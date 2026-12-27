import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s40442 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 6936804524210208047140) (lf 57349)) (node (lf 15503515783) (lf 1116971880478392336) (lf 15503515783) (lf 15503515783)) (node (lf 15503777927) (lf 950349690858405902) (lf 15503777927) (lf 15503777927)) (node (lf 16443580645) (lf 1044909887320621064) (lf 16443580645) (lf 16443580645))) (node (node (lf 40133852274697) (lf 3277107) (lf 9002857878166480322602) (lf 40133852274697)) (node (lf 130303739076749) (lf 16643981342) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644899552838074382) (lf 116009483239460) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023324234301610) (lf 8707655913298387664908) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113809185431691) (lf 3309929) (lf 107764756545596) (lf 113809185431691)) (node (lf 12685090965) (lf 138554572243056) (lf 12685090965) (lf 12685090965)) (node (lf 1777863) (lf 950367285863284792) (lf 1777863) (lf 1777863)) (node (lf 62129722695761) (lf 792721505279934484) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253527) (lf 13087801408) (lf 1253527) (lf 1253527)) (node (lf 4362592287) (lf 8265069196502723313736) (lf 4362592287) (lf 4362592287)) (node (lf 6241820749) (lf 630578719991365640) (lf 6241820749) (lf 6241820749)) (node (lf 2023655) (lf 10738073650) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597575) (lf 3195149) (lf 1044925280483409956) (lf 1597575)) (node (lf 57728185999397) (lf 9150512881256066826256) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668906181) (lf 1071972719321268238) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 6051198665889813790732) (lf 16577798375) (lf 16577798375))) (node (node (lf 684626317392527492) (lf 3260741) (lf 7231952435987167510576) (lf 684626317392527492)) (node (lf 4228210727) (lf 112161729380396) (lf 4228210727) (lf 4228210727)) (node (lf 62128917192783) (lf 1004406082137194534) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127639757) (lf 104463000387596) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361882121) (lf 3228021) (lf 129755123646526) (lf 44531361882121)) (node (lf 12819308695) (lf 1116987273641295912) (lf 12819308695) (lf 12819308695)) (node (lf 8120901717) (lf 1062965523153518652) (lf 8120901717) (lf 8120901717)) (node (lf 132507124957360) (lf 1071938082557263892) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 101715631349897) (lf 16644595832) (lf 101715631349897) (lf 101715631349897)) (node (lf 1441187618913452080) (lf 1004392885984198664) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 2089183) (lf 87970057682952) (lf 2089183) (lf 2089183)) (node (lf 9187586568371679461560) (lf 1098981673909780540) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 4630814725) (lf 3490073) (lf 8560081975002093977638) (lf 4630814725)) (node (lf 26941055131661) (lf 900803493189976088) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 1071972719723921428) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487820872) (lf 1044923083876270092) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624270987) (lf 3211601) (lf 8560172052492199690288) (lf 13624270987)) (node (lf 7583703085) (lf 139650862661696) (lf 7583703085) (lf 7583703085)) (node (lf 101553901350691461298487312) (lf 1099000916034355242) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9298240007368015970476) (lf 134149814779916) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 6493974569610265067656) (lf 3416479) (lf 15972810832) (lf 6493974569610265067656)) (node (lf 1515673) (lf 1117009263874179112) (lf 1515673) (lf 1515673)) (node (lf 14564270233) (lf 1062972120760156228) (lf 14564270233) (lf 14564270233)) (node (lf 13724936101522781798484) (lf 765703206855852070) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10551960982613777399830) (lf 918841539252813888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 1062972116733624328) (lf 581699) (lf 581699)) (node (lf 876647) (lf 6789149491433807593480) (lf 876647) (lf 876647)) (node (lf 2056435) (lf 15570567272) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9597689991) (lf 3227943) (lf 130853024677926) (lf 9597689991)) (node (lf 59926403915789) (lf 7822338305145354944536) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 130856044986478) (lf 130306960629957) (lf 130306960629957)) (node (lf 1117020816129425608) (lf 8707610877302113878028) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112709673787525) (lf 3318163) (lf 134152230699056) (lf 112709673787525)) (node (lf 91882494649641645356941328) (lf 116562057658446) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 134704470204565) (lf 14161412144) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203907735759) (lf 792711605111881742) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1243039678253408274) (lf 13087473688) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 137451571331226) (lf 9298059838636526469184) (lf 137451571331226) (lf 137451571331226)) (node (lf 2056413) (lf 15570985064) (lf 2056413) (lf 2056413)) (node (lf 16443547861) (lf 1044928582776586282) (lf 16443547861) (lf 16443547861))) (node (node (lf 417827) (lf 83572547584016) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 950360685840629772) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 792708306576998408) (lf 1925283) (lf 1925283)) (node (lf 1139548160517701820) (lf 6789167521225479897124) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 155655) (lf 3293443) (lf 101166076067876) (lf 155655)) (node (lf 22542605918217) (lf 1080943082922639376) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 1004396184921784334) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 8781695088973470040072) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760533807327459983364) (lf 3244349) (lf 107763548586026) (lf 79791760533807327459983364)) (node (lf 8707709974640019669132) (lf 12885426216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978770998051014) (lf 1062972118612672548) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727060930637) (lf 6936804511016068513804) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 927820697673220230) (lf 3260781) (lf 12617121852) (lf 927820697673220230)) (node (lf 16443187349) (lf 139654889193596) (lf 16443187349) (lf 16443187349)) (node (lf 2023635) (lf 1062965522885083192) (lf 2023635) (lf 2023635)) (node (lf 13577312605488510992464) (lf 882793497827508244) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 31337759285257) (lf 13691543628) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581247) (lf 8265069198701746569292) (lf 1581247) (lf 1581247)) (node (lf 15101305037) (lf 720654014831771656) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543863466164312) (lf 846777895753318456) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1335443) (lf 3375377) (lf 8707908128071660404772) (lf 1335443)) (node (lf 57727649128457) (lf 94568200896536) (lf 57727649128457) (lf 57727649128457)) (node (lf 1044953874296258756) (lf 14966439950) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040911047) (lf 8707529812508821061644) (lf 16040911047) (lf 16040911047))) (node (node (lf 900803498022609030) (lf 3424585) (lf 7010609521500759752752) (lf 900803498022609030)) (node (lf 7449600043) (lf 131952938975276) (lf 7449600043) (lf 7449600043)) (node (lf 62127843418185) (lf 1071972720931880998) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823949) (lf 107761535320076) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10035389090457605750792) (lf 3252619) (lf 13153992772) (lf 10035389090457605750792)) (node (lf 16577454247) (lf 954868679756480552) (lf 16577454247) (lf 16577454247)) (node (lf 6510288921) (lf 1098994320172548156) (lf 6510288921) (lf 6510288921)) (node (lf 8255332403) (lf 765702107344224292) (lf 8255332403) (lf 8255332403))) (node (node (lf 7969714099905612644488) (lf 17046683683) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691389089) (lf 116007603945480) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457348696) (lf 10738532360) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8523849851) (lf 107762877595716) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13221568645) (lf 3440927) (lf 8781478932684030279718) (lf 13221568645)) (node (lf 59926403964965) (lf 1134990677302902808) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 116009483894820) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205487591464) (lf 10738565132) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1155085) (lf 3375445) (lf 1044931877553176624) (lf 1155085)) (node (lf 4362477585) (lf 123158724870216) (lf 4362477585) (lf 4362477585)) (node (lf 1745107) (lf 122607358066736) (lf 1745107) (lf 1745107)) (node (lf 69826572574827) (lf 828750301896310798) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 792721505079378056) (lf 3539325) (lf 130857453863016) (lf 792721505079378056)) (node (lf 16711622809) (lf 1144037459110920232) (lf 16711622809) (lf 16711622809)) (node (lf 1007709) (lf 127550328823888) (lf 1007709) (lf 1007709)) (node (lf 16712114419) (lf 846768000148668454) (lf 16712114419) (lf 16712114419))) (node (node (lf 123705863905425) (lf 1144021520621748288) (lf 123705863905425) (lf 123705863905425)) (node (lf 1613893) (lf 14161084424) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 8781397851398063046664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727329366077) (lf 15973220462) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10134610055) (lf 3244331) (lf 792726998274670634) (lf 10134610055)) (node (lf 130304007577771) (lf 9150539907251877609496) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062970472097464516) (lf 950350791846445092) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449976939) (lf 7231889365801174908940) (lf 7449976939) (lf 7449976939))) (node (node (lf 918813498284261508) (lf 3473761) (lf 8707709980683172020280) (lf 918813498284261508)) (node (lf 132504104607889) (lf 138552290541646) (lf 132504104607889) (lf 132504104607889)) (node (lf 9002984002601856041108) (lf 116011093688370) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144046262788374758) (lf 101164599672846) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117108257235091) (lf 1144021517937393688) (lf 117108257235091) (lf 117108257235091)) (node (lf 1423205656265465900) (lf 9371864829330008408128) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1826971) (lf 1099008065611399276) (lf 1826971) (lf 1826971)) (node (lf 8523817079) (lf 96767761072176) (lf 8523817079) (lf 8523817079))) (node (node (lf 1351717) (lf 94567664025616) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 950367282910494732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 96766150443016) (lf 1876069) (lf 1876069)) (node (lf 14093884496544902529118) (lf 8707628904894762926116) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 8560136017098110894116) (lf 1106053)) (node (lf 57727649128487) (lf 7527172381168909221904) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877828) (lf 950360685974847502) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 129751499767816) (lf 15369543845) (lf 15369543845))) (node (node (lf 79791760605869320014209028) (lf 3408193) (lf 11409162282) (lf 79791760605869320014209028)) (node (lf 3288686607) (lf 14227767336) (lf 3288686607) (lf 3288686607)) (node (lf 8781650092016033906830) (lf 14161313828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68726792429613) (lf 101164465455116) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1187857) (lf 3375473) (lf 9003074060844199149628) (lf 1187857)) (node (lf 16443023509) (lf 123151745089566) (lf 16443023509) (lf 16443023509)) (node (lf 1826967) (lf 1098994319904112696) (lf 1826967) (lf 1826967)) (node (lf 13577312604388730732592) (lf 10738630676) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 88520954929301) (lf 14228676692) (lf 88520954929301) (lf 88520954929301)) (node (lf 1581121) (lf 8855446074954330406990) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 81372987424776) (lf 16980353229) (lf 16980353229)) (node (lf 13872496542763149099064) (lf 1062950677867495480) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 8781713118765142343716) (lf 1409359877)) (node (lf 3020251147) (lf 113259898847256) (lf 3020251147) (lf 3020251147)) (node (lf 1044953874296242312) (lf 950356288330924052) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9076870068535266164902) (lf 765699906978791436) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1812045835) (lf 3375437) (lf 8707709976285125509168) (lf 1812045835)) (node (lf 7449600015) (lf 109964048269376) (lf 7449600015) (lf 7449600015)) (node (lf 62127843418129) (lf 14966636582) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057627309) (lf 9395896332) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 97316511015053) (lf 3449251) (lf 129755526299716) (lf 97316511015053)) (node (lf 135252279607446) (lf 1135012667535654952) (lf 135252279607446) (lf 135252279607446)) (node (lf 15101272277) (lf 14966816828) (lf 15101272277) (lf 15101272277)) (node (lf 66528306159701) (lf 855774099891798052) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7969822190145161560200) (lf 109962102112286) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115557105825) (lf 950362884595482632) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709958095064) (lf 6936714436824497684488) (lf 123709958095064) (lf 123709958095064)) (node (lf 8523833451) (lf 13154648132) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 11074183301) (lf 3178789) (lf 107763280150566) (lf 11074183301)) (node (lf 33538393350181) (lf 7379562404179991855128) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928551661581) (lf 116010289201200) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835915977) (lf 6936714439023520940044) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017446539126980612) (lf 3490133) (lf 11811815472) (lf 81000834017446539126980612)) (node (lf 26941055115281) (lf 139651399532616) (lf 26941055115281) (lf 26941055115281)) (node (lf 1744981) (lf 1004406082808283184) (lf 1744981) (lf 1744981)) (node (lf 7584211023) (lf 1098966279539032078) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422724115) (lf 3441023) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184537) (lf 7527172396562072010796) (lf 136902151184537) (lf 136902151184537)) (node (lf 679963) (lf 130856849883216) (lf 679963) (lf 679963)) (node (lf 139104933028069) (lf 1098969579281874982) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 123156108083344) (lf 1144024269602144328) (lf 123156108083344) (lf 123156108083344)) (node (lf 55531042021381) (lf 116009215295500) (lf 55531042021381) (lf 55531042021381)) (node (lf 1876163) (lf 7231889363602151653384) (lf 1876163) (lf 1876163)) (node (lf 14020088513050138345532) (lf 6789149506826970382372) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 9002803834970951778346) (lf 13356032135)) (node (lf 130303739125901) (lf 11543085086) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 1004399484933111844) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846266603) (lf 8781415867995595816972) (lf 16846266603) (lf 16846266603))) (node (node (lf 918828891648401540) (lf 3162467) (lf 107764488110136) (lf 918828891648401540)) (node (lf 1080969475564863632) (lf 136353669906516) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 729111) (lf 129756532932658) (lf 729111) (lf 729111)) (node (lf 1144045712696983758) (lf 9530114062) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14295441557) (lf 1335336) (lf 14295441557) (lf 14295441557)) (node (lf 16980123837) (lf 9298113881832055013440) (lf 16980123837) (lf 16980123837)) (node (lf 2056395) (lf 1099009165123027054) (lf 2056395) (lf 2056395)) (node (lf 16712130803) (lf 882802294725836848) (lf 16712130803) (lf 16712130803))) (node (node (lf 10773348921001831055364) (lf 113259361976336) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670172895966150788) (lf 1062972117002059788) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 7231970428395444469768) (lf 7047258149) (lf 7047258149)) (node (lf 115457101795695841518534718) (lf 7010555471708161441828) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 8707718976887310499876) (lf 1597573)) (node (lf 31339370061861) (lf 8265060158517142978576) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485861384) (lf 1004407180038225934) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274567) (lf 639588118269378572) (lf 7047274567) (lf 7047274567))) (node (node (lf 84122371432581) (lf 3547567) (lf 129753781469226) (lf 84122371432581)) (node (lf 7449485351) (lf 16912449576) (lf 7449485351) (lf 7449485351)) (node (lf 44535523155985) (lf 116009617211430) (lf 44535523155985) (lf 44535523155985)) (node (lf 110016824868412175078228012) (lf 8707709956493916209164) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 26939175854089) (lf 3482023) (lf 882809985938522174) (lf 26939175854089)) (node (lf 134152767963284) (lf 954868679756480542) (lf 134152767963284) (lf 134152767963284)) (node (lf 9076798002143725928598) (lf 950367286131720252) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 132507057856689) (lf 8707655917696434176020) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88520954912905) (lf 16107724912) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738222010417) (lf 1004380791356112904) (lf 35738222010417) (lf 35738222010417)) (node (lf 1040479) (lf 792721504474628104) (lf 1040479) (lf 1040479)) (node (lf 136904835801273) (lf 882808891795603516) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 2483134469) (lf 3326229) (lf 8560054953404329705510) (lf 2483134469)) (node (lf 1053936882281627786) (lf 136349643374616) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13758980235) (lf 950367283447365652) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642313) (lf 846764700271607820) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403029131) (lf 3440975) (lf 7231979457584931782704) (lf 10403029131)) (node (lf 1450033) (lf 123158187999296) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 1004407181917274154) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127393965) (lf 8781713105571002810380) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 88520417976457) (lf 3187075) (lf 1099005860212703312) (lf 88520417976457)) (node (lf 66524816023593) (lf 1135017065582231592) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272265) (lf 14966833214) (lf 15101272265) (lf 15101272265)) (node (lf 66528306045013) (lf 1062939682751217700) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1269907) (lf 918841537910636588) (lf 1269907) (lf 1269907)) (node (lf 869299194305118368) (lf 122604673957896) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123709958062240) (lf 8781388844198808289288) (lf 123709958062240) (lf 123709958062240)) (node (lf 2072827) (lf 1310800) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1105927) (lf 3309861) (lf 8781695105466144456742) (lf 1105927)) (node (lf 59927477755949) (lf 7527172385566955733016) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344827939109294114897932) (lf 122608164274236) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803273) (lf 8707601870102859120652) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 95117487743115) (lf 3490135) (lf 8781713125362212110384) (lf 95117487743115)) (node (lf 35737416572945) (lf 131955086458956) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762089264516544363790356) (lf 1062965522348212272) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735787) (lf 765690007347609614) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1220629) (lf 10939924496) (lf 1220629) (lf 1220629)) (node (lf 104466222497946) (lf 8265096202707324796972) (lf 104466222497946) (lf 104466222497946)) (node (lf 104576584825608356753915930) (lf 1062977070374420584) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712114389) (lf 828755800662409258) (lf 16712114389) (lf 16712114389))) (node (node (lf 1008911880453030032) (lf 1144030866671910996) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 117111747322053) (lf 1004393985764278284) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 93467615510536) (lf 1892547) (lf 1892547)) (node (lf 139104664527037) (lf 8707610890496253411364) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 22541666164741) (lf 3260721) (lf 7231970447087142141994) (lf 22541666164741)) (node (lf 130304812916909) (lf 13825064990) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929465414) (lf 950362886474530852) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 7010555458514021908492) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 3342691) (lf 129754720993336) (lf 5301739535)) (node (lf 168232929878050) (lf 136354475212896) (lf 168232929878050) (lf 168232929878050)) (node (lf 974871) (lf 1826866) (lf 974871) (lf 974871)) (node (lf 62129856946225) (lf 134149948997646) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080579607) (lf 13087637548) (lf 2080579607) (lf 2080579607)) (node (lf 12953559213) (lf 9372081002112122585152) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 16376389748) (lf 1810525) (lf 1810525)) (node (lf 17114783987) (lf 1071953479075741744) (lf 17114783987) (lf 17114783987))) (node (node (lf 1026915284114751620) (lf 136349106503696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503794375) (lf 14161117196) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 104462731952136) (lf 7852564549) (lf 7852564549)) (node (lf 1148555359906676926) (lf 8707655926492527198244) (lf 1148555359906676926) (lf 1148555359906676926)))))) (node (node (node (node (node (lf 90117) (lf 3227907) (lf 8560118002699601379364) (lf 90117)) (node (lf 126455045701766) (lf 864770297587630096) (lf 126455045701766) (lf 126455045701766)) (node (lf 8486430125394151096454) (lf 1004392886386851854) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 1071931485487497224) (lf 15638241477) (lf 15638241477))) (node (node (lf 40134926016521) (lf 3309875) (lf 103365502009386) (lf 40134926016521)) (node (lf 6936768500368374268044) (lf 16912449566) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813078204559) (lf 1044951123033391140) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 8781442889593360089100) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431687) (lf 3342697) (lf 1044938474622943292) (lf 113809185431687)) (node (lf 16443220153) (lf 139654083887216) (lf 16443220153) (lf 16443220153)) (node (lf 2023641) (lf 122607895183416) (lf 2023641) (lf 2023641)) (node (lf 62129722695729) (lf 87970862743572) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1237139) (lf 13422362659) (lf 1237139) (lf 1237139)) (node (lf 8523358271) (lf 8855365006862502707272) (lf 8523358271) (lf 8523358271)) (node (lf 8389369941) (lf 8559919828922833928200) (lf 8389369941) (lf 8389369941)) (node (lf 2039929) (lf 127554087092274) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1204363) (lf 3244301) (lf 1062939679261327396) (lf 1204363)) (node (lf 57727112224777) (lf 8855446040869469945872) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502109321) (lf 1071979316391034894) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 6272559594774731063308) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379382255801213173892) (lf 3293509) (lf 828759093828583472) (lf 7379382255801213173892)) (node (lf 2886000655) (lf 113261241024556) (lf 2886000655) (lf 2886000655)) (node (lf 53331750412305) (lf 1044951123167608870) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127639725) (lf 882782498147827724) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44533509398541) (lf 3277173) (lf 130854635290686) (lf 44533509398541)) (node (lf 12416508055) (lf 900825483422728232) (lf 12416508055) (lf 12416508055)) (node (lf 5973385241) (lf 1062972120223285308) (lf 5973385241) (lf 5973385241)) (node (lf 132506990739632) (lf 127553281785876) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 119307817394313) (lf 16912769148) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115691421873) (lf 1004393985495842824) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843297) (lf 1044923083607834632) (lf 1843297) (lf 1843297)) (node (lf 1121531562716496056) (lf 12617777212) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 9463472261) (lf 3522841) (lf 8707655927592038826022) (lf 9463472261)) (node (lf 59926672416811) (lf 927825091356852248) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388921869) (lf 1098994317488193556) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751488355205487820840) (lf 1062937482385784844) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476885643) (lf 3244369) (lf 8707746005082144538672) (lf 11476885643)) (node (lf 4362477609) (lf 112163608428616) (lf 4362477609) (lf 4362477609)) (node (lf 101553901350691461298454544) (lf 14161362986) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9298226494919463764140) (lf 720657313769357326) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 720655664502898824) (lf 3441021) (lf 16375513168) (lf 720655664502898824)) (node (lf 2039993) (lf 1135023662652096552) (lf 2039993) (lf 2039993)) (node (lf 16711884953) (lf 1071972722945146948) (lf 16711884953) (lf 16711884953)) (node (lf 13724936103172250566740) (lf 792724804620124198) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10551960982613777399822) (lf 1008911880586788928) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 1071972718918615048) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 6936723444023752441864) (lf 942183) (lf 942183)) (node (lf 2056427) (lf 1071986464424575084) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134560903) (lf 3326247) (lf 134151559610406) (lf 10134560903)) (node (lf 59927477723149) (lf 9150503878454858579992) (lf 59927477723149) (lf 59927477723149)) (node (lf 121509793800333) (lf 130856850292846) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117024664621465800) (lf 91268860657676) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 112711552868493) (lf 3375457) (lf 12616958002) (lf 112711552868493)) (node (lf 106114751766673) (lf 123159127523406) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834406084) (lf 14966718512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203773485263) (lf 8707655914397899292686) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182981044251920580612) (lf 1080971123154092056) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548349) (lf 7822338327135587500096) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 15571083368) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513108) (lf 1062942981286101034) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1351843) (lf 9150269686876188377104) (lf 1351843) (lf 1351843)) (node (lf 125907571875973) (lf 1004403881369075724) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990851) (lf 8560081958509419560968) (lf 1990851) (lf 1990851)) (node (lf 9335178535360133824700) (lf 6936741473815424745508) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 7010609514903689986084) (lf 155659)) (node (lf 57727112241189) (lf 1143993478645350416) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 1004399483456716814) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 9003056017858387312648) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605864921497911300) (lf 3277117) (lf 1044928579018293290) (lf 79791760605864921497911300)) (node (lf 8707709976289488437388) (lf 13422362664) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 999912930287337614) (lf 1071972720797663268) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727060930605) (lf 7231952416195958210572) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113259362508938) (lf 3309933) (lf 8707908141265799938108) (lf 113259362508938)) (node (lf 12684927125) (lf 105557411561502) (lf 12684927125) (lf 12684927125)) (node (lf 1728663) (lf 1062972119954849848) (lf 1728663) (lf 1728663)) (node (lf 13577312605488510992432) (lf 1044923084413141012) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10330573011789929414664) (lf 13691805772) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114341567) (lf 8855365009061525962828) (lf 17114341567) (lf 17114341567)) (node (lf 16980386013) (lf 8707502788712033533960) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466164280) (lf 882806692772347960) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1597587) (lf 3440913) (lf 8781695104366632828964) (lf 1597587)) (node (lf 57728185999369) (lf 105563317338136) (lf 57728185999369) (lf 57728185999369)) (node (lf 972888033719779464) (lf 950349691261059092) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911015) (lf 81373255860236) (lf 16040911015) (lf 16040911015))) (node (node (lf 900803498022609028) (lf 3457353) (lf 7231970450385677025328) (lf 900803498022609028)) (node (lf 7449436175) (lf 136350985551916) (lf 7449436175) (lf 7449436175)) (node (lf 44535388905489) (lf 1071979318001647654) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057823917) (lf 1044912086343876620) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035389090457605734408) (lf 3375481) (lf 8707908145663846449220) (lf 10035389090457605734408)) (node (lf 104465954029718) (lf 1008911876090232872) (lf 104465954029718) (lf 104465954029718)) (node (lf 8120901705) (lf 12617146428) (lf 8120901705) (lf 8120901705)) (node (lf 1126035163149394130) (lf 792723705108496420) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 7969822190145161576596) (lf 17046986878) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115691323553) (lf 122604673712136) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457348688) (lf 6125057697579801018376) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 8389615731) (lf 1044942876427747396) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 10000375941) (lf 3473695) (lf 101166210285606) (lf 10000375941)) (node (lf 33538124898317) (lf 1143997876691861528) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388872717) (lf 122606553661476) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205353373736) (lf 6272631652368769122316) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 42334217707533) (lf 3391829) (lf 1062946276331094064) (lf 42334217707533)) (node (lf 7583834161) (lf 131954818023496) (lf 7583834161) (lf 7583834161)) (node (lf 1728707) (lf 950360688256548912) (lf 1728707) (lf 1728707)) (node (lf 69826572574823) (lf 87970460336142) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 792721505079361672) (lf 3359103) (lf 134155988795496) (lf 792721505079361672)) (node (lf 12953526425) (lf 1117024657037197352) (lf 12953526425) (lf 12953526425)) (node (lf 761883) (lf 127550328922192) (lf 761883) (lf 761883)) (node (lf 139104664576213) (lf 91270203179046) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 123708011454617) (lf 918844288233209928) (lf 123708011454617) (lf 123708011454617)) (node (lf 46734412161093) (lf 14966390792) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 91268592222216) (lf 1892581) (lf 1892581)) (node (lf 14020088513050675347548) (lf 16375873652) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11208351879) (lf 3260715) (lf 8560081977201117233194) (lf 11208351879)) (node (lf 103915460059301) (lf 9298167903037351002136) (lf 103915460059301) (lf 103915460059301)) (node (lf 990904631520952460) (lf 1004393987374891044) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315742763) (lf 765688907835981836) (lf 7315742763) (lf 7315742763))) (node (node (lf 7527046280383705464964) (lf 3490145) (lf 103366441533496) (lf 7527046280383705464964)) (node (lf 105564995944592) (lf 139651802185806) (lf 105564995944592) (lf 105564995944592)) (node (lf 9003002017000365523092) (lf 116011630624818) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1080995317913796814) (lf 103363622961166) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295408787) (lf 1335326) (lf 14295408787) (lf 14295408787)) (node (lf 173731159187500) (lf 8265069192104676802624) (lf 173731159187500) (lf 173731159187500)) (node (lf 1728715) (lf 1099008066416705644) (lf 1728715) (lf 1728715)) (node (lf 8121147495) (lf 828759099197292592) (lf 8121147495) (lf 8121147495))) (node (node (lf 10773096719422698307588) (lf 105562780467216) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7822338331541218279556) (lf 116007872626700) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 8560117987306438590472) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544902398014) (lf 93469494558756) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8707709969688055742500) (lf 1138821)) (node (lf 31338833174537) (lf 8265042144118633463824) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135164195684672269221896) (lf 1004403881503293454) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9003074085041038983332) (lf 130851011411976) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 84122371432583) (lf 3440961) (lf 8707908131370195288106) (lf 84122371432583)) (node (lf 7449485355) (lf 15033172008) (lf 7449485355) (lf 7449485355)) (node (lf 44535523156041) (lf 14966620196) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792233005) (lf 7231970430594467725324) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9346855575561) (lf 3408241) (lf 129754989428796) (lf 9346855575561)) (node (lf 103366442385556) (lf 900814488306286622) (lf 103366442385556) (lf 103366442385556)) (node (lf 2023623) (lf 14161477688) (lf 2023623) (lf 2023623)) (node (lf 132507192107241) (lf 6494019607249497178132) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84122774184073) (lf 15033720928) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356260921) (lf 1004379691844468744) (lf 35738356260921) (lf 35738356260921)) (node (lf 1135030266232471756) (lf 738678308946083848) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 136905775456441) (lf 1071957877122252856) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 2483101701) (lf 3227925) (lf 129753378816036) (lf 2483101701)) (node (lf 10994736873683535806474) (lf 116558433779736) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5302231115) (lf 1004399483859370004) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 792721504743063564) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3457357) (lf 8781496952580097933360) (lf 2885787659)) (node (lf 11142328850567661961254) (lf 112163071557696) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 62128917192777) (lf 1004399485335765034) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590605) (lf 8707908114877520871436) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 88520417992841) (lf 3473785) (lf 130855037943876) (lf 88520417992841)) (node (lf 1107989974287171734) (lf 1144019866924613672) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14564368585) (lf 1044951124778221630) (lf 14564368585) (lf 14564368585)) (node (lf 68727329415253) (lf 882795697656070180) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269787) (lf 138546786926627) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 1004406080123928584) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013431976714764448) (lf 7231862342004387381256) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17114833147) (lf 127554087092304) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 1044926379995037734) (lf 13221666949)) (node (lf 26941055082509) (lf 7527136356769936703512) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 122607358967856) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803301) (lf 7231862344203410636812) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887797121270329483274) (lf 3539285) (lf 8707908134668730171440) (lf 9887797121270329483274)) (node (lf 62125695672361) (lf 113263388508236) (lf 62125695672361) (lf 62125695672361)) (node (lf 51132995510293) (lf 950367285326413872) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523735147) (lf 10738581518) (lf 8523735147) (lf 8523735147))) (node (node (lf 3422740499) (lf 3473791) (lf 3422740499) (lf 3422740499)) (node (lf 12819341483) (lf 8855337969871575646252) (lf 12819341483) (lf 12819341483)) (node (lf 1007691) (lf 1728592) (lf 1007691) (lf 1007691)) (node (lf 139104933028053) (lf 11141382182) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 123158188531864) (lf 927853686511222860) (lf 123158188531864) (lf 123158188531864)) (node (lf 97926681079912863791333380) (lf 122606285062156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 765686708812726280) (lf 1876131) (lf 1876131)) (node (lf 14020088509751603462204) (lf 6936723459416915230756) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 7305658333200028598407) (lf 3522863) (lf 96768432144426) (lf 7305658333200028598407)) (node (lf 103915728511141) (lf 12885426206) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062970472097415308) (lf 116009482993700) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906726091) (lf 9002776796880513089548) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 3228003) (lf 1062950674377605176) (lf 1171471)) (node (lf 131954281685136) (lf 138552693194836) (lf 131954281685136) (lf 131954281685136)) (node (lf 778263) (lf 130856849883186) (lf 778263) (lf 778263)) (node (lf 1974385) (lf 8707908115977032499214) (lf 1974385) (lf 1974385))) (node (node (lf 14295408773) (lf 548904) (lf 14295408773) (lf 14295408773)) (node (lf 1548461) (lf 9371954901322555981888) (lf 1548461) (lf 1548461)) (node (lf 1663131) (lf 15973638254) (lf 1663131) (lf 1663131)) (node (lf 17114800375) (lf 96767761317936) (lf 17114800375) (lf 17114800375))) (node (node (lf 10773348923200854310916) (lf 116557896908816) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 1071972719187050508) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 8560136001704948105224) (lf 7852630117) (lf 7852630117)) (node (lf 140204310388927) (lf 7231916400593078714404) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 104464611000356) (lf 1138823)) (node (lf 26940786647049) (lf 8855355968876922372112) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147973) (lf 950367283044712462) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 8559928838321111941132) (lf 7047274535) (lf 7047274535))) (node (node (lf 110510650499205) (lf 3178821) (lf 130853293113386) (lf 110510650499205)) (node (lf 4228259855) (lf 17046683688) (lf 4228259855) (lf 4228259855)) (node (lf 53331750412361) (lf 950360687585460262) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091627) (lf 8781496932788888633356) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44531361898505) (lf 3506545) (lf 107764890763326) (lf 44531361898505)) (node (lf 134153036398740) (lf 1116998268757737502) (lf 134153036398740) (lf 134153036398740)) (node (lf 1777753) (lf 116011093852220) (lf 1777753) (lf 1777753)) (node (lf 132507124990184) (lf 96766955749396) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 101715631349909) (lf 16643981347) (lf 101715631349909) (lf 101715631349909)) (node (lf 1441187619047702584) (lf 950340894362599432) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778271) (lf 87970057437192) (lf 778271) (lf 778271)) (node (lf 1121531563521933528) (lf 103364831084604) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4630618117) (lf 3375385) (lf 93469628776486) (lf 4630618117)) (node (lf 1417261) (lf 138548666662936) (lf 1417261) (lf 1417261)) (node (lf 15772278987) (lf 1044951121959649300) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642281) (lf 855771899526365196) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476770955) (lf 3457359) (lf 8707718983484380266544) (lf 11476770955)) (node (lf 3288703017) (lf 131954281152576) (lf 3288703017) (lf 3288703017)) (node (lf 101553901350691461298487368) (lf 1004410480452206634) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9298240007368016167116) (lf 9003074034455920082956) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 97316510998665) (lf 3219847) (lf 15570108496) (lf 97316510998665)) (node (lf 66524816023577) (lf 1135019264605519912) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711950553) (lf 116011630723140) (lf 16711950553) (lf 16711950553)) (node (lf 68727329300565) (lf 1071946882005975076) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1269899) (lf 1008913530458210348) (lf 1269899) (lf 1269899)) (node (lf 869299194305052832) (lf 1044951121154342920) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 843877) (lf 90169080578056) (lf 843877) (lf 843877)) (node (lf 17114816755) (lf 1062977066146562152) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1006706695) (lf 3326245) (lf 9003056034351061729318) (lf 1006706695)) (node (lf 59926672416781) (lf 7822320290746845429784) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871749) (lf 122608298491966) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052579048063176) (lf 9002749775282748817420) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 112709673787531) (lf 3359067) (lf 9003074054247129382960) (lf 112709673787531)) (node (lf 62126769446953) (lf 136353133035596) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400632852) (lf 1062972119417978928) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192090831) (lf 8560054940210190172174) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46730922074131) (lf 13087408144) (lf 46730922074131) (lf 46730922074131)) (node (lf 137451705696426) (lf 8855392013067104190508) (lf 137451705696426) (lf 137451705696426)) (node (lf 1827037) (lf 1071984268823871592) (lf 1827037) (lf 1827037)) (node (lf 139104664461525) (lf 846770199171924010) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 303139) (lf 1080987068958376032) (lf 303139) (lf 303139)) (node (lf 125907840344261) (lf 1004396184787566604) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 6789194527430081380360) (lf 1892515) (lf 1892515)) (node (lf 1139548161054703836) (lf 8781397866791225835556) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 40133852209157) (lf 3309873) (lf 846770193803214890) (lf 40133852209157)) (node (lf 130304007577741) (lf 14227767326) (lf 130304007577741) (lf 130304007577741)) (node (lf 100948774286038799349235726) (lf 1004406082002976804) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 7231916387398939181068) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080497675) (lf 3178857) (lf 8707718990081450033212) (lf 2080497675)) (node (lf 1378164161560985618) (lf 138553498501216) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 103367511432038938879508502) (lf 950362887816708152) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 62129856913489) (lf 738678309751390228) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080563219) (lf 12885426211) (lf 2080563219) (lf 2080563219)) (node (lf 16980123837) (lf 7600977402648716738632) (lf 16980123837) (lf 16980123837)) (node (lf 6510321749) (lf 720652915320127496) (lf 6510321749) (lf 6510321749)) (node (lf 2023667) (lf 1098975076840013872) (lf 2023667) (lf 2023667))) (node (node (lf 1368103) (lf 138548129792016) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 14966423564) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 882780299124572168) (lf 7852564517) (lf 7852564517)) (node (lf 1148553160883421374) (lf 8781442902787499622436) (lf 1148553160883421374) (lf 1148553160883421374)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 8707691955289546227748) (lf 155653)) (node (lf 26940786663461) (lf 900799095143464976) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 950350790370050062) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 9127460872) (lf 15638241445) (lf 15638241445))) (node (node (lf 40134926082057) (lf 3326259) (lf 882798990822244394) (lf 40134926082057)) (node (lf 8707709976289488486564) (lf 17046683678) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532717199) (lf 1044957720103157796) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792478765) (lf 9002803818478277361676) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 79174434898054) (lf 3178861) (lf 1062952873400860732) (lf 79174434898054)) (node (lf 12416491669) (lf 138555109113976) (lf 12416491669) (lf 12416491669)) (node (lf 1777815) (lf 1044951124375568440) (lf 1777815) (lf 1777815)) (node (lf 62129722499121) (lf 828750302298963988) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1237127) (lf 13423108168) (lf 1237127) (lf 1237127)) (node (lf 69823350956063) (lf 9298113886230101524552) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369933) (lf 8707493781512778776584) (lf 8389369933) (lf 8389369933)) (node (lf 66528440295481) (lf 129753110380594) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1335435) (lf 3293453) (lf 1071946878650286116) (lf 1335435)) (node (lf 31339370061833) (lf 10200793112) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595131529) (lf 1098994317085540366) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 6493920523659648335884) (lf 15638257831) (lf 15638257831))) (node (node (lf 900799099506311300) (lf 3342661) (lf 8560118009296671146032) (lf 900799099506311300)) (node (lf 7449436199) (lf 116559775957036) (lf 7449436199) (lf 7449436199)) (node (lf 62127843434513) (lf 1044957720237375526) (lf 62127843434513) (lf 62127843434513)) (node (lf 130307900154029) (lf 8560172032700990390284) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44533509398537) (lf 3309941) (lf 1044942872669454404) (lf 44533509398537)) (node (lf 16577405095) (lf 918839882200645672) (lf 16577405095) (lf 16577405095)) (node (lf 6510288969) (lf 1071972722408276028) (lf 6510288969) (lf 6510288969)) (node (lf 1990771) (lf 129752305074196) (lf 1990771) (lf 1990771))) (node (node (lf 119309428007049) (lf 16912449603) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115691421857) (lf 1004396184519131144) (lf 106115691421857) (lf 106115691421857)) (node (lf 12986944728738600517712) (lf 1062937482117349384) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1121530463204868280) (lf 1044939577892864062) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 10000343173) (lf 3359007) (lf 96768163708966) (lf 10000343173)) (node (lf 33538124898341) (lf 1008889885857480728) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551710789) (lf 14161182740) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807456308923179341512744) (lf 1071944681640542220) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624500363) (lf 3293521) (lf 8781532981377116962864) (lf 13624500363)) (node (lf 3288670225) (lf 113263120072776) (lf 3288670225) (lf 3288670225)) (node (lf 101553901350691461164236816) (lf 14966669354) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9298240007367613317292) (lf 738678309348737038) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 792713258540826760) (lf 3473789) (lf 8781713156148537688168) (lf 792713258540826760)) (node (lf 12953526425) (lf 1080987063388209192) (lf 12953526425) (lf 12953526425)) (node (lf 9150593986187708924056) (lf 1098994320709419076) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 139104933028083) (lf 91270202933286) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10551960982613777367054) (lf 1008913531800387648) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 1071979315988381704) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 8560036922513145774088) (lf 942187) (lf 942187)) (node (lf 2072701) (lf 1099008062188847212) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208302727) (lf 3424553) (lf 6936768498711723900970) (lf 11208302727)) (node (lf 97318390292645) (lf 8265069170114444247064) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 1728672) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117024664621449416) (lf 6494019602851450667020) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 112711552835717) (lf 3408225) (lf 15570108466) (lf 112711552835717)) (node (lf 132504104607917) (lf 131955220676686) (lf 132504104607917) (lf 132504104607917)) (node (lf 8117540287063797563540) (lf 116010825220146) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140203773452495) (lf 8781442890692871716878) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1243039678052057092) (lf 1134990677302861848) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 68723839311917) (lf 8265060184905422045248) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827019) (lf 1071986467847127148) (lf 1827019) (lf 1827019)) (node (lf 2023543) (lf 1098971778305130538) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 9663922192) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 950362884863918092) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 8707655911099364409352) (lf 1990819) (lf 1990819)) (node (lf 1139544861982818492) (lf 765702101975515172) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 548883) (lf 3326211) (lf 7231970443788607258660) (lf 548883)) (node (lf 31339370061863) (lf 7600833256674315042832) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729259970569) (lf 116008006598670) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 127552476479496) (lf 16443547845) (lf 16443547845))) (node (node (lf 79791760605869319544422404) (lf 3350935) (lf 1062942977796210730) (lf 79791760605869319544422404)) (node (lf 3288686631) (lf 13690830888) (lf 3288686631) (lf 3288686631)) (node (lf 1071978770998050958) (lf 1071979317867429924) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129722466349) (lf 828739302619283468) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113259362508934) (lf 3342701) (lf 8781695117560772362300) (lf 113259362508934)) (node (lf 16443220133) (lf 109955994943518) (lf 16443220133) (lf 16443220133)) (node (lf 1827015) (lf 1071972722139840568) (lf 1827015) (lf 1827015)) (node (lf 13577312605488510795824) (lf 1062937482922655764) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10330573028832560988180) (lf 13826023502) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114341567) (lf 8855446073854818779212) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 78074452492296) (lf 14832804045) (lf 14832804045)) (node (lf 13872496543863466033208) (lf 101165807829048) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 7158066364012550996100) (lf 3457297) (lf 9003056033251550101540) (lf 7158066364012550996100)) (node (lf 89464347790445215167578120) (lf 109961363914776) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1044945627757707400) (lf 950350790772703252) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577781927) (lf 738678309214519308) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3490121) (lf 846773492338098224) (lf 1138699)) (node (lf 7449600039) (lf 138550008840236) (lf 7449600039) (lf 7449600039)) (node (lf 62128917192781) (lf 1098994318696153126) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091597) (lf 1062926485121794060) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 79724190736521) (lf 3408249) (lf 9003056050843736145988) (lf 79724190736521)) (node (lf 135252682408102) (lf 1080969471201902632) (lf 135252682408102) (lf 135252682408102)) (node (lf 5973286937) (lf 14161510460) (lf 5973286937) (lf 5973286937)) (node (lf 2007157) (lf 828752502127525924) (lf 2007157) (lf 2007157))) (node (node (lf 7969822186296669536392) (lf 17046683715) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115557171377) (lf 950360685572194312) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457315920) (lf 6272631650169745866760) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 8389615723) (lf 1062957274937262148) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11074117765) (lf 3490079) (lf 8560136018197622521894) (lf 11074117765)) (node (lf 59927477723179) (lf 7822194189957278826520) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132727140365) (lf 122606687879206) (lf 51132727140365) (lf 51132727140365)) (node (lf 136905372803303) (lf 6493992581253686394892) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887652990688889487364) (lf 3424597) (lf 1071953475720052784) (lf 9887652990688889487364)) (node (lf 7583703057) (lf 136352864600136) (lf 7583703057) (lf 7583703057)) (node (lf 1990867) (lf 1004403883784994864) (lf 1990867) (lf 1990867)) (node (lf 69826572574799) (lf 1062937482520002574) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1204243) (lf 3383707) (lf 134156257230956) (lf 1204243)) (node (lf 16711688377) (lf 1135039055815114792) (lf 16711688377) (lf 16711688377)) (node (lf 680011) (lf 127558314950736) (lf 680011) (lf 680011)) (node (lf 16980549875) (lf 1044926383753330726) (lf 16980549875) (lf 16980549875))) (node (node (lf 123708011454609) (lf 927851487487967304) (lf 123708011454609) (lf 123708011454609)) (node (lf 55530505183301) (lf 1004380791624548364) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925349) (lf 6494019600652427411464) (lf 1925349) (lf 1925349)) (node (lf 14020088513050675347516) (lf 6272640672762163413028) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13355835527) (lf 3309867) (lf 8707655929791062081578) (lf 13355835527)) (node (lf 95119232770189) (lf 9371954879332323426328) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 1004396186398179364) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449960491) (lf 8560054939110678544396) (lf 7449960491) (lf 7449960491))) (node (node (lf 918828891648401546) (lf 3514795) (lf 882806687403638840) (lf 918828891648401546)) (node (lf 131954281685164) (lf 123159530176596) (lf 131954281685164) (lf 131954281685164)) (node (lf 729159) (lf 127557509644338) (lf 729159) (lf 729159)) (node (lf 1144046262788374734) (lf 107761669537806) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10268876933) (lf 1597470) (lf 10268876933) (lf 10268876933)) (node (lf 1581245) (lf 9298086860234290741312) (lf 1581245) (lf 1581245)) (node (lf 2056403) (lf 15839420524) (lf 2056403) (lf 2056403)) (node (lf 8523800691) (lf 846773497706807344) (lf 8523800691) (lf 8523800691))) (node (node (lf 10773348923201055662114) (lf 109960827043856) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8412634141899923931268) (lf 1044957718492545036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 8781478916191355863048) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544365527102) (lf 6789194542823244169252) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 9002857874867945439268) (lf 1204357)) (node (lf 57728185999399) (lf 8855337954478412857360) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527523827993837576) (lf 950362884998135822) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892455) (lf 134149546344456) (lf 1892455) (lf 1892455))) (node (node (lf 110510650499207) (lf 3506497) (lf 8781695107665167712298) (lf 110510650499207)) (node (lf 4228259879) (lf 16107044904) (lf 4228259879) (lf 4228259879)) (node (lf 53331750412365) (lf 1004396186532397094) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623630630956) (lf 846753701128798220) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 26939175854093) (lf 3441009) (lf 130854501072956) (lf 26939175854093)) (node (lf 134153036562596) (lf 900825483422728222) (lf 134153036562596) (lf 134153036562596)) (node (lf 1630359) (lf 14966784056) (lf 1630359) (lf 1630359)) (node (lf 132507192107185) (lf 6936741465019331723284) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88520954929289) (lf 15033983072) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356260913) (lf 639585919447449608) (lf 35738356260913) (lf 35738356260913)) (node (lf 794719) (lf 747685508200841224) (lf 794719) (lf 794719)) (node (lf 136905641238745) (lf 1098979474886524984) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 130852890460196) (lf 4630585349)) (node (lf 11611234443) (lf 123155503644696) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 950360686377500692) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755017) (lf 87970325872652) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2885804043) (lf 3490125) (lf 9002857881465015205936) (lf 2885804043)) (node (lf 11142328850567661961230) (lf 113262583201856) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 53331750363153) (lf 1004403883382341674) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127590573) (lf 8781695091172493295628) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 97316511015049) (lf 3506553) (lf 1062977062656868432) (lf 97316511015049)) (node (lf 1515577) (lf 918844280247222312) (lf 1515577) (lf 1515577)) (node (lf 16711885013) (lf 1071972722542493758) (lf 16711885013) (lf 16711885013)) (node (lf 68727597867109) (lf 90170691551268) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 2080595987) (lf 138546787147816) (lf 2080595987) (lf 2080595987)) (node (lf 7121298999747529801888) (lf 950363984107126792) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1013431976714764448) (lf 8560027915313891016712) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 16980599027) (lf 129753110380624) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 1071947978161913894) (lf 13221798021)) (node (lf 59926672416805) (lf 7822284261949826400280) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827885064449117683724) (lf 122607895838776) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789388489) (lf 738667310071709708) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887797121270128132100) (lf 3359063) (lf 8781695110963702595632) (lf 9887797121270128132100)) (node (lf 35737416605713) (lf 116561923440716) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327135043605) (lf 116010288545840) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523735143) (lf 8560027918612425900046) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (node (lf 12819194011) (lf 9150485875051465343020) (lf 12819194011) (lf 12819194011)) (node (lf 614427) (lf 1826896) (lf 614427) (lf 614427)) (node (lf 16980582645) (lf 792727003643379754) (lf 16980582645) (lf 16980582645))) (node (node (lf 123158188531856) (lf 1008918479804039244) (lf 123158188531856) (lf 123158188531856)) (node (lf 97926681115941660810297348) (lf 950349690724188172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 8560054936911655288840) (lf 1925351) (lf 1925351)) (node (lf 139105067245805) (lf 747687703466000420) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1122313) (lf 3211569) (lf 6936804527508742930474) (lf 1122313)) (node (lf 97318390243469) (lf 13422362654) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 950360687451242532) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 93467883945996) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080514063) (lf 3260771) (lf 12348686392) (lf 2080514063)) (node (lf 1080969475564863632) (lf 139652204838996) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 974919) (lf 134154579509298) (lf 974919) (lf 974919)) (node (lf 62129856946281) (lf 8781713106670514438158) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954846693886673028) (lf 1597480) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 2072765) (lf 9298276011418640646208) (lf 2072765) (lf 2072765)) (node (lf 2056347) (lf 15973736558) (lf 2056347) (lf 2056347)) (node (lf 16712130791) (lf 1044931881311469616) (lf 16712130791) (lf 16712130791))) (node (node (lf 11611185285) (lf 123154966773776) (lf 11611185285) (lf 11611185285)) (node (lf 5302198343) (lf 1071979316256817164) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 8707709954294892953608) (lf 7315693637) (lf 7315693637)) (node (lf 1148555360443678942) (lf 792723699739787300) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 8560172045895129923620) (lf 1204359)) (node (lf 57727649128485) (lf 8265069165716397735952) (lf 57727649128485) (lf 57727649128485)) (node (lf 110514274869385) (lf 1044957718626762766) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 78074720927756) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370117) (lf 3195205) (lf 134151828045866) (lf 110511187370117)) (node (lf 7449600049) (lf 105564659515436) (lf 7449600049) (lf 7449600049)) (node (lf 62127843434569) (lf 1004403883113906214) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873101) (lf 9002857861673805905932) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44533509398543) (lf 3178869) (lf 12751339582) (lf 44533509398543)) (node (lf 1098981675520786580) (lf 1135012667535654942) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 6510288981) (lf 1044951124644003900) (lf 6510288981) (lf 6510288981)) (node (lf 1085498367919587504) (lf 8707709960891962720276) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 101715094446217) (lf 16644333688) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441187619047702576) (lf 122606285029384) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843423) (lf 828750301493657608) (lf 1843423) (lf 1843423)) (node (lf 1121531563521933496) (lf 1044938478381236284) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2483200005) (lf 3408153) (lf 6789194543922755797030) (lf 2483200005)) (node (lf 26941055131685) (lf 139648178307096) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197963) (lf 1062965520469164052) (lf 13893197963) (lf 13893197963)) (node (lf 62129453998121) (lf 882793497290637324) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624254603) (lf 3490127) (lf 104465416306736) (lf 13624254603)) (node (lf 4362477613) (lf 136352327729216) (lf 4362477613) (lf 4362477613)) (node (lf 101553310987325458780586000) (lf 1044957720505810986) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9298240007368016167084) (lf 129751768203276) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 97317584773261) (lf 3375485) (lf 1071986461069115472) (lf 97317584773261)) (node (lf 66524279021593) (lf 1144027563506122792) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101272217) (lf 1044951125180874820) (lf 15101272217) (lf 15101272217)) (node (lf 13724936103172250681444) (lf 1098968479770247204) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 34636696870935) (lf 900827140743299136) (lf 34636696870935) (lf 34636696870935)) (node (lf 869298094524989600) (lf 1044957718224109576) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 876645) (lf 6272640657369000624136) (lf 876645) (lf 876645)) (node (lf 17114816747) (lf 1071984265401319528) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 127554489745446) (lf 2617319431)) (node (lf 33538124849165) (lf 9298059816646293913624) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 127558315409512) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664621465828) (lf 90169349013516) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 112711552835723) (lf 3391835) (lf 129754184122416) (lf 112711552835723)) (node (lf 62125695639569) (lf 138552156323916) (lf 62125695639569) (lf 62125695639569)) (node (lf 134704738771141) (lf 1071979318672736304) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203907735783) (lf 8781415869095107444750) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46730922074117) (lf 900827137522073616) (lf 46730922074117) (lf 46730922074117)) (node (lf 137451705696410) (lf 9150666019036560490540) (lf 137451705696410) (lf 137451705696410)) (node (lf 1810643) (lf 1071984269629177960) (lf 1810643) (lf 1810643)) (node (lf 16980549861) (lf 882798996190953514) (lf 16980549861) (lf 16980549861))) (node (node (lf 319523) (lf 1144037463741677664) (lf 319523) (lf 319523)) (node (lf 112713432342661) (lf 950356287794053132) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 6936768480020026228744) (lf 1990891) (lf 1990891)) (node (lf 1139548161054703804) (lf 91270471270436) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 40134925950981) (lf 3162419) (lf 8560136020396645777450) (lf 40134925950981)) (node (lf 103915460010125) (lf 15033171998) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465358) (lf 950363985986175012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 792710505600253964) (lf 16846250155) (lf 16846250155))) (node (node (lf 2080497671) (lf 3211625) (lf 104466221613116) (lf 2080497671)) (node (lf 1378164161560985618) (lf 139653010145376) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1777875) (lf 1004406083345154104) (lf 1777875) (lf 1777875)) (node (lf 62129856913457) (lf 747685509006147604) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268893331) (lf 12886237248) (lf 10268893331) (lf 10268893331)) (node (lf 16980091053) (lf 8265060189303468556360) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 6493884492663606050824) (lf 6510321741) (lf 6510321741)) (node (lf 17114783975) (lf 11812470832) (lf 17114783975) (lf 17114783975))) (node (node (lf 2751782919) (lf 139647641436176) (lf 2751782919) (lf 2751782919)) (node (lf 15503843527) (lf 950340894765252622) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 8707745983091911983112) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 9002803831672416895012) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 8781478931584518651940) (lf 90119)) (node (lf 31338833174565) (lf 927820693310341136) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 1004393985898496014) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 8707908112678497615880) (lf 16443613413) (lf 16443613413))) (node (node (lf 79790579942186610048679940) (lf 3178813) (lf 8560172049193664806954) (lf 79790579942186610048679940)) (node (lf 8707709976289488486540) (lf 11543085096) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532684431) (lf 1062965521542905892) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930661) (lf 96766418878476) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 927820697673220230) (lf 3244397) (lf 1071960072789819452) (lf 927820697673220230)) (node (lf 16443187365) (lf 139654620758136) (lf 16443187365) (lf 16443187365)) (node (lf 1728711) (lf 1044957721445335096) (lf 1728711) (lf 1728711)) (node (lf 62129454063665) (lf 846764700808478740) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253401) (lf 13423370312) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 8855446071655795523656) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 76974940848136) (lf 15101305045) (lf 15101305045)) (node (lf 66528306077753) (lf 1310770) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1597579) (lf 3326221) (lf 11006509092) (lf 1597579)) (node (lf 57728186064937) (lf 10200875032) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668906121) (lf 14161133582) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577847527) (lf 6936642381429482881036) (lf 16577847527) (lf 16577847527))) (node (node (lf 900803497552822404) (lf 3408201) (lf 101166881374256) (lf 900803497552822404)) (node (lf 4228210703) (lf 123156845821996) (lf 4228210703) (lf 4228210703)) (node (lf 53331750395977) (lf 1062965521677123622) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091621) (lf 8707745985290935238668) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10035389090457605750796) (lf 3342709) (lf 1071964470836330564) (lf 10035389090457605750796)) (node (lf 12819161239) (lf 927847081589604392) (lf 12819161239) (lf 12819161239)) (node (lf 8120967257) (lf 1071979319478042684) (lf 8120967257) (lf 8120967257)) (node (lf 7852679219) (lf 747687708834709540) (lf 7852679219) (lf 7852679219))) (node (node (lf 6789122479188201341064) (lf 16913031292) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691389105) (lf 1004399483054063624) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 1098966279136378888) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056315) (lf 12751994942) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074084997) (lf 3408159) (lf 8560118003799113007142) (lf 11074084997)) (node (lf 24741897609229) (lf 1080947480969150488) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 14966489108) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751456828358694338600) (lf 1098966279404814348) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7453250302387237781643) (lf 3342673) (lf 107763951239216) (lf 7453250302387237781643)) (node (lf 7583703081) (lf 116561655005256) (lf 7583703081) (lf 7583703081)) (node (lf 696403) (lf 116010288300080) (lf 696403) (lf 696403)) (node (lf 1957999) (lf 792721504877281294) (lf 1957999) (lf 1957999))) (node (node (lf 792721505079378060) (lf 3506557) (lf 129757942218856) (lf 792721505079378060)) (node (lf 16711688377) (lf 1135030259721961512) (lf 16711688377) (lf 16711688377)) (node (lf 761931) (lf 14161576004) (lf 761931) (lf 761931)) (node (lf 136905641320661) (lf 828753601639153702) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 106113677861009) (lf 1080971125838446656) (lf 106113677861009) (lf 106113677861009)) (node (lf 1663171) (lf 1098994316682887176) (lf 1663171) (lf 1663171)) (node (lf 876611) (lf 8707610875103090622472) (lf 876611) (lf 876611)) (node (lf 68727732084797) (lf 15839002732) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 13355786375) (lf 3162411) (lf 7231916403891613597738) (lf 13355786375)) (node (lf 97318390292621) (lf 9298086838244058185752) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629901) (lf 1826976) (lf 130306960629901) (lf 130306960629901)) (node (lf 1925227) (lf 6936741460621285212172) (lf 1925227) (lf 1925227))) (node (node (lf 774698310208405636) (lf 3440993) (lf 1099008059235991602) (lf 774698310208405636)) (node (lf 132503030833297) (lf 136353267253326) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834406036) (lf 122607894986802) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372026984762366017742) (lf 96766553096206) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268876947) (lf 1134990677303123992) (lf 10268876947) (lf 10268876947)) (node (lf 173727132655660) (lf 9298077853035035983936) (lf 173727132655660) (lf 173727132655660)) (node (lf 2056415) (lf 1071986468652433516) (lf 2056415) (lf 2056415)) (node (lf 8121147507) (lf 11409817642) (lf 8121147507) (lf 8121147507))) (node (node (lf 1400995) (lf 9664004112) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 1004406080392364044) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 8781442887394336833544) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2089087) (lf 8560054952304818077732) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 846766895268331556) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 9298023783451228373008) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874249) (lf 122605076365326) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 8781713103371979554824) (lf 16443547813) (lf 16443547813))) (node (node (lf 79791760605869320014209030) (lf 3375425) (lf 1071950177185169450) (lf 79791760605869320014209030)) (node (lf 4228259883) (lf 13825065000) (lf 4228259883) (lf 4228259883)) (node (lf 1071978770998018190) (lf 1098994318561935396) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68726792429645) (lf 8707691942095406694412) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 113259295359110) (lf 3285391) (lf 127555966140476) (lf 113259295359110)) (node (lf 16443220117) (lf 113254932480030) (lf 16443220117) (lf 16443220117)) (node (lf 2023647) (lf 1071979319209607224) (lf 2023647) (lf 2023647)) (node (lf 13577312605488242360368) (lf 1098966279941685268) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10330573028832560988168) (lf 14228414548) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2089151) (lf 8265096221399022469198) (lf 2089151) (lf 2089151)) (node (lf 16980353237) (lf 720657313366704136) (lf 16980353237) (lf 16980353237)) (node (lf 13872496543862660726840) (lf 1044936279357980728) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 872488965) (lf 3522833) (lf 127554355527716) (lf 872488965)) (node (lf 1400875) (lf 112160387203096) (lf 1400875) (lf 1400875)) (node (lf 1044953874296258696) (lf 1004396185324437524) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15503777959) (lf 747685508469276684) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 3539273) (lf 8560136023695180660784) (lf 1006739467)) (node (lf 7449403407) (lf 139649520484396) (lf 7449403407) (lf 7449403407)) (node (lf 53331750395921) (lf 14161330214) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091565) (lf 1071933684510752780) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88520417992845) (lf 3424633) (lf 127556503011396) (lf 88520417992845)) (node (lf 135252682408086) (lf 1116998268757737512) (lf 135252682408086) (lf 135252682408086)) (node (lf 8120901657) (lf 12617244732) (lf 8120901657) (lf 8120901657)) (node (lf 68727597867123) (lf 846766900637040676) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7969822190145161576584) (lf 17047249022) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115557171361) (lf 1004403881100640264) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709890961569) (lf 6493992579054663139336) (lf 123709890961569) (lf 123709890961569)) (node (lf 8523833459) (lf 1098986071956291652) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 13221601413) (lf 3522847) (lf 103365233573926) (lf 13221601413)) (node (lf 59926403964941) (lf 8264916047727113371672) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 122606956314666) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789404873) (lf 6789140486433576091660) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887797105876965343236) (lf 3473749) (lf 1098975073886928944) (lf 9887797105876965343236)) (node (lf 35737416605737) (lf 138551887888456) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728659) (lf 950362887279837232) (lf 1728659) (lf 1728659)) (node (lf 8523751535) (lf 1071944681774759950) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812111379) (lf 3408255) (lf 134156391448686) (lf 1812111379)) (node (lf 16711622809) (lf 1144046255204073512) (lf 16711622809) (lf 16711622809)) (node (lf 1007699) (lf 129757338239056) (lf 1007699) (lf 1007699)) (node (lf 16443662549) (lf 1062940782262845478) (lf 16443662549) (lf 16443662549))) (node (node (lf 105563922038928) (lf 1080973874818842696) (lf 105563922038928) (lf 105563922038928)) (node (lf 46734412128261) (lf 950340894631034892) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990885) (lf 6936741458422261956616) (lf 1990885) (lf 1990885)) (node (lf 14020088513050675216444) (lf 6494001601647080685604) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 8781442906086034505770) (lf 11208417415)) (node (lf 130303739125925) (lf 327710) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464460) (lf 950356289404665892) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040960235) (lf 8707628891700623392780) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891447050372) (lf 3539297) (lf 8707746009480191049784) (lf 918828891447050372)) (node (lf 131953275011216) (lf 131955623329876) (lf 131953275011216) (lf 131953275011216)) (node (lf 974937) (lf 127558314950706) (lf 974937) (lf 974937)) (node (lf 1144046262788341966) (lf 1071934784022380558) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 117108257235077) (lf 327715) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953559213) (lf 8265096213702441074752) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 15839518828) (lf 1728667) (lf 1728667)) (node (lf 8523800679) (lf 855780696961564720) (lf 8523800679) (lf 8523800679))) (node (node (lf 88255274378863047984037892) (lf 112159850332176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 1062965519932293132) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 101164197019656) (lf 7047258181) (lf 7047258181)) (node (lf 14093884494345342271550) (lf 6936768495413189017636) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 103365099356196) (lf 1335429)) (node (lf 57727112241161) (lf 7600977371862391160848) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 1004406080526581774) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 720654015100207116) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187370119) (lf 3522881) (lf 127554758180906) (lf 110511187370119)) (node (lf 3288653839) (lf 16643981352) (lf 3288653839) (lf 3288653839)) (node (lf 62127843434573) (lf 1004399485067329574) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016382146554406048989228) (lf 8560136003903971360780) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 44531361898509) (lf 3457393) (lf 134153036005436) (lf 44531361898509)) (node (lf 134153036562580) (lf 918839882200645662) (lf 134153036562580) (lf 134153036562580)) (node (lf 2023575) (lf 950363987596787772) (lf 2023575) (lf 2023575)) (node (lf 132507192074417) (lf 6936768486617095995412) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101715094462601) (lf 16107462768) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356228145) (lf 950337595827666952) (lf 35738356228145) (lf 35738356228145)) (node (lf 778319) (lf 765699906710355976) (lf 778319) (lf 778319)) (node (lf 136905641238713) (lf 12349341752) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1409392645) (lf 3293461) (lf 134151425392676) (lf 1409392645)) (node (lf 15772000427) (lf 131951596797976) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 950362885400789012) (lf 15772262603) (lf 15772262603)) (node (lf 66527500738633) (lf 828750301762093068) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9597722763) (lf 3359055) (lf 103365904662576) (lf 9597722763)) (node (lf 11142328850567661928462) (lf 116561118134336) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 62127843385361) (lf 1004406082405629994) (lf 62127843385361) (lf 62127843385361)) (node (lf 130307497500845) (lf 127552744914956) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 97317584773263) (lf 3539321) (lf 1071984262045827152) (lf 97317584773263)) (node (lf 35737953443865) (lf 1008916274136809512) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368537) (lf 1071979319612260414) (lf 14564368537) (lf 14564368537)) (node (lf 68727597867093) (lf 1044925284241702948) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2080595979) (lf 139651063988264) (lf 2080595979) (lf 2080595979)) (node (lf 869299194305118384) (lf 950367282642059272) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709958095008) (lf 8707601867903835865096) (lf 123709958095008) (lf 123709958095008)) (node (lf 16980599019) (lf 134151156957264) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7231862348606289805445) (lf 3260709) (lf 11140726822) (lf 7231862348606289805445)) (node (lf 33538393350157) (lf 9371810764144247308312) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947084) (lf 116011094507580) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835899593) (lf 8560027917512914272268) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887797121270329483268) (lf 3424599) (lf 127555160834096) (lf 9887797121270329483268)) (node (lf 62126769446957) (lf 123158993305676) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632900) (lf 1044957720908464176) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523735119) (lf 8707601871202370748430) (lf 8523735119) (lf 8523735119))) (node (node (lf 945840594210685075) (lf 3539327) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16845889707) (lf 7822338316140471222316) (lf 16845889707) (lf 16845889707)) (node (lf 1007643) (lf 1062977069569114216) (lf 1007643) (lf 1007643)) (node (lf 16712114405) (lf 93469226188842) (lf 16712114405) (lf 16712114405))) (node (node (lf 1008911880453030032) (lf 1144026468625399884) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 97926681115943859833552900) (lf 1004392886252634124) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 8707628889501600137224) (lf 1990887) (lf 1990887)) (node (lf 139104664527069) (lf 8560036937906308562980) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 22541666164743) (lf 3244337) (lf 8707691958588081111082) (lf 22541666164743)) (node (lf 130304007577765) (lf 13690830878) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028331806735) (lf 1004403882979688484) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 6936768482219049484300) (lf 16846282987) (lf 16846282987))) (node (node (lf 43432789811215) (lf 3309923) (lf 127555697705016) (lf 43432789811215)) (node (lf 168228701880338) (lf 131956428636256) (lf 168228701880338) (lf 168228701880338)) (node (lf 581655) (lf 1728562) (lf 581655) (lf 581655)) (node (lf 62129856946257) (lf 130851414065166) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 11544059948) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 9372062987713613070400) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956932425629850) (lf 16376291444) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2040055) (lf 1062946279820984368) (lf 2040055) (lf 2040055))) (node (node (lf 15369347237) (lf 131951059927056) (lf 15369347237) (lf 15369347237)) (node (lf 13893181639) (lf 1098994316951322636) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 103363220307976) (lf 7315693605) (lf 7315693605)) (node (lf 1148555360443547838) (lf 8560081973902582349860) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 107763145932836) (lf 1335431)) (node (lf 31338833158153) (lf 8855364976076177129488) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147913) (lf 1062965520066510862) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 720657313635139596) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187435657) (lf 3227973) (lf 96762392363056) (lf 110511187435657)) (node (lf 7449485327) (lf 109962706092076) (lf 7449485327) (lf 7449485327)) (node (lf 44535523123217) (lf 950362886608748582) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057873069) (lf 103363488743436) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 26939175837705) (lf 3195253) (lf 127556100358206) (lf 26939175837705)) (node (lf 12819308711) (lf 1117005965339246622) (lf 12819308711) (lf 12819308711)) (node (lf 5973385289) (lf 1044957721713770556) (lf 5973385289) (lf 5973385289)) (node (lf 132507124990128) (lf 103364025614356) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 119307280490633) (lf 16643981379) (lf 119307280490633) (lf 119307280490633)) (node (lf 1441187619047669808) (lf 950349690455752712) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827023) (lf 846764700003172360) (lf 1827023) (lf 1827023)) (node (lf 1121531563521802424) (lf 1062952876890751036) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 792724799251415078) (lf 4630683653)) (node (lf 33538393350187) (lf 927825091356770328) (lf 33538393350187) (lf 33538393350187)) (node (lf 8634004080183119200394) (lf 1062972117538930708) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500509225) (lf 87970326118412) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476787339) (lf 3539279) (lf 882802289357127728) (lf 11476787339)) (node (lf 3288702993) (lf 138551351017536) (lf 3288702993) (lf 3288702993)) (node (lf 101553901283135817486237712) (lf 1071979318270083114) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8855504637150434525356) (lf 130851279847436) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 97317584773257) (lf 3391869) (lf 15838576720) (lf 97317584773257)) (node (lf 1581241) (lf 1080980466318344232) (lf 1581241) (lf 1581241)) (node (lf 16711885001) (lf 1062965523690389572) (lf 16711885001) (lf 16711885001)) (node (lf 13724918087124272316500) (lf 11007164452) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10551960965571011592206) (lf 918839888039215168) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 1062965519663857672) (lf 565315) (lf 565315)) (node (lf 942181) (lf 6494001586253917896712) (lf 942181) (lf 942181)) (node (lf 2089211) (lf 1099005863165591656) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4764852231) (lf 3211559) (lf 129753513033766) (lf 4764852231)) (node (lf 59927477723173) (lf 9371846792941266337816) (lf 59927477723173) (lf 59927477723173)) (node (lf 130305886871693) (lf 129756533358700) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080992019110461640) (lf 8560036924712169029644) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95117487743109) (lf 3473755) (lf 130853695766576) (lf 95117487743109)) (node (lf 62126769446929) (lf 139651667968076) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311307415701) (lf 1098994319367241776) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192058063) (lf 7010555459613533536270) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1243006692703223812) (lf 10939990040) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1126004373065121946) (lf 7527172407557188288576) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1810635) (lf 1099005866588143720) (lf 1810635) (lf 1810635)) (node (lf 16980549845) (lf 93469226434602) (lf 16980549845) (lf 16980549845))) (node (node (lf 352291) (lf 1144046259834699888) (lf 352291) (lf 352291)) (node (lf 125908377215173) (lf 1004399483322499084) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 7231916385199915925512) (lf 1925315) (lf 1925315)) (node (lf 1139548161054572732) (lf 6494019616045590200356) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 22541666230281) (lf 3227955) (lf 8707709972986590625834) (lf 22541666230281)) (node (lf 130304812884133) (lf 16107044894) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929432590) (lf 950367284521107492) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 8560081960708442816524) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301854223) (lf 3228009) (lf 8707746011679214305340) (lf 5301854223)) (node (lf 12685090981) (lf 136355548954736) (lf 12685090981) (lf 12685090981)) (node (lf 1827033) (lf 950363987328352312) (lf 1827033) (lf 1827033)) (node (lf 62129856716849) (lf 765699907515662356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893319) (lf 12885450816) (lf 10268893319) (lf 10268893319)) (node (lf 1564735) (lf 8855355999663247949896) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 7231754255613330292744) (lf 8389402717) (lf 8389402717)) (node (lf 2089207) (lf 101165807632434) (lf 2089207) (lf 2089207))) (node (node (lf 10847144904496058220550) (lf 79167521800208) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893165191) (lf 122606285078542) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 107761266884616) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 96768029491236) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p40442 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aee1ba87dea573162c95bc7b90fbd4ad64478895129a23b442288eb0382152c2d4524da49a252a490c73d111224a449052b38dc2122294cd29910891ef63de87bb0bcd4ac601180eea52b13343dd872a906f132441b484d909a4a541ce52af8992163427352ad8992139a271c3d909c54aae2ff86bca553132427152a791da23aa8afc66f0e2648a2055d15f031902a6054801101554a96164839ca4c3194c93049278c3e17fc49352a38b3603d40e252a189e216a294fc7490eae179a3a8c2cb073d1b763b985a10e8a1d443d986dca53b1d243ab86d88dbb1fd436cc6d90dba179a94dc543035549ae2cc926aa5332534471526b8b52238c4a68845129649aa94bc54324bd20f629184c710794a564768894a4db14fc32c87a2919749b4465529387120ee2948c8e3251f25344a5528d8cb21c8a945c181065d4a263dc92878b221ab43f0528586860cba941c8e322ad4a062a587cea4ff14a42d4527d8fd6252c4a6888f073549ee36787eca4cf1674933527987ee10ba93bc8bd0f9d49d64a0893ea4e71064453c8cb1282229a466c931119949c6263851d09b645e48ab526f8b321ea492487eb127e49b64a0894e907b136c0c688cb128220f2935c1c109f21faa934c7bf0ee616841c587f6a4cf14ec92b52658c3e1fd2931c7cf0b5222f645e893ea4c31dcc2d0864d0bce1ef436c87f4a4bf06040d5525d8e8a1d442f3525b91da213292cc7770f3d495e2c585b4a4ab145c3cf525391d623b449a52518736493e422924d929a223a925c1810efe0cba924c7a90f9d1b162ce86c4a48f1d64922c5350f3d07be02081eea48716341ec84e4a4830cec297818ea47f10f48b5485d8176466240ac08b10ba24e440a523d8c5e18b428c523b8cf61ba291cc7bf0efe1fda91bc5e10baa01941015235926a21064768840a46702ec073523190fa2142917c5ff0cb948b6300865ca457180c8c28660a45317fc35f51eb8262039a3ecc7d90c0e1b0a078c62b0dd103b6076801301e121561b391eb10a9489e29f8518a44b1c642ff86250cb9488e3378288a44318948e3521f820a48760348518a3171404281918a9117243c445521b8c3e1ba290cc58709cd485e05f8238a42b0efc22883d6a42715dc05c845d01dd4846008810491472384451520f88be119c2bb520d87f210ba905c6210bcd48261d382f2a4031bd490051d78dea475a903c3fb0059481605980d487ab0efc26a83d4a407076c2fd81eca40319a434a51ff815e045406651fd8de61aea8fdc6f30cb947e62998518a2ff180432f49278e26197a407c05322fd1e9640789268f3b1e7428187a491ff24a447f51f78cde1af28fac1bb037200b2410c93b104147ce2ee86e88ffb1ff400751f183720d728f7c1dd05f12006400800ea3db182c35e51eb925222228f4c929120d247e48f893b11f90fc61e1846507e1479e1df85f909aa0f5a8f2c53309cd478e230845b0aed4786418887d927221f2421c18f1027204c42151df8ae211ba8eec74123b705948ecc80b1249475e334861723ab1a543ffc5c9120a24e447847e58ffe21f23eec7dd0ac21f928e9c3c307e147460388518a39f187c32f51cd8c3e19728e5c3bf07ae1d048e4c8a11247243c49147ff9272221a17dc1510e4e078444d87ff10fa0bea433c8671272226a8e3c06b04052436407890ca38b24e442e4861816611445a68232900b201443048f98b92203c47c51c38ce219cc2bb51c18cde1ba28dfc5e7005a08042f3802d0f020614199447383c646f40fc85cb0b9a11ca8dec0110026080c2ea8238a37719d411c51b982a20bda440c7d90d79201e4038880a36f46c440f51b58786015430883eca3670f0c02a861107dd20de29a84e89017202c41b51b19272219a8d7c1e100120bea239c203003608e2236c4730abe11b28d6c43908dd46ae2a0842ea35303548d3c90b104b238441251a59046468e494889ea343078c02a861103f1467e483919d925221528cdc5f7007a07ca479c80511e617228ccc67b04712d3634b886712722412362c5870a6216ca360c6c10b9a1b125a5c829021b2534422410b8216006c0864b21964218f45aa4b3f969a2d2c39b8b3ea32f179c36f86bea32b03042bb51938c56464633786f0a31f1da43c7918d873e24bc4988892a31716743fa8571091122ae48c88aa8ccb167429c85b28cc719942e58662a313167426485310a3136d610882051b6945c62ce9170a2db167c8b651878176099c07351858842106c28c51838cf61baa33ec67d047146061b084318f861f042f3442d88621404216517f8786138430683f0947f03d451f517d8cf219dc2bb4a3f81f228fa8bdc541035d45e6472864b9282232a324c64b0b76192245ec94111c9204640888bca2ef072c53951758a7216748b5855f0b6113ce27c84f30fd545ce2cf83f722e310d4245516f8b3a45b61fb848ea2d70fdc2ce848aa2d31efc3fc51678b3a16242d851658f721f8a8b1c43508d11bbe6df8ddb042a378a376c6ef0baa1bb28b0c59b0a5e05e419d81c5031e457e422894d107545761a4915b8a8606ba8acc7eb036321344768954834f06c428281a686b7227449d88c086b30d6c2ba83588d6b180432d46b38d421acc2f346a38d461ad42f351578b2a14742bd85a8a2ab14a42d240b9817202f42bb515383b607ba8a8c04b01d1) (ReplayFast.packedGroup 6 0x2272429c93b10a522ce48c88b2905b246441644fb926213ea432c93110c9237e498892e91af250446b48d9929a2362437c94d10dd22364468902918f223446348a5911a2292462c8e11189206e470881a906b243c41a48dd927223723fec9390ff9172647a85c891bb23c42e448db91ee17222acc8df0ab1236646d855891af23742ac44fb91ae13ea406c8d909f5003e406800e9007200c00753d98c3607fe0ee81fe8b4b16542d241c18b3607022d3c5950b4d138e299858d09c51fbe2cc87eea4cb168493253898a864e229ebc1cd0b6d4a5e1a49296a3cf00fc8f3521783ce485a8e3c1e5238d21760f3885ca7ab18ac8c1467d83ce19f28b4c5a122d10fa61e183e887df0f0c1f7472b899a1caa0abc4cf02ad07e60f181f88b6716742d9420383ca080a275c4c909d5139626484e489d31324274443f878e10fa1f5c3c307d50fb61e183ec8917167c2454403878a100a11cc1e7047112362cf848c8913167c244448f8b3e123a248c59f09211fd62d087f48ff316843fc515d830245723fbc5a10fed1fee2d087faa7a714e496552e5871a4b9294ac779252948860f2922088e7099423953d18a72459a9e7c53f0cb21e829e6c3f90a314f2e1e58412a79312b49e3c689227d4f160df855508f545562948595031e4b0c8aa53c3886a11ba9e0c53f277f19643cd53bda5e21e329ddc04301414ee630087630bae1972932c77d24c94ede3ad874b0db14ed634d92eea767167c1fb8518a76301d41e4842aa597167496551e985ba1c3a44fd1e9113d245632c853f271122a648a88a8a75f251c45ac8ed11694eb644c8946a757181432f53a98eee1e829d3c181035949fe3b9834f0f3e1e8c3a4926091d7229c208483f8b2a49fc47588e711da24c449a883f270314bc19e80850c7e4e029d2c42d08561804311865c8b5316542d4432d865a1f3a9d1c5870b614e86297833d010a18fc0c792350f1d4e7621a939ca73f4684189539d8b1211a29cdc92d0f1116e62ce85b8a6230d040b89310a733166c0bc81c0a72f18ec4225395a49a0e7a9c9c88f07391ede3db87b50bcd4e4649888a8a7034e040c7538f8b164baa9c6c78f1256252e4a6859912961faa92bc59d24ad21fe494887ea7171ddc3aa83430f3d49ee2cc927aa4d749ac27884ef22b14e263bb938786921e8a9c2c34f0f39139e29b84e689b3131c26c538385862a1a981c59b260521162cd839f111e224c4a68931108a24bc0e0938189f21e3a9bfc6c722d94df62c585b0a6f70ce41cf53798c76435a5a9c63b0c7e2d4a9bbc63d21ad16c62ce85b0a6eb0fd420b5373925e24564988914a5a314d496853718a861d543bb83490f3d4dbe0f18314a6db1dcc3cf535d80a205d299dc31526ba0c5a98ac3850ed20ce42cd81790a5e4cec98a4809801e2384404524b871e492a966c59b2599139e3af84e6a6d70d640dd919983ce46629b4c5ff0bcd4d9e0bc818ca6cb06ec21c8576a6c723ac476889506724d029b0c22b1b754d7e263815909b54d7602881f8a6b7060428c5359813e06041a0917aa5670fdc95948d18a2a06a244cc8ed11a120be44c882ea6af38246dc820b1b9122de4a688b6a6ab1ee41ba835ca69f16643b4934ea377079c8dd53538b164d463dc875525754d3e367870f0fde4d369478910a69706349a4d2c111254b4626492d089c7132427152438992490a9a3c8970741245e48c8916a4ab141492a53458b221ab43ed53438eea19343cd51e58992163c3af91e4a6830b0c1c1839ea5a31d4c968533f911e0e7a273c4c90b1e139a377d04104561bba99ec5910fc121ce44c8872a6730ce499c533b929a223c495883b073e1e3c114818ea6730b0c1cf5337856e4cd64a98871923221c2999c6ad0b221f8a998c22f06c149462cd9250a4970d04925532f8992139a996c7690f520e0c93e493f8f1a0cb6196893ea65749d444851598b324562994d2fb0f1949f62cc927ca64f162c992c59d0a7a16c2991c72d0fbd48e61c685a124714c8698f83170e9e1d842f3531f82e605ac016531d8a2a144c197531b8b1e1f8a98cc4350aed4c162d09304a62f1d2c2f352dd8b2a15fc3d492dca62b21144a581c10aae1faa989c3890b3a48e2196c94112590cae195851706594b5696a8788a2b345640e052e58efe4b92988c181261f14dc0d552e58b424b92986c38906da0cfc1dc530b8ac2158c1ae5309898e1cdc26d530787120d141dc5305871e48e2981c1c12603493c1cf45b58b3a14f42da52ffa49a0e7297ec09f22f516de2ce85b6a5f7192c49652f98132024c01652f78ed249ba931c5950a4e15fc93152f5898e0f2c26b52f3925a1e32978d28f125523564a688d509f54bbe3bc877d0bcd4bb6443836aa5d7167429c85b0912f226444b52e992a622ee48c88baa5cf1ab423752e58f661fda971c081031d4b863af858f0fbd4b7e1bd834b07794b763f592910b51139e0b884e6a5b716641c3927a8b4b149425985a4a5b313342bb52d78c4a197a631c6ed18c54b5627a8416a56f0dc495b52d38d361edc3ed52d18b1e139a950c88f112a2534476884511d64a840e052cf8d9e1c3a90cc4c924314b3693f817911de0704427c899109d4b2e2c485b2a59314ec92c52c78f724aea962c54324b14b0e47392c1926220fa95fc7750ee2179a928d25103814af64a0893f0fa1)) (q (ReplayFast.packedGroup 6 0x4d760418128a5470e1c9514a4f8af6169a2a2c6e10911134e54e8545039a27a45388a29154a05e42918a4f0b164d4c555938f153e12dc040863925ca2abc3b4833f256e1cb43c48933126a22ac42084190316134ca75935c949f2a742a28a29154a29c40e689e9155a293c55593fb26262aba9fdc17927cf1ea49e3c7692891293e55685830a760d1c3bb879f0f461cb4319935d149e2a7a9aec523096e0204a2083cb22ce2a82527caad0de64f443608aa109624f1a2a2caa7153a1514a698a4f154a2a7c2bd84b30b4e238c972935c8a8b1514553438d868e0e3296ac2cd01ea04a22a2d4d325aa15143c18a9d299e53aa96ad4d3149e28a45528aad153e455c25988e711be53cc39b93fb25aa06249f354f3955a2a948ab88e3251e25e44bb8a9d299e2aac1c68aaf24fe29c21c6c77726da0e343d187f70ff61d5ca78c61f0f7953be3de87f4a9db19fc0628238a9a72a7419f94d329d714142818389065d534e5538a9d29a64b94552915726ba238aa74c11103a14d760868aaf145229c41c4935503660e1c9cc4155a6aa0c5c18a815526b9539e3b4878ca9cb181ca71c66f0bcd534e55294d3155953862398358a9bf236c45183d2a9bb1efc1ae54dba51e49faa6cc7a90ed21f2c3c486f50fd1535e8d283d2a91303dca44847ca9ab03dc0df54d3953a293c19f8a9d154e455c472840529ae2aac39b94d5155e1dfca6954d7953a455c47284050eee1e7c39694d5155e534e1c687f70f4e534aa6ac7a929a749d4325858309ae136c3e787cb007e0d9c34486871112468c1e954d18d122a825acc21b214d293e5278a4d0a522d62527c5230a3a293aa67c34d155553360f994cb914a216aa64d0c709aa3c6aa63c60907d9100e2018518a98b14f42dc54c381ee50aaa0bc4d7282e116245ac8b512a9530626b92fba5f61e22406c80d126952fe1ba8316a97b05c427254bb8c1a0fa2a5cc935296f4a9c2d454b582fe0292a59c6ad0d4e0fb2a58c0b701cd52be1fb8488a76b1a9c9da54ad8ee21caaa55c04f07d5145e28b81aaa95315cc23754a78c1a0fbaa52c3f527c1504e2bd851d094e0f2ca0954a3820600b2a50c3ef0c1211baa4fc7871f2152763569470a9371cb4a3854998c7e2a1aa4bc12f091552563d994938ee61fd296ad39111be4b52979c3f525e5524630891d2a91f145c0d7548d917623a2a45c49527c152262aa81bea90f18cc38854858cde1afaa41c5390b7149ce1e5858124e61362a40d32909b551fe02783eca8fb11e497487e8a8f74b0449d5479816e03aaa3bc3f501ee24eca3ad391082d51ce02480a2a8e31ee43ed54658f521da4a32546f9176212aa36c7b70aed51ae3dc8576a6bf1cb49af54698f521fa2a33c4f90f19519636687e8a8c70124021846ca8c315c42378469009e0fbaa2fc04b01cd51763bd872aa8b7154c3f454598aae1faaa2bc3e1085551562f3945388761b6c2445451917611f2a27d429225151363d4944b8ed21fa2a24c0f5070e07140d887eaa88f01140515445808611aaa21c5d70ec5510620c88a7914e135aa1fc18302ad50f605f91989277212445c893aa8774bbc3fa54398ed21faaa1bc6d70fdd45f68be8485087d50d61fb848aa8674d0c3db87dea8630f2ca0d542f887211aaa16c76925b950ae1fa847aa85301241f552d58e6e18e496a5427859a04a2a12c4370aed22c60c288b0a8472554a10d25b0389507e29d85b0a83b1ea43e5541b8af61cdc8ab9179a2f2135aa0cc4d90c9623942d454179166233aa0ac47f25d21fb2a09c4d90c9623942d348eb8b020f2c47584d8a82311e438488119022246aa07c769281b1ea43f5540b8d121c32a04c60d07d9501e97d84d6a80b10d424454038b1616da979c6d108fd20f629187370b06136c41e864b09f24bcaa00c53b0b714ffe219847aa7fb155423d53fb8af61cdc2d3917909b54fe68be86eaa7ef1d7c95453f59012236a9f9d23105f94fc68da8318a7df1b3c3f753e9a7d21e229f6c5870a6216c29f2c8df27ca4f9c1e4872d09d54fae3fe8830a7d313d420853e78c721e429f2d39111be18e420884f50f1d4f8e3d987f4a76f4edc3fa53e1886611e29efc5130f414f7695492ad02e60fb29edc05307d94f1629d9166a56b4a3c96d52a18b46074a93fc7a925b549c630183e89007200c411521590b2209406b520187ea03fc49d48018062056c0458801102d472e32c91bd87ee10a28dcc06100ce122a8cdc72d0f95465e363848e9b6b011402484e4929b0614033851892830fdc21548b1830600b2229c45308f222dc458493b8b2e4f1249cc66f232d21862fa88609263150c93f45958b2a4ad2497c595254124a62fc91ca92330b6c9bc490f8af649c20f7c5fd03dd240e2f5920091ef17d490a48f5841e36d2478c1e1237123b60f391bc91c3076c8cd41c38b36070a2d6c5950b590be60f082f885fb078417e42f783c20bda119c1df04650f4e1df83d287af0efc1eb41ed83b607b20f9c1db03e511ee2cb847a89b7131c26d44d7898e135a2d5c5950b551fae2cc87ea837f166c0df41c58b3607123f6c5990fd91fa62cc87e88fe316643f844818b2e120223fc59708fd11e62cb847888fb165c23e41f183b607c20f5c1db03d52036476880c915b23b445648039252200a419c929106520664948818900324ec400489d9276) (q (ReplayFast.packedGroup 6 0x5882b17c59f0b4219ec30f86f0ac4f589c1368bfaac5b0c2cb155627ac4e2feab15c1ad03a558a63d1879f0c9a4a7aaefc3430eb2577a527c51d149d4a6694c81c4ac4f09f4b12c5690ace0d82b11c2911989588631586f0ac3f112459a561d852e3252b0dc7c91531586631591c6ac2f00e40f556158b3e02fc035810eac2358446838ccd043a31dab09c5430f455846b088cd7044231c2b08c219044e3212b07c53f0a86029ab06c31509c20c4ab05c03b07a6469406756098066454ab03c07100d6122ab02c67504d2485a8cfc5f72c06467c34b55658c2e17c4ab296038072454a2ddc5bb0b821a5ab00c53d03924b2aaffc6d70fd957f61fa849b08f557ee021812d2b1d2e0e5c18b7f09362e2a5bdc4ad16f557e624b849d16f92dee25084b316f52e0e24a84a7170557de33786baabeb018c0c995c8abe714d42c78753255157c636f83fd091157be2c684350d520f94234546d8b2251b2af6c4250c0601241f755df8a8605c495795df09d1505e28f9416abd717fc303879aabd3149424d85a6ab071494ac155e78a4a16b28ebc5eb23ad5796173871cabc713b427b85a72532070223cc95312aa22ec953847909da169aaf0ce771fde098485855df8eee06043d081ad2bbb0124301842507d9576e33a860b04de1afa7e1cfc31ef21c0c7de55d984da013407755d7933218e44c355d5922e23a2ae9c4050cb55746304860d0fb9567e565863b151536fe54a8639151536ae6df821d042208a46d54dbfab3e088c1058dbeab9b5734ae890b6ab3f567c6d755d19ffe097474355cf9ffa097474255cdab9a405c1298e9eab9b094412b8e5ca423484407455cbab9641f4808823d215d572eae5823f04a23f9aae5cff7048a41aa5aecb5d20223a5c12990ae96bb2d7473f82511cad2d7612e82571fed2d4e6d18f4d04123cda590ca8716a62c845ae55c9808a029aae3d5c71fd639d412e9082ab8f56bc12582451cb956bead79016ab8b571480782471d29571612582451ca9570e83d8e6b04ba3f92ae0ce492b7f097479f55a5ab7e569473382491ca1569612795a4ab7f3a64809824720fd56f6ade824b04ba3fa2adece6f048a3962addc24f220956e6abc87deab6f04c424555b58026008c0ba50fb802200740ba50bba21e425c122902ea1531c4c9175019804e0064077500b833202827f8cff12152406412c900aa153094412a90fa9fe33fc485d825f215156ce02395b18c1607e2ad7ce9f048e420aad6c1cb24ad56aea82865cab5338c41228e2cab4f403c74a8253215956961308fe2ab473924ad0cfc7049e3d9a929d2530f1d567e10b8fceab3b149c2d4475b8b1e1a9c3ad87daab3711f42a385a6ab33056492155978ff21fec3be87bcab2b15f42d355938afa12b42d35591809e563e05b80e8ab1b02ec074558b80a213aaac4c05100aa1392ac3c5cd0dd5561607f81c4a7d700c49cc81c50aa206dc0da805b09f605941e093eaa76f1f849db87deab0715fc2d3558183ce0d622a6c84b117621242cd80f707ea13ec2a6847aaaff14bc0c6557d8aa611e245ac4330d9a115c45a87e8aaf71a8c3f055798ac2158c1af5577887a00b2921c533248555d6299842eaae708e433d86750e3d55c6025804f09c955be31c9148a76f1ecc9da93b6aadb02dc084556b8dc21c82ab4c5290b51559e868811f1d615596322888d10b5558e2b88468aac30ffc081848aa997532c1e9555f8b221ae43f0555d8c8a022caadc81b1201556602180e8aaaf10cc23e55558d5e1f82aa9c7b906b9554636687ee94b714842958a5aaa9f14e421753298e6e4ca2aa6c5890b6d4ca699484d6a82f16041e59416aa97467441155498d261f42aa3c6af05155506aa095492a8e419412e8e64aa9308f412982511ccd551e12282471ced5506aa08fef1c9a092c7ef5541aa82392c12b8fe2aa8b08f412a825120fd550e122824921615506120823f1ca141c685a8e85049641c2a9fc639269d02ae0bc80ab273154f602991d2a5e34bc43c7553b8a9216a2948d2910b4d54e631186210a3154163009504aa6f09141289072aa2f545c2d34ec78ed23b1aa9acd6f0f9235e226cc3cb09b14eb69d69248a77b1ea49de87eaa4a7494c2d355338a5e237c960878f09f20632a98c35d0cfa0d62a97c013047154b613891baa90308dc2f34ec78a421cdc2c194809b13385c6c4811f1d8d54ae25c85aaaa531e742898757085e53dea7b8428aa4f1d743ee552586e2541aa30d38f0b161ab4a309286aa471ab48b15521867e0e241b694eb261616c2a8fc63f1c1954761c4836d2615546e1bd87dcaa330d1c3bb926caa2f252c47155158b221ab423455138e6e1e32a88c53f0cb210a2a87c1d105d20eda1c6c53b0719543629d9259868e4962007c8a5001d542e02680e6a59f0b349675509817e00b2a83c389076d54162ff87dcaa070d1ca75938aa9eb237444d51ed8cea47b29f3c7a306560cbc31281850405134e54e84d329ea07345148aa9154a4f9ca80c33f0b1653ac2d853e794e205e44f48aad2a022aac98993e7155d540655685830a4614ec8b38aa1068e1ddc936879f0f462a7c396863301020f2c2559440a9ff157c2d854fda9f21f72a7dc0bb04714eee03293baa9f31c643ce54f78092474aa7ac4d3153a2aa419f81d105d253ce1c494d386da0edaa67d25322ad) (ReplayFast.packedGroup 6 0x343c1038c8c977b2ecc0048c0b199a325c10a8cd7055e0a8c66e962f19652ece004859f01e6042c1718ccd177a325c1098c54941733445058bb319f931762b3850f0e552ef62cf8bbd1816042c8e38625067e335c666822b18ab2e9c0998c52977b2ef462a8c1d0c4a080c19f8065182608945cc4c55844e0cfc6094bbd8b3e042c8e38625067e2ef40998c5d044e31525ded535194a2ef2a9ac229044a341a6a8cc29026e319a68fc6690d2d27fe4ff8d4e994b089c1148bae961f16740e949ff80125894587831f13fe32946588ce3040a324a652d625161e27fc11d82691406324c1848c4799f235bc62388e1193b48c44784b9d9962324c1058d62961f2c3c68a962513fe2e72642cc9d0456087c6424c9d977a08845d04b9dac4a002464e85110a1e0cc46498221043e2e7264ec0092a7a27fc625813f18d72f2c10f8c92989b18946934b9d973a282462e4c4bac22312c6268ccd040e087c6a84c4bac2231ac6384b0f80122c3c19f8c4b057258446268c6b98ee08341128c6b14122e82626c2050432086c64e8a09175d312e19f8b0f0f8a347c6528c4d18e20eac6254ca5999a0eac62a4c4d8012081c10f8d5105c60eac626850f06260c543038b9d00ca01141018ca501413546b088c9714122e9a68fc0091a2a324c68f82e319c5347e50187c50a1e081c10f8cb106262f2c0328045040602842e58ca58bae1894b0981710ec532860328202976708346504b3d9a2a0894113820d1796358c5048cb0961f58944ffc00904de09944ff8cb114060c1c6718d15044a089c5e58065040618946b14a0b99a233f411282271766347c504c065140f18941014a03aa6a34c24ffcd3119c60834a9a83071a2921e64ff82852c5e588443c49ff8b3e1684b1b919310f321e44ff8c6b043a32924ffc211040a321243ccc7119ae082c64b4009801227fc50383910476167c2d08a031412222c43c8b3d19c52826004839104760d9a503c59f02222c3cb1e49ff9aa200242cf82e305ca0eac08589ff161e2ffa4ffc59f0b421bb40858a0b13fe281c50486cf01fe308a59ec2e10de61bb46ba859f0b422cf26aacc6b0532323259ec6d1167935461b98d4f8ace15a41ae4b0f8b3e2c3a619c2a9054e308a501c3731a6113868ce9616801330cc1b98009019235545018d4f05161674595859f164e16845998b0b070e1b5c27095470d622cc459287a90afe10cc24a84790fd913862cf8b270b4213845994d4f8b3a2cac2cf8b270b422ccc1738b2d0dda1b342508d50940735542cf8b271616280ca9e80f71a9d58d6a9e8c6689c32cb436684e0967b1b3c59e4d5598ce1674b1d8d54ac4f1c9cb0ec85110fa0be26aac3732c4a319c61980090476143c28883312c2a5884a9e81111aaa31ec60b80392c2e02bc6b3cd6710b135566aa919f9a2a0e646714d559866002411d82691aaa324c6b78d75089e1bdc334919eaa7b16740ea4d4f82162ffa619c59d18660d046a74c3386e658946198d6aa407167428884ff03a6075404981ac9ad7143c28883309867159c6198373046a08dc0fb81f503c6143c2ce83170e56349c2ec8201005a059c6a7c1d318cd349e10180210bcd30ce5448373001208ec2b485670a1e1444183831106c2099419896152c42349c6198cd1053e305a619c59d1a9e33246298c331816054417b81d5006e02bc44181111acf20940664d4f87320a7c6094d279a4e33741cc8d0e9a8308041984d37826606b2660c18703a530fe0328c0f8c56080a5e6c59d027e07525d1c72705f100261b9800889c31bb46ba4009847635ac27080092c6a00cc0f58851238a589c5d1859f0b422f3433d96210de218546588bf580ba07fa5ecc40f0c892f362708d7497470ae414282830b3e2f6405b810f021601ac0978c4d051a313a004c4e11ad60ae4b13859f00120a141418bd9016e2f340878ba500d60a345d14bd98b3e16845ec919317ea30241468c0697eb0a44b0e4bd9997e0a446114bcd8b3e350243ac111021500262708d6b001209c45fa8b930b3e16848c98bd9052e2f3405f8cc0801313846b582b92c6a589c11d828b017630fc4288853238a21f443a8d4f00122f146b3920318460a5c14d8cab1a6e303ca9e87051aa154f62cf82e1161f03d407c8b0e981f0e6418f8d0e801302ec2cf962100122e8c14b8b99021604bc5ce40098cf6167c2d086f10c2a58849018cb1052e303c0ff800905ed480e2cf8cc09a9f167c6938bb32c42328414b8c17198301840874c2f8b3e168437644e19ad658d4b1f84e1185d30fe0ed81ef03d607b4901803d0be217dc61f44e184e2138411d859f05320a7c14e8d4f1852042c0888cc105c1353e6a78c17180e30641cc831f1825353e2cf810b025e58546264cc18dfe1be46a74c2f9ad630bcb1f4cbb8c2e1912617c59f05260a6414f8c95181201ac05b810e90ef044407444e183b608ec43b919d03de07ac0f68033007a17a42f885fb0bee30fc1388293197630bc660846509c254f261fcc3f1ab158fe6b582b92c4e0a0c14c829f17b258545e64d6b99c658941338bfa9a8304b4085472980ca00b2006c2fd001a23e20a9c72902a606d48ac4c3f978230fc6b58d4109c257b2b1ec10b185158ee1a081d2ac730d040d756378b3e168438986ecac6b589c64956338de657dab18c6a50bcd58862cf85a10cf6)))) (q (q (ReplayFast.packedGroup 6 0x2ef458acc5318b2095c5e94a038ace156c305860f0c0a1f7c5018b1516612c2e0048087153a1a645854b27965e2ca439b8b309617338c662823f1a6127fe0088013021d1a66b128d4f0b3a319c1d586992c7635aa34ccc67075600240438a9d2c2a11ccb1086992a7a04f409f839705da27fc38c8b6c93ff167c2d08b2716162ccc07f86d718450e5e5d08be717ae097c5f8408798ce0e5c5d7808713fd302e0f3836097ff02eca964087810e04f46054397810e0e442ce839717fe319a1cbc087072216741cb835318ce338c66281d5025e0a446144397975e0e5a60ec13b277530661cf924d0fdd305e15e8a869827005c0774c0b872254f2604cd2319a2095463d4c07809a56c2601c5cd03f12ffe09e81d497db4a7c3d04bcb8c0a2ece02681f8967b01940a14087810e30a45e58c67167a2ebc1c883970ad2159c5d98c030b3a144427f830b03a634dc0ea4bcb97da319a59ecc670b3e2cf45ef808718512cf65ff8baf010e30a42cf8b3d0266042a59ec3910b3a144427f81d3035a0c2c1878b3d1796324c5fd8cf91af200bcb1381ea97ff2ebc0438bed17fe15a42b38c0386c258546b54bff9826305c1cc8c0a97db0e44a9e8087026e30a25efc13702152f6e39382fc97672f6c5d98bdf18e209041a98c6c97bf094c123835319652f6e5ef8bd704a208f45f3835317b52f8e5d98bdf17ce09445eb4bb3976631c412b8c7a979b00e45054bc5803608e25d9c25304ba3342043c087175f319c1c888818b3a58ea043cc67110227fc0438ce306a6588a440cc6707222f3463383912a7a0e446338bc517662ebc2ce851109fe04440e98187035a0c3c5fd8d7919262f2c2fd8039110207c25e2c39117662ebc0048bfb192634c412e8a86976715a42b38bb306c211cc6b54baf872200245d789ff2a7a04fc5de8be303c60c4499d86051a2a2f2c1158d62975f0e440048bc5175e0e445d98be398d634525d9c59d0a2213fc1858bb2978b0e442ce8b1503a6312c004851109fe0c2c5e081ac962b2c546714bc18c0a2ee25dec59d0a2213fcb154bb9808e07e25d0cba104c209746914bb383a62f340d64baf827e0baa5b6cc85175e31da043cbfb010e0e5e69c8ce3072e3452440c05b17722162043c3912a7a044409f8b6d1766345401c839100122f2c10f805b177a021c40b88532c2e07c413082470bd217c42fd8d6f198a358c6bc86750e3222025dec59d19812ee640d808696db2db469c4bb399260e442ce851109fe58b25d7cbaf0446341a5d5c08b174f206c42c4ba58baa1afa5d0cc7b04c632225cec4d515e52e662fd814c9727054439393f285eb1c6417a4b6d9a2a0e4c6984b3d967a2db4638821f174d2db6112821917412cf66668c7704362eba58acd15044e358a587c039015e282e6b381f293ff467c698490396320f2c58a4879863e0c621b4c7270403054417e400986e600220a6c72702a200369f981f280130024006814d067e2cf20a6c00d00120b0c587890310f207dc0fa81e3001a0ae44ff80090476282cb128235046e58841b4888910fe05341008d270e4a317417c874d16da33ca0a6c2030bb21894016814d05ee339c1138cee961f1a64481cd6b06822c3c6334879801a0ae4004887912062e4c1028d54972700240068cb112070ae46258699863e353a006c00d1a2a1a64b1285110a1e0034198962103ce08dc11a89ff04762e4c0fa81f704ca09bc6648cdd19b6240c1018d2718ba0c449018c52920717643128201005a335c0a6890305ee21fc4834b9399261444287800d2c4a0cc40f38237046a002411d81e90442087c6258313062a09a41338b99190a2f045d58b930c4a18042fb80391a4e07cc392961c9733019402282030bb218940168d5917da33bc0a685f700720bdc91881f2801b1a6467180090b3e168400686ed0e2e353cb12831f04ca2e72006c00d05ce58d25b6c59f0b422de436b8b6c801b35d400682f31a720ac46a8400d8476589418f826504d2099c6588c931ade311c67c8bfb03ba187401c86690bee0c240f98d7910a2216c393887d00191a662cf85a10d322e6467182e50766318a5ccc69919c6167c17183a70766042c5ff82b118b51a666718bbd03ca2ecc4ff80090b3e15a42b285a105c60b94376869917322e946878c8d03ea09d45dc80c71aba08ac5e28065040602842ec802d02ce50fa5dcc625040600842cf85a10dda07942b3856503ee09dc32e8681253e31746934ba597662ef400489ff0d32167c2d082e50dda2e946048c3318312e9600489ff177a1a6415882ab19720eac6274b99801227fc34c859f0b420b9437681e917322ee45d28be304420aac65e4ba58012167c2d082e50dda2ee4312820300ca2e9410f8be3855632d25d2c2ab17492ee65dc8d0e8d33167c2d082e50dda08ec132826904ce1a646878c8d1773088410f8d5d14122f1234ccc931772342c5f186690bee00e40f9885b121a1a642278d029773088410f8bb900ca080c3128bed1ab200e433485f703e6216c4868699089e35325dccb93178200e433485f703e6216c4868699089e2ee25cccc131806088410f8c1d14122e625decbb30012167c2d08bbd05ca1bb46034c1997fe0eac60c4c0798aa301c6118cab054632fa603cc07055e0a946044c07980e0aac64a4c5584ca315465882af1826081c6014c559956) (q (ReplayFast.packedGroup 6 0x1fac935895112aa24ac41d925b0f1a49040c6873727d54b8616492e0a4d70434947926aacc722dc24056618c7212a4387565f892e03fc9ad565d8fc21f7c3a586a2ac6b172cb1a565b8ba2176432d56598bb2080a62ec5d9078a177c1e38c5c8ba7174c2ed865cacaf02dcb2ac0610209594e31d8fc0a9230154a485651aba20fa2ad5d2652b55593e2e685d50cb959363038bd2ac971e34495810d251e51649cc5649816e0412978c769287218ec978563d8c7258f2b23c531243250243e95645840601bc197564391621462b20c251206511660f181e70505115622a854708b158fe2818505066158f6166934ea6131484984563b8c1219cc35d56398cea1aeab1bc5ff0cb658d62ea86baac5f1f248a3562d8a061414197562b81ee11eab13c061014157f63d495fcac4b0a0436056238b9a17743b156218c1e09d45d947e58fca0d9ab0ec2770d81585613380eaac23183402791d2abb35764acf55fd991a503aafcc27b0d8113fe27f8576abb3173c2ee86baab8b358c97c55c38866125436b84790fdd555e36b80f92aad565624a959481d702ec07554a38202528aa13c769070e509aad6c23506bd567e303876283df1b840f75577a10641cc1288feaaad71ecc3f0543b8b3e0fdc6594d238c7e16041e58d2283df07bcab5857108761954a1d438b871645a29d9c77b0bca4ecaaa1c2e5076d54f634787caaa6b1a7c2f347f98ac20e2c3fc83bb2af20b9442e552d87160ee215fc0f5057e049aa8ad1092122093489f541d8e6e1a4ca0e44578d26032c22b551187160edaa75c3f716d9235e1e59128888b49d432585850a421cdc26b844511ad45e625383cb22f2169a9d9c3f727662db445854e18d261f32a6ec33f07120edc19594e10625111622287caa97b078c1895437894e2852a18c6330859509e58587eaa83715f4ab454178c1e1f8aa05d36725874b0cab454078aae070a9cac383272a503a995d32b0f994fce368935b10221c3260cc2cb0ed21b3c1c18c18a77712c4368935b10222cba9adc6d12aad4d5e995839ca65300440098104a60314e493c52e181ea0e0498081c4a31f0e1493984f1231d49be086928f24dd4b361c292510aae49f2959c78107fa4622939c769070a0e7c981888f0aae252a937c38524d750e42ab9398a463043494781c30aae50e2901c52f06761e3a8fccff919ce41b28cfccd91aae1bf46b2517d878a132c28c4dbfab3e18fc6df50a981b2037c01650598926129c5714d238a42348a805d22f0bfe2e92742ce8509aa389278bc5cd0baa19826d5c17d02ad145e28185169adf0f2c31f912e9ad737e488f82232035358e0f283309abb42ac85a84d51e2d234628088d09aab10bc2158d518c06474a6a6c0610086029250ec4b1095a125c50e48d7898e160446b4d39931e264401648a78de618e4acf4739aaae20443874731914e1042048c7390e620bf440385c8811f023c00080909a6f0604b1c478b8f1613bc3c84d278fde4ba4aab4d23a80e1e4268ac769070a49ba687c58507964ca2685c5010b65341e36684970e1913662c084d89a0707946934c4d83ca313267ec525286103062af80c099f3147c93948eb8a3e23aa5e9c67517a52e0e5bd8b8299e71284afc4cef808a402a673c23d2a85337628e941a99af0e3ca6e4cd18c3e42a2666c0bb2bb1296e2978a5a99930cfca7541ef8b424aca0edc1db03dd23de01d88f68fa714c43e94cc58a7a56b2660c7b9197f0dd49704cbd8f520e149354cb9891e12341ff9576996f169425988e9122e1c4265ac77d0ef21ef436c87f8996713248fc4cb18aee0306060917c927f1da449f924888a710cc2294cab8102509a652c4332bf931ee1e183c50bb217442998c7a992f1d543ee4c9584060cc2646c94f24ea1f2a45ac4971169322629885872551318e1e385df078a17646314c8587860f142ec85d10a7231ee32e842898ef256c4c8898b130e032ca0b4be797ce4d5c10b82231fb531c61e18c6d8a6e52f2635d13521921be489b4c638dd2122262ec6e90921316e2ba87e098b31b4436b89de97cf382482c8209205523d66d58be711ea3f5c10d8dc498ab5714ae14c538fd6313e27c81c0989707a4ad2825f2b79311e1aa857698671ee43f049d38b42132c1e289cd8efe4d6a4e5c9cb092a129c4e649cb93a6126c4e54c2987860f1ca8a4c2387860f1404f8541085530261e383c50a892fc6357837d0fb92f9e6d58de31fee08248204be387860f14a884bd78a86132c1e2877726b52f4e13486be977b1d542a1834f26d927664eb89d1079627625d7c33b2afd2e868fa843106b922a6454871096db040421e848a966757dc35d86710fe92cbe258940a8fa7161c27246778c3e19dc2f347cd8f9a15243e94b298d161c3258ac84f12ae50da585c5490aae4b32501c8e3251e57fa34cc84f12ae1fb2004cb0b0d3200245018a869617220419f869918950fc6027860907e1220634c8009010e2a744408be316163344638824504be32cc5ff8cda96171a640048087153a22045f18b0b18f608fc12c8c6d17fe3222585c6990012021c54e888117c6094411e8c0917fe32da501cc931a620944671488180122c2c5018b1503f217340048087153a1a6411c80bb11012c560048a03010e2a7434c804d1103220458a4a038012021c54e8699140607e40268051008e) (ReplayFast.packedGroup 6 0xb9c1454a678b3e10d4af795f1086215dc529d56123e929461c381c2901b20340488b4714a253145294a5794ce4bf2528cb47298a2942209c3f50926104a52acb6d2be2144c64a4a51968e4dac406809114aa1cdc048880d14ae5a641e5948314a1295e464928f260a4fac52b536b8d8a2d1e8b7951326d60244559809103020d0497e8b46aa2720340488a2aa817182430392a8a6d720340489311145520364068091157d487645f884f037d343e1c796b899fb0e3c66b936b0ff52d0e921830909c5203667e916f2a9a02445a18091101a0cf4544480d812233f48b787690d8a2acc29781790b36161455b87371a1e2034558516f81222ae267ec091157e14bc67e96a89b573f1cb1b8fc099fb238c9478091284e2d0a36cc77f071e1b625a3cab719fa2ac25a1d30515812cb63c186631f8218e431f8b2c8db31b643fd4a6b8baa1af2533c5151aa929764a888df0f1129261a08181034e145cae249b5a81e232cb5843e787ce11aa4d9c06d2439259e3a7945c92cb0b8c1da45c98afe502a1e8c9170e150706290951283731cdcb4d418d95e62b3c1e58adc82f754eca1c415b837236aa048c15b0b920ce419d8a49298a056c2e48339067629249888b430a4226d44d9818d070a1da45a391570af6238c472810d251e48c432594390fde155c3d887af1f0e07040a980fb01fa1b540bd8883110a202404888f907a2135a2e4d6c9031a0e143b4815b073e49ccb49918f111e2254278817902f617b49479231254e50e43f785490f621ebc2d496cb0c2e1b1c0798a6b149225944b3863f0b922974403916f05ee3e0423b8a66ad93056cb6496cf86722a62b66d28f24620a7c3f756c9ad9606340ad96c9262a2a620a9c2f702a60be2a50d4a108d55b261618a48ab335a2c7e34c03809a02ec1368c0304714c261618a9882532d2c094418d82b605869828b0882b7056c0c68160a3c3024c8548146831b59f44aa92a72d66253c325818d030e4c44984925f1e22146c5768f870b061cdc8f084d6a6130564b588aec831b59f44aa92a72d663e1c0f0818d146905860b096c899bb469c34b4161ab324c449258f870a4e5aa4472864b0afe061c0b0930915e9058647881511106202c0b0815f007e3372b65c3411f2d5666acc9653067614bc0bc86f32d925aa447388df25824d9c0c780311f2e3e1c0a888f111062214405888d02ca1cdc66e8fcb0f161e342f78307081a1dac79f82230c895b260ad930515f95b1e41d9240aca74c1451e51e1807e4782accd6530f06056c9828f872b32134439b8fcb147a0cec41e8f9702ba23c4181830710fa4ee47d18f3f10a23f041b296c58be207caaccd305160628f419d959915e954ce0ac9532ab3314bc57e8a9b0afe5aa441f863b11ce2b44acc9532aca74c1458196531f8e1a2456f5653a60a2c0cb1a8783245e594c54d415ba98a056ab61c2df26ad47860a882f723c2057a92fc34124bd5b069258af4ad7f08d41b0558985fa16fc0f9415b82b656240c6931512dd56260ad95890d8a28caac4d67d12a2237c3b485210e6e1e34995c339144d1e4619d80850c7e1e420add54d02b54b860e2839f01e60ae40a449ad8bfa07ca0fed3490741056e9828adf260a56243628a3d067605e457a8737107a05740ad96bf0a7216cc2b0856303fa4b844fe41fd935a26a4995837305ce0d741bf8a9b05863dac9818f69063e06dc4788f43110607f4404532b955e4cac1678a9aad7f2bd4b5ec73715a2348c54d5589a60a1b143c18b0315ea1a2439b8fc72bb23f2aab8c2b90739203629c880c87c301ac082405787c236d4ab8958900ad5aee1618a94909b21340e0518ba3161b842af85610912144c3fa54a589265292b5cccd706b2079c8fa56b78a4e0e143b4817924de2c2cb5ac8e32d564562b59c5272d515ac62c193089a1716246859404ad5f0a7c1cf56ada3ea15da1f2c3e519115aae2a585a8ad5315fc2d453478b1216d249bd347126d519e2789466ad4f3df46d4821b1e7d5a6e254969aad4b0b0c8c756a38d122bdab50c33905b20e7a9ffc49527fd5a7e370968ead3b0f2cb4c5693870a5a4ab4dc581079618e49f456998a42160426b56979d0e37a40898ee6ad2b18fc8c756938ed249cc278918ca79b1e049e6567981ee10ccb3c40eb84da03aab48cdb503595a3e3bf968d871e1feab45c60907d14fa629593e8ad130fdc6aa55498b0a0d94aa456878e5a4632b42c75d0e9a179ab41c7ef2d034cd415a44118a5616041e584d70f0e1042a60c521298123ae1fa88eaacf30714a379678a7d3135c467864b115624b49f4518da31a1e3233fc67f087d59fe2188576acfb0e14a07539585924e52b3dc7372bf959e624c847aa98712ac21994c2a43314c490c49418a722502995c3650d264cac1d05207878a481ab3bc40709f553861b294e0908320a4094480d898e14bc420878d07e62032b3ac5312ae2591ab39c38724d559c617890dcacdf032c75e565d8f6e5972a7bc76925994ec61fb853929ee4c02420c52f0f1a24b449a864b1082135c9d8818eacdb208440b523591260e7a3c8c791246a4902b25c33b0a5e1da41c2964aa3171b848c585b0acd708f480b56698bfe196ab33c2cf0741599639b87cea4a316141b286930736494495ec8910aae4af29f5c387281d063619d81790a5e166c3b483850f52))) (q (ReplayFast.packedGroup 6 0x179a8cbc33b232d509e1259072a8370af41ce53e5857a4f92a04c6b108dd4f961b2839c824f0b54093538d897216b29b1c6390e112ebe0bc8baea68b22f43e85319906a228297dc2d506ca0e8297cc0f325cf10d42464b638992167c21a95f116c54b662cf9318a4830b3407a83870d9e0ad28cbc5270c72242425988e72a664f928acd1090f9244fa7c0c45f0911380644e88fc995703dc6554d3781ea1b44655d48909ee11fa5b9c0f519552dbe21a94ae96d310d43728b2c96cb167caf88b2c96c757bcb3f4b2d8bce10c496c4b2b8a96169a52ac84b021a22ec471959a949310d42a2480d87fa123a116c59125cd067e70090210412414a0a9c153169e2034273822d12fa2604595809922b210142c88a55033e2cb4a508573087250fc5244b2d9302036c8c78a4896572d3c11691592c02054c3c18b2b157618e455c8abb09661014331913a9657054c4068b4f045a580455c84e7156e15ec1a081a702b2456429585910d5a58dc5958ac10ed2526c97d84da96571eccae28f81268a0c3c0d34a559a6e497c04c809302ce00b421c80db294108b65a7880d0c6a08b24e1c2c7269d27061fe8518937f54e432e48658afa570a116c15322b249041168b6510ca26fc0a98b4f165618fc0498075101a139c5b789c3138a06041a089c102b2059c67c92f909262dac21e8a5493832d3c1a08153101a139c5b7858107962dcc3b48b2b0c7e530439694be90cb21948ac49bf82a649041168b730ed245645b28b4f101a139c5b783cb0a5610141a08d37034e14040ac816702da13641f588c9251e44a44e189c509262dac5b6802d070e040c8cb87ee845b4904116915890cb10140a98b2c845b14ac5a7880d09ce054c9b180750132024c9c689c1137e2d8c5b48b250ed2455c31f88e311ce0dd48fa8341251e237c43293550f120dfc39692310fde0c54157829f03d208b29c6cb4f101a4d8c0a9852b0afa129c2d388e7272201d42738ab7079658dc20c5363969e2034273815306824d8c0d3537f8a06523a9b1c1591566504c55b535982fa059c0d45241a4962d3a8acc153169e4d645584f818f664a1a0aac37502a902e605c80ee969f2d3caa681531456203455c9305158249047c09156969f054c9828ac1156628ac5a79158a5db4ab42758533236932d665a87f6a58710d4ab0526f8c12474a920ccc1156d456655c941b1f03238c947942699fb09247ad4b4fa8062032521cf3f040a3d4a4b9c83f1f2d25be16b839c8f5f12cc3d7477f8efe33f2484c4b30b5923e6280848a907f3df41cc8fa28f631e340bdc92b02f624d23d7c8e32bcd02ae05593670a964b0a3c8c87d25d918de44589088c6b162c2da441189ca50249564153948610143c181530cc636fc7e04153901a290c3c8883f0702500c29588450ed22a4c5a791592bce238c47288e7251e192c46f93912872155c2a487b10f5e578c4b9896f09ce2a442088a8d0b221ab4a388f810e5a054c3c488850c6e18d447c51598f72101424d84a712ea25c45478a8d09ce0dd421a95f10b221ab4237846926c60384a534b4f908a0e04a018a9310a61da45a7839f2bce5b344714b4f90a6126c253839f151e2a3421a85910d5a11bc0718c16908b4c1454d483f901a20fc5219403067218fc42296a515f921161c083390c7e14ac1618844968b3c5c11c4845908a29941cf4b37a96e22523c7c769148e1e3c2a494b8948f1da49c6483f901a290c31f84050f061ecc7e0837524ca54143304791901a500c3c8454f867605e4295859b0ed249bc1c29159125620ec9cc854f0f1e4904b3b88488f234c1452184050f061e443318fc10c7218fc5a78b452d6e291a3c8cb37260a1e445138a35147a0e1442993408f234c14521880d0f222a4cb5b8a9a8f234c5457e852b02f202140c792c111ce1e443969315107e506c2bc949d15bd4d8ea2e86b30fc52cde19c833b144d290e59b880d0b1616d452152e19b523cfc1048f52a31f059c0ad4b37966e4d6452148538a4e214a02bc54102de015a59bca43231e0d0459b83391f2d463e4068a43260a139c5638ad115164d8c8ab4853911e22540bdd28f254e05ea0f8c85303e129b616d863b231d299644a854b296d297eaea870e94872034a018a42948b1cb490c4a4394be290c9708a6506722912532c381260a29b43b4937f073e223c94795130fde03cc07f86c722da29929bfc2c314894b86521833b02f24c148f2927315f947961618a9294971d2c3954a43a3ca297c40692e111c623bc9478897260a0e04a89969b067203cc5258a430ed24dfc3f7569b87020e7c7cb8fa7063e0a5c7a95513a46228f2521c0ff14854b8629391570b5228cc2be875f09c628ba8f2ca5f101a4c14293833b02f25adc8f2951311ce4b040c7807511de225c471810d07024b82a89d15715e947963af91e509c605649b392c115be239ca0d54cfaba2474a98dc75f26354d169a28303250d1d461c0875094bf533c56495132d36455c477889711c64a3c9828a5f0ed20e1491896af0fdd5a6eb5b9693a60a2b42a67d4cf158d57163d99344aa270ce419d8a40a99f3304406c091101a2afa9b5c5610fed45be36686ed1f91203640695132c0245bc9b580912b8a2ac429087372c6e492c5608769299e1e22b1bc63f151157169ac9512a6d70244a899311156d4bf60b89242968f) (q (ReplayFast.packedGroup 6 0x5dce1c4832b06b20c5423983b4a3d318ec8f452b986ea4ae2bb8ce3302263662913d1a501a927362d089cca027404c7954a0b84c217dc5054a6b8b9629aa809cf55048e38ca7f7c6212a7246141f785350cc53f8e32f865d0eee489a673cfe32a8a339c8324fe39fde404c1218fe2aedf43ac80b8207209d58beb17914aaedb445c3c3910eab571eccad555ad805a47d4ad6544189560f2ca2055278d4e549abb5c6db295d5da62c886b928e15d9e2f3865d086252b63a494acaecb067402281352c4d5d8e2fb82612c054dd6295849f27224b049ba878525c55d8636684a50f522cbc488975f916e4a3c9f084f50fd15d761a38777065d2d6e349868916b55d6e11a802caeb30e1ca1654b7870e52dababc59126a15d5625685aaa5171ddc1c4835125155d4e0e883b8aea354742d9574f8c3e1ba42e6865ca4f71ea493d56dd8d5e5b72a16c52728592cde59b839cae9b5b4c4474a6d867229b2ba5d4250bcd5d26165953e98330cec60c52858eee4a12930c07104051eee93087bb292524be1a7929a8b2b223c2ca892f251e51662779458ae8f1b3cb6957458fbe1e743cf86210f6d45ee0bf809722f55d0e3b4833b24f959de88990170492420aa30c6ad0b161f843ee94610ae259daba0c58b2e7f1abcb9ec7b906ee1f82b9dc58b2e734c940e75393870a5b4c9c957378d52179a6dac5871b6a591ab9ac7570bfe1e72072c0dd01ca00b2a6fc3bf29bd1fee3b987fa801b16f42e2800c9f270a3414982911e8e3e4cb0c8ec88e8717e43a157338c060fbab98c44908160f4a8e4c23b0d7d1d0e26a83d523921d0ab97c4d507aa472439f572d8dee5cae23b84beab1321a48ce887f2b115ca612f88e0ae4f385c71882ab1c895c963358232ae471ac4236522f8e3248baa5ac42529690bd670f81631c6909e613c82f4ae4302444fc571f8036004c052571d84de2f02adecf7d1da6045472455a58036004c0504e4bab4a56f4131824d1c955c6e37c8d1eae331bdc68f5253806a494c0455591ab2257ec21557179f463e9c1d18f7ca96b180c330542f839216d2971c52d25c518b619f832b065e18b48e35207839616d202bc09f0a8216341ec924300ae10ac0b4920701b650ba99fc1ab296a069a8ecc385280e0b2499f427d84fa2f2a3a0c7190cc5058e0a884d50e4e058c8ec8740a633058c98c83d6925313543938928ae2b05440af57138412086c82257119bee10348804a158e0e103c50a570fac6a48bab86c57b0afa2b52929cba703b53cf629392529e5b3cf47964c178586305a98bd31721ae1bec86853178dfe1bf489d475b8b1e1d6c98b87daae17016c017811301155c262f5861b081e1c043224e51834202820f8c5fd03e139367288e4c882f13c427b8416ae0f020c2558e04a65f14dc99757058396134ab81c4f912955c0692581ceadff149c2d656fd916e4a3c23e56fb8e6e592a522c15914895bce31596f2ab871dd43b885e724ba570ab7cc6e129295bde86890f50432409ab7ac489091a0ffc08256f3a3325bc600d8202addf150c3cf55e1806e0332801c21d2c053fb67f6900304223f42796cf2b1e5a089c79b4e519ca2578412882531d3157867288e8104ba5782728c25f04c2095473b4e4dadde394472682632bc1394612c8e50addf3fe472c825720253cf679e821d04323e3a79ecf7504423daa799cf3d1df613547994403a47a100ab6ec37d192d516e2be84af0b554ba61c193ee88ff0e440a9447d88fe11f427a945a995717fc3304547894632ac47196dd0a8d1fc60e281c309ee13e42aa855709024ba43f856ed805e17ac22896eb881a0f4ab74c675242d591619585d70ef65912279c38509e557160c087770692358a36ec6dd2b8913ce947810d09e52cae0e281c309e22caa655c8b7021a32aa90ec2d926b929564258a55117613b423f45478b5616b42a3921cadcf15fc2d5546f89464ff4471946e803f007c0128104a6b7125c9ad40c18ae60302b72c371251158ee22d963a89b3147c26c4d4d825a353265ec57f1979153624f854ca883147ca20486183be2182b71c4f50fe1138e3a984e2adc3238ca03c387280d5b460858ef096d316845b4562b8c5648eaa03c10d280e5b42a37c0f709465b5c2d6854b0a8e13b40e1946f2c555b7e05f83e0a43b13c490e540781ea501ab6ec54b0b55487607b921d08f95b6e0ac890e89e7070c0e2855709e55b6625a95e6a5f31b1c97c56d7894616ac9fe88e2adab0204702494b9296223ab69c10d251e1fb43f78557189d16561c2888f112a165494792a72a7613ca65bc63d196d5b46947810d070e13cc9514e5184b63942b66c8e30b555b2e3d487d09c33386408f8ee0ad930e1cb64496f86ca25baa4ec0ff29395b263d495ff2842255427892a72d515086aff895501fe5082b5cc7a90fd95ad6a46847aad630ff424556af870e1b3c58587ed12aa5a96953925b2ad2152c9cc569b8a6a4aba0c5c5290b9101ee03d815d031559fe399873b11b559de3068468ac6f0e1caff55e38042009c1e281050915570e329879ca7fb22dc08680f7038a070c27b93fcab3705e40e255338a525aa2a89c34d076d52fe399873b27e952e607a82c9056905ee293817aa96f2c2c0bc85270ed249acb5a54898caa5222075c04d01d552761c081c4a9370e0499c548f859203d476f54898c9e) (ReplayFast.packedGroup 6 0x587a48ec13b01d923ee7e28f3e8c9319247d788fa8c9317d4322868d2dd63ebc44d46418c9200122e1c03f0bea0f543a1972f11461a2c2e189010c811cf610a8b408c9309347d1427d8f0e17d401a822b04fa0f4c349868d0e7a247c324427d9142228c49189010e7a1a2c32440059f8a1a0c11d8f2904fa10147868f5d000a3d64ad08f851eb609647aa95b1060a3bfa002cf0d1eba17d413e84051f8a3ca459c86831f8a3ca413e84051e1a3d742fa96ed1eca08ec7c28f5b17961f247b087871eae1c9c39e891d124a21f445197a507a600145ed57a59e1a3d742248f5eab6300fcad856ed8476183c59c81f9009a3e12ad0cf0d1eba17d413e84051f8a2ce479443d5807e0f5259ccb39061600fc77f4f0d9f8a3ca4718c23b23412ce6185830d1dfe3d94ad083d484fb3f147948683047646847ae827d1ec218145e581f91f0a38c4028830d08a23bfc7b295a123cd09f67868d971f8a3ca411d91a11eba1a0c206827d06223d9418583051eb63d643e4822b0fba2ce213ecf0d1b2e3f14794823b23423d74206803504fa1a0c77f95b11f0a38c4ad096ec83ff017430d821703fd568618695a11ec956c68d08f5d0bea58847b295a107a909f67868d971f8a3ca4341823b2f523d54bd282591eb609f48d08f611eba0c2c17f840d04523bfc7ac81a703122902ad0c2fb1ead3c367e28f2904762f047b085eb1e1a3d5412c8f5b04760c347b28bc11ec246847ae830b05fe3d5c77f8f590e4e00fc3c3972f08123d7a786cfc51e5208ec02386831772183c3088f651eba53e47c28e3106163c32a7cc13b2451527e0318197014148a6b8f80e6a3d7110407651db816e47aa7e2c2491ecd3ebe8e28bf49f2b229440e808c9f17023440b881d113a22341e9868d0c893e16bde8e391c6209347214f099e523ce41268f2e99fb13547d84a6994d2097c67e4a699ec609147cf4a618e3248a213cca6104f208ec78497bd1f162f045dc830d23420c2c17f85e914d2093c7b28f5d1e1b3bfc7ab84d505f623da534cfad1f8a3c347c2949f007629a27c5cda5049e365a784c2790476182c5dc8da894d31354393815123b61cfa531c049298d09e613c8a619ece091c79f49e388960484508437b86f63ca412e8f5a86f7092c1238f2e84f308ec13c97bd0c165ee4a7c949114c2092c13c8f9900ea3c1c7ca83071e1109e653089e329f25ed411d830b14c60bfc186879d0e3209e41bd86c094c70c341278f0d29223eb4bd78fc494c3298c1858a691eb2298ca7c94911eba01d477f81a703120c345308f6494d3298cbda823b075a0baa531d4f929223d744f18f5b14c63d942fc8a69060a0d3477f8f5709aa5eac1b28ab694d35ef4305823b2f725efc03a8eff034e5f1a531c0751f15278ea7c80752f6a08ecad089e314d2298c7b28f8b86220c1c77f8f09834e5f1cbdf4a6393c653e4a488f5d14c63d6418297af1dfd298e11d97b52b42278c5318f610f0e5f12534d4911eba298c7b0807506160bfc1868eff034e3d647b284d503121e1c53449e384765ed4ad08a6329f2524403a824b2b625f247cc8faf1f560c2c17f8f09034e3e2c0c4878713c55f2611d95a10c1653e4bdc8f951e21298e38c900a93c7298c06589e29f2b092c03a97af1f420bfc0d38f952f8f0624bd34a6189aa27cc0658a60af87032c4f954f9a9f256c61868f6704963e8aa7cc23b2b6253e4bde97c32f8b27e40658adaaf8714d4be191a109d15f0e30597b980a207e2a7cd5b12f8627e4bda97b90b1e08ecad086c105fe53e2bdcc30b25d956c6ad897b92f8704847dc55b18476014418595b12f795f067b0824b1f395efe7ac824b1f115ee6bda823b2f725682a4fcfc5293e3eeabded7bd1ec6092c7cf57bd84c6093c7ad57bb9f963f043c38f96af731e0c8d084e90a661d047d88fc11f7210342258a10af6f5edc718823d1c595ede12982411e515ed6bd697b39c923df41208f66af63177436157af89aa27cc0658ad4af5b08ec07657ab89aa00fc8eec1510e4e4772bd4d7a904b6093c7aa57a99ec609047bb57a793c2032c51757a59c66390c1218e30af4707240a957a182e24862ac5c3852da511f64278957109622ec07b86cd08f94e4629c94ff295d4b56277818e90570154ac54417896e4b5407a8829105604349c88417038945fe3bb8543271245fc3cf5777870a5dda22ac0cb0d261152a0ac6d72829115e219845690e721cc45f579f90a60e7a9dec5210e6e1da49de579d8df21c0c6ad4cdf999e1f2466f579b8f6a51725a7c1d3169d5e660e686c4ad371d64b4d57978086028cbcac01b01d15e4e2c4846aaf23150c1a781acae7b164435c973caf1f0724a62578d81ea2942bc5c55d0a3106ae0bb9467066a06aa432c38310c949ce0bc833b24e548d69609234af13180c3cd57878ae6158c1ee80e108d55e1621a917307ee11ac096842aaf0714fc21749bf8c0a26fabc0c1e506555dfe54d838714dd5bae2f796eaa0ab143428085150a0e54e420f865e9fab423c1519054833f5dfc7ea8217033d5dfe0f48223033d42163b487ee9ba742142068dd29e7b0ce431f87691e795d3682b82af1de11d46367974d0ea15df62ff86ba8f771eec38d577ba22a420cbbcc2a5209d4bde2c1873725ed5dde3d4836525fe50e2bbac2c70da20ada497c17d02ce24ba95cc72d2571))))) (q (q (q (ReplayFast.packedGroup 6 0x26842d5898d12d21bccbcd89ae92d316745eb83c300320084982896913be4f145f189d713a226dc0538493010a4fb44ec8dfa9e1326842d58f0926a6269a784c5ab134226343d483851e1205dca10546b8b3a0f1c265858b28d55e6e4d085df0bb21dcc375968c8b5716ac4ca56cd800a3dda683c9111a0d5236b7e96cca7c312542be84ef09ea169ca4693e0af27125452a57738f525522bafd5e72b16238a23cc57d086611e4baf87e911c613bc2d355139d620454868547786da544a52ac0ff0dae0e1c52a87f08b5716ac4d04e4b81fe29422d5d3050b4625b4a3b898d1c9626bc2d588e30dae0e1cb69574983024a12b91c3c3078e5e4aad0c6eb2b415bb60e6954cadd74f44b2d89872bae127489d566181fe3bdab0fc3c3078e163423555b18a664fde2c783c327ed41a683d906904a23f92ad0c6d11d9d55f664289daa7371cdc9cd553587861d7c6444ef981ee3be2a94c7371c29548e1e193ed22520f2c4c85501a10642dc1219112a9f3038cb914c718b1a31c24e6c4cb078a14dc4e654f18fa60c44644539b8f9e49d49cd54d5878600641e380270b12459c9e88531294211a435880e6a94b020c70251798a3a45e2725c49b0942261c5f189989897312c7255477932a15fca3b547b844a084c82247db8aea1f6aa3bc57b078600640158027004234e4af989a69e131ddc78454658eb23c32a28c5e30ba245f43b181cb0aa145f62c38c709e1b14dc7864f098b3a14ec8be4a6994d23c224e5cc231395512e2b685670a31316e2b18c5a9c6b05e471a54418d5654d2a19c5ed081a0f529dbc26517714e7e01d80d4a2a30c148a882829af704546bd536f860e1e6a987c171261d192632483c32be54d26b5484ef2819192629a8648a6774dbc99d533f8432411298cc6cd2ebd4ae61658ed0a563254c45d94a4a5370e7c9a492e2a46b48d40c7528386ea4a227adcf5b24534c14557521387ea1274366957d289547ae10390a4a3a31d34bcd4f5b955a162c9928aad1eb647442c59501039e16da8e8c58b285e28a27e2c58b27ad3ebe0d8978c9f070f2c8634f7f8f720d827abc4b71ead3d6e5568f5b1efe29c495c964a9eff2ab49a98aaa9eb72ab40c38a9d27da0cfc2698b38948b14bc9b38a450f193d5e1c19748975f05645d74f0f8ef60cba786c17109d13c161a2853706da54740b8939f09c93c0eac592829df71624992481187ea124c16586d12cc220449f04b5582e25a6a23ec4a508f92c4e1c881ce88fb0e1423e48fba98a23ea23ec6cd08fa03dc3f848fba90623ec54e940116aa500c0488b129da34bfc3f64ecb80964ac40ba48fb91f62a7a45ad46508661b3445a976112a60454a2848fb872223ea2a8c33f06da5dca2a6c54d09f61544a6a4ec98aa213ea761c53b25d6196493685872a51391607b849f07ea05e4a3d92e29c7716249034e358a5a0204a3b4d9b8a261dc4a2a4403a3a2100a398c51f0796124c1fa87309b1f0384b994b638b22548a5afc7750c9a1e8a59ec0b722a12ce61b8929294b3071c4f44a41806a5baa3fdd047043a40f23fbc7730ff653c43fb49259e4e08747a6492384363c9a48fc1c9280123eea4192eb0b0e134a39ec58d16c51926af987530b1e5744a1946418c021d8c2e1c5d70cc10f5e2c094408747163c3d993b6861717fc38986bc85eb19bc38a86be84fb5bd40854231809e484a0b1c60328fd00167e28f3f000a38c47d8400f831200c404640059f8a190400282ff1e7d00167e28f3f0462003c320800506160c347df8f8f006a3c2c0c48f8309aa17d40b14005846200d432085f5000a093c18582fb1c6e387c0c4830d1c8e38d426a82f502a209f217dc23b1795058e0a8816304fb1a4c98c4231801e1904002824f048608ec47d82311af62f2c6d1423184762f047ba8e41061a04ec7df830b1e160bec7c1400f8c82001412782431f8a08ec0078405081a10241d1823105fe3cac71683ad04fa0baa1d1c30b1e5638b46c9827d009648a2118c00f081a1014002824f04863f141188efb1b1e387c7808047027602a4052851700ca05fc19842319f8a3cfc007840d080a1904002824f048608ec18682311ef6369c1d18e468463003c2068405000a093c121823b046236747b58e370747011ca7c4231801e10242068405000a093c1188e3f0f0e1354026827d05f6366c05280a9267e01940bf929b0a6e1cf47a242fb89aa00fc2fa823b05f647ac1eb427d82763682118c00f081200141218f72801f190400282431f8a003c795830d06160bfc7bd8f010c923daa007c641000a23ec1e4868304760e8c236804d2c4207e418582ff0b96003c1b682ea801f08c431985f507920efc0ef813b026210b40d3891f0546248c101805904fa36747c68f051efe00d4b988151001d09f613e8f0f1b4e06241158a4084fb1e1c2e18d8f1e061c9c13e49239e8e3bf43248f50923f3b447618ec90c931e1c2e143a3849e08ec49189251c760e8c175891f1c5e186c1518e17026a35ec01a82170c91247e4928e3b123e385c1558e450c562cf4101491f8c660f2409a831f1af610b471f891f1c6d249615082a9054e38bc72296191c2d248e11d80ed047601340fc85cb05fe0c2c31983c9027604c40d3842d01de006c10189230e0211245bf8b3514b20ba45af83371b3a085c7a349239e960a8c765491f8456) (q (ReplayFast.packedGroup 6 0x2e9e2848330811b00cc0f58ba7011947ae2de8232a3bb1014a634c4786ae311a8dfc02f0242022a461cfed0816468c461972ca2f31dec90551558812287a742ce851cf5404ebdb90128ea30e143a8513987d252ecbc448418592501c07a8840a08f15fc29392912899410639b969ca07b0664bca94468b2b0e142ca4743807e1d0a505c039141528560928a14a00700dc0b241f1807a07c23c7c5270f1d37161668dc4943f010450f44578b0a115a7fbc0bf2ca91cc62c087309b6b14c46da46dd98521b727f6c5f52e613f5e12990029fa315f48bc4fcf84de47b2185c66f06153f0e09696569f5310ecbb543d58bf20f526e0c3c71b81292e3e08a4a81231f140484c5d98ba06fa631cc63037d03062b580c09df309d45e54c078502301a33fc0c50cfd302660481be9d9f471c2ea921696d31b8c5b44e25af0246fa710c4cd276534de2528d369bd71614a0e4ddb892e4fca6e2c0f927751ce624b873880f7148c03d40ab8a5202aa430c66b10c13706af181be921314944844a4b8ef6292a652c58b2aa931de2c3967498b30db4a6e4c238e1e57545274be38eea1894b094b959efa3e5c1068f529637010ca584b198f825172522c7c923b9287e2fe94cb03b5277e25584b70d2d277602783f108ca55d4a6349db8bee454a4ebd4c921c127562fc972e8ddf27544eb86ef044e08946e249d793aa370481e8229208d27564ea89d7041e08446f549d793aa376c10b90a493ab083410a82131bc51fee3fd89d51fda083410a8ff68ff7275c3fd8219044241024ebcfd11f9e089c7eb49d5840a082c8f549d39bde082480449d1892a287a4e7cfb508a23ea24c6c5f72c11115e24c845692cb3f0c4b286f90dfa3eea4b2cf770dea3dd245fd0d11d62096c89f47cf9d6244fc13090268dcf3f2476984771f7117267e48fb90dee3f1a2d5cb1d16321cdc58d454f870649ea23dc387284106fe2a785ab0786269c3e78995037e1cb439b8c89132106fe37389d1131a16ac4b6854f0b921f3c4ca89cf13a603fc0e6898b130e124c1fa896102f210cc1e18027127611ec46688bf2d3a213c4c881bf038a1f4c64481b306fe25924e9c6e70b92262c4c689d1130e124c1fa896d0b56153c3e78995139e25840bc852f0b2e00640138021020e256c05180f7010224ec9ba8b9509f5274637387cf17c626524e7c78328a11f3e2d58527131a17244c5959511c622dc4b687cf01fe32923e7c54f0f9e25844c6896d0a82269c4e996c9135d1f3e2d58527131a17244c5854f134e565447388df092a16144b683c3003200ac1e28027004205e43e7898712ea0cf48aa8075085610b429989d68f9f061c24a89d08b93153c4d389cf132a16ac4b687cf2d66239c96088df12c205e4293898d0786006401580270042275424d898712ea0cf42e4818f02b201d4921842d13af34e431987370f1527564b6898d004e008408780ff1de127464d396b311c622dc086896102f248023e7c54f0dce269c4e789950afe16ac4b68783131a00642f1802b004e17440108c710ec634e439b89d11846261c24d95e911c6239445b927501fe261c1fa83c308f6154c3e787cb13aa53e4174897904b2433a4eac7832bae596c89c49d18b56153c4d38021004e00ac00c8d390e6e178c3c185d10ec625b44c681071df2256a4e7c6e70b563b3c4cc87832dd62632373c9810dce153c4b685ab134e265498289af0ed259f44a889cf067225d24e7c9a711be4b040e0899122fa29144b0495d857a5dda373c54f12da16ac2938981134e5aa4471928f2cfa54c22a7c96d131a153c373895d1396260497289952f2626ba4e5cc291315271e174833f2a4927167138e2504a238824aec6e70b1625744ded3d7130125763e2854f2e823d6c9c78c290f72162c373898d1302262c1b892b712ba1f84a9a872d0d0631da4ddc58b2e7616da4b1c53d039d1b9e4c6854f0dce4e3c614898b130e124ca9146e78f7225b42d5898d078e132c98289950a4e021c4d78769070a5adc37381b30a96155c2bb96d72a2e25844ad859113951b9e2d5898d12da4c144d787691c9606c4777454f93321b9c972896d0a9e16ac2ef81530042009c083898d0bb2256c07b95a08dcf153c2ef85d90dce25b44c680270042043c62c89d68a9f4c144de89d513b651ac0d989bb0b56277c4b689c5139e153c9938962938b16ac3c1957c937b26342d5896d13aa26ec2ef85d90dce26f436689ae937b26f44ee8783190a1e0cb2d956f13a126f63b483852aa2255492d80ff0fe126ee4ea89bb0b5626342ef85d9138e271498289c90dce1b344e38783190a26f4b2d956e93ab2754a98d305135d27564b69531131926ee4b6898d13762754a98d5311331275697289ae9377177c2ec92e50dce26644d7896d131a009c01086cd137607340838ef701ee256a4ddc98d0d9a0f0c8998371222a25b401380212cc2041c09b812f21be3afc8a0844b04ae2754b9e89baaa63128452a521381f23baa45cc8b912a2484a784d2a906221392715c4d51c5525961b6830912ca54c2652c987194a262a777c6d707061fba767c58927ae53525f1c539078600641e28021290610ac0e681cb014116ae2d5896c92d30734a0045ab8b5654744b449d981fe3bba4ebc0ff1d9d26de0e6948292bb1264249895c92d325a44c045ab9342507c2d549699e12) (ReplayFast.packedGroup 6 0xae4a1e829501920dcc269828a84ff0a541a9836314b21e4413f8c01180a086c3158ca1172d09fe14a800d19860ae406480af022a09fc14596f318d2282c653427f83ce4ecc18d827f0c5631a410e8ca28f23296412b8363052a21ac0068cc30cf6079c15c80c9099a132c5cc91ff10464674b0b879118d12e661b1867b03ce0ae426684cb180a1e4631596f30bce0a2c303831a86a729641a98295001a330c15c80c906e6079c64f828b0c56134e13f831a86a70a54435800d19860d4c26996f3193d134e83183032de632b464c8c6904a62e621a9c29510d631840068cc31a26079c064856b099215741a98205041e084463c8c83173e0c0c9d995ed191e4dd4643847127e631fa1a9cd3506060a5c6008c0d184a094c5c981ea852b31840068cc30cf6079ca6e8295060e0bfc1a9831f09a633a46948c371a3a327c1088d35006e079c33d94dd1a3a132c26484cf017e50f40fa802d06d2016403088830b7a228c40d811f2866022ca288d1889a7157414a82ff060e003466181e70cf653742b684d30f2230ec62182111a2e50f41378c3d0fc6586a3c8c2ff060e1e4452cc297184d1e460f3867b29ba15b42ae943d04de1f8c6bb879119da33c4108961a8f23095c064856b099215740a88369110621f4405888720060dac26a87c91a7e1706237949089a7095c14a8353063e00346618307195a30b464c84d3287a09bc65383690f921e42269c257006e32b464c8c0506d247fc412888286a70a5417f856f0ada0d7214ac00d1986318414a906319f50a56630835319fe003466182b909920d8c12b8395052a50f454e8c11076a045452c84d2852b079c33d84cd099607dc2f3862b052a326a1a9c00d1986079c33d94dd18c2341415c84cd09960d4c13781f71a12179c381862b193608443918a9486a70d4c33d81e7099a132ca1e8c11052e0c5c64d860f0b81537626684cb0c3e18142f34c61866a00346618c6120c714242858c3498c3318419a800d198619ec0f384cd0996418c31585e70c1e0c5a831c335174f142c5d34d35852e305268bc29717f932a661e84511871318619a800d198614242858313186b0d4c1974ba384a6095c63c4b57ad8a07cc2fd8d5e90d700e401b8c2a8ccf132428384fd0ccd201e2f885ed191d199e937968b009210ba321c5eb0d2d171e2259062874b208c8ce96c4801b003467b428f8bf607ca006c22f0ade15b4006836306c109fe26684cb29c907a61088c82801b09fc147800d03d2537417f828d193d07a61468c68801b09fc12080b303d200e40068151074a30d2147c27f048202cc14785c7186a31d401b81510019171e147824101660e9401b8151001a0a4460096190526322a006c00d2b1208ca1d2c241016630dc61583030072310c2fd81f3074a2142147c27f051e30d417f8c36851f09fc12080b3006e0544478828f0b8e0bfc18f8d168b8f0a4c2e38d0c8b7b2eb417f8bb084ff0904059827f0b7a00dc0a888f10b8f077c441880710d608cc2e3828d101201646078cae8b7b0904059827f074a21445ab84cd099630dc61581e3061a16f4403886b2e4a08cc61e8667051a182c61685c18c56179a2decba318850e968d8887d0466171417c427f852609040598c411a4a054413f8c8b16ae21448d8887d0466171417e427f848202cc26684cb03c60c346b88369110a201c446886b2e4a08cc6308d650cce16f42e0828d051e182c13f85e7195234d431283a51ab62a7411387870596190a5abc039043207aa526c0c90aba0f242b58471099213545268b570312114468454e3819215741e4856b08e213245df93f3173553761468c9aa9971f245d851ed8ade47b2a64d1b12e4939460238e50a8d71bccb1247e58fca23c2a2ec1332c4d514620291b2a88f012493754218be2082c30d8644a767187c9d9541d8c0610aa9f9c4d508a22d5a9ddc55d09fa16c29d9c4cd099617fca7153818e2a42c633786eaa0db016c08c808aa0cb15ac264855d29420faa27fc4fd09fd3a661e9835b097d230e08d8449118539de11f8e989ccb41b48328e65049a39da832c263049e4192836ce8120da092c858537584a6096c64352f583ee0c5293dc5cb0b9a1ba2831c44f1a7d2dfe25a84b916fd3a36010802702092f7e15290628a3f147c97a4b7d96fa12c42568a1296fb284425c8b7c8fe7144c3f98488811b023409b83ab17be07548c582f291af12ac46b43198abe1222046c1370756073c93d83ab1d1a2f7c09b818103aa4fb429e9167011a06b49ba83f7276210a4306861106314dd60309329014944be9ba8ea92252113c898408d875604dc0ea853d0b62158c2b0855f0aba2f7c8b393ed03023a340c3927b03324c04046851307fa01b464a49e38816278a046d3290b3e0dfc28c84890eca0ca489783612c2a0232897c37305d50236363932907d60ae40798361045e02fcb02943d020a08ec1328059011a4dd4b418ade811b41448948dff225e407c10b840f0119120e2cf8507090615da9bad375227e112c75e5375889211447585291817e041293dc3ab026e0d040e7522391be4b049c04dfb895637ea900c39f249a1fb2746c3ab17be04dc91092010e2e073c0ea853d0b62157c24483410a2606041984e8b9d1a3a2c7474b7196c20f2c5b84e8b88923a2a905c6e92476488a900c3ab026e0bca8f6c56d06c1))) (q (ReplayFast.packedGroup 6 0x13d4a3a88e68b8f180c30092a88b83005405244178106105a2ded3570fa1134e0e98fa2872b0abc82743538c021e8a17fc2ff20990c3605d8e4c85ff088c7e942d185b227ea13fcc4f281907861a081ac829b047c06b400d829a0784435800d04fe07ac428887d188a23c467b427f83c232420f4ccdd01ad003612981e1001a330c9ba823b04fe322cb7484d283c307a40f0827f001a330c283850905fe08ec1a982d085ff07840a6827f001a330c15c8a8704de0c348cf82fe861b0034661814d150e09bc0f0827f05725e7417fc71d15290b4612b826b84b634820f4c1e104fe0034661830d05fe07a41ca826b05a2355a135c26b0a0e14241a9439583d213f40f0830d0a120bfc3d0800d198609ac0a6827f0992141c8d08b4106060d4e30587ff03f223b43184303987a35a426a8d3e85a335a43c38d0883d3096c0068cc304d6053454341e1819207842e081e9053b351c2288d6c83d303242ae81e10ad61704238814d15190786302814d001a330c0f380c90ad61334265855d0cea09bcb8e81e129122a1c8d0825708d61b0c1ba8bb11a32346c205844b166907860f081e8852b0c1c19841e9801a330c7e783751a5907860068cc304de053412b8a86829b09fc0068cc30a0e14240a68295041e07840f487ff04de18c45e08bc883d30a541028c9083c30a7414a820f040a083413f82b9019215ac264855d05a230ac0f48c7519162e7c64395ed08e231fc2fa845103c2241c8d191e7191e0c0c1458aa085a30a54106827f05a20a6468642d185a20a7414a827f060e03242ae856b0b8211c42b683630fc635b41a982991ae10d4e0ee87c90be6269456e84511a8633ac30e86f90cd21c9c8ea42d1852a0844107820d03ba09fc0068cc3019216f41688c3719f6348469283070cd218742e08ce91a52346439385f309aa0efc46d88a311ed0b4613582ff1782341214ec295041a095c12d829d26ea348417f8d08853b095c11d8295041e0814106800d1986132414e886b185607a463a8b9f17460c0c6398c8f2bda17fc33a80c90ad6157463f82d112521f1423586c2853b56cc2de4295829a32ba0f0c6f90cd2114434b414d84fe003466184c906a600dc0f08395053a4884312829526ea1ca410c821b0e7e57b40a688e10b8e21646108d43104a02bc08a845101a105366848d3f060617f4678814d1ad1171e26495ed0bee238437c866910b6243434b84510b8e34ea39fca4517851ca69108c8b09a70a7c600429583ce1334265829485a3112c640429d872a07841a9827f001a330c394829d0476094c9ba82d105a63b3c6458c831802089c63a830318e6323c40381510e4e2f6c4418885114623143d2873f18fe1824269473f87aa135431f873e89a7132402483ef24de1014220972b19010a760f0839506a600dc13f829d04320874682830319da2d5c5c98d5e853b322c641822718ea0c0c43c829d18f90e560f083531746134c312839518f2087468e43958fca320c1138c75063e31cc1ca8c7c8fcb086410e8d05063e33b46998395872a1f92394c729043a086c5dd4729973e08a464144d383c209fc650872909a60c7c18947298e520a74645472984360a745e144d398fa086c5da41e189a63284394800d1986134c3ff880303c22ec45df8bc704d6096c8d094e3176d07863948803001a330c26987ff06a6142c27e82250452078413582ff234234440d68d091a02096c52641e1806e03246908d291a3a48842e08ce9182a34640f08151015e016c1df84d50ffa226c47b4803861a0c1c5d8822519f51ca60068cc309a60d4c13f880303ce5bc43948bc3238e291614f8b968e53132c26780470e5121563e48d5e90071ffc112822910aa095c01b80c9060e339468281e102a248842e08c111006340242ac257006e032442a8d5f2442170467a8c251a8a07840a88803815e016c8ff83bf100521562ae856d06c61f8c0648855244217042648a4519e233ac3e48b9c948b00dc0f0815114b213542fc8a451ad9296612b8d3f18361f24057805b23fe269440145c18ad613242ae85c090ab0ae46ad8d570df21f2438e8b008fff079c26684cb0cea182c2f344d386a609fc0068cc30992185431284d3044a08a46828d5b060e0bfc6768d5f1a3a078439382570ffe09bc8d08aa509aa34f23ffcd1d1abe15b42ae87e31aae1be433487c90be61a544d287fe89a718941a9827f001a330c2b6855d09a62f0c5dd82270b7a2eb41b18257060e2ea45e381e10e4e21541378bbf0fc61f244d291d690ab13248d08aa509aa2eda3c8c29f183d134e0068cc30b96011c0fc84cb099e079c032975a86a709fc0068cc303ce132c2678c4106a61e443128c3b04522e6c0238065005a02fc269479184fe31046508b9b045230ec91084d3853e2ff21a9c1e7099a132c264886b1856094c10e821b18762e6c91086252bda2ff461c80af022a17f40f98859104a034465482958cea4da213fcc45001a330c13f8295287a0dcc696429584fe0a540068cc303ce0ae4a1e80c906e60a2c9d9823b2c3232bc0f483530f8a0dac444919d2c2e32420f4c20503d10d4e1a9829510d60034661943d04760ae406483730516079c9d99619195e324410281eb10aa157427e81eb10b6223426984412c6a1bcc36f8d610b62354c82c942089a7216441282c901ad0d4e0068cc303ce) (q (ReplayFast.packedGroup 6 0x2eee1668bba96e708b456a84b1146605e41a38b731052043498992a315e945963d483870a5e0cf497850b593e628cc1168ad5158e420604084ab0152381283fc1cd05d20e2469a507186da0ef270cc3f90de136ae7438e1d023a3ac25c2c6ab0caa1c8a5adc0112f2923de9898346877723dc1a3822d039a520c5c28b5b06de0b8c1c483ba91ef0d1c1168405039a2b5447b8e4929563ec4a008fb9081211246d548f7880a073456a80c91f7223dc22795989a6b0db41dd4c758ee657ac5994b5b95aa1b045ad8fc6868f31d483892e515ea0dc45198aed0a5208b453d8d3511c64a3c1c483471c320e1c5778b0b25b541c65198aed0a5208b469a88e524ea41c45798ad50afa0e249828af50f5231d41a38e1906c60dbc3e88693154941c653d8aed045a2b54519852915de564c471928f15e631d4934927f15e931d653d8aed260a31d457a435d8ae215cc1ae50698abe15c43ef4b6396c657446275063a59e4d34a26422d845a40566649166845b11041168aeca0074a3c9f54ffdaf1a06c49f54fe98c3e1e8a7efc36d260d3f4e7d793ee9ec71bec8574e67896e58f272dc349258932562b0857108d52fb635894f92bda1c8a1bcc2e506f108b656a8e5b045a2fb464a8a7b24962bd455b8af115de29b45484c9594f60d241168aef17da2adc0c0937115e65b041c087770d9e5b24b698ae111c62424563833116de58648b94bed845a2bbc53d928b15e2149c1a289f309724e3447188e9280e245c57a968f0d8e47a4548422d9ec608b453d8ab713e6168c1c0946f03aa2b8421a95f117da2bc49828af510a65a845484bed870251bc570898f1322150c98287770692457457a8075108212d456386591f522fb2116ca7b1cce3d8c55b8381045a2bc44299339152108b60c0898f13221ddc1a4822d15e65b2457084352be2558464a422d86921ddc9368c3d045a4e227b1d6e514f62bcc945930515e25d6457a437986f20eda73bd6e12b3939ce34e97369b1f181430787a0845b10dc3568591045a363c2344e6fab9a39965ff8ce69cb72b545198e65156e396c5788e67067614a460c838315de214c0bd942d0736539c57983630e5a164435691649cb728ccbab8af314f6396c7334e659cca399e9828af49ccb399463a8a7a9ccb49a457a950315e628cc53d8e5b8a525aa4471810d070e5b24b69959b25f22b8270cd50f07713776a0389f29b9b0e1cba34dc3839614f4ba84da182f24f1a6b8c6cf05964e4a6b0c659175b027c5d6445788ae4ebcaa44d5f9abe358480882631cad358612f82611d2d357e759902904ba442a6add1b51e11100e19283230805354e1c380ff2829075e0eb8f7c9a87162496c480d8dbe203269fc4a72bcd34f66fb90170446443a69dce9f2226093c8414d35ae1a16a2699c44f1d1533ae6758d3304a2094c74e4d33ab9e42d2675d0151ffa095c72d4ce9a0d233ac1228ce899d733ac80745c38b9e170a692c6a70d5a57cc95f80532782531a68fc9dd0859345e12290669a27004400d80ee9a1b017430d955c9a0b37741228dcc843308648178dbb04523ffa63fc3610ae631fc8fa4cff98c242dca138e8699ef0f1c63f4cf58abe158c0634cf18ac60d82630cc612106095c73a4ced840e4cfa5acc21920123ffc1128dba84332d646f782191bd12d6610f8b5899d741a411f8ff499d341ec11e90ac99cf55dc673966b216d339ea9b823f1ffd33961e283c7091206fa66ecce719ba339411f82591fd133967fc824d1fbd3376673954504be47e265ac75f0fb932be53e80ff15c5310e05d8c429953326c2444ca3879250c264dd43d29da122a64cd4470851323e540958515cd322ea9781f899071d2c2f3451f8b02147a640c71f0c3e1c8a3a5c58f0f6a1d2c3ef4c7f878a122c0df4c3386e230ca63ec17b29cd31d657894b7146531ce00b802902ea52f2609c025182531a68388c691d3a09048404c6984ae08fc7394c61848208fc74f4c4f8ae257c43db42439cca090c62782411ced313e121907f04ae39ba121c25904b6090c7334c4d9ece3df41488ed2802b008c00a80ee9887010c0774c418c0a182c3914a4394863df2194c3290e56313261ec54316be4974ae196ee987700147b14c398a4e169a616c58f09d530ae337871324353096a9c8660865f142c284832e9843559c7024c1f8572049408c8e189837172ca214c119b26082c6ca4c0d86f20cfc9494c0583624a8a600c4b90e212ff691e8ca097935d348a04bc38bae47ca5ddd4070d9e24443864b49991a49fa588cb11070e2d225dbc6cf1f912ed607c941497631efc65a4bad8a8249e21a2c389068a071c5cc432d8b061ea419d87690e6e0cb40e04ba9873a2e96447889517474a3c9539348973f0b241c192ff281d2e7611c94ed037615da5cdc53f0ee64efa5ccc36d07712e5e64493db243107f60fe818e97270ebc7be4b578dea347a5a0c5f500760f4a084c0bf021129667b98da1023e38fa526c717085d29162f8822322a5273e51a84ad146d269602e8209011524a62e58ba491ef3ee47d8844b1c9123862c8846e91b704c4ab648c58a6a0fba442c58d278521e6034810490d7181432e4807939e38fa401d5fb1bed1ffe3b092ac8ffb0a4c7b347e5a83a198a3d2c297209d1cfe358872981c611ba17fc2ff1b851be61508f5286a70d1c1a992588c63) (ReplayFast.packedGroup 6 0x112ca9b566bac0a3baab33c08d1f45598e28a851324c2413aad0d5a11465046e08d9108acc303a405d92d2acb70a648275657a09e0abc88a563d81f22ad2b18d711221d55ae2c5956aac4b0b3416589eaaafb12c425489ec99e71b3cabe4b8199e62e042548b88ac3712a450c55f382a628e2401c29321050476091811d024a200aaf4ca97277a2a62af1cadd277a2b6aad0ca39147a4ef451d5213ab42484aae7c2ab2105570e6038d3cab43042c775959981ea03fc4f8521394f227940859212ab1b29dc53a83cb14f5562653f8a810c7229d2ac2c2ab1dd555f658186d115d555de56f83cb15a155d61238e9eaadb30fc827556793d603dc55a555d954e2b5c4fa80ed01963a7aaaacabd0e6e1592aa8c6c12a46444aaa2cab3157e2aec2b28ab10d120f2ca9bd1132d164402a98c5852d9554be0e68fa290073bac4018e9eaa4b1b3c4fe5523a9a22aa456c869316015346a688f5b0d1a2b72a68c68b29a14e6e87590172ede087c61f8df69c7b2becb518ad69c3f576c30590832bee0a4c88a4b759c3e38f426a8e46963b1da43d4939a962f2dd40a98b1c94af072404f8a569207240c58b5517827a3e8aa89c0051f3d543e1298f2ea67f3e7c99f8f2eaa0708ec1784e899d12400413090e8a9f3083c7ee517f97c645fa95ad2b5127953962e797b094a710d452992d8962b0e1c58a8e4a8d7f1afc33994aea9c71a4c75e45c78b0e14ec5cb85c70f4153761488eeaa9b70ecc7d1544386de541aa1dd4432875349e36b849901f2349aa5bd1c71dcd52360e58fa2a8eb0b3c85b546fa36e5c92a1cd1a108d94e5e16d9396a84f531c145532f8b1a4cba32ec5c70cb93ebe7d79438a72f0ce49cb52f5a25252ac7585231ada648c436380f3197147868f081489ce739cc23449378eca0ce43c6c9370f194ba6a13884aa35b0b2c97486cf2d0111e624a8478a07b010c81e49d5807e2752710c5e31c4132e66728cb89727036c8d6437d86fa4bd25abc5eb16ad0eb61d68b92918700d446143538eee0d4a8a8c2172e1129160198a44968311445a04fef8f821caa58dc12d16353fb60998ff69d874f147614fd7806a3fb255bc5f11fad15961168ab68183159406043018602454271ac5cb1fdd366e38a95129b131dd46cd47bb99ca1eea316c3890c59067e03a819e9af7127c71a41199b125dc408c8d7aa8ab1e04a215451a80e223a4b3c7c112cd510e289877b28a910e60dd84391659509e45d9426822b04546c6532d83020782777c33b26592c7e07a80f9163d05a607c8eee82b705a40ad4eef8dae0e0c16492a51dde3b4444784f50aa6598aa19c53122cd1a0636d82370d0127062cf8781138150c625186d72919509e2199426a8573bac969c291210532d63578cb4a5a30df4351931a8eb71d4c3ad4d25abe61d4c1e1875b8a6a4d0c2c792d325a234943dc875aa69b0d0c9a653f3a94645b228bc34f0a861d640b88b5528ca069c28b93f2a5f34be42795427892650aaa12c6c71da150761528f78a82b1cb43cd4b378a522cdaa04c6e129254fceaee87a0a7c310c4ba553dd8eea4afc2189424a7b71d649ee85c727814d2e93e839b09f213bc9a552b18dae4ac4aff48658dae4f8443253c7866e599a9e0c77706861e82576c68915d94efe3bb8343248d4ebe0c092f0a75b1624a045293a5260c529c6c359065658b41978237247a340a6a0c237046a179c01687811a814bd63ae92f4a5ff0e0497f53758e5a3f429b4c16d03ea0c4a9afd2bf2c511dc63ba877128814d363aa96dd06ea549c99d533f84c238e297fc2bd166d4a961c192a49ddf4bfc7775331866e4d02983c6590a7e46f297cc29f2b154bc69308330a58b0fcc20a52b98ada15bc99852a9886a581c10183fd0c565012949d35f0625498628c923d24c14a2e9479468a4ef169c49e52698d9e3c0a0c2c185116247d4b5f5259a75a136a90dc3430eee06048ffc3312f222f8c65051f9854a3d9a8f9c6cf07061ea495c51d78d9e0e0c95c51d58d6e58c28cfc589278542d6304842c9f430e047b74f079e0e3e6426a8fa0a0ff318485b4fdf9e863dd410b8d989fa7010cb8f80e89f8b49dcb544bbb8bae2eea73bc7bd2925377691e91c6998b1cb472d4bbb8bba1baa5a5c40f1a192bb6256870c8b7b0b2c34485bc93231a24385498f8f8a5d047ad48af82f24b3234dc3871fa5169e947854e8ab7073c0484333af0e47d215fc843115d08b653d898f13220afc2ad85a7045a0d4461e869b066630ca116c55b25ca2bd415f8cc515da169c4e389f3045a2b542be8e7715e11a0621d86808b4f156c2d39371057d169e15f855b198a2bb41168ad50afa2bbc25692e515ea2bc429385a711c62d2c6ee455b857e3f7c15f928b15e24c1457a8af3070e156a5b9c6cf0e19156e15f81cb285a2bb2199c55b0aba0d442a18b5f03020e243bb851924c20cca4e1c63b13852d2e1a282be91ef563414248b5adc2516a1ddd4db12790d1e3b484b10d121ea42c288b4857f28cc1a3822d15aa29ec0bc83bb11ee4e3c4e38ac713e612ac972974115ea2a9406592a316960afa47bc3470776162c53d8aef11ee27cc5b992eb158d23de1a38fc5077728cc53d817915e60eec5dd89f311ee2bd4951884f12ae4fac578951921692eee83f8346877708b456a8aef077627cc2588a7b15e61a245dd88f715e9)))) (q (q (ReplayFast.packedGroup 6 0x2b0c204910f09822a845e095cc89830c9c05a93ed102e37dca14910122123a7cb968ac30812443c4c589890076387c85b86f3022208ec06b8827118e130423a877921060a1c149871322291de685b82370ef21c4c88a829f05323bac910904e8ef30a2c38f8c810c0a179c37886610ef221a63a48fee902f387c85b8327016a44249f6978f10d23a7ca559101006a102c4c28987158628b456384492226494c7658a9f1e3e062426a8fa321d6445c0e6812f060e2ac47759017059e07c60f8881720d9494e884840b022208ec06f86ab04e20a0484190170436494c02c805d23ea0a4c82791150c56460270fc3271c3e37dc09f8135027616e42db8eeb1d3e14042af972d0916219a70fc32710d2545c74f40b5864e02d485b8e1f273e4baca418587039a04e48848e9f2aba4e029cfce1f064e4e7c74f942b82723e8a9cfc0b5216e4424b9694b315b2444c38386ff221e50ac88a4e1f816a42dc193939f0a724baca41937d0b0e4424aa88e1f025e037c77591751aaa0fe496982712306444c88a8705216b11dc5724e1fa21242dc74f94b3222642d470f8237050542d635d977d216952ce227870515b14e7e6fb939f1d3e02d485b93ed221252ac880840b15961c1c37f8705221e4454889942b8bfe187cb34866f26a61aea9cfc0c9016a42dc193814b2e5a07349c0cad905962aca05ac327016a04fc09d86c52906500488485b71d3e54dc2c58a7715b654bc23f9544816b0c9c05a92eb2906162c09b813d2212554477591751d3e219c227911304d258d4841938124270aac88a486795a603fc53b40b5864e02d4aa887c50b161ee43ef8f5b285e1f843038bd32106219c80b82471d3e04f42db4867925237dc18391b506224eac8758f1f221e0624b888a2c816b37dc193823b24263a7c09e813101be099c13d86c522123bac1f590832226440405a8fd710ce5c92909cdf710d30c9cbc7972d158628bc0428a8c864f0c9c85b88692cc627d2434c327216e484c43480ed1d3e5a044f789e920fe573412d80472226576c33a860b0d864e3ca598cc113da4e7c8804869a4260c9c85b968113de21a497585872212557474f95fb2cea50aaaaed48d0896444ca23910090d30c9c85b88692aba3a7a434c8692d030c9c85b9663823a4422909c327216e37dc90980ed1d3e047c4f789e920fe573412d91130c1619d4361938f2e59484e19390b724263a7cb3192eb0ac2158c884811d13de0d84b3ac23504e203a4889804f2d39598e19390b72abb4fb488494ab023a44044f793cd93da4e7e1e589f2a42737dc19390b7023e27bc43492eb0b0e442422591012922405c10d89e690d35cb44f74327864e5574434939f25d6158c2b0855f29060bac0e583ab2b4a484cb40835ea73f21a4193955d01da3a7c9f69109285254dc88089ef1586045c2048eeb1f46443c9108bc101522a340d0976e90d30c9c0768e9f2aba4e7c6fb93cd0a724424b86812122261c5438c9115272210bc289968d10d14f366fb832701da3a7caae93ed221254dcb60486993e21b5c4fe4327a73e21a456b89f52cc659d41938e9f2bf6010c77580e901f202f4a1a8ae2864f34b4698948d22261c541349109222a420cbbd844b0552328488090fd064e108c9e6567590d22b5c4fa972b1591598e5498df72cc65c2474f56639bee099c13a9083202e34f410f82090e2e43ac827911510db0c7c436548d889e4422436c2a921f921a69cf823b0de634b4698948d10da101429c92eb0b0e21a438a871904f609dca239115221e10a474f90172aca082cb314869a73e21b48849483291a0b94889886904ce3a7c2278ab313de045c7758061011a042487e918b07062b7a436d48d1fa63a7cb51886d04ee59d2b51d48d04ca59d67e98e9f015214f4b8f93ed221253142d8953703425954909855f151a4e6c246548da73e37dca4692eb29064424b3a8e9f2e1a048488989e70e3209dc69e567584ce55e40469736a91b37dcb97948d04f64fb4b3a548d9bee5cbc889948d1d3e09d4b9d8d3d02c65a8ab9dcdf72e5e279c545972b89564422a46d72b22254e7e9cf8af715ae27d42589108a73f4e7caa880ed0f8a162c3dc87df1d3e3d6c3f0860717a6420c1239017060e0c445dc90eb1e3e37dc0c497a7240e0bc29cfd48d273e09a4ba092eb291b4e7c13b97472e7637dcba6948d2e955d366fb90171a7a08242ff92d7209d5d2e4f38a2701022a2aba3c26919e15cee054948da40e0bca9cfd48d273e5cecba0d57905e60eaca41573ba5d64e7a434c40510d257ecb9bd175242521a6841911304763a7c14480b32e4a21a48d18b4122025cc69f69490a73f52344368e9f1fa637dcb97911305e65cc4abc83ab181921b684191130476032405982892e4a46d44369101104a11449cf548da22608ec1328267202e3a7ca46972b2e6e4404aee9109221e113c3808ad8ae6f101401c85f7299a2d02a46c2671d3e0bcc889948d2e555cc69038c332dba1a244fd8a9901062b3ab97c9ef151a020c561548da91a02a2678c56119e15cb69f6953722115cae6fb91092e1b113cb60570982424422b77c0e9009e44047eb9108add70a8c77556e5855a43f2b6ec9f71596020451b56d7815e044c06656c1824227bab5fc70122115a8e884969d88924402b41c7a908ad5a068cc94aeaceb442474f9537889e) (q (ReplayFast.packedGroup 6 0x440477581631f46443c391812f14290c96192851888371bd465d405ba02e37dc69894c72202013c02d8d3d0412087c0b184210836413c8758d5506460c94659405b809e17dc6fb8033131a216442d881b121a2234226805b0b96180c887840f22a2022c82780590405016e0278df728fe474c20285330116016402d805d1dd6413c910927911b5113608884af097258542268696a98f405c2fb8df7006653347eb548d85264454a42c291051a50de7759619209d4e7e06684af01a9130e01788251036130c0665381805e5b5cb36906c8fef3a7c6fb86090786101453097090fed298680b8df70476091c17a9083222a19d4b028bd314c23bac379910f1a7a17c430b89a5ae16556c32247f79d3e02d480b802f019a208c8ce8819148a443c3fb8eeb2442269482747f78e322f4c84190171d3e5c2c1558209043e445482790eb239a187c17a81e5063e1fdc90551a9816619ac78f8697006e46a28c2cdf7005e101480b8261230a42dc08f821b131a2164412881b019a494e003808aa30b442480b82610bee37dc0178d2d1a620484227832701ae4454411919d22a634f4104939b0c061c5c8e6904f06461e4c8c25227ae3a469e4339082a32710142fa825b1a5e442283fc60b04ee2ee2765cecb0476093c5dc8bc12106173488792171dd641660578b849d972d04451890b0bea2d44b8c80b3015e44548418eeb1c3f0994a1e4d2f8076048c695c44b18ff535c06b4b85822e07c25a8c03b244e0f4a4dcc4051bee047c5a291130c16078c01d83c9221210b422580d71046468c1e985f9222e219c84186752bb609bc361864f13725a12433c28d209e0a444334b458076096c2288b41234a035a59ac277016a37dc1e48405221210b450887190bf258748058755222d2846090844b2c15230680b8df7007611445a08261143e229469e8209104e413cb6b8867a4423baa40bc40907a51de680b85fd007607ca261c007237d11363359082806300c4256943683e310240f8432781ae469cb8c41f1889617bcb0541e98242113c0f48a1105ce2d4459a8261049e405c84191b508e6440482785f5042e084cb05910f21d602b41a18b4483d3113c09086f3005e103c205910f22021c5c8da9115202e19a413085f703d102d605980af2cd6420a018ca1b0966284200ac03115ae02d40f890b7089a00541938a930986301c80b821d040a443c827864f1941130e88491130e461124aee9100864f37dc0f890b7016a00c4549821b041e089480b904f21d633343bc4015889a07c405a803113262b5c4ca83271592205c09680432212416440684c3298e4404204910f0bfe1c4c218848f1972019c00a827118fd130e88491130e46112426148218c1251fa40bcdf7016a00c456491090d7f103c205910f0987058c880444da21200c457b81f1216e02d419387050e0e1bfc889910f222a17fca4282712106110e14882319dd604bc7d141f1816a00c4193813b03e22a4c11887192b8508c6018832703e20b9c55380b522122b5c889869308922bec88087b90fc2013cae8858f23a507c605a8327221204ec098803115ae34b46988af70952125c5648ae3286a157c2b88573087607c413d8a61046210b20f8c03122261f8471e40b580622b5c74f80b5291a2a4c88981f1216e442422591012bba443c10e82270422405c875904f23420c7c137835883e302d419381ef827e3e8a05ac0b51d3e00c456b832702221afc40b814503de2a9c70f907e83df44242279113216e37dc0178d2b1a5e08ec3578afb03de07c4137908305260a3488a93052326413a0f8d0b703e237da0f7c44d0886113c37984051326265423a81ef09862bf446087a92a62208449e80cd0162236240bc03115ee1afc85b8e9f15ae4424227844b0e0e1bfc8899101221e445430495f718564b941658ab88d7f3a7c0188ad7064e4424227844b2226440435f82e70e322a4c8d08d3c8d7f00c456b8e9f2212113c889844b2202182405a8af717a6125c571881705ea1afa40bcdf704ee2a4c80b8209043e413c8758779863e0d6205ace9f00622b5c05a91090983113c225911314c6440205ac03115923a7c6fb80b509822a9c3bc95cd236a440420591088ef337dc0188ac915ae4424227840f2226131638c910e898300c405a8ad71d3e0c9c1738df7216e44242259101236a07c680b821b152502d60188ac915ae2bdc254910880630c9c2609483098a04f409790b71dd64b4c19384c12906131409c8df727da5e3c05a8ecb1e3e00c40978eeb027a42dc20280bb199a03bc80b804f043607c488040b589820c9ca4184c5025e45d405a8cf71dd604e409e92eb0ac2158c605853922124fb45c280df23a6355488083f90ef24602262c3270982520c0e68405016a44249f686f302223a7c40b813f0266557485b8eeb098a2acc54680af11820b3c41080d2902f3a7c19384c125d6158c2b080b5102e219c0a283611c3f02fcab94867864e1304a4180b522124fb409b8eeb22ea219c227844b2226440438a87192922445469e8477151d205e74f8df7005e0c9c26092eb0abe101405a910927da1bcc088823b05ce2e140a288172202112c26280d71042230240bc5392922474c14589ff231652bc615927889830c9c40b8df7285613023bcc27110ce112488944c1a7da205c6fb94292202387c8848e9f2e5a) (ReplayFast.packedGroup 6 0x494889870500b60054071826d13ee420c38f94dd298e42da047c28d2105016e6fb90b7002a110480b80330436016c0478e9f2b9a047c06b84e11045023e85b9017043600cc2208465221244042fe840b143e0f4c11d8ce7114a20748368a1a80b737dc85b9017043600cc00a8441222609544ed8859104a016c0a68e9e80b7005422090b72226405c2fb82551bee00cc10d89db10b62434b8d911522121c1409286970cd6420c42e80e313cd005602d808f023a41fc08e805b011e07a474f80b5202e442417084430982443c00a8247210658147758117170a440430482f5222a45b423b81ef13e10056221910905c2101480b811d00b6023c0f48e9f016a00540f58aa106020fdc257955d220227a41ef813505ea123a260d10905c2101480b811d00b6023c0f48e9f016a1c642ff95dd17a6440484182470601110e88482e1080a405c02d808f023a07a474f8039016a00546968d31047609a49cf90831046467418091012bba0124211910f0be2580c1058221209e43ac61f911505563bac09a91c7293e48f2180c5fd08962d42170c05b011e04740f48e9f002a298c2609101158612cc20484c515b107a613d891c823b023c02d811d0c16011c0fc811d00b642dc137948d2105047685b808f00b600546968d31202e44240f48e9f2b9a00e408e910107865774304944714c601248878533080a10742f88707156e0874ab2885910b64454412888d0cde4e7ca108645015a413c30a81e50bce1decb21411da02e00e408e844b01ae208c8ce877883d342dc04795fb1dd6016c5ff92d2811f016c6fb808f03d209dc6038e9f221221a459a874a84631f149d5886b03f2468420287830eaa014488091170e863c7a0f4c08f1bee016c80b910903d23a7c05a82e1221e08c420287f7220217f450842e19bee44240f48e9f0242023c02d80b5202e103c0f880bd2202182453042318e3217fc96b8bd3209e420c1528927222907a6047805b04f603b40988eeb03d208c4216804f0c1203bc17a80bb197508c6775910900b6005438c915f222a45b423b8ad3095a2b920f4c05b011e44246fb80150d7e2b0c2568acb0e3234f454540bd8066359c522408f9bee016c00a90b7017a07a474f910910d20c04887842d04521c1c1e194910a6649e421783f9011e08c40f5867518c1023e4348405023e00bc02d80150b4608ec22184c3104621ec40c82e1011e0e440c384d2860337dc05e81e91d3e016c85b8301028a1a8c46096e918c1230688490b70d4637dc05e81e91d3e21a44dc874ba3424402351cdf7017a07a474f910910d242dc02d860b03c608ec13789b9210644041e1949105264454389861f2bee1d2c3514301a21221a485b811f00b6182c0f1801513de256c2258495095a44044f889f7292201542108fa90e2652244f381f9295e1d3c112826f0abe10f48758301255921a68da91010896102c561444d99825242221c23b04de033405990828463182c0f18c830d8507ae5508495154507a685b8443017b42dc6fb9017043602f408881e9080a44240f58e9f2b9a130c42c961683d737dc05e81e9216e016c7328405202e086c01981eb10b2206c11841e9817a37dc88481e92b9a3a7c08890b7202e086c019844d098621640f5444d843600542538a8c83d344246fb90b7202e086c35f8a8a817b37dc85b9017043602f474f811f13cd02f680b90b71bee016c00a80ed047602f4884811d13de125425689f113ee0fdc5bf8d1e817b42dc6fb9109023a1afc4f6405b817a07a40f7911300b63a7c884844f017a07a42268a8d008e00544f784b5022e12e47658eeb1f462b64880806128ba52448d08e512bbe0b948758adb06722aca226c1e9017a07bc02d91131d3e4424227901704c22a840f480bd002a168c4f7811709723bac7d18ad9011a0b9487e942b156607641c181a115be4e6cb4741e99bee07a422684052212016c74f812122265c34017844f017a21a488091a10476099406b9083103e02cca6448698bea28440578eeb026e3e8a0f4d11300b63a7c884844f017a00540f48ac309662b62226c05b1d3e444c20291851182440205ec05b1d3e444c00a90b704b6442422794b31312262c550871f0e463204143828b0cf618142f380bd2bba44042fa8d2f2326126c3308ad31b1221a205ec05b1d3e444c85b9109089e52cc38f80bd1bee0514b0c904f041e2a3205ed0b700b63a7c8899109023a113c4f7405ba226005422680bd026204ec8848eeb1bee016c13a8ef9221e103c8d09101085a1124561405b9bee405c02d823b0492420c05d919901de445402788c3220102f62269113002a03b413382752106405c4c695fb008603a47e980bd221250aca6b910f041655b490954d7a2120054aee841f2202122c2248ad3094627baa15c9e7095e2a324c6c0ed04ea08ec02d9108889b1134a15844d2bf63bac0219661216d113685b844d08873334026908308862632a63d61929992636a6380e8889b37dc85b9113202e00cc10d8255131a2164451881b29ae42dc2268405046341b411854d79bee444c85b901704aa086c4c68859114603b414280bb2ddd484e9098eeaa99b0a3482754c7816e5372a3fd5d52b2532eeae7911496ff086c3899115150e09c44014a1badd23baa018c031142b12bc5bf49d193a2286a226d0b72226442435f8fd720da))) (q (ReplayFast.packedGroup 6 0x445488786f50fba445cbbd8c1d27123c3438d8b3e811f08ec0478bb908e61734827921703d9042610a90eb060a042478f408fa226405c13082ad1d3d003e05b823b222a444c334805b002a11046fb800f011e420c0ef824f1d3e3be488785eb0c2e46848809711006a537cb1091170e4e438a047cdf72226016c00a844108e6413c047910f0bd61bd410b814d055e3a7c26294ed07c1131601782170b1a46cc8848405024234321f0c05b08e6413c6968d31188e5b92047c05b002a3be4a1c400f9bee405c047800f209d0abe15781ec801f4454104805d222602dc124908304c23a7c11d81ed03ce016c00a8131242e53b42ea85dd0bbe0abc00782ef05d639cc1d983a70ff25dfc87e400f855e04c405d800f21d50abe02791da801f442488991011fae102c452945f103a003c78f408fa22602dc80b8249210609846fb911500b60054047910f0dea0abc775910925ce1c6c85a414d9bee053488042af9d3e02ec09883e0811f02dc11d91130492420c1308e9f29da445400a8d2d1a6248847759109118644042318c47011d02de88a911300b6005422080b7221e2d5c48391a3055e13146fb84e1209e5dec9db82650c1e18445439117220208548f390eb060a3c7a270c0471a5a34c4239806521060aac7758135238e589c05281810a8248f2262c2af222a00542208b571216209448391a311fe290488084c5209e454488444c580b6005422084732342420c13a8e9f016600bc06a42afa22a00542208b5712162094483919d00b6405c5228df7055e420c1558eeb09860ac474f44c380724812158c06111b62dbc6a642af802a11045ab8907233a405c5228df700b60ac4827820b2ec60abc74f8eeb04ce2c6a158d017148a37dc02d923703ba3a7c01c96c483bb099ca7d40b7a226445402d80b70c0a07746fb93b721062824bbc41dd80b6445400a844105621814334847304ca413c0fc8a872342077430e80510426440478f90eb077e17d418391170213438c8f3872729e902de88a82b1002a016c88a9113016e37dc504904f03da04d4030810916de518c05243dfae32010444f83d2855b04ec0219186816f405c88a80b71d3e0ab41ef904e855b016c15782ad1dd6599c87e43dfa02e488477580af0226282a05bd115016e0ac6841977b03d34884ac240b78bee005422080b7209e0824b04885b121a5c6488440b780b6099c9108eeb150e087c875831f011f0ac487e405ba16e023c0f480b700b60f7c305804704de07e21efd4852105023e05b8e6f202e42dc047910f043a442405b801508820f7a047d017016e07a433780150c3e1c4c047823b2b9a339c185943d08be119c0f387b90dd61f7c8b9848b0d6a0f1492e408fa16e016c0f484c5209e023c0f49109016e016c85b801508822ffc74f80390246035c411919d09863bac3d284c58c3e3282261c1e71a5a34c403092211856413c3df820503b644041e1804923ea478a0f4c0b700b607a411d95b31cdd07a685b9115100644540f484c30e4202dc88490b70dfe09bc55444c3816e016c91390b683d3442405b90b7002a110480b81e9221e08741efc4c31d3e1194193d155220107a685b83271dd607a43d24327a16e4454910965a83db0abc77540b780b642dc00a844122261314887870322121c8c05b8e9f04b6048c0f69115187e413c14b8eeb13ee04cc7d141ed8bd62d5c193890b0006209406940b7a16e07b402d84e1016d041e58d8eea816f444c2628723216e443c381805b03da00541ef80b7025a018402380a516de041a270cc3f209e0a3484184d384da2172262c1ed03c6016c00a86051782131414384d30c3e19ec23683c32bda52d42f387472d3614d495f83050f3d134e26281ed00b6181402380151a5a34c438f846d2bda109432f86631c6a57d4b4d44c5a16e07b402d8bc104da420c50494cc8987048c01c9215156d07b680b90b703da443c10e8723222644243828a94898318ac33d8443a60a1ba220dc405014907b688990b722121c1480b81e9209e005485b8441040a09542fb81ed04aa17dc428885b10fa243434b85c523de438a1efd1152212005477592e7216907a6504805a833b0674ae4411d805e02bcb85966d019d016e85b805b023a07a411d8c0718c20c0633a81ef8c16322a0f4c11d00b637dc85b8015088244240928c071d3e00bc06b8823103207bc0f4910f0452103c8df938100ba50da0f4d0b703d2469a170d1730dd507a608e801500b642dc60381ef0e2609bca1e81e883df42dc88a8803222a42dc6fb9109024a09bcb748eeb028a4b9c23b8a0c823b016c6fb90b7002a1104889811d1d3e00bc12d811f01ae208c413887f11fe2064486910908da1c1430885bb05c207bc88785eb04522f620f7ce9f04b600bc00a8441023e035c413890d104620140f7908322121c142dd8d2d1a620c04827820f17e90c060f18611078619ec30f85e700aa5bc4458917924c248ac3ca8fee85c3442488990b7222a1c7cb8c829916ae16fc2f9904f221e445c31283070622197c8758f1f21c6101411291af001d07be12d866b10ce443c381864283d33bac3d2861f0c0a4f548b9865e823b444c02d90b7023a08eca80885d222a468488085f51bee00542208bcb221e08a40a6d7111482380420d411da22642dc8848705023a2aa43918bcb00b5047685b8df72212) (q (ReplayFast.packedGroup 6 0x27da008c40507d9003e4fb82c91575000602d800f00021c54337808f20fe09dc3058df70d7a02b48878015042e07e48278011181d005602d800f00021c5404782770c1619bc35e80ad221e41fc6fb80150882301c74f80b5005e046c827805d2212048420780cf2cda022a056c61f0461023e007805b00021c5400a84411a5a34c480b808f2736041c6fb8c3f209e082c88785ff20aa249c6688405084e10943c991092202146405680410bfa0f4c84188a5104e042474f811d848e130a084c0430276527a083d0170cde1c5403a82091a7a5d34827861f24420b82047d0170002003c02d80150882023c6fb9109015a420c0838e9f0072091c2618823233a454c0ed85f12202443c2128926820f30fc82796eb04f62c6a056c001001e016c00a8d2d1a6209a4b028bff2376041c7758e9f015a16442308117061644040f8910e820f19bc38a8269173a1ee43df927b0d79023e02d8075011e413c08390830546047477541078002003c02d80151a5a34c40f382692c0a2ffc8dd94ed1dd63a7c01380c3055a17fc30f946d0615023e00780010cde016c38a862b08850006007805b002a1104889808f221e17ac0008e9f020e04240a68df7187e413c10a90eb221211b4380861123424edc182823b2352420a0a6c109020e016c007808f221e085c115904f21d65864239831f1dd6420c15390fc8213041c00a805b001e444c047910f000217ac22081091bee30fc023904f0c36442423687010c2246849db823b210619ac15186971dd6241c09a806111fe02942028644822709941774109802a016c0079113011e443c0008e9f0bd600bc084904f22121c040908b4a8213005402d800f2226023c88780011d3e1104b0c81131dd5041e047910f001e405c0838d3d041655b2083c01500b6003c889808f221e000474f803904c21104bb1885110b2471441280d501ae001c88481211bee30fc9ec904e800317ac22080b72106077c3358001202e09d408396212342445c88083bf029a37dc61f904f0c3604220a6d1a1220208ac52090eb11360c1443e8f1f06d2438a083c001202e09d405b9083029a37dc61f904f0546041a0a6c001202e09d402684410236413c05b90830546476c775411b80ea18acb0c820323423bac02c91012e22290401a88a5103a046c0454001816e420c3358441049205346fb8c3f209e082c61f904f016e420c124866b0bd644243808697120a241c8e2919d13b600049ec414d8bd61104522885b121a5afc34b408fa226003c02d80150e2e187c047904f033a3a7c0a693ab055e016c00786050552420c12780b3002a1104017946f054105360f4805b001e023c827819d0e2e405c1048df7029a420c14482a31dd604d4177414d811e413c0f49017041237dc00a805b001e067474f80392226098430f87170882460c0f68eeb22e602bc32f80d50c06208c0a6910083db04d47fb41e9802a016c007808f209e067474f861f0e2e444c0f490170c0a4eac154908303da0abe6fb842508d907b600a844100ba00bc0f6882305410aa6132867b19150a86059824f01a907b62028819237e44220f4c01500b6003c047904f033a3a7c30f87172226110413080392ec6216441284c301ae420c8c18885221211b409095ed1bed0536020814c833b02dc84196eb016e420c08ecfa3011a0a8487e40b78cf60772047c00f0c3e016c38b80151a5a34c4101807100de3f8c2e686eb086a581a007c0b7221e016c007808f20fe37dc13b8c0723423a7c8809711016a17bc5089108816f07a4047800f00b609dc30581f900323be474f871920fe37dc00a84412c0a0aa47e78eeb209e16443dc9351055e1f7c3a08307080a43ac109811c811f003c88a805b002a405c05b81ed221e023c82782b11dd6581484182471d3e11940ce91092202228c37d840912025082158c08f2cad06762f8844108ca44248808041102d023e88a81ed221e185c80b85f1016e003c02d80150882023c84182471d3e119488491010df6010420483d31146240415586451dd60ac469e408f83da443c80b808f001e445402d8015088258147758bff237653b474f801b015a00e41568ca10c5e124488481170df611dc0678823104e2a3c43f88c7044212fc87190eb11e210140ce8f1e855b443c00a84411bee34f4089c113023a103c88441eda02e023c007805b002a0ab4bbd801500b6003c80b808f055a413c88a960503d90abe08b9108855b17fc38c911524424b5c7758b6f037e573c154d2250c4a07942ff87190cea4aac681925d163102de80b800f002a110405b910f0be20aa484182ad209e082c1578e9f0986552cb0142af888211941939108855b44540478a87044221b487542a9a02e02dc047800f202e443c00a844117fe46ec74f80ad00720e9406a40b7816e07a6841977b03d2445205bc05b001e4454b028eeb016e28241ca414da33a26b205bc015001e405c047805b0e3219d4955859103ce17fc6988df7150e0824ba6904f16de18940df84392375023e007911500b60054220823b04f609a43588e9f2106130c411919d05565dec1548eeb21fa488488785f1148a580c6fb8221026a4824875400fa22a016c00a8441222619a405b823b001e023c84181df049e092474f90171df258845dc910f222e46842e585e90c2e44041df814d19420424827414da226) (ReplayFast.packedGroup 6 0x4fb40e0432d8a7a4cb20e0c1c106e6165c08880ed153a2acc55f80cb2aaa1a4c7608ebd2c461f620e0d3ed03820cb41ba859715be2b442558af52aee2c2482088cf116611541b98aae83834e3c19681c11612165c542809115ea1cdc290853d022216741b192eb0aba1dac8ba83f72652355416481a3126e2a6a3b5ca850b2e2b7c0888aeb0932115e07b96d0865b0dd41b1832d173e2bca196c36306e60cb416a886c865b2ab45088a708383165c088837301da070454e845701960cb222bc59715650cb60e78e488383070419687c505be1bcc3b5432d83821bcc088859706ea0dcc56e952301da3d6c360966e8383115c0e08aff15ce0dd458293ed06ea165c56d811106c60dcc0768aab065a0b54be2869309563a1c75e8acd0e2a4e420e0c3630fa61f144348373173e26a455781c127da2bd23e9c36306ea282a3b5c1110b2e0dcca6886c12ce1115e1ba859706e6115c56d8b07160a5a0c555445788ae04441b188690a9a2a1454193ed0ed5115e1b18457271e05a456844578b2e0d8c22b92eb0b0e283424c8373065b283408880ed1d621f4c0658aab14522abc1968aac941b2b7456d8a2f15be0cb456a445795862b4456787a908ae0dcc54f493ba2fe0cc2461c77703020d2419845978b124c948b3853b0b2e28e42cb8a612a9a07349f6837506c628945158a3314761cdc2c18d152ca51e169828b068b2f0dd453085970f0a0dcc98291670a7655340e68abd22ce14ec1b18aab15022c1c0bc87a9070a0af423d8ed115ce1b1c0564785a60a165c530954d039a07f69f6836306e607f42b28a0d15e907f63c281fd0f9a2b020feca0d03fa2aba3c2ca73141a2a122cbd1670a762c14530954d039a0d8c9f68af3260a230c3e68b788a9b0fd424f85970a5e05e407b8e451af624ec3c2854c94c30db452b476b8ab61daa52bc1cf2a99287ea3994449437019c8b846918b061a42508c38525ed28363d48a0d1dde2892506c3852e86236a505c8c31475276e43d8a8291ff28ec47f92cb145d1f4e56a97c3154910762ce87d31b6a107465949b99ef61e1c7ba49ab980a49fa4c6cd991eea088c79543bb87762aca4b7c17908f50eee1dd88a292b7493cacd48c18722230451c42d78d160b5c4b7895b109925763668a3092b7152c95e493f85ae0b7c4f4490d85b60b7c4f345bd82f20b2c2de48eb98c614ec49f890d13562a1456f895b147a0d3c0e4937f26b2145c0d781a715ea14540bf815902da0c3c52b802d0f422b4431984a911d62db4575495b95be0d8c0bc8373155e0b5c2dec585070216f42ab884c927f2c0c3d48ad906c629fc1c283730f5a2aa2493c87b14ed247693b88a2921b0d8c8f9490b90f629fa482c349274d23fe51e89e111460e14b6148a38d1254c241ecd4315b9043e6a1810e8f9b2afc3d488a3127a400c53947adaa920af49ab478d821a03ccacd476b944a0cb453d47679f6e3dec0928da68d23161456a43a18a421cdc2c1925883830cec97d88932582237c44892750c9614bc39b8583107a070445194670f9a538426b815d0ed61d9c3d692e30d22537a0fec9a9057a0cec41e815d0b061cdc29783a103fa1e3444888930ed61d9c325927511be135c45194e10f1617bc20687ad29bd230e19d8b0911862a0a46dca3b147a28944ae8a28918705e4a7b48c19476156c51248a58e5a1cdcbd089f29147160cb32489b950221eea03888f254921b6436838528a20e72436cb9f150521a651d8b9f147907f6297833b02f207f242dc179070a0e7444992c110b5219e19b8179070a494242dd2d525992076247848d0a02157c2d94817960e1b5c5734805959a021451c4249a256407412490869007160c39b8521127d1fe62908b1c806700cc111840f175629123fbc67504d213145e986bd0b221a8a3f9c4050cc11e960c09329014103c633780f08ef3172c3bc432586460c923cac9d114451de62ea86c283df19d413781ee8e97140428995ea8e8f2e0c5c38b8d09262e423a1c5a1188d1d065bd8b808dd7019c21446a38cea1a8a35fc4250092197c83295f51c691ad663c8ccf04a62f92351c7b917391a5e32c80a4811f023c66746799c4e3a4c26a8e9c8c8712243f983fd29dd18be9da93e28c3b0dec71c461584c23a7a2dfc12f00d659222ddd6190289138630281f900a24cb2037c625140e01c403744c58b9617345e28202898708ec11c44bf8272556223bc0bb04da542a221d07b2b763a5221cc7b32abd0fb6507808316c1022e02e808a87c314d429f91b2877f15848ef43a58ac652a21cad2870ae22382193c53f2f0649e470c406f80de3f8a17fc0b707150b8630f86ed0dd249ec33c9435239d0b4683a90e904924002158c4b716f90abe1a1879c854f0a9c88542ad9b6237d41248dce85430a8488242a385460bfa153d011049241f2151c2a30416085c6d842a3a02237cc104904c854341ec124900e84631ed4a82867683e314c46ad41a38346065428c41edad762aea007d625001d07a60f192bf253e1caa0efc01b0026029a0cec2d1157d05360a682c90586279a0a6ca89058a27aa08dcbcb03f20d343ab879c82134dbc3d141078c0a473206bc777068649b2069c6270de1033e30f86050cc102d64588330815b501428091668007034c00180d6811700bc045408f801a2f9202dcd291a32135461b4015858a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d3411943958d5e038c1ca472fa89a536436586c90e6a1cbc4794b7fa36a509a5bdc7b3197d27161d98e85138a2dec6754b7d876657325bdc25109aa394a5bcceb71d221e1c7604b63aeda43aa5abd4db216d1f3608887cc96a3125c98c41278932049a3d2c0610f49046e026811a96970e0c8d648cf919e4a1a59fc3751a1d1d1e1ba933a83fb124c0fe47418e821d1a158c111056113865e084e083e3161c0f846818f861a0259bc37526d12cd61ba8c72965304e481e477f86ea1dfa58ec1692a592c6e1ba960c94c70dd498d4a6186ea0d62508c3752a4d28360b49460941705a465249db86ea353a4e7c37519ad0c6e1ba831a862f0dd418b431d86ea0c7218ac37506292086232882093530dd4a5e400986ea0022440c375110125260f38d4086e70dcc9c649378a124f72493c375264124761ba836092170dd494948cf98522d8a189c37506250016002831290cf14d49ed455b8722156a2cac2e717d90dd61ba8004877715041dd430f870a249a002c169061e001457d430f861e00140b0430f800a0d8c1878373155a2a0c1c2941b06db0e142ca430f800a0db455f4005861e05a4982800515f91e36973871527850c3e18787a9000a05a41b1836d15f229f455c8769070a49f419c8a92861f0c3c1b6800502d228d453e81691572219c1c281790f5205a41b182bd08f61eb49c9839d15c62b5c363888f0f1a4b9a002d30506c615fc0028a85119e242c1b98aaf160e149c97f490ba60a233c0028a8506c615fc4858373155e577c57a851d25fd0c3e0c0830e921700142bf930506c60dcc54288cf147a242c55748cfa60a001448e45bda4aa4a12002c36306e60db40028a9d14e20e149c18ba8800b0d8c49b836d000a1ea42bf8363119e16f455e48cf800a1ea41b195df0aca147466288ce800b15fc1b1800506e625245148a712ad20e1447192f9175125261b18936800b15fc002836d14e628ac4f596e12ad100160b4800506da2af45a78a72800b1ea42bf816906c60dcc1b68a9d03a628acab4852911ca233c1a1877724ea1cb4b65800524aa30d249bc383126d251e09b871e928b24f45d18946926f0af45d4430f869e396c3bb830f23fd249e1ce8595911e1654086928f0a96152462941c7838e4c4248ec36d1581242e1c082bd166d23fe4e78a2e91d73c6486184d521b5236e26a8f70919f15fc7e248b3949e575459448ab89421b4461148998eb214d49e0486782d2219a434c2c913e9219e1b98aa68b7b16f493186930e5a55549978ab290872ae40488a7c8e63089c1068f4c8b7b4d14b594597800a3f1a2c0cd23150d114e464904083fb0f2c2c081fc87770d040c0816d013a06b20b4d30502d10a7e3e6974b010628b20b4c36d02d10706938968b0e4505a60e0935302d20a7c58483bb1606165c56f8ac106c65e3c54285bd14790eee0e0853b02d2165c14f8adf16121614560891f27da28f45428af502f22a6c19b85230eee0d0c06b879f15a255dc396808508a6135a14fc29f038205a41b18abf0e622aec539859707751cc62cb8ab3123e4fb451585650a762a243bb852312fa26041a180d72c521e7c3d18ab10e5a18cc1e5851f010a1cc44678ab511564b14a29429f82d25e3c0e0853b0b2e0dcc1b1829f1086548c3608fc7038214ec0b4859706e60d8c14f88432a461b049df877710ce44e443488eb027244ba434c18d2261219e3bb853b06861e7c39692eb0af20bb4433924924ee07b486e4867960235c454148438eee14ec1a1879f0e5a4efc2d880d70af2210c51d8a2514521ea41c287ac9087210c5798a7b1522219c5524843908649244a388990a3e2a2c53a8867153d210e2918acf15062a6428f8179066e0214229c84311a50a7e56e8a2f14ee0e143bb93bf06861a443cf872d249224f44a4810d2b16225cacd829f07390afe19b8085057d049e07b93fd1052032c093416986ea114c1b1816910d227ec4f589fd123a27da434c16908a6165c4348373161203b4360886d155d21a60b4886908a6070429d836311661ea446d88ff157629cc95a88a291ff0d8c48584b105be228c3448945122e521c9c448db9456073c51288ff146d22ce4ed8abe82d3114c0b489fb13d627f44f283850f520d8c1b987ad13d1104e1a48ec282d321a422981c10b2e05a4515841311364fb4558856509560f2c89494bb24e24e12209cab5093250048bb95672da105a643484530382165c0b493ed082628f457a889b15a255dc2559129292249c4a149027227638141118a9a88270704a0084530826073a44dd4010a763b0c32c81a124f1104e0e08363069e3b0c43d93ed0b2e29d4ac684ab06e64bd40658a7082d3114c0b48aeb09322bac22b8a8482d30d8c43d816914f10afe29682bf0825045608a8d8690db032ca714869830e07043ecc1cf28011f4e1058dca8f9b061c03f974a88a7165c56f859713de2acc1b1892683fb0fd422941c186da07045838a8106ea0dcc2cb8adb157a0e1458287a915560d8c3d641c186da4fb43e981c106c607f4bc789e513fa27ac50889f283fb1f4c3e2836303fa2b043e6856483fb0dcc3e281fd11b51f4e0e087d306ea27ecbd18a828fa70d8c1ba8a0b157d0d1e53c8347150911567888cfd1f9507061b681c1157a070422a8b068ed70fd4a619679117613e44a9940c88ab0d8c44d41c186ea) (q (ReplayFast.packedGroup 6 0x8fc61d41c79e7e5c5c11e8f6682e748e40aac38902e6071c00a8551067e0d146648a61065654745c181550eba23b40fc455182e60cfc189831502b21cb43af890f04590c36186825104be3dda186cf2b04b23ce20b9c173038e0c341da82e91425124613190dc876b0cfca79430d868a071e91c83890b460dd419f8a610656071c18681d10aa20ed4396875f08e608b4b6d8312861b0e2419f832f2a3a276c1958a611992139c0c0822d247a14742bd915711ca192c5ec890a838f0e2419f83750b465d4c00a81730712298419f832b2dbe4c741ba96f306ba1244782822d161227ec574857b173d062e7198e3904a238b20b7c53702dd05ce0b9822d0a3a15fc8ab88e50c960cfc5d5417382e600545438b35067e071c9df83892a3a0c341898159155629c40c58a28861b58b45c141738c3a0dd41c4951d13b6298419f87c5002a3c1466484c917060c54189876102e6288c1748c1d183e1f0c33e86c30619307e05c8b9d0cea393223cc7a908f130367b582291b39300605f94ed0cfa15da5f6c4c90b1a0384b564b879c9a48cc66e4b2187b210aa30ec61d166a4efc00a8a87067e0dd4264838919920cac4ed930d2a3a2e0c98e831516360edc3b0806f027e10a45908d3c8c3b4efc30e8b3497074684784461d867e0dd42648015071233241958a6113b64c34a8e96f31d9e4c741ae8491076e04f409f87f708e61f3c237831516364e945c1437b86f656a430e4b35986a288e2d181d12619098679f8fc704c23922171c4ef251505be0b7969082d728a455496af155d005600a82e302d5284e5418a1314751ebe6e687ae94272c24b578b008307133c0c192f0856333949f94031856200c4509961b1445298e3ba8fe8942b03d407c8a78941b4fb450649ab8b1e597200ac5c1002925d63db957a905f48b4435831c8c6306047878a61231e0df459b8948871b1ee453142b1942a0ac2094c1292b350ac61588b8709562e321bcc1fb02ee0cc21b7c2cd0d9e2bb208ad697183e04521a9d04b1b96087c7ee43479aee351c26a8c4485cb0d745fa8358802b005454c82e5067e0e241bc42e5981a0b940e5801512e2279c4ba8a95144e29bc0bc8347071a26ac54d4347981a0b9400a81cb144e4c4c65942e5802a29bc5498a9513ce12e4b7388e3251e4c1493f8a9a82d70cfca21401586de005205ac72d062d005619f801505ca541a00acc0d02d6072c2ce9305067e30dc00a83470eee14ec9df87a306a62cd431883ab19c2429c037947b19da37a47ff95a503ea02d2318c33f181a4c140b583470a761ddc9f34373840e36ea1a3c389039634a43188347160e2bfc540838702f203d40e2925b160a255493f434780fe072c19e834706e637ba318cc53045e29821b9d32928b90d1e03f81cb067a3ba46f780a927a245d4acc834682d730340e8833f06e620bc5f682e502d6150c3bb95432a32584c1bf8b5f0c6618b453e8a8314ea149404184b52b0618c496e462d858a03d4a5b8d4082d718b453e896d15062a042bf816a8c5b20bc0c082e507120e1c16280f50c5a3b7a5f6c33f181a4c141b9882f0302541c1d5975d17da29f453f8a810972343a5f6cc0117da2c0458286cf1b9a12e448891e898032bdc6628af9070e18ec891974f223d2fb61c39407285a238c57f84b92dcd20be4f289fb13ea0e241c3942d2e9227e21b9d305067e27f457e8a85058a03d441782e506e6150c6a08b5f296d0dce9828b090afe26bc583816bad66149c472864b067e0e24b22816b06e6242c116482f950a03d41628afd16122c0c25c96e711c623bc474810d116e20bc48b8d3717da2bac568838918025d245834c01960612e48f4863b0d8e30045b78c5c9a830b1407a90a7208a3b9ca3d8215265237a486b80610d2d34f681790f7043e3832694c9e513f627f44f089f722ca27e2691cb03280e29fa439d35b10e65dd268fc1690779343e53f8a8313ca2a1431d86cf20c5343654d8a99151a2a5434887370d1257f2681c2151e850d1e53f8a7715060d1c4f24cfda47e5562675c5010a2a06ba52ec7690e6e2974a074015858e00524c6c5730ac611ac14084688437263410d8d9304523cda66bc48b091a0ff491d4c839dfa08447854c73990631ccb8994f8998b1b3c57b4cbb8a723552659ca9b13ce29bc54c93fb152d329670a8dff09aa3642641cc731b7608146e54c739bd25c4c7ff4c539476314c51e4c61abd22a6a62ecadf16061a245844c5b8422365210dc98d043a086c6d14c53944a28dc93f9335248130de7468c5c986b05c462c4c23ab0256b24b3c74f2529062e19e818a82d70cac0b580212cb105ae5308237046a259c1b98313062a05cc0b587611c490dce530823513b60dd4ac081f503ee22c41b94c1d867e0e241ba835d14c2547439f8bf523422c6a5fac46917fe11aa2e0c37507124d5419f951d14c2276c1db856f18b609a4351401d803a17025f6c2dd26b92f160b68bc5034d2eae1ba838917552f660f78ca128e20c449964bab86562eac5304bcb86ea47c25e2c047008a0c725d5c90b08e60eda5d4c38928ed2e8e1ba8fa2973f03e4a184b8585ce4a324d4c171069e26a25aac171069e1d64a328b5527e1297e0f1831491ef23dc14545a58b4a12cc31e8a5e875b0eb45ab49bf8cc615044df4b818dea43325a6cd871d2208ac75b48f38cd6) (ReplayFast.packedGroup 6 0x1b0c80c899500420f0c0b494f1050d039e0b9801500420064013854701ce5e644ca4547ac3e0082000c375000100ae2e882f519c9008601085e303d617442c087630bb218b44d0802b0cb6575c8a5402b804207ac64285468043151c2a8898b11f606fc2a38ce50d8e15448c585ad03d600640158027004226844c3898b135e24fc69c4551ae4655342a894d4927f513448fc8cb208123ee0df854719ca33dc22083c30ba225049d895fb0e2644ba433c383281d1d6ea3f8aec8e7b0d9436ec37522251a660f589a08c5b16040f580190056009c01089a713421cdc69c45ad934e16062c08547a60a00640158027004226bc69c896d132a05cc4c085471e0516069828c630b164c140f583c31852500c9be853d0b0237042a88961135e26844b6898b225e49cc3578c168b0326f46e04551825e33da0f5c1eb260a318a0f5cdc11812339467b86c701e6154448f896926a626044b0896d135e269c1c287a903d515462a8898102e626522a8c551037e167c5eb89608aa316044ca855112d9160660489ae8aa30e14b528b0b12aa1fb42a3c6c719c90de612f8ffe86c70dd412143338aa2544a143c5df004e08e4144424384860a1c0b542b7986a5404839824d21b90a261448c4b02d502d60ac80b483d71a64acd41b9821a566a0b5c1b9153a05ac1c19228837329c40dc9239155d06e61c3816b82d630dc0dc82b7280106e615b81eb15522aac1998aa71eb623ec0dc8c44866705cc0b542b782d60adc0e68c3683d705ac61b82b7138e2ab417481692f3207344b4954d154a23ec55583bd15421cdc19a858082d705ac553859d03d62aac29d83331546507c2ae855f0ac2158c48e8ca90a2a144c1a192f0866705ac55381eb15561dfc5578a711eb61ea415b891f12de28a20f5ca9d02d62a9c53882b72f4607ac51442f18366273a0f5cf5b188a5bec914416b86f22aac1788a9d03d62ab41998aaf02d62a8c1b1851d0a522a946298a2886c71ea450196a882d70ccc5578a9d05e20de4555816b14e207ac55687a906c65aa4471928f0fda1b1c08692dd09f225e44bb8cbd038a16b40d980f3154a1cf48b6848d0abe219a1b1c2b70a5214945148d61153d05ae5578a9d056e2aa425684b315422a7c5388435295e45cc0b582cb150e0bb4b0c8751013e41141098de886670bc41bc8aab06ea0adc4bc89770f7e0d8c5519409155212b42598aa1153e10d4a5791732ac250f4199838f06bd0d8e3df897912ee126c2508a9f1552524c94e8b9a83d725dc2a38aa906c65be436e81ea86c725e44bb854715521d6c552915711de225c3168aa303d6126c3569289153e0d8cab8928c8c5b455c4718aaf14e216b678184f30d8e03cc8b692e7153e129c5504547856e25e44bb84a1095a12cc5518aa1153e29c42c884350a7e52bc27195612f0a1b1c552833307b63c0c5b48aae86f30bc42d18a9d056e151c556877f155e29c45a78379155229b454343798f720de4429817b0a4e0adc3c794e7073618cc396836326662a840f584a7175a2a7a2a3c5a3056e50b45578a7124962d3a178d22914e2168c54e82f11452074c29496a5161616b44aa88e30fda13cc07986c714aa0aac551848d29da3d7a178ca9d05e22ab42bf96e7285a238c4728aab251e5b4c279864b0eee0d3c2a195df281a1b1c0798aa509de29544858aa309c245b497387a1153e4dd455042f1953a1f9c2d184e7154a293c78188e30d8e13cc0798a55154645b4973937116690ade538862d153e27a415b8aa702e62a74b6c88e305e2151a316c62d15560adc2a389e90a7e31ac54e893f11c629c4178c1d5280e2abcb4f82f098d70adc61bc173154d24fe3168aab056e2a9c2a389e928b6455c6358aa1154a12e41ec91cb155118b691482b7154e27a45388173153a0e141b696a1150d0bc6554893f07220e3c1788fa0856f0adc4f48cb315564fb431688fb188a3d6c61b85830e6e12ac1e5949927d132ce15b940127da18b20dcc1b9186f5534550462dae0a2a7215bca71072227a41648381186e2abc8ec8335056e2aac1bcc339150d0ade4f48f5b0a761ddc15b8aa916be2a1c175862c856f03d4367927f12a62554438925b056e0de49514c3793d20b241c8854723162aa41788c37155614ec8b38aa109624342635ca4f2dce5b64b7f945b154a2ab454f8aab09c62a822a3d229154627a436b8c6b154e151c5384c6b93d231ac51486d701f23d6c3d48cb3093e23ec0e58a71153a0e14676d637198b06c43f84cb39eb61ea45388d5309ee11ea635ca710dae151c0bc8aa708f61ea47ad4c53954625dc251849b03d627a402b8a9e988b4fb45524bafacfa592c4a8872d25822ebc90c4c3b86764e5261bcf5b01220e44b804b9f85722e7c5d54c35aa0208fc12c9098864b59dc1929033049a3faa192c24504be4262038c0710649307e0f39480983b3834104905c86ef0ddc4a48f7e97b34c5c86f91490e0e450237bcb812192434c37b90d497032e0438086fb21b12e065c090ca975731ac37f870522892e7e37e87072279067e0cf8e04966b2a745438aa715422aac5578a9f0afa129c79e4a239b0e39741118eb6887f17544e0843e94272b041c38a7291db58fc99647618ec2097c12e8e428ec338b41318f388ebf08fc71184d51cd11d7612b824b1e261354833461d84ba092c7f54551ad9a))) (q (ReplayFast.packedGroup 6 0x27dc51b8b3514fe060c56c419186ca1eb20c1c179070a4d4c580853b0b3a2a5419b925102d60d0c9a0819102b20c4c0fa8a95066e05e41c287a9132e07b423d920115ca1b1c3bb8343030626dc65c4b3596064d4c58087a914fe0e1459a8a95066e07b49004b3594fe4d4c580859d0d8e05e43d4847b15ca0d0c21a84890a0e2a8a596c33715292c460768aba90db5e3c57b45c193ee03b457b85c103922bfc51b8abb160629fc98a8a948b8303b457f815314fd038e071816a81db2bdc6e184191606170453f8b010f5227dc51b80ed1b422bfa076c33f160227dc00a816b0a764efca8687770f4608b4396863316224f4456c86c101da21b2588c9f72dba2b2c1eb93c515b12c2e1c48a6095db003c1cf4aaf8932349c27a8bb4955b455ca2d96d915de2b642718aca9557273c3d04aa999862aa411f823d18f12aa6667824518dd2a9e2c587e2954b096475949db8c4a21aa3aec3ab06b10c06180831118b10c0618080152342546c30581f900a230b40098c0706e205ac11691bb04810c0600a91a12a36182c0fc8051185a301c1b8816b0f7208b4180875d075656e2180c0150602546a475c8eb154a434a475c23f04b2424a3afc9db0ebe095c12c8ea71d761354714475d9e0e2dd41258f5d1dfe13547b2424198d21d746ae867904823c5426a90788ebf23ac1318e848ebb1d743af8e84954b09348354aa38a022a8628a851325e1276e6ae867904b63c7487f84d522210c361868f9f1e5e09547b646f98ca6179a1dac67b0bcd0cbe37c8375067e0e24a8e8a6113b60cac1ae832f076a0ee4174813d0fee11ba00cc01917d926ae00c89aa92eb00644ba4a9f8032307a1bbc01906ed18c600c8630953b00645d040e580320392543c019184508c600c82308c870064321462f803218ba0f4c01903d129c600c959694a700645294a67803239da528c01926bd292600c943a945300649f04a1d8032515250cc01923c1285e00c92d0929300644a4477180321dc2501c01923a9061600c8184926f006449b49e9803258a24e9c019189d274600c8c3c939f006495f49cd80322ec24e5c01922f1272600c9440937b00646c443a380320e8a4dbc019294526be00c9684934f0064bb349a1803252224ccc0191659265600c8b649317006459f46d980321b624c3c019215122c600c88b08cef006433b4981803247d2498c01912611ede00c87b692f3006494f4977803249724b7c019263d249e00c892692db006497747bd80321ef249cc019127110c600c843092d300648c046b380321aca2f3c0190bcd00b600c802c915300642c684c914cd1be60b98ad7083323ec17481cd002a26dc20c96ed2802500c331865b2a461b048a34419839a553420c88fb05d25e6411681cd2802500c53783870df110664db9799045a0d1451e852311f60ba45818a9b057200540b58ad1010a18f4b768adf2aee12a434688a90831258656693bd159d23ee19f87e9839a347a3cac5832cf51d96545805715191d861c48b988df3343454b46af8d5e40a412290928d5f097c1268fe68d332ffc6ea465f9a7a197c11082231bdd197e9b090088cb736fc57f863d159918b611f8dac8c2b0054a7d45e3a1a642bc1318e7e86e700541b945df802a57340b5423985122d1c11c45d984be098c72745d1a3320a222d6c4050cbd144600c85110a1601a48fa9195005916062a187a08aa3324c5fd825319c5151e7608e2b1d51151637c8fa688ab11541164373a02605aa1a9c35313a6084c1b941c786fe00540e3816a89cb1394122957489cb405c1258e5c88b3116480b8e5d04c640ca22cc4590c2a444a22cc25f08b1071e0e384cb9e7e09147b3445984ba3af21e3c761267d05560aa8b10878b0f1c1e284590932128c5c644598f2a0f1e50e83c70942129450c43c7943a285c25c8b88878b2e444e884af17150f0e357816a850b0a144af42878a4e0e1463e4285ab8a26720f5c1e703c61164aa0816a83af0a1466e816a837f5da40b5419191264b04447928f021a4e64a2c936681d3172cac340e78ac2558a055c01903ce5422015cdc92092087c7ed402780321f74b9a858b0a765d12010ca7f146e2c0c1c280ab0686056418b40198042039c00c8cc927ed006601380190042039c2c786991302266401595b12a6a25844c39197132900ae4e68020804f318c00cc02101ce163c34c81bf0b3e0f0c1e384cb078a4fb400c89c70a8a33944ca86c70a4e009c2be896d169e054c2d4853711c6139494781910a321d9401585570fd226ba015c1bf01ce00849f68019138e265434c8527004e15f44b685a911c6043467b80f3078a0f1c2a28a5103860e044e440279396039a00cc375004e177c00c82390042039c2c7973e8033039c0108cb50032009c0738c2901d205ac0eb802b19fd075e00c802701ce30a407485d103f20a22073c9a701ce075c67b80f319ca1b1c1e281bf078e151434c8021135e25b4a26838512aa496ca16959b132a45f44b040e781ce26020ebc5d103d6075c2ef86bb1332269c4c58689050d07ae01081eb18f50a1e34c81eb0bb2174432d95d7228d075e01094330a8e0a1c07389950d32008463889610a5e06fc2ef83c50ba23e043638981134e5aa4471928f289a26bc52486bd1332038c13d82cb03ad0a1e010858d037e0f0c8b140e781ce05cc00a85df0ba2) (q (ReplayFast.packedGroup 6 0x223c086928f281a503c27c92a315013186245855f18c216c2659d08512ae225c99c895310e252e451381c913cd32a6af98a249897312c5404c618a7a14c429c848b0abe507c247917111b2462c0b48c610b6d322e04084ab0796513c7024c618d8e0e440e7845306ba322c6304c9b87020e0c5424c6186fe3182229ca3d144a28ec51c8a2d146628bcac5845299170cec19b8a9698c30b9c0e08c611dda431c8788297190b0c7c8284c618d8e56344f482c3073e223cac5957715e927a66308a9091b34df42e28501176a263a46ac7a90592480419a89e8837b14ac3b487a90b321614263904111924a3c46c88d5037a503a621cc43144906765418b0516122a640ce9695159d31f64f689e713f227f44fd852b0c7e1ea45234961abc62b7a25dc96115a10d6e25d835b1fad2c8e59184ab1649062e63e818b04ae543a63ec18b1eda09747954c7b82d239345c397ad009e4e72638c6750bfe1b0a528c34f14a131ae0e7874f2f41278e88e911b1bf2278c75044e189c215922e2c48f091a1404a7f44bb8892102c25d42f98d7211b217bd1b110fa0bdc17c800b0b8a08ca634c98106c1318e982802098a735646ab8576989f39247e3825b1ef90ed630f83b498971f9c621c33b15062a146218a6e988b0d949e34c43a68249344334c3d8eee160250fcb8908dd1afe30186be94373e6c71f825d1e69028e50d8a1f0145286e0308a1a89db0434471884b1176565427693fe986f08d40164c35880a029a5d5d60f27512e7e2258e98971f25b4b464b2da18e10248684b03885a432473f90c113c6378a577d0f11d22076e091844b03b62164412800295db2b544f984af09322e3a23ccac1157e2acc55c847915692b966b391528a8b15147b347fd8ffa3f22556c4ad09422b4a53fc719271109fe4478891021a4a3c93a928104fd28de36381fc927717ac30d82170c8922a655a82cb15c922563058c2c90a7455c2d388e28f632fe412b8ce0886f11b4235860b086e1af23bcc77915c6127456447798966128456246f78dee2e7c3818baa81cf164471881f906ea039ca0b45d18c1607e435844e1957a2afc3ca8ac087cf0dd467f43778ef246420b9d40b0d8500662c695ef086a5584af8859f086222a400c83e681db363c3ab8314810f298411a88b0804300840b980ec804f1da429387b080432aec5818027030629fc2e88aff00422c041a193bf15de455c47184f301e63c0c363877706da0e0cb6492f915ca0e7c8b68a95066e28dc0c0893a80432c0c01381830ba22bfc043875506ee28dc596802086ef1ddc3aa8343062e0c5402891d10a8606048c785811b1e0cc427092610ade0dda2e8c38314fe0db499c8a94804f2c0c1c185d1004e2c0c4298aff285a0cec5808a3709ce2bbc44a915690a71ddc42988959a46238a429c5d1066a009c8ab924715dd17460138b0302220e0c4298aff0ba22bb2429c11110a62bb22e8c88f112a4a3c9538aad26922c02013caf727da2bdc4368026847708ec2e84c2d847647da600c23b29c91ca611d8c0082d71ca40b54b8384762e0a4d5c9ab02d52a7e54f816a86ef0ddc0b546318c6205aa5c3c23b170d26364c6816a81cb03940b5473f8e7e05aa47bc8f702d52e165c2816a950f2a1c0b54015802a05aa5bfcb7f02d51de611d8778985308eca3c4395872a05aa535c23b14d5308e11d96f2898b08ec26244e18476138260fc23b18851a8e11d86a2976708ec5d94439887205aa60bc23b22bd046e11d811a982708eca2f4c098476548a340c68102d52cde59b816a943328640b54a17942e05aa4a4c94902d51dc63b8816a9407280c0b54185830a05aa1bec37d02d52fc611d91ba97db08ec6454bd7a75a05aa05cc23b01712f0611d8c12977308ec68945958b2a05aa5dac23b19352ec611d8ca8925308ec4944b9d84762e725d0c23b25552e6e905816a972308ec76749c9939205aa5c6c23b2dd10c2e11d830a85eb08ec17a4b8b84762ee25c4c23b29d91dfe11d877e9417282c0b54987930e05aa5b4c23b20152d965f8816a96b308ec5e04b47847650f259fc23b23312cd6af2816a962308eca584a57847655ca4fbd54702d51d1e11d874692eb08ec90b485d8476217249cc23b127119f611d867c8d4b1a940b54281850205aa13bc27702d507d60fa816a84e709cc0b5426d84da05aa13ac27502d509ee13d816a84e309c40b5426f84de05aa132c26502d509a6134816a84cf099c0b54237846e05aa06ec0dd02d507e611d81f885d708ec17542ed84760bb2177c23b05dd1a7e34f816a85cf0b9c0b546b18d6205aa360c23b0d811b0e11d86c281df08ec077428b851605aa35bc6b702d51aae355816a83ef07dc0b54283850605aa35ec23b0d79036606c816a81bf037c0b54235846a05aa436cefb0222295a35cc6b902d50f5eb9e816a804f03b457b818307ae2c0455d8975146e265c0b4886d15fe0d3c013486d960629fc43691d892eb2c0c53f8111030e073c9338aff001e49ca1ebca7f01da2bdc0c18b1116062bbc088897515fe0f5c51b81cf06862cb47cb4975870a4ef4436c33915290f5e0c0853d15b22bbc08887771cb64e2439683d7030214f41a481ad1cb62a5418882f316b10f5e319859d00ea0f5c565841f0f5b5e2c2d840278eaa009a2e0c97502d5060e2e08af701da27dc4368b111606) (ReplayFast.packedGroup 6 0x76ea0f807b017e03f4060965526020414036945309865b7c1c889bb2652462c64d826503b60fac11889e715322a345378a8b15222a5c25583cb0122023488c42318462326c0cf829906b612ac53b8adb067247621adcacd158e0ce425d429993f20ce463e423195a22b7c4fe8a9b0956067a0edd329072214c4362841102e2073a0aec07b017e03f4060810500da514c26196df07225954134826f02ba06e613e819d8abe058e2d889630b6d05761c8918b18564c0447a93ed038205345468a8b1f062a4207ec0fb00f602fc2c4843517ae2fc49e140c183720b9c0ae80fd27da49c408880fb2316326c03d80f303ce5e3c0b18133033a0304329864d137a076c33a89c912f23fba0edd41f0ac2194c0f3864d01f605a4145871f0cf607a41da419d82d20f0c50582310e3d030693880fb02d203042d8855f2be219846558c41051503068c580fb193601ec23a81690de613f428085af06b6030438f826f03b6067488490d122820e6414c90f5063e415a0cecc9b033a431c880901f22660b0c1cc8299190a2bba0cec6f3033a3ffc6f48e87008217f42058b9e83b742f488e8ea12236406c16181da86b711d42ce85a30912311c61591211bf244741ad911a82c7462c0b494012806058a0dcc07b17122ec428081b9026e16e20dcc07b017e295a0aed3ed00f602fc0ae8b4717e21c6a0aec2e702ba09bc391415d81f601ec0f3823702ba06e42dc41638722058c654852f0a5a2b320dcc2e702d20a2c8c581c903721dc4390879b0dbe25e20dcc2e713ee326c07981b90642063c1cec339066e28e2190d5a1073e256c07241b985ce27dc64d819d8586063e54b8a27067627a20aec16901f60b9c03d89f702ba03f48c58c9b01e6167427e851b0a7614f40b181330b5e1c842428c47217a406c88e8ea11ad6076c88d41638722052c654807501ca05e48b081c515b62b34578884907964b047b88f990732063a0aec0fd01f601ec0b491b502c60b9c0ae828b0a625a2a0b1d1b5017e05a42618bf11c9a173409b86c507d1057607e91b501f605a40f382e705161aacb458667172e05743a789c906ba27041908b1a82bb57c43a789c881fb01ec07d80bf03ce3ea426180fd0266520a07ec2e71f5214e48c58169260225044d08e2100aa0a2c615939081f701ec7e180fb0a720fdc4a0804f27a25644b44812f0d8903ee03d839101f6162421a8bf5009e03f48c39739086a16248c58c9b0722167496584fd188e05347b740fd825e038c5a38d0a81f701ec5ff918b193602fc079816903ce484409781032802500c3628131295603ec38e8b47130e463c1c88ca901fa03943488153160903ee0b1807b017e484409786c5280650046668fc317fe462c64d80f302d203ec06f804b171219f47f88bb106aa2344241857901f903ee0b1807b017e484409786c5280650040818fc317fe462c64d80f302d202ac07d857901fa14f49ac40fd872232a4072817902a607145828adb159a2bc4423852d0796192c7d68f990f92135a07dc07b017e484409785b681cb312c542407b80f62e242468b3f00262174245850122d6236407280fb0e2a4fb48b383eb225e2b7207dc07b11b203945c4916b159e2a0c246848b10ba462c64d8b3f0186141c07d89fb291e13e41ab883c81f7051c0a281c903bd039611788d900f62e24246916b0916140428980e52316326c36387a906ca0af476840e5a316326c3638169150a2c2456882bd06ca039458393c527da2b7c89c8af50d2655dc855871521fd03961c8918b073a223c449886f297227f4bd18a3d24462a6a03dc8d90722462c0f38c610a2a144c1ff83f7033a326c46a807b150a2c1c584809101f6162421a80e481f72c1c568839103ce2b7c27c89fd2f4628f419d82352d7a107457a407ba316326c46a8c6107ee0fcc46c822f0b321cfc03d876927da17143639085129e25444a989550c9621c492d80fb150629dc53d904114e903ee9f68cc92972114cbc789fb13de27b482089f280f71cfc8c58c9b11aa067463083f703ce2a0456d8acd09f227e403d81c9231e286203dd18b1936235446c8b050e7e31841fb8a81033a0ffc2ce81e7147225bc11a8c77037203f407d8a39159a05e456d84f913f21ea44cf899b0a2614542ce8c77021a4a3cac59399281a1b4c36a81b50eda01ec20e8af080f716140ae88d3119a204c4a1807b10124fd4b3f953c82bb0f2c296858509b2135c0ae94be98ef141c4478cb5073d25be1618a96883b25bc63b841d028933260bc852f1d924e6265ec17102de591a27cc2c909f11cfe63083ff0a020e440f38589086a4b2c072c73f17ae073c8c780e491ab171433d86c718c20fdc0ce93ed278a0704a0085130a0223648c5859d03ce235465e8a3d15362bd419b82c32aee332265ec5150a02144c2839261197a4c243d487ed12aa496c1618a27151a2a445378a8b0796566c14b9050997b32f451d8a99031a0cdc664c343214132f628387a9240232d619a8aa291ab4fb49e281c1072207240a68cb511aa27bc4f98f8313d923560e088d515ba2b3c0c684ab217d32d65428adf13fa2b4427cc0f509563b820cecc610a2a1404289859d0a0e0b9c15c83f711b20e448c585c50e2e16e40e793870d8e08bc27c8c9b033913e619a92f0833b0e7c63e819d111e2a1443794b8833b0e440ce839f18fa)))) (q (q (ReplayFast.packedGroup 6 0x17c1c293ed2f1e28cc4af8077145e05a41ad858b271e4df45089651145a14041e59129092628c403d89d328a61f7c4d7891d0ae657c21adc7e7265656820dbc28b00be278403b89ef070a0e4437989bb27da27ec09589f280bf1da41c2926b1256480c319833b02f220ecabf81ab00ea49cc15c93ed262a166439086c7210a25444aa925b1992566c9cc83f30782017c20381b72a9e260c4008ac6851727e4bc7828b021a223c51c9331152d0a2ebc78a3902f20e14acd939901e606cc1458ae700f624742b083218ae20b4647c85b0851711d464741b5a5d2566a0d5c179070a49acb6341779c9a0a2a0afcb1f144203fc500414fad9e2c12095c7a9281e253c4a9882d12a2237c32587690a7a061c2cc84c70a4206d439b93bd0f2a4bdc52e844520825a640ac833506720e64347814f079e1124228815f10722234322861909f605dc0d581ad039201d409589e6859f2b6c3f38a77070a258419c8a8c836b26d41d083931d8d01de1678077036a40544f542cf86420b44167835b0b124f5c03b83ed27a22ac21f6c1790ed24e84544435b8b124f5c03b8a7286434f1403b858927ae2af2168c077260a162416893d715810b460da8079a60a27f203bc2cf030e4c1403c82cf141a4f14982818705a201dc58242d1a60a0b3c9e28a0d01ca061c98a807715310b3e98293c5141a0b441678321147628e451e8c43070a59f44ab88972672289a190c2d1059e06d498293c5141a58044f289f913f627f41c2967d12a2237c45289f90ed20c844f993bd0672279a190c9f925fa27b429587890c7e279a168c1b50b125bb490389e0859f28ac0da960113d50a7e6828dae852b05d418d427d82d20d62118c111053d078671885d108d906d60888589036a10d49e8886d002a459c9f6850122e24ca458894a0814710d42c480a283b70e1c36b8cc50fdd06d608885890b6214f49e8810b036a28fc7788a31093e28b20dac5890b6214f49e88111142a042c08880a90f9a36320c7c13f015101e69e28a0d15362c1c5848a3d067614bc03c818f036a2bd439b858303b6078462288911126192c46f84d719461e2a0f0c0e305ce326c0a282c301e60c820edc18f16264f4a0dac5390b3a13245a18aa11641063e50693c500f22a6c51e8ad1010a2a6c5838ad10c7e2c249f68e0d15ea1904a944079941a2c2454d816927a202a49f6954d0b2a04fc1b2947480ef1ea49e28a0d01ca0e140bc81db031e0cdc98a81e11336267c1b28c45059e22bc9a5884d112209fc42d876f02b2152c0da81b724ea01dc03c880524861f444048af10d0a59fa0c7c385152e2ebc0c741e18d62038c2c493c3278a283407281790f524c5423d8ae683b703940bc83910ab6073c54b89f90d8a4f4c19b82d925360d6a0dec2d1037a3f8412f9076837b09141269004837306e46378c8704b231e20dcc1b904a2097c66c41b99a420954667419d994e32b43e48c9e82bb15b42b58c5310aa347205fcdf71c2a1f24708404b9c8e3edc0918f7a803b00742c48163086a00548b385011761007603d815d0aca462c03d804b1376007405f81e715822afc53989eb0ed21ea4a2481772566161c29e81710ffe0d045248cbc82bb057400ec0bf0096007403d93891579057602589bb00f62afc05f853d0096007403d918b158227ac53987a90ed21cdc26886910a42501c7fe94491192155427b84d7156606f41e491bd1561041603080aa817f012c03d81cf28022af4082807b0096073c4dd801d017e058c2dc80fd8abe23e205fc1cf0d8a15944f580bf26525b7c908965526020fac07d873702ba09a455980fd100d057652c8767164623d418386ee820b012c0e78b89176203ae28085b8809700740b4801517122ec428083ff0b724df42d89291091a19ec02583ab26150306bd6845880975eb439186c30c16573200ec01d002a2e249f68bb10a020ffc2dc92910396123459f95b518b1007600e87170b8a058c05f855f04f900764dd918b02d20074060804b017e4ca447b8c2b0371012e025819d0915012e00e81691376030407585010b72073c28a88f700260a2caac804b03c103f62558ab081f72d845b38b71141e2cc41f68dfa81d7462c61585c4818331c463d401d80f603ac00e8b8916b22ec41ff929101f90076060860503ce041402380fb003a45d4067401da2da007465c410581d601ec07ec11513d503ee0f394010a76073c2e2867b14a1030605f810500da514c994965504de18140f380c101f60ed438f40fb8c0a175c3e081e90b85030629c89a11aaa31ac362407b872203f4060816301f6057403d80bf01fa0304082806d28a6130c03496df265205a40f3855f2dea1c5c47b8605076a287414a8b1881f7057403d80bf01fa0304082806d28a6130c994965501f6462c64d859d03ce4c040ed855d0abe161caf883eb046214ec391921f04ca26f44bc8612846308c42c39301072226ec8c5841108a62b6c20e8acc88a7114c5428a8314ee29ec53a891f281d114e0488acf15ba1076255880688234c04391808d13c508c689789ee83b701ec05f80fd01825954980815d020a01b4a2984c3072226ec99480fb231605a4117941f03b623dc5bf823085332c1c4fc91d9150108c638e86c719360e440f8814d160608c414c835b0c7e5c1c56d423199362a6c54c8a6f031e2a5c0c38cb30121) (q (ReplayFast.packedGroup 6 0x97c7cd40738a02141403942a185420ede1db824d04be3f921dbd08d048a408a1bbcdad049a36da19fcead0496423217fc60b00a207e20ded7c11ec239041228c071e6d042e0858e6d04c6424a085c24d04963aca060c01506ee03040e697ac81830ddc19f80c103e200541e3810b002a05a417f83b703790f1e19f83a7078e16e42db850326d50f1e19f81f109da00521bbc33f018200540b4837708320ecc1e344198a1e3a221dbc01525ca1b021bbc01506ee05a4ae34377802a07c4360858b067e593495b433f802a05a4ae6801511f65eb2085c4192f59030600a83350182042c3f497ac8217030400a81692b99030619a80c1039a2c7420c40c1857207c43c1801501821b0449492e5067e18ccb348c172722042c010812706ee27bc4f289f12b321ce21bbca151ded0cfe00a80c12f5a07c40b483772c9a0cfa1bbc0152b5e139400a433f802a07c406086c1066a5eb42c581690b3a2d8c5bc87df0ada005435184f8854f1b0433990690c0e4722060c01502d2030213ecb89188d090e35782a683e3090c0b4833f077a0ba403b80152f5a07c413e97bb0e320f1a13ec1f1048605a419f83bd04fa1c64bdd427d848605a419f83bd03e20ba403b80152f5a520c3c197bb1e2e18145f68f8483e3090c0b4833f077a0ba403b80152f5a520c362878306ee0c040f8827d1f090dde1218169067e0ef41748077002a5eb436287832806116413ecc012b3d090e03b801502d20734bd6827d06ee090c18395cc8487073403b80152f5a09f41bb824302d2573400a839102d20edc2b2949106020c143af84ff8cea182c36143b7802a14c42c38b82848701dc0b4814d0486182c18383b70b0e4bac5cb43b7829a00541c8856529220c14120437784fa15240b483b7039a01dc00a854b003a19fc33a8bf1018654441ab84ff0d860ddc2ff872089ff162c27f937c8a97073403b80152f5a05a413e8cfe8a93073403b80152f5a05a4121801d0e3e320433d95110de109f61d983ab04fa1524239832a8a9309f41d981cd00ee0054bd681cb02d24fb422c8bf12b6a0c4a287c5d91d1e097480241f18c1e07c4b118bec84fb0eac13e44fb849a3af2272c4f909ca39d227cc61d002913de2c580150b3a30cc9dd86a289db106417744d98a862d7a248d0b709223a1a265c4cb1f45135e6cb82451b25131e98386590a7e49e40248649119e533a249c387092512ee25592f4892b0d444e84493a80e238cace854b0a923eba242cfa31f8e097c79f448382225eb223dc0772f59115e4a29772832350242b886e10f7612243a5819088a710cc24a838101fe13b40e28b2b09ee5ad2222d6a9269213c4a11443fa92a4db453186e312ed10762be9754803f4fb400f4413a7da0202208c179070a0e7c981888f1126155c94792c125aa1faa203c50d15450fb61a08630879f0d0447643c194be2aaa1dac56b087d0e8664d8a12873708549ec4393813e46aa1adc49d25e5046e08d8014867704bc59e4041808226b216bc1e707690b3e0b48aa6856b1a7c34042838986005213fc58714f507a62e781e883470d9416b41918c8629c2095c50f126d049e67980208103020402f811107221f62040c01f00be01dc0b4808100f6049c5198a2f145a0f2c25592f522520324b4582ce824f020400f805f02220e4403b8169024e04ac0c889bb15b9064619d852f0ed2017c00f816903222614567858b14220e0c16489d3264646320c8c1112101053667f828282572c145788adb159a594446b4127803e017c03b812702562bc46458acc825730ec02f412780be01dc61d8ada8103020402f8111072201dc0e7812b118228bc0938a248257007c02f807702562b0c53b854d15b504ae095805e824f263c1c28126825712647dc4081803e017c5628a3115ce02040d58a78803f0e4402f81112906073c2098191056a09fc379801f15c22b9c53c83850255007e0c8814d06ca520c975855f0aba14e402f811100ee05a42ce807b22d63ea41fb95f1003e4ca4ac88d5503461dec4d089c9237a0b3ea488288829b09fc0c887a925d615e42af805f02221f9c1c88915059e52bc64d814d28490b3e5708ae714f2200c3fc87871a290ad613f938f00ee2b54569889b059d09fe0c8805f00ee1ea43f38c9b08ea044450a810b1de212641938a7683234e3c02f807715ba0644574849915d2044422b8a828323520c9c7805f02220e440e78a831136053c8ec405f80ee06444f7805f283e4d4c2b0856313f61ea41c1827f13da4ac44f8807b123909fe06b805e8323017c29d85b10322070603d81b78ac6158448e41918fce326c9a993ed2f1e01dc0db827f056a1ea41938ad3158a2b840c883cb05ce070486382c3151d0c9e07f86d719d90ad656e8a3b15d22b3c145c0ff036909fe0db87e7193614ec2d885630ac24d4c9f680770cb23b0c19a828b04fe2ba407f86d70fe20af44258871056a08bc48e427f8f520d941cd8777282a09fa145c65905ce2e14390869f0de218a464c8326836f1f9c64d935300ee29dc5418a790f524ac406b8a7480bf1f9c02f81b72f1e0a2c1ad4239ad165244a5583e90b9a08e21adc0e514490a2e9f6978f0fce01dc0b4858b271e59445128a77150225ac53a958d14b60cec3b491012252124c53c8a1100f6274c8448c9b14161f7c11f9686836f279402fc1b70516) (ReplayFast.packedGroup 6 0xfc0f78360807f15742b784c9001a46cc2b6856b08e2016c1d7400d86ea15bc2b6803f06f6132400694910ad61574237856d007e15bc181403f9c6200362b7856d039a0dd40068311011e0ec41de803f02ba334c66f8add08a20c0c5ee415d880a07341ba800d060a0c4404783b1077a00fc24a86830ade157414e8291044e0894106815d033a189465094cb178d0a4614e83bd007e023c00a800d06220dd40e6856f0ada0a445928371060709b41b04291853a10140e68375001a0c14188808f07620ef401f8495073234642fa8291060634bc68d42918732315c136833b0522330a14ec405039a0dd400683050622023c1d883bd007e125400a829d04da47b214ec405053a0e6468c8be508a211a214ec68316ce130414e8be8898311242288bea892b005467d8ccb1a0234443e492b9198609b45f0845116ce11a659d82d916890ef62b6856f001a0dd404783110aba0dec3f1403f8762023c00a800d06220c141ba84c90a12142c198803f198609bc6908d6919b234241cc83bd279e2c9c11382251aae28245df43bd8762023c01f8cc304de336400683051a120dd46908399062235a4284850b0662005426484c11aca0ef4593822713b6355a1dec3b1011e00fc661826f19b2003418285090a160cc418884fd0f4248843c843b1811e0dd42b7856d075f09941b043478c0a1d1a135c26b17ca2fbc12c8bdc84d70d1c1358cce868f095c1318cd8811f141c27e84290a0e13f45ac842a801b0ec41ba856f0ada00341bd850709fa2d64214400d868e183c5c5800d068e0c1c0e68405002a00fc6618265075e332c6188cd3198e33645ee803708a22d045468ab311420cdc41a9714807f0dd495c400d86ea15bc2b683610762003415c83470c1e141c27e83af011e2f3c01f8bef2e3a10a201fcbe9007e1014266850709fa09642fa842917d60b5c2248bf307a6227cb8d43b18a0e13f42154347868e0a9c1d7c1cd19990d1e28384fd08560d1c2b783750c16011c2b681f906f709bc1b0408f86ea023a1a3c1cd06ea15b42ae87e309920d1c56a8af31ada0dc618184511a8a1f2468c430397ca1f245fb405b8ada15743f1837b00b60c0c1b8826317ed0dee2648ad515e6159434983651a410dc602d830304c62f3c26a8be8818f031c01641ed858e07b2148c29118290a9e1ba91ec839b15ac283855d09fa11a4235842b08522d6414041c7875e1ad20bac4ad097227ba018c375002a071c018817519fd030673880c11d0505d6018817502bf0ec43ae40c1847e3a6a018c031018205d40e6801502be5f1433a84f7002a0ef4361415f8062057c2c580150b3a071c110cbf90d45030606081f12bb5057e01881690cea05d40e380150d86182c3038609191208b40af831d138a19e20afc0310cea005436186070c1232240ba81cb2b6a2fc2018c67502ea071c00a803106e20ec4361860b048100c60188675002a182c18086c2806300c40ba82a703a219d40f381c7002a13141d987152c0a1c641d58b8917e245a424680c302be12543dc837b1d6e3a8472e8e91044205521bdd7c506f61f5c1a2825d1a5a34c42bb43459922324c2bb415f82ea07440e380150d86181c1a2837b02be5f1470e44c5838e177a1d7cbdd04a22f52018c175054e07440e395db0bbe19d400a86c125ca472430385ff2bb624a40ba81c7076658141a2837b2f8a48ec0188eb086f72d8c5bc825d201240dc3c3902e854f19d40ba81c7002a151430585ff0c0e18241d784c506f60dc497289c70bbe0eccb02813f054e2d8c5bc8cd7085a09743a0902686f719d41bd8544875f19d42a2860b02ea071c00a85490d820ba41d797348a93182c00a837116fa5cd22a2c0152392271c36145358a6a095c38386fd220d14d627686fb216609747fd44eda15a09747fa44c586f6271c972817506e218242ff860b038e005415385df2c0a04fc262842d19ae1d040cf8a9686f7071c00a837b0d810ebe1d795cc86f70ba43058351802a09061ba95cc82eb0dd41208675002a05d4361860b038e062c1208675002a05d436186070bfe182c36081c705720ba438a9605171212341de801506f60d421dec34d2e690dee00a97bb1c9256fc5ab4351af8a15221a2c3512e6905d600a837b02ea0d1417792de82eb0dec1ba8015048219d48e486090c0e576c0e38bf11982004c011822d02ea13b21bdc2410cea0a0c0618b3906e20dec1d3955286f7090433a828300261a9c2a28371038e062c00a437384a2394a13cc279158612d44f74279895e129c4f64241802a0dd40e3837b002a182c0fc81c706ea09041de83730a6a071c00a82e9265209e4b93454982be385a120c60b0a8a0c1c6788359074e09022a2c1f900290dce33781c70a6a1c5400a83730c161b0c4e397b48483053400a882b00aa0144120822c8a6b00541ba86c1038e0c04ae341c7980e071a1dcc95d1479071e5ff80150a1e0dd400a97ad027a071c5ff801507725eb41748c070a1f0dd467343b98772005460383751cc90ee600a892917720e9c1d98bff0406151214fc29f04a218b46d741c7838e0ee21e0c5d50b960f020dec1bd1f39141662f8c4904be315a27ccedd1db61bec76c44ed89da3c1a1e2c40d148200d47ca43c18a6a0f02018c3c522da00c2276cf3304ba2dd2272c3011f9d106679b8e4104ba3e721e3cf351f6a))) (q (ReplayFast.packedGroup 6 0x1b72265c6311bc909ae1ba826a856f0dd415b801486f309641bc445f86ea13ec69d4401a242098c7504359a122092c758432586ea16443db83250e9a1f7a192c3750f6e1acc99e407386ea01cc26583d680e70dd4039832507520d62192c0730b22153495b83d706ea0c4c1ac83ab09d909161d9815d86ea132a039d75706ea0f5c673862f02ba0c941eb8073132e267412283752b8e119409d813d085a55344c9874102a612cc4d8424580e60c942e9407386ea18bc0ae86a1064a00241eb85910f721f7c4d795c7048a117c23285f501c204ec09e920f0e8255344c084010c6e48949328073004210ac3bc463786ea1d0485d842d0ef22bfc0a995888c5f0dd419283d72a06339a269c13d0b7905761ba832503ae0a241eb815d06ea134a192c37507ae1ab4192461b886a5ac22fac0e12b6e141c529454d86ea0c941eb44d394d20f5a122c24519850f161ba95c6867b0e7455e833d14550e6e31b836a86471094af695dd2d36198a181c3230f261e64930422186ea571c5f895b5063507fe02f8a9a83bb0dd4737418986ea39bc35840c386ea571c5f880c3171216443dc834504ba2fec1104035802a0ef401a8b4d04c61ad47084035802a062401a82631c2244c48a3905f00ba0f1406581fe806b3aa475e8eb71b0e398c2fa840d006a017430d8f8a831300540c482631d523adc6c38e6300ba0c0c1cd41899c2207740c483111e490e8e84b824b1d6d0e5e0ce83970816376411f8de8872f431c11f9088833b434411f909082d301dc1cb854d231606749c7816913da0dd434189ef12b227c41d1862f146e27ca1cbc07709a6067603b87910f0e005401889ef13f227ec0ce834d072e1d643ab869307d24f34898479183e21e1e982854d8a9a27aa269c58b006230ca221c3750886134c15b476f86ea42da3b6c375202d011602289f48ecf2fb413246178be2185c37d8223081e26923aec2fb04d91d2e27f80771f9d171e98289fd00be168c0c1934713de1d2cabe89ed0eba0d243bb87670b8e27ca3b3d15d252e4e1403a81590c6633e23aed26713f64c144fe805f0b46060c4f2934713de161434487a90eb91d2e93389fb260a27f402f85a3030627949a389ef0b0a1a243d4834f0e961d763968b488e9745ec93389fb260a27f402f85a303064d1c4f786890f5225644978bc5121a00b43a589f116a2341a3a5c92f0cca48fc2b0856301562472128c37504a2569a276c37506221d2cae6425186ea13b412882571ca91d3e1ba84cd1552079c33a85e68e970dd41888e64848b0dd464882451a5901ce098813b00e51d061ba902722120914848473f86ea3e7237ac13b1df238c4216433386ea0cca2c0c34f0b011bc61ba82b68ddf0dd43778324861b0dd40ea830c8ddf116405d8c1306351bae1ba87dc890b0dd42424397872e1e72371c3750649194e1ba830c8b7b0dd45344397872e0bec18a439786ea196432985bd0eee4b24371817705120e5c18e94fd248a1e7c27e827d0dd611b42c946eb80a65cca371c1f900a20c5a22cc37508b113ee27d909904c639d227dc24b09f51b561ba844283b3066c0ec461d9c16187481646d3896212bc57b429da3c649ba0eece112262451c75e905f03ba0a72123c6ed19e6091a35ac22b228d08f67b38f3f047a3df22a3c13b05d5047e4eb8ca5023e151a357c7051ef91a9e01c8ae48d2f228c45e95928d1f0bb413b468da15a3d8c8594685a46a5c0c1cf4681aa9607ca33fc6070cf319d435e464984ba0d82248cfef0bcd110e2ad8490867f110c19f8263049a39aa323c5630fb5191610590428c87095c6c2463184b2098c6be462d97a2314412b8c568947128c5474629851a3d8230ec20920b5186622780b311e5184e745844b1a6643ba2efcdd1049e35fa14ec5ef053917665568ad315b2128c17389ee8a5314a42938a3883ff00d4206805d102a07fa2eac5d50e021bec81845d5a0461bd4812419d833a520a2e1c2e70e45165e09e85968b5f08246f6459994fa12b453b459585962c022adc55b04b7096c12b86dc8ab73af412c855586ea3a7a2a6c05f13f90a76206861b053a191a2a5c40d22750e2e1c585c9004115262fd85fd2259151655d8ab3092e2ad2276c4ed1cf90e1e1c383268a171cb45b245098e46033c38f44f79c622d6424a4231846227844f680852e950dde0268c28855b0ab41bb825f048a375a26aced3022e3922262ceb71cba082c73144c1a04e09747584495808e02a405085390dd511c610b8fcc88d325b43fa43bda1f2098c74843b1876240e41048dd48763088c1058dbc875f371c1058e0687331e8c184879a8723085c793404593f601144fe437b8a8629421b8c25d17f1039e02680e686c340bc7ee82171b75091e81a909b048e3afa19dcfd92052085c6db430390c6223442f889d081a2904346893a853b103447e8901113a206c52080cb01150a462dc813d2f5909ce05d80ee83bb45343c3914682d305a4ab541c7838e1ad412b825d18dd073645d8480808b0e442d189e103aa279404889f9252e4574022815906921f9c98889f311863c0c48780650d9e1cb401086971879067676183b32519057609e9502811f29d45688f03159100fe2b7856d007e11cc48e405b84ca09cc1b0403f974e00fc1ba8275009a07e42e6856f0ada07741b0403f8ade15b41ba8305060e) (q (ReplayFast.packedGroup 6 0x2a6c3d48a95121a4aa4367838324020cd4b1f9166850f001454a8a89121a279c54d8a990d1212c414342958d120a1e5b98283800a2a6454485a7122109167bd88db1e0108b641d87ff081e0a7c43141f1800a0bb20e8c38506da0e7a0c5c13d090905f630d91c125cd05ee0be81670359055625684b31585053e15e817b15fa05540a78a9305b62bda0bdc155023607440c58b0902f65aca0c5c39515be15f40c541d18236053c0aa418b8a4e16a40bdc8ef112e526c54d4155800a0ae40ea8091105a0af40aa8afd1612046c1e186eb0e5a0a1c16489fc82ab00140ea82bd0572224c048886902365adc143872d16ca0d0451d414f8ed20e140c5815506722a4c293942d02f6053c285878883170b9c1c2863323ca50b40c5814f07861c8a0c5c38523ca50b4143872d16ca4c220aac3850f1e479208dc00502aa4a84010811b14da0e14a168a9909ce49a45484155800a00840a98155121a3df20aac00502a60bca08dc3810042149c54d949b14ca4e5a061c241000a220430783e70daa19e433a85910faa2e74018c7b10ef100a63d980170052078c4ce8bbd0eaa32fc14a401b8f6e4aea00ad0ed21e611447454009a3060a22002c38900360024002835d0fc60054718846a8037002400a8e310fc6006c5cc8305060e4bb422a401b8012006c530847307660caa00dc0310012001469a94d3060e07c2002c0091806001400a82fb0b2e0bec15b4009a60a0054004801b006201cc2c88bff0185006e002818b05d2008400a811b027a16f405b85c8801300140c58009003604f408d803108820cba00dc00503160ba400a801b0b7a098442e838a803700140c582e9002a057400d801480130024002952103160ba415c8015069a0e9c1d983ad090a3cfc6328fa702ba0554535825d0fee2ffc91784c48317005401ac1dd04a90016002818b076600d400a8241000a062c1d98035002a09545ff81d0831708b41228035002a0bbc0c5422d83a200541168bf1171a091401a818b0e2a1c644378419050656947248f3f1da63f2430b8da885070d2c002422d845a09160e88035002a2ffc242422d806a098400a40c38602030c3c341d1806a001400a82450a1d00160028035002a1b8c01a8015045a0744002c035002a00c417d80051c7601dc1d482830cea19fc33c84c3063a0f94ada430186f201ca002c761006a00541d48301000a006e33f8314800b0bec1d483510602581433a8031006a005438a871925ce130c00280010cbe13044f384a31525001600d8cef00090d4601a8350875300c42c8803500e6002400a82fb06f31a8c0618778868f0974817430185060bee5ff8b0a84ab0bec18082550ed90c061bc964085f71dbc1bc90dc850700d41e28014845b02ec609831283a3005401a845883975eb422c411b88b20052089c79d0f461dd44bc40358c2a046c1d5811308e600d41a6832a82bf0bec36a411b975200d2089c015006a046c0af8614806b00d430a81cb03a2139400a81130da907460af80148397005460384770de200541778035806a301c00a861503de057e53083ab07cd00d630a80150396183c5d9803502be0d8a01ac0150396183c01a8bb3060218547188bed2c46074463687e307561b520e5c01503961bc423b86d483e3005471883a9060a1f8c3af84eb0459072e30a83ab09da18541d583b3002a38c43a38317068e29842e684730986006c677889c806b185400a8e31039601dc0f897c509ee00c4bd682830ab6117c2aa83b308e60d1c01a428380ee00c400a8e3129e20c04307962303f2004c14183ab09862982141c28306c518563468615002a38c4ad18031036e11ac64a889f8ae62472346c89f0c2a41c43468ba2913f18540f780151c620c14183889f0fc613ac22a489f802a0e9c627489d806a000230ac0151766173430a889d0ec20e9c530489d802a226e60383328d1b0054724826304963f1c3468f668ab7156c7434767849641ba276c47714c10ef61de84ec8d1b182c33a876686eb0dd4346462d86ea18b2449c37512e522461ba8c9681830dd406042a386ea0a8a14fc375053d071e1ba81c683730dd40dc453586ea14d219fc375067d22361ba94ce88330dd420c43c786ea0f1a437c3751435062e1ba818a8a0b0dd428244c786ea131a156c375055902fe1ba80be84730dd411c41bd86ea06f2121c37504850a861ba82a090db0dd4634486386ea58c23afc3750ebd217e1ba89f684770dd411d45e386ea178a0f5c37503d5216e1ba89aa8b830dd42e0485586ea2e1a426c37515390b961ba82e490930dd4543439586ea0e5221cc375087106161ba818486bb0dd41ae484786ea357a41fc3751efd20f61ba8b9a90770dd4674417786ea05da41cc37522b120b61ba883e90570dd4ac0481586ea302a409c3752ca120261ba95aa900f0dd4a8a480386ea5742400c37516b91ffe1ba95ca8ff30dd462a47eb86ea55e23f4c3752a0905361ba814c8fc70dd498547e186ea25a23efc3751d2d1f761ba8e928fb70dd46f847d986ea42aa3e8c3750fc11eee1ba91068f2b0dd4886479186ea4032144c3750511075e1ba81d68f0f0dd4698477986ea34b21afc37506bd1d361ba91028d6b0dd485746b386ea42b2350c3751e9118de1ba8f6c8c5f0dd46cf45f586ea3e222a6c375221113ee1ba910e89db0dd4875425584aa) (ReplayFast.packedGroup 6 0x2b6c2588a8101ea056c1c0809b1dc24ca466a83f70a7a167c05a80751aaa1f942c3865d239a54e4a57843d10f102d600282fb15ce006416a89f915fe0b241798adb09623dcc540853d01ea3b8466a8de1034206643d289c1105d026e047865b082d015e00c82fb15ce0b548c586c505d22c1a00cca8100322bfc57c809b160a015c4718dcd0f09015e2bf899d083a24248ab96a92a562b6c0478af10a52015c4fc409b80322bfc57c809b15e2139c3dc82fb15ce267451c96af160e5a3c52586e50efe285a04dc2d507022bfc8ab88e3021a3734583809b14720bc49cc409b95fe455c4718dcd24962c1a00cca81260a001405a8af103861b1c57c82d5160e00640ea829902b64c441ce40198032074429285290136023a00cc2fb15ce26742be801883a30bec57382d5133a16a447184f325f203cc0e8880d091e123419a83ff087a10ec49340b583861b1c57c82fb15ce0b548ab88e3260a2c1c27992f901e607448b692e7066a023c56d9413016a3f420e1caf90f0a0b541c082fb15ce2674781958b15e2238c180895524b65a9451c81c301ea27e404d808f1a7e006600c8ada81370bec5738537133a0fdc5d68fa9013638844d041c3838a070c27896aa86031fbc3f684ef2a750bee5408475260a205c58381cd870e155c0e642efa7a6023a0e6c0ff070e392c58a8553109613d40e6409b8a66026ca2b42eda2ea4fb417681332d110bb629c83f7013610ac1f192790abe4734a5742d5800a2af2051c111011e028cb6a42cfa7a2023a15ed483011d0ade21a82b3a95e023a14ac7b90fa10a1e3fd815a82a700140a9422f85ce1c7a0fdc08302b507b60fa81768367182c35d41ab800a07b40ad41a38e5a0b3a047d693056e023c5168a7503462b2414a96af1595068e00282b7011e28b453a81b30346499c56692730356054c15e89ed2dba0b544c7408f8366139c0d18635056e2b1c3f38295011e1b3c56541b385da2b3c15b8acb05de06cc56493bf10a62b1a0d9c00505de14ec17682b715962b3c0d187e7036628b41d08a75059649fc367895310e2230c0fd82b3045e06dc2d941b394ea0adc56782ed15960b2c14381b285df2b3c0d182b7159a024453a42ed83460adc14a86c505d353140404087810e0d0c1ab94ad030a2522043c087250906ce36782b707061ea49008337056e2c345028179180a153a0d1c00514ea06cc51681a3039e0a1e15b811100be2b2c0b587508367068c14381c913da29d415b91d9066a06cc56582e9159a136415b80771586476419a8385130a4d4c56787a906ca2abc56292c9056a25e2174c005056e29d44f680f50ed2076c1748ac483670adca03891101ea0b2429e83850d9e0bb456687690d362d2c0d9822f107e2b3c597916715850bb69a98acf11865ae40fd93368347001415b87e703460a545668acb0d9e074c0478b55158d0a1e15b82ed050e2b2c6b88a74850f0adc143898f00be01dc0888ac32f5a032c2aa42ed856e0bb456482ef1596017c15b887b14e90bbe15b91f3159d0bb615b8acf0f52168c14a91d715950af660c82b7800a2ac214fd56113010a5698281a3159a0a549df8ac6852b2b2414381a3159a2b3c56887a90a3a5aa414a88e3158629d404784f30d8e03cc973838715890a5628e87a90afe2614b5488e511de192c93a88972a920d0c53a815b1216114c0fb9331158a28b415a837a850f068c9a68acc85070e0c164979e83471e0c9828ad1159a2b2453a838503070db499c815a82df03fc0ed416b866e056e0b58a9303064c1454d838314de056c4f39407116a124c07a88e3151a2a5c22291572db20a0c54c415b800a05ac537816f1522056c5a793bf152d05be0c18a6f02d64c1454d8a931e06455c36386d711c62a3c27992f901e6074424783350345056e0c18287152a29bc0b5930515362a4c4b88295151a15f42298a8f02b6238c69f959d1516358454b415b89e6562c97c80f30d8e074424683350302056c2af816f19710a560c18287152a29bc9828a9b12e20a5447184f301fe0064547429582d62a4c4b8805715161494b5484e715310a1e537816b03064c1454d8a9312e25abc6e686cf144e238c781841d12121d9454842839516138c54841ff891e068e283840683070014544416b800a2a240b58183151a01dc0ff8a9703462a6c21c880927a20af46df82ed21ad068e0d18a270a7a060c8b38a8c834700140ff8a9703062a3403b81a283ff060c9e28a8c83472a5460c8a8883072114002816b030604444dd4183800a05ac2c592eb15161f9c54485a303fe060c2549353152e198c453913a82d7001454c8a89260a2a6c53782ef152a0a1c14f82b702d60a0c1fb8a8d22e21624b00843527a604bc51382fb08dd05ae002930505de0a1c14f82b7152a2a2454d8a6f070a2a645458295151a1624b008435144e05e40d1816b05f72a541c2817d0a9e03cc4aa925b2b350a5654a84a9052a2a62177c00515124c1454d8a6f070a2a6403b81ff003e2a340888a8b0ed62a3c174c07b036e058a141c6f3050e0a0cbc78a26850700145448a9b14de2a643d486890b0a14e49398a9705061b3c3a88dcd0e160cd449e863323364ea215bc00515120b2c54a429f800a2a6c5478a990f522a245378385064d0a1e1438005152a2a244f38a9b151e11f45374287800a0a1c5468a891532))))) (q (q (q (ReplayFast.packedGroup 6 0x74e00281d28653001455a4327800a2daa190c00515710c760028ab28633001451542ed800a2afa14fc00512fd08c6002897a83f3001453941cf800a2dda0b1c08d00ae1c8c00281cf05ce058a0e7c00505d6073c190807725d646d4047803f011a507c02b859d03f2004c02388630032056c31f810b167e2e2424641f983c607e42e68b9d123a15cc14f41cf864200fc03b859d009a02e413a40cf80ae1c8a046c08d25d61814a0f880d0cc10236975941f019e02320c7c5b10a7a16dc07ac005039d023607a808d003903d6176808d25d61814a0f805706c64fb42db85b10cc214f4af8818f01ea19040028169011e015c8c5807702b608c4b8380bf15be104c5b342ed811a01dc026958e811b015c046871e81df0134077408d826e16da02bc0570e26171404683c30f724df45c68501113e1222046c2ed011a015c38981c10b8a4e449f685ff0e320c64a2984890ad615c42b9891d1fda0cac320832918e6056a18cc0570e260bb49c885ff0b3a140428a850718490bb6a0f855f0ac2158c40a891d00ae1c4c24485132be217fc33a897905d902363f1808c85db008c7f78a9e811b015c38985b10a020d742444057800a015c38a85c52c0a070409b808d0fd6058a0e0c5b90b6e140418c405780ae1c840e0855f05da0654b038c0e85db07042b1855d00ae0c7439086df0cde182c19587e08383015c18e87210cde4c0403b93ed2d1616c427e85010382173c176832b064e2c64183963e864f1c842d885010f8224742b9961909150bb602b80770e4216c428084fd0b6e0bb42ce8195064e2ffc1aa83571962051400e4327829a16fc2458571113d0c760f281e30329070636f866f03810bb639086df0cde01dc02b930127da5a2c18e82ed0b62140441581c19392179c5da860b03810bb62c585630ac20c7439086df102a1fac4e4874b05d90c763f180050b6214042db84cd0bca173c03b80570e421b7c2ce816308620c742b9848b025e298426685cf0cde0cac2dd8194863b32c41af8bff0289065647a815a81fb04b409c881c80af015c0ca8c0701f9065602180770d5611ec09c85b901de14045b6405780ee015c18e86ab27da4ec40ca80a9298a06840cc8312832b0c74355807727da4ec4a238057008e09bc24a853d298a16c40ca8199064e018405243278ac6157c02381e319ea122c1ff815700590c7603b831d064e078c83f87210cde1b7c49c832f0d850c9e18e8077068a1c54337814d038e0c9a18ec60b063a0d162e287212c0a0f1218ec60b05d9008e33a84c3171a004c0118cb880af015c30586ab05da171409a872085db1c540ee4057af1e01dc9f694470d06462c9d8808f05da078c83f87210cde1b7c2f3832f063a020402b8adf160e2bd46b7815a863b1c8436f86c706390cbe0f187b50b1626bc95d431d83c6179c9f6918b063a507c2b081e8865701dc1378327864e1b0a176d3ed00ee4ec4a23868323160bb4099813f0b8a20340f5814d0d8e19bc2f3807b099a0c9c361831d0ee214ec4bc879a864f16741e1858b0d450c762b28019000a0bc455f83018ed21cdc2c182fb8f523234a3442f1800a2b02176c0a3011d03f6176812d027216e407e85b685db4fb403b93b105da53140d08b2906250bb69f6807727625e5a164cb5304460e4214ccf3f1b524b841118a071f81088641c9142808b001402289ea837308840dc86d503720a640eb885d0e3d0a660dc84430e3d06e671881b9009e08840c58298837308841d281b8844306e4232869d1c6215a42b785750ac62e741e241b9800a088471881b905922e2444082e988b211848f1834506e21de2164c1b90789088671881b9078a00140dc83bf05920bac38c86090ada159c2b091c31c62079cb028bf1002610c417482ed0442137c26e831a8443140435686091c620fbc60d839304410bb600283bf0c1210c42b0878d05d61c643568e3105da0fbc60d920d013e0882176c3d9011e159c2b68e311636056c00c8403098a18fc1a384fa85d3273c17483992d360ba49a180d7294d0ba629f88c4859338c401a41b988c611940dc82c9172638c4174813d0cfa16f2174c67d03ad0b267188465009e2154232804f0533461c37141b9800a119414c82d503720bac14c82c905ab132400691b2859311940dc813d0a090a66002845d08c622042bb422d869e00620e8c58f0ea64aea0e1c09f011d07061168129885a023a07ac55f0ae21f4205ac979055e52b437c40a39f823ee42048fb081370db499840578a7607042d8401985aa0bec573801900ae026c8c58413160d026e04d89f915fe015c51c801905f62b9c05a93d1011e12dc05140b585aa006402b8a3915fe0b2c04d89f915b612c45408005070203d40e7812929061f3204dc2d515fe0b2c02b8a3900320bec5738a810702026c29c80b529060bb497540b5a7a645cc5b7812f01e604cc363919f2b364c04341884b0c660f4204dc2d515fe0b2c540815b05aa015c51c808f0a5a05e41c08337100a48d202bc0192f1e006417d8ae705aa27e4164809b231601dc02b8b0715b60e0c00f8a81011e03d425590d1223a0234778409b803214f48b3800505e6056c57f82d513f20b2400c853d05f62b9c2cf8adb09623dcc54083810136335405a9279219206840ca8bfd2146085481f40b5800a006416a82fb15ce27e416482f315fe) (q (ReplayFast.packedGroup 6 0x6f2148cec51e760aac794419f833e023a13fc57b283109e685f840d219109260a28b8d07cd022e00188231032022c81d829320c1022e107808a848718dc31782290e7d08f638c839084732ab456b849715c508be5ff807283f700d466686f082e7158433887b702e507a63178d971b46369c6d2866b0e0602a20e8c1770c0e042a0e3c1472b7a003a0a0c9b7001d04660a08119001d070644d823c8347054c53b419f8c7e00620c1c6b30d6a10243ec4169885a218c0474163865212741c584a1011e4f4c190415782ae0bac7188eb7027604f4216808f02c605a42058faa82d3055c1758eb7027a3eca0b1c15705d63adc09d813d1b45055e13a8eb6825b0aac70d4123881a023a08bc14d0aa2071c351410b82ee58e40a640fb84ee11b203cd3b10a3e023a022c3f7011d003e1c48079008a05a4631800f260a27f4a92939313c901e64ac804502d2318c2ce8079260a27f44f280f50a7a060407d89fb06ca463c1a08b3702b629b400c877701da4bc4043c087054d03ee98280fb13f903f63c48683034503ee4f2804502d2318c9a9801901d729b40ad407980f2011407d89fb0b1603ac2da89e081d70114933801902d203aa07dc7c501fa03ec4f040fd808a171cb9089e481f71ea43f3804502d2318c0079525070605ac9004045a60a0e244fa89fd01f627ec022953311de225c998815a81f703ec982838912b203f46318d25250627bc4fe89f510ca27c4263881304f24f3489440fd81f61ee4982838913fa27d44f295251e0607444f940fb80324c141c489f513fa0e0c0c189e481df526c0ad40eb9832318a067c539011d02de975808e816b12a415940a98be61f241cd8694814f05c4996408d865e2ff2010c0212ade006203dcdab00f6045c0918ee680f7366c778405785f6161418e40158c26005200ec59d0f59004e03b918b00ae0234009801d02d2029c03d80a905ce05dc09680fd02721b1ca009403003202d4245855f06ed02d600c86c507ee023c1a5815314ee2a1453d834502c6147a054c01d02d2015c0468013014e01dc60f8b8902ee2ec409f80ea814f075c09d8288803b029c04781110026023402b8077003a14e41fb959119f9029e20281110026023402b80771fa6007600e8288814b101408880a8802707a4047810b27da029403d918b00ee004c280853b176a00642b2898f014e18cc17880b505d9029e0098501014e033a05ac6910e6e1da40e0401383d2042c9f680a5011a015c03b80b5016e1c5c00982e70039004e047823b108e1f3c009840f08120fac3ed8db304ba35fa05ac0a501de16c42b08563003a015c052810b011a05dc42e86db131e0ffc28a86df27da01ec0f3918b130e2f2c1bf8157016a05642b2819f05d903be0468057014e05dc07785b10b72157ca4b40ef803a0292053c1fb021602945da86df131e07a436d93ed00f6079c02b807705ce029c07d80bf12f203ba0fdc10b014a2ed411a81e927da01dc11c801c83d3042c9f6808d00ae01dc1fb853912823554526804f02ed042e052810b00390706a6083cb0639042e02b810b0abe12344a3810b0abe52bc047858b0af24fb4052807b00ae462c03b94010032054c1a58a77150a09fc1a3834520821da446694c1128618cc6f58b348217015c052808d02162e24117419f803226d4178410b8912123428085b3026e04bc0bb40a5a7da023402b828900ee0294a55804f07ee32ea053c16903f6023a052c08d00ae075c14480a7014a4df4a01853d027a03d2053c0a71282023c04680570512075c03b87c502160a841568291081e14ec32082428217029c4a0808f011a015c0eb828900ee0b9c0b48b5b02b6020c077941f0abe57c4101810b0e2e1e5c2e28b3d0625042e38d819f0db612ac4c4897881df056c3e2808f00321904a8f40a79282023c046805703ae1bac05280bf014e0b9c0fd8168814f023402b828903ae1bbc1508131027a103c205881d0e2e0922052c941011a015c14480c903ae01dc05280fb09a60b9a052d18b1612023c03b805f15ba063425d408d811a06dc00e808d0abe0e5407795f10ac2015c05283630e461c7c284860505ae1b6c0f440a5811a056cbc7855f014a0e5404780ef00ee161ca48858b00ae0b9c0538137091a1c5c085807b0552183c17680bf010a0c62053c2e7014a0e5404780ef00ee02342c3949100ae07040a187171c3e042a052c08d0abe029c24583ff0149029e03080a5808e0e54053978f01490e560778077011a161ca48855f00ae0fdc29c9435128252bc2148061008e1c5c2dc836328ba463c05540ef80ee33340db808d831e03bc04680570b850dde362866502a6023c53b8a85150624fc53d416391965132077c16300ee0ddc08080ef06ee058c0468057072a04d409b8e31260216cc04785010216514c4ba437780ae02340b1807706ee0e6438d410b90c60cfc0858409081e177c6fe4399872a387c22f43958e3a2d1c1b14005800a151a0ecc00503b10cf6002833c861b00141864393800a13821c8c0050d1d0e2e0028544871300144f54387800a58f21bdc00508f103ee00280fa86f300146544371800a22a21afc00507410d76002884286a300145a7434d800a55521a5c005162d003e002800e868f00144814345800a16aa197c0051101075600281d4865700144be42eb800a0baa179c00505e5) (ReplayFast.packedGroup 6 0x1ec14a411f874a2472039c1e303ce01ca07bc32909420c82072c31d095e0c82064c00f0da62b5c0ba8ad880f7047c09d807b0b1e16440aa94910192048c0e480e5011e072c20480f702be096c3ec41cb8bc6096c55287de81cb164406481550b1e524403d812301ca047c2af858b0392313c099943504721c8c63141c980f6164406481550b1e524409180e5023e333409c833281cb0004216808f0392333407288ea839300040af840b099618c4321415f81ee096c13190c28247055403d815e823f01ec2c897ad05d61b5203dc58f0b220554064858b0abe1f5c091800f2f5a063404782eb001e52441f395db00f61c84a578b5905fe047c576407b87ce2d1c03d418d896a12ac56b41238b1616440aa818d0abe03243058123033b07bc1f34123800a0bd46318239295e048a0c6cc0702ab03242c585910abe06340aa87d7033a072409e81dc83930f141209605000a318c11c94350245067618d81d906290556064858b0b22157c0aa8254831b00d4064858b0b22157c0c6819d000a318c11c8123295e50d417a8c17026a200c216419d801e5eb41e2960509a90636064858b0b22157c0aac1cb000a318c11c8123295e50d4a7581310475048e047815509522b5a064c123019216440c6854d04ae13041ac90d10c1611ccb0282f51791063609180c9117e0586175813b800a07c2091c5911d62163c091808f295644a42a6813b02c21d040ce8ef920fe152c702416197fe04ee2a6913f100e097c66690268247000475881230b2200d4666819c82471644bd6858f000a04ec09183f1085a3be42ff8bd30e81048ebd6813b027a048c2168ef9078d048e0009491009e09cc1db40f79cf63a9c12c87dc813f3a8c6c08eab085a048a04dc2c702b501e60078137025e0d8a00ec161013600645418079003a0bb41c2847f0ed2003c04f8afb002601dc5748d2715b9027e54182ed0136006400e847f0926003a04dca8300f200741768777260a2c24a008afb01ee2bcc28e91571e06238c36384f301e6026c51d929706920564487827f0dae1cb457493cf013d03de07b8a3b0137056c1768a83260a2c2400e940101362bea07bc01d0a2d01e600e8b0100f22ba4982916f161101e69828079001e2c0400e82ed1612165407b8afb1efa063456e8fb90966023c8b98a83026a5abc23f8a3b22ba00620c6c41d0392238a07bcb0916020bb403c800f0b3e007454185b70ea211fc2ae80190a761ddc19a82ed02b60cdc9d78a3a80f34c1458480f715f62c0400e82ed07060634176838305be0724447839f066a072448888c900f107266e68a82831b006473382bc80f3007429d92cb15ba1b142588af3259e18cc9d4872d0eae01e207bcb01097200747dc401f8392003a00ec28b01ee003c0e48afb003e0074047818d15d2075425984a716022b7421a92c32be2080c46141d5831a2ba414580f7001e072457d930516120bb4541801f06920074047975f2bce1b1c47184f301e607fa0c6c28b01ee003c0e48afb260a2c24541801d011e126c52a40f7803a023c0c68ae9093e4c1458482ed15060e1407b93fd105248740ad418d82b60074047817b00262c0425b82ed260a2c245418083108105ee08881d4813f4b9c0c6401f9506007c0079305161200643b4809f15d203dc0ed409f85da4c14584801f03aa003c00c801d011e004c7ab8b00803f00649828b0905da0a2c0e48afb15060db40a78385013d0076145930516120bb45418385003a006400f800f03922bec1b6814f013f4dec0ad401f85da4c1400e801915062c2408881d5003e03ac580401d85da4c145848a83051615040c08777013e003c0ea801f160211f457483f70039027e14581c915f6027c1a48a830a824c1458482ed1346577c1dd817b15e63c0c36386d705622ba2145ca8305da28ec0b582ed03a603d4088828b18c61d440b0428b80be058212ec25704ba3fca13ec03509fe1b52130c341062d07de0fb8176849b15040474219875e0cea0fec43110d907864bc89cf0921077e415884c837b3df47dc87071f81068e25884a515a5067e10c815a8317188c30f848e82af3ee43578fc682a7318c0a9859881cb103c2048dfd049a374206bd5c11745028e0dc8c94800b056c1738111000a01dcbc793ed00264c1400080a3271e023c06b805f15be2a1457a957715d628f40bc82be81af0d7c18c81f9063a0a2c19440a380264fb403b80a306be0bc42b282ed063a0ca434986d7072607f406b808e8147017c1b28b08807f06dc2db4005a60a056c173803f0e3200140728e3103de41fc2168001011e0a4453f81d301450396002803f0e320d7c0ad82e701ca04fc32f8d6b063e0a9a072c2e7007e1c6400283c517e21c540f38023171a056c0a180e503be035c00c81530dce29e2072d389013e0064047863f0831001601f87190e2a0b9c09e80050262301c5ff81bc807f0b9c01f818b05ce03240ad96211df21bd40ab82af033d00fe173803f027e09847188b8b008e2d640f0860f055e006489781a2807f0b9c22c82e700020d7c718803f08da0394448845f08020cbc9df859304f9039601f8e3100020d7c00c845f08022e24239835706aa0cbc2bb82ad0dd6164c78681d306f20d4407281f8855b056c1888307079e0cf41de42a7800219245114291803218fc1d141bd8002056c26b82910446))) (q (ReplayFast.packedGroup 6 0x6fc0e08f5504ae301c719830501663c047b48151006e0da44418825101603540b2844109a2511c122425784163cac0df8f5503820c1c7bd85ed0c6e3ddc33587c91ed21c9c054836b0c7624820dfc1ef180638cc1838f7b0c6e3ddc3e4801d28e206fc2c794911ee2114456a83050489089e046831f14c23dbc3f1822704360194115cc0f2d1e0d7a113c63703de3ddc1838f7b024751c40914225ac320f62046cf2d07ca08947ba8f6b04563664046806507ba301c3058e33171609bc7aa80b3008e089c1888f691e020bdc40f95e0844f3dac4dc8bab003108961f28f2d07b60f8c60383e9044e08947208da304ae01941378f61181e0a4c7de43e99e5a0f8c1ed8c071c6e095c1378f931eb10f961f287311f1e08447a343e59eea340c7b5408d858a3cb40238065014204441268c51030202321eec3e31eea3dac1158d99042a0f747a143e387c6089c1088c0d07ba3d1a1f1cf8f044a08346d18f4d07bb0194101862b07b31bdc1ec43db8bea089c39f43d98e3a318a1ebcfa51e6208747b743d181c600141e7c1d3001d0f2e022831a878f129c25683c585f6318a1e1c2e50731028e1df80a30d610ef61928031011d072684296b903910eee21a82ea876f033c2d943a18d061a2c1d0410da93a04340ad888f293505060a080c2814f14dc05343b38a8624121d7c0e3001d0eb600f934686e7003407183728757183419f43a9853a14621d3c3f3279601121d1c93118c50e86071846c873f1a141cf84ef12950e6e022832487330a441924397808a123a17cc28b008a023a179c08f1aa20c6a175c04509150446088841a81430444050427d82220bca07ac11101e9052e08882ea801f052c00741438286003a0a3c147001d05260a4800e812b025400741c38386003a071c0e3001d0386070800e827b04f4007412f825e003a098c131001d04de09b800e827f04fc00741038206003a06cc0d9001d037e06f800e81b7036c00741398272003a049c093001d026604c800e8203040400741338266003a09ac135001d0016002800e82a7003413e40c982a603220a7c14f00310b2617c843683cf01d4164402383ce008a127c24f0c310e5641589cc83830704bd94391801a30221c6c4ff04dd0e260068678870b17c42a442f9801a0be21bec00d11290de6006885e86ef00346164373869623821b6c00d17410d8600686bc86b30d1c37541bf801a06fa1abc00d0d810d460068a6a86170034185434b801a1ae21a3c00d07850d1620283e8867f10141f74333880a198a047c42f011d0c96214808e863710ac047431787b2023a186c3dd011d0bfe210808e85f7196404742f58c9e023a176c3db011d0b9e32a808e85cb194404742bf883e023a158c427011d0abe32b808e855b109404742a78846023a04ac095011d025e04b808e813b027404742a18a66023a14ec3fb011d0a461fc808e851714fc047427f8b36332213ccc2f27f109ce00685c084c71f8c172425f86ca000212ed1d1001a0df44a4415f82be381212dc361183a088c3e942598682486c48583111cb5094e31f815a849318ec0ad423ba8020062117c00d07ad03f63b483f50c7214ac45c947d2822237c3d380fc84274d4c00e402b805608bc6dc8213200d08be10385ae83b34f448a0849d011d073624e91368393072c00e419d8f4e1ea400e800d1415063e24c955682e71b5c0e6416fa69a318a0a2d42f001d048e3e4801c801342c4004411789ce003419582f10aca455c471834107da463c1bf8117166e48c208bc2f106521da40b74115801a216a073c11501870514007407b8b421df428c4031809222341c68cc1288d0036018800d00f6063a018c0c300620034073822f2f59039e018800d02c20c32061c03102c2045a05ccd9914b204847194031801a030c23b80c3006201ec05c95db052902e6018816100f602e2061c16107ce301c073403182461ab400697ad065e00c2006c12302c200340ce8034817701544c0829c8173030c963400d82460034410808f017604e40b0807397fe01361cb8000801b048c0b9800d0ca2193c603822f16d1003609181730bfe00340398324801b058409181730bfe00340e4832f00990036006874e809b058402680b88393048c0b985ff02c21edc0f18034817301ec05c4173824602ec0e4813903b2208423283f1009e18244ee86670a1a0fe45e0853300f605cc05c41ff9ba610242078dd083b7422c843840b1ba9076605d81c9027200040b0815d047e10b4047812303b2076c0ff840b17fe422a0ffcbff210d076e09c8001047e1a620ecc139000208fc216808f03b210242078bff1ba1076609c8bff1ba50576216808f02ba076413c8de083b310242078dde82bb10b40ae808e83ab075412e83731cf507563ee879104a61f620e4c1610392045e03d811702450726091860b1716048c0b0824882bb43246f1840b2181039e0b086f08177058405d8333017607240738161199a194a073c0bb02c2095407381c8809b013401a40bb839202ec0e48c0702b9060e41d87ff0812060c68b8ff2839305840e48c4e83974d3400c41c982c201ec19797b30c5a1a8a018c16100f600c435183e682eb46ac8d9409f885a027c04740bb81762fc20afd13b081a44a20aac00505d504ee19f8ef90541027e000813b013e092c6e9413b8e9a3aac125908a8247) (q (ReplayFast.packedGroup 6 0xea20abc22902b505562e585ff0c163284143414b8c162e2a091ce0f0e02382206bc291011d032e305838904dd022630f85ac805f00bc025814b00e250045d1802f001a00741b280d10096032c7dc800518c6058c34584ad008a3f1c18e83bb280a04c41be80d6805f012c091807128020c840178123019601c47dc84b9095e318c17d8157063900be0918071019650047dc800518c60c84256831d01c639240b1930500060eec022940505e2208c09a9619103236a40fc8f5300ba00bcb578088824701c4065828b02464e2c00e412380e2032c14594011f72055463182fb1f82055c02582b9000a056c091818d13262b5c24c8ae303220ad457e811307061ea419a834f073e28d20c6c005095e26242ec82b50686044a0aacfb902aa12e4256818d01c63924001882310fe056c03880cb0516319c63293bf06861ddc7cb879f25e23e1c19b872d030223c44878a32831b3ee425684b90de601c4a0080cb031a4c1456f418d82b60e0c5d2933111fe070c8ae415580961bcc3e2807101960a2ca0081551c7a3f1c13b827b2c6a31d441e8bb715f9055637980cb1f7209f422086f301c639240018827118e12f423a86d11f924c1437640cb80e25004054cfb90196318c25b84b3093a12a45718ad7086a0dcc00e815b0c7a3f0405481198b5a188c30f940481a30d9419040cb82aa032c0389401269a00745d18fb90d623f1c3e48fcb0096001424f84b513262b8c21a82b52be225e2065c07128023ee40c68005009501c602580d118c6032c0aa8c6718ca3ee438c871702b63f1c7e481191e7e064c0df8fb1055a0bfc6d4829925c2087c0388f96837f17dc22483de8327034463180cb0e323f1c7dc815502323cfc2fb87171f9219a40ad80051746127c25a808313be36a44838a09014a46747a994c52e52081c0c68ae31e223e5cbb292e68233318c38c8fc7000a09d41328e4909aa3d9c09088611b523ec4024806102220ab2065c0d118c6032c08c815702ab0554025415798c63f047dc86b10e361c8c7e380050bd6056c0918da9187e3d4c1058f3f04ea392423682ed0552093c7b341238446048479f82751c9104667e082530031032e02580d118c600647dc80050196056c08c801d068e500c38d812315ae176418e86e106720a0c56f4123868e3f1c37584af0932113c224899315c639247d886df10060454b08411981a2318c0028fb9023212bc24c80d118c6048c190812580260ca2091c0d118c60064048835d002629e208cc019063a024453b40cb97460034241801d1c920d94065831c81a30064068811902460d2c7dc94030de6032400c412382321fa4379812282331bcc00c801d01a202a408c8123a39a172208cc01d00320344054804b0de648947a9964f239a0db47e4826923f10356379833281a309247e040b98de64732054cba30bfe18040df40a183ae11940a640658d7e0c8a025c15b008f046410281c1008e01d4113821b0096083c3508f411e9604940078c07060e3d3c7a887050151012e0238227043601d410286370172301c7bb83071ef606dc0914047808e012c1148c63023201947be40478096011c08c8f4f1eee08347c840658e0a3d2c1068f8c8097081402381d70452318c032804b020e1722025c04700ca1e640ab8065040a011c0eb822b18ca0842023c047180e0892021c0950562176c0219538808f01942ff822b045208140a68047065e035462880d100960ccc05285ad0222150c0319538809708147aa81191e863144032814d065e011c0f585ff05620afc1568f71038e018405082a51ef2334430f866f0f0625e42f389cf00961c9428c89d503263c02068c0d51c6601942ff822b048603447b94243840a3d5408c8f43045201942d6861f283903461028f55016601940e082ad1ee2112c01d80d11046207c8d191b123d60f4a06ac22901a908ae10281191b2e36641468d9484530464521806504521c4c10287fd1ef908a6379820503822e8c7b38fc704360c1c0548fca840b08146d481191ea6083c7be40b98172003a113c2270412083c79542278232248c7a14205840a089608c8a42840b081410dc1191729055e17d815718c508460238211032e018c61a4211865e011c30295390fe61e4c1a7894d1869081603283072e3a1bac00e81e9974606fe7e387c91f9504660328a0900ca18948e38065023206fc3ae8c4c8087010c0c088b1014203620dfc0650c4a3284b5340d5858e318a046c1dd0ca5019601b80d5011a0194492408d8422081479b4065811a0c7c06a821b00ca08ac1eb40d5811a03540df8c070c1607a40e08b91171604620f4c26f044906fe06a808d037e07a44b2862b063e5864530826d194204620f4c1bf01aa02340f4826d044b0c7c53041e983d202340df80d506c6019402381e3186e019402381e313020c14a1f41e9837e035401b808d048607a4112811883d309b418381e904523eec7df80a91ec106fe06a81c118460f6206ac08d006e06fc183822701aa095c10882451e9d02a633580a884af3eec122c7c90dd600720dfc1bf060e089c06a8c070c160c145c58c8304de09141088628848b3d147178f410e4e054405982fd110621f441288872bc20b641b342279ea208447df41bf837e08a462d41bf9e9a083c6d140d58d42084439f4037811a3dd41138fdf1e86082c79583071ef6) (ReplayFast.packedGroup 6 0x5d8417840c58da20ca205fc8570157222c1b540a7876236b42388fe6814b2d4c0f38c108117008418a408382b6080c12d407d8d9e0bc2027ceb320522c3c77940118022013c0854071863a3714194406d844e0dd438386ff0f2901ae190849b065100de117844c80430084a4880372bbe01c40109491006e029c010803700d6184402a8011032101ae010973080d304dc7dc4037804200dc9df949080cf0c7419b8a2e80c30bc419b8a3c806f0084a48861100aa004401b806080c7074c023406182b60cf47cb82a12746074a02dc00518c500de0ad80212922113418383052432074c00e804704ee07a2012c3070e5500860128265036e00dc8c7802100fa0cbc16a936500c2016c03b817a80b7009413e8020804b00dc0f18055231e0b54197807d00c600b40bf80610c22072c010815b00b6318c16e806b00d208dc0128067031a273c00c89bf26f100960ad8c6305ba078c0cc802506464dda035d18f00c2015430881cb08c616c40bd406980b6056c01b81e300aa463c16a832f00fa018c016817f0c22072c01083630d4a01a40738067136601b4106406998c60b74197802500ca12dc31e90c880c706ec06e823523c60d8a02dc037231e01542e8805b00c2037411a836280c3184402a81cb03c600b40bf8061004a0cfc031930e80c306a418281ae80b701dc0bd8020806f008402d815b006e01dc034403780b600dc010815b00ce0184034d4e9008d019e631815b096e529202dc05b004100de010803700b709f403b820e806f008405282ad00b6318c01b806181ea0bba01bd4e902b60b7401b405b80ee53a40ab402180b6008400280610266012a030c06100b6008403b83d080c301f4071805b004201dc00280550ba20d8c0308237065e184416a81e30386072c8c780ab00da26cc4e5808e80c3015430881e3067e163403081cb231e05c403181050a2206b2030c3cf00c230d2031c307060a4aba02dc0e300ce051c061805b00ee018c0e9406781c601f4041402180b6038c03e8441065e015430882d503c6019c0e5918f017e04dc0a080690ac626041d2851100d626cc06586a512da034c09389cf065e26fc010808a80d301f402d80bf026e463c30880550396038c19782d503c6478c1b18237015601a44b689b2817f038c007808384ee099408f406780b6038c02a861100ce158c1d28277001e074c10f85b080cf016c03e832f00aa0b540f191e3010601a4033886c80d30cbc02a861105aa078c0348103123a099411b82051c6a269a041c05b01c601f419780550c220b540f180bf00d201b40418265046e003c4b681d3043e1462041c32f05aa478c04140bf865e0b5403e91e300b6038c033808386c601ee09b802e80cf038c1328235001e043c0e9405b82b6016c09a8133008d016e02d806380fa0cbc02a861105aa078c0e1918f01260cfc424802d10da16340628c4680b701f402d80e30106015430881e300c630d443693b7028e0b3c0e94063865e0b5402a861103c602540318067067e16344b38a2900f6087c05dc1d3005d020e07180550c22078c4c083a5012a018c033809304ee1a9419f814712da46240e9405b810601540f1805b1302018404980ba80b7038c197806503c60b5402a807d0106163405191e300b6081205dc0e3074a09dc0a393ed03a5028e96c843523722602041c07d065e015430882d503c60cfcaf68095130202ec02d8205077604cc017407d8ac201f405b807d0106038c1df82770486032c30881e308620a443e087bf0ae2110405186770c4a0ab424481270117437c709808b1d7d028e041824300fa038c1df827718c618440f1843105220c5c05181750421028e0e181d30379020e30881e3086201f402a80830ba20bd405182750e45020e03e8561016e318c03e83170f821ee430881110106056c15383e105ba00043b180bf021104463dc8c630c22078c218807d05220c5c3e085710cee0ab417284892772056c00e82dd017e088425c84a515c502fe140827702423082041c7b918c6078c21887c3010602fc0ad801905ba18ec27d90d704ee04260ad801d003218ecb1740bf8aea15840f1812b0211020e0f183070226306a03ec7b900aa184419f815b003a044403e85d10486020c05f830706221d6426e8def265a0cf203ec1110c22015419f81e3086201f431083332d361d64182924480fb056c631863d03c610c40ad84411c1a4394041807d010a038c75b8003104620ccb8a8f23060a0c440b890f707820cf2088c61100aa0cfc16a81e3086208ac088824381c6028a088c32f022108ae3088055067e078c218832f05aa08ac088c0a5022214dc3c0894c8457038c0ad8c630c7a0cbc1df806504ee06ac86b41ff849a033c0e941f39046207c8ce91b123d607ca0edc12903fe076a092cbd918c5039618e80e509320492114c60906c1089e1ba874d0dfa1eea112c2fb05f1048674381211bd1087e0678531067d086e0bd8fb88423074c1d7420fa9d200ba0e5c24d0a6e0cfa04ec63d0c7e072c6314025813a0092106c08f139e26fa0f6c0df03d9081e40a81e0840b1bb41ec41d7886a4f0c35b846b00920cfa0e3c0cf008a0bca0e0c0cf0795025e36680fc8027004c6314025812e00b200bc025002e21dc0f541bf8de609f20c9d15711ca192c487851f02b2093492f932d032305ec0e1418d82fe)))) (q (q (ReplayFast.packedGroup 6 0x1c2c48d88ad082a14944c987bd01450136026800880ab38c4010404f886a04440048005009e015404181e300420d440564083886a0444041815b181e0292041c0350286167ca0285010a2a141c0ad8ddd0149015601a804f00f600044428083067e014c02a80cb280a234405d40cb886a04440ad8c0f04b5020e01a81430b9618440ad91c70149013e21a859f001200d409b80cb077e0e9404185e90c1a184417492e7086a0dcc00e8111001200146318001006a056c607863d054618743e4804e810700d40658885001204dc30d84350222000419f80550105032e00481370c364b9c21a8111000a18241bb8021010501ee21a80090b12553409b82d0801300d498280d701b603842c485b700f6182400486ed06ee03c4615817d004204cc0ca40ad8c12032c02a81fc8013036c01a80e10b1201ec304916727da02b4084821f2bda0022070c0db260a035c00080e101ba038c084940507fa16b2070c0d7260a036c01a81eb000204843768bc3185e043c010817d090e280c23080f118560a1c0ca862703ae02ec0d284c9032e146206dd305006a035c000846d01b630ac0d5812481b7035c98280db18c60d7c08240db806a063498280d718c603840a680db0b3a162462384350dda049c86f81d906e1036e01a80e1029a11b406d86b70d4a063464a930501ae000405d835501d20424071940507fa081cae940e983021bb441e80f11856270414381a50329038e631812721be04ac8a040e1806a11b406b8c95019603a448e40db806a11b406b80e30001035e01a800101ae06e423680db01c2052c08f40db806a035c0dc846d03ba0f9c5ac80da81d3158c164898c81c70f9c33a80cb06da08a408f40e181862e340d740db971a030a06bc6b1021d03060d081d280f70d8c50f810e801327fc061400181821efc060803500020024087807b0d6e1a940f584688183000401a8009021e1ac40d5807b056e000401a8009021e1ac4050c12721bd01ee00080350012043c358807b0b12033c050818d08d615cc21a827900da0e62050c07b019e000401a8009021e1ac418680a121621bb403680d7012a262a050c03500020024087845b061a01ec06782ef0b121ac461786b70d4a07ac1dd8045020604cc04789810c3e266203dc001006a002408786b10d6e07ac03d83bb086a0114081808d049a070c0c8808f0042028418684610c3e4ecc615874303bd0236031815a80f700d4000806d18c600240d5815b00f6008423690b102264de400c407b806a00040368009029a4f540ca81c300c50026004813f005d01ce01080fa80df023c06b8be7053a080a004c009056e00040ad800500de04a401082ed04b6197c0398127206a384c111914880e7079418f8a7080df002415b8001000a00d4039802105da01bc144807782b600140358127046e01da037c2b702b61a9403b812700d735d46b9806f00d501deb46896d0ee6174a039c2b702b611b464a818d04ee01dc310862500e501de13b82b702b648bc145831b0a2a144c286926100e71fd4093806ba06a41841048e12801300040ad8005006a01ac036812900420024315825a80db03a45dd861f05ae42c40a0846c80d701ec1dd40018002013600281f0800300d400081b908da06240008035037211b434e86a917da0f9a000c00d003a00d463182c100020134035806d056e0d940628e8321aa092c29a80cb20dd01ae01a804d06a242c41be866f0776053408084c2809b00d4236804b9c6205da000cc630582003400e868b000211b41d28363117e09ac36e8cdb055a039c5a3872906ca03da000cc630582003400e85ff06160e2415b800104be03143b380c0806b038c006801d02ae04ec026803518c6012c34582c1025e097c1dd8329018a07e407f8ee506163b8a01ac0e305ce2ecc01a404b8276012a026c04d1f72013409d815701c6003400e80db027204bc12f806b18c606e4039871f167e201a035c00d003a1a2c16090cb06164b9c06290cc809b04ec0ab80e3001a007406d808d027204bc12f804d18c6127419492e7167e0c2c378404d801a007412f8077037201ac9738b3f0099023609d815701c6058c070814916b20232070c07701c606e4006801d01b60384079800104be0344195806b0afe040c0fc802d231e0c6413181792ad20dfc94c416381c6003400e8c6309660004aa680d08277055c071800d003a036c0028131027a318c12f81f90276058c1dd8435091612cc28092cb064104ee09d92e7065203144ec413b967e0c2c09d415781c6055c0f880e301b606a40c18e310141060e07180db030606a65ff8b3f07b1060e071800d003a055c631868b03520b040c1815b180e18f4869415781c606e40ab41af8002057411f81da82af00140ad8157057605720abc00502ad06a607181a9000a06e40d6c157025106a607181f10356056c0d4846708ca057409c81c3076e018a0d4c0e303e2036c1ec8b3f0de103de2c480f6832309340e1831a831b15742b5846a82ff21ac199862302eb033c18d41718f32459a07bc32109660adc07b410f821e11b20abc1390095050601082888257127425982cb064d049659690d682431b541be8240823f09440ea84091001044e14583c282230ffc081848a821f00840bb40c79302031a084c7210249041689190bd0dfe447206ec6090c060f62069c31d0652) (q (ReplayFast.packedGroup 6 0x134190837b2b2a05bc2938018809b000401a831d260a0bc4004818f1176254c0a0835f2bfd004e0048013043500d601a814b001100d6000800900264c1401a8aeb01f22b7c24c88751de100d69f680130b3a0024040853d142a21d4613818102b60d0477492f106721ddc00c402786860062012c1c30119008e00091dc801300bc000805f0b46009c044800902720c740e9802306920ecc06581592826577c2b240238002009c02f85a303a607e498282f1063a15f400c959d11c64a3c08b93eb0039002602d8089004e017c00480350046044407780f68047022402d8009018e01340f581f50046179c218877b004a061419891c70185008e02d8089001207ac2eb8083006a009c02f802301ed00d6044805b001201340f5802700be078401a889901f600043bb85a3063a074c0c9872d0b0103ee013856481ef0074178801906be50b2077c38f0225031e02f85a303a604cc02d81eb0112024c0cc8099130250fc0168235018e15c448e408980b6053c000808900b607ea044c00100b60034044838d180e0f9a044c05b03b9009e07d818100b6022400c805f01de4c141af942d003a03dc006918f068207b412e883f0c8e056c3968339004d03be000930500be022400c852715be2a142be85a911de225c07740fb80be168c0e9408981124c1402f85a302de00740e9835f01f623bc082889727ca017c0b7801d01f623943258349260a15fc06585252bbe096457a410580be168c04481d3260a0d7c02f834902de007422b80cb094e016c0ad82c321a1032e02d81c3078a032c010819e81f7000402f96e71a7e0f1c0e193850196203c1d9408980021e0c0448285260a017c0b7801d145e2b7c2a18181069229dc0b98ad301f6255495396a90a4a070c09340fb80020e0c3bb816f003a4d2409d88e30d8e4be4279830f01e60d9424680fb087a0ed407681e08113017c2d1818703a5017e00081050112007c009805f02a60434982853b15be28f457580ff06be06d43bb8343078a1e8a086c019020a022402f801f260a28f40a98179002604345754153a60a2a120a7c00102a60f9a004c00903ed013611b804d06c50226044801903a629f4082805b24960d040a790a702af0ce40ad40898002074c1a481810eee264c1d18afd02de00742a18a7d020a0cbcaef88c301da164c12f817324c22b8c2b5856f01f60222082c1f9064200040099305063a0d7c178832902821b5c21980ff0fe2212c42788bb12ae5b8c24040cb878a04a2011c0f7020a032c01183630cf626ba000c1570b124c940ab8589000203d42db4163a1c21dbc3e490dc82af00040a5c17b005d0526067832480071bcc001406b8de601aa0a1c6f302fd0046379801081cb03946314141833a318a09dc1c918c504ae37985ac824f089463141258de6049a090c6f303a1042e379810a81931bcc064411b8de6046a08fc6f303650476379839082331bcc1c5405f80be318a089c39518c502060408c6282230de4631410f8de642c2083c6f306ad04161ac8c6281f70ad463140f7868e318a078c6f31c7903a6379964e81c71bcc62e40e18de658aa06dc6f305c1035e379810681a31bcc32e40cb9902318a062c6f324f502b6379883c814b1bcc3f240a38de65df2050c6f3134d027e379970e8113265463140838db2318a03dc6f32c6901de37985d280eb1bccb1d40738de65762036c6f32bf1019637993b880ab1bcc599404f8de648ea026c69f18c500d63268c6280571bcc37440238e3e318a004c6ab18c50016b1784fa8007524c0504001806a0004004800518c6008c001804d047a17fc02784b3093a2b8c982802b0712091a027c009000a318c001834b003a01342ff823d0c661a0c01182b9000200d43888911123622dc953958300aa01b413485ad0c4a00ac57186d11faa0d6a015c04d000617fc0048005000216b4312815b006a008c036804f047a162498281710b6e049c09f802a80ab0e243fc404f800a0cca026c02300120014000804f004600240028c630572000402684b3093a2b8c1d68a3114f214b41c0817902b60cdc0429234809b000c0048005000200d4631844103e2056c03982690c7a40848458eab0072047405981f2800708bc0008009000a008c0268035009e318c0ad863d03e201cc15c8441003a000c259849d15c60eb45188a790a5a0cdc042838102f248d2001d1351d564084343800300721a02027cc6302b618f498280c506521bb40e6404d806a11b43018009000a07c40398289065e01940048005000200d40f88073011201dc011c023001200140008035009a11b43018118809b008c0048005000217fc08c4023886a0dcc00e8009000a318c15c8001006a01ec026846d074211ac2b185790b1a013c01180730d6e09a40ad8083196e04dc4c9861b0fc1008e0b4825f01a21594259809f11661b1c011404f80f602ec01a8435009a11ac004813f026a4b9c363800508da15e403d8373003a044463182b9000202640f8815b04d2169467a899306ba00b44978018809b01ec21a8373003a0444004800518c60ae40008035009e04fc09a804925ce122c36385010a26056c61a804d278622142bc83ab0b4a0d7400c822d0f4101360008009000a318c027804d02b618f421a8049006a015409a861b25ce20f4245850707e61b1c03a83c900f60ae4341860908c2) (ReplayFast.packedGroup 6 0xe6092903320be0e5c10481351c2100c60ad82c5006100ce1a18309060e1cb419a815b003206143c58935254e00cc18483071e4640bc27d90e50072451c64e972880730d0c9f68072806700640c28f23205e439401e81510066451c083860700e605bc268867502ca425c17b883080670074b5980f0806300740ad8019001606143c58171021a4dcc02f401b827e3ee2005c017018d001e08382710062062402585f1043a001c0058ebf052e0a6c7318ea1071e0382005c0af0d4d001e018804b043a17c40c48107000e18cc019805d156e00e442c881b0016006c02c8e028017001c319815f0062012c0c4810700ba2adc42b88350be20874353800b0072001c3198609004608a402984d100b20594790405d820e09c4003863300b23aba019c00700663bc2025c1ef000e409a019c1331f7100c608381ef04d23ffc0838271006209a40038e7c8063041c33a8269000e18cc01886b302ba37843048a4502de215c3e280aa8063041c134876f03de041c1388269006604843e286750062001c85f80bf008100ce00385f10072041c13490cf051e2f34428800b10fa2f6c84f4007823a0254025810704d219d40038031218d001e025810704e207bc134811d022618cc01a80591d063fec6f380bd000e00ca02cc1ef020e09a40ca930501c1012e08e811721ba00d4025826704ca03b408b81231cb2052c6c2803300b201746078e608297012c1328267022e048c72c814b01d9048e0258123030617c458741838096099408b90328247012c133826501da045c31981231dae04d4b0c833b02b5048e2f8804b04ce09940768117179a001c01981231b1604fc7664123822e18cc09a96190432056a076c113022e18cc75c8211006a17c45878bcd1dea001c09a80330245012e0b08095023a045c0f990c310ba012a04ac11d022e03b404a818303e62d1c771905910ba3a020c1c161012b03b431983c9081204a42f78113022e03d404a826704ca3ae472c814b987e3984105815a812b00d40768117023a17bc20480f51d0209b47fc81f30c660f24094809502b6303c32240ed820e09c408e81ef04d217bc20480ec81eb00d4225803b18fd03b67438fff007200d46954087808a0522018c0310c1205ba00dd2530d4d005e0df8017029603d429e859d003600343bb83490302463c9788b3701da021a00dc15b00320ce40c1401380260abc172801a846f4d4c00c40758c1201d40d182b2834314ec9e04197819e065a0cdc22f0031060e0c180f581ea08da0c1c183029608dc0d0819b0659060e0c181bf214d0036006825f003908de0ad81bf008d065e022822682874c141154009845e065a001c003001101ae035800881a7050c004400180120004069407180120004038407d80fa0022008c00900020042033c00100cd03f607e8008825704ac004422f8492002200bc001002d025e04b80088457000456f422980020d12091c123001104960928008844f00041de40d581aa0022112c00105e506fe0df80088063000401841c78002071a090c00900020482111c7af001102d605a800880af000402b410b8012000408540c980020324004421f8012000411c411b8236002208fc0090002047a10dc697001108462ea8008841b002400085988137026c00441198012000408c420787720022102c4f90011080e20e800883fb00041bd41fb800212fa0fbc00114ed043e0878008820f0004083800881e30004078800883eb1d6c00440e981d200220f9cb81001107c60008ad683db5abc00441e990e600220f3c36f0011038e00080e300110796397800883c722ac00441e1914600220efc00113110386070800881b7036c00440d781ae0022068c0d1001107766e6800883b7264400441d9a7de002205cc0b9001103160628008815b02b400440a5814a00220ebc54f0011075645c800883a3204400441cd800252420e5d53f001107263a88008814700040518008837b270c00440a18142002204fc0090002027a0ddd363001101ee004800100f501de03b80088373597c004407580ea0022039c00100e600220dac009000251aa036c00100da00220d9cddb001106be39c800880cb019400441ab965e002202ac009000201520d4c0012bb906969e48008834700240009632833f49fc004419d923200220cbd34f0011064e96d8008809f013c004418f8002203a0c6c6c90011062637e8008830b18ec004418385be00220bfc2db001105f6169800882f71b3c00441778d9600220b8c689001105be00091fd001105a600091d2829f000456a4141800228ba09dc4970011049e2548008823b1c1c00441178e020022089c6fb001104462568008821b12c4004410580022b4a07dc709001103e6385800881ef1c3400440efa3f60022075c63d00110396259800881971b4400440c780020c72046c70f00110226163800881070b2c0044081859a002202fc7110011016e60c8008806b002425884b9006a00240008107001a0c7456b801d023a1cf201ac02f01ea002400084b7096212e456b80cf034629dc9258adf006a013600c8009008a167c0c0877706921464a2584cf099a15ac2b782b3243605b448e80c5129100d6004800101d60c72015c02b0011004e3f4874505ca09ca004c013000200d4072800880270004982803505e20c74004801306520e1c36b96fd11c6))) (q (ReplayFast.packedGroup 6 0x6841c940358fce00cc1af87c5001606f40ad403383f207b419040318b66157c175402d800e0a2c1e580750349001e00380c680230934112400b803a499c00c40078016005c0f8800702824c14115805b00220062003c007003a162c0a24011800e084a005c011001607da008c1f7028200b40a781430022455a016c00709ce0072003c1f7018e4c1411581c9000e019c0ad4007818e07dc003822b03ba238c0b981050702005c12f801f03e25aa4a1682230a360132003c1f7018e4c141158007030e056c03381c880174c140f6822a800f0504063800b000d009e0b3802c8017002c0f8853d03be031c00b87c50002097c0c0915b0132024c0ad892f005a011c06c8135046a33d42d9400b818e1f142d1800b0002005c0a0818122b602a40e1400b818e001e00c809103ed000e00c80030f8a001c0b890f9013e056c0c290f6800f00640ab832102e20444005800700620a7c11880050b0a044461c88e711be239493a88e3251e149c013821a8063041c89f402783ca22241b3400780164c140e780070047080c008c1dd11c5002e00c8007260a046a003c019022216140b88c3911d2245c003817b02a5001e07b90470106001698282f080071f14000c343000a000c3198001003a00c419a8019001605c436e914d0f8e1cdc1a09305000e4fb405d400794662bd42978006801700140018633003a0d0400c833502824c14297822b0f52001e1c18a46800b031c000801d00620d0c002822102224fb419040058002007406381710dba161400c8005000618cc01883350aca0d34290878b125a192c93a84db0f960d9c3d5888910fe0804873400580020074018815b02fa05840b14003800200c41a18019003a056c0c2800480030d0c0038001020e09dc0018019033a056a003c001020e008413b8031000e1594182809b13ad001e00081070042182c0018031060a068c27488370a060a8400c805504a601f48a4400180021b1c0058609000e004403a968f0249001e005860902de19d40838001000e000c01c807b00da06fc0118fe705563b5409b8f36804706fc0ad86c70bf6006c736812d026a471c6c182091cbd006e5878bcd0166081409a91c7014d002e00580070006026c86b400b80da041c13480390006001c011800b000201ec00d40238bf617e480e401b803640747528023210d006e0138e571fce02cc01d801b236e0332013c04110a246c484b801b8cda0a9415582330166386c8e38e5e8017001c0008039020e1a0c00e80310016005c01a8231053e056c162805f1226246c93a92a700363224982856505e21cec399818d02ee078446e888706cd006e019800a800f0d0c0cd4001800218240d1800700da041c1348003007200741a180190e6a006c01a815b030a425481580231d69006e08386090346007489b9025211e3abc0c28253016601d4353801700e1000600382b9000600e4341801d0062006c0058017021a06ac2c2891b254e22b40218783045a009c0258319041e056c2b28523260a14ec03f80eb00020e9c192401b800e01b40838269000600e4341801d0062006c063858502b60ae401f80f71222246c45b92a7008600f4075828b064a07e402281b9065100f68108385007900fe03280c68037001c083815b04d20ae40018683003a006c01f812701d603e4488928f03ae050a01fc129027e0d0c00c803f0191006e003806d020e09a401c801b0346449c812908f1d5e17e4011401b820e056c0368269000617a401e80eb003604a201ed08b1d564084011c0b31799001e0018039020e1a0c00e8031004609c408585e90c1200f4003805d00d6020c864406b866a01ac03780e503e232240a78737045a4c140a0815b045605fc042841103ed01be0ad817f1cfe03d4860406b82b605fc73f844b2181017606380650b0a3aac3a680fb204235248928d4b179a1f1c48b84470162156201ec01700960d0c1a640278016161400b80fb12364a9c1a1804280470534001803d0046009c02e808302b9017600b81391f71009e011803d0c12068c04190cc80470534083803d002e036406f80030072007401880270c120fc4011807503460a8410f86c503f601bc0ad402780ba049c07281f11912053c39b802680bb005c0d6403d800600e4341801d0062031c01e81a30c120174032c12702220464043832080bb031c2c283430032010c4748917045e03ea02cc0eb02b5012e7868c89041d00f6084800380f6028c2ff85e10cde19c4339803d00da027c533804b0106000c09582b2809701f404d90de808700641a68c3919120c8201ec0a30ce619bc33a85e10bfe01ec083809f0256299c01e8277037e010c159812521363afc81a9133016617f45e6404382b606a4159812500d500f603d80a30cea027c2ff812b02b600e4083803102160c140108837007a022474390731e36431c05983d5234a578201ec017058a275c2b2403982b600c401c80a3013e19d43378d791aee453c84e830317bd00e60188343003206148a54033802e080c190403180720d0c01986010e5a0cd404f80d500ca03bc0ad803109921894197830704aa04840218c7280731cb419a80330c660d0c00c878b1266245c495928f0c02027c06a80ef0172056c0188625060e00f400c801d007205c40718867018d00e615c803901f100f61a1803301d2180405c8077171d) (q (ReplayFast.packedGroup 6 0x3e000809b004632bc57180290196005c10a8217013a06140e18019069237ba005cbbd0031001e003853d0006002a003c01d000d002e000800700164c1451e82071462003c07e8236803b000400593050046162c00185b326a6007c00c8a3d1462003c04b400780024c14011858b00060edc00f8a3d02e628c2000c001003900160028865000d00ae0038453000900a60f48006804f001c0e88004804b4ce40024021a916001a00dcfd1000d005e0d78006802b480c0024013a826001a007c433000d00362be80068017049c003400987020012001c00702b6002409380eb22760004004801d00061fa400b4003800e00240118003024e01a2004c0010046000c0ad801d008a0024005828b044e0b940078135238e04c41e58037001a0acc2af857106a61e5c95d400d800a000400e80370f0600340568029087e08b405d400f80020074022828b044e1e0c1cb82eb01b6157c0148012801700040048045003a006400781ff0016089a007c0c91f71002e0228003004604fc09b80a5001d002600080088007001400080230006003400e80df0016006c00a858b019e065c1db8139025e071c0c580d0802b0004005801b008a056c00e80030046018c1268191008e089c301812f001f02e41cb400b8002001c002815b02fe008c001800d01be00749a98063002a150c02281c30322089c112860305ca26a408a4009819e4df400e400380460024005800f02b6026c0108045004a000c0ff808f244231ca010c007002b049c868400f800e051c06180250182049cb7b815a8017000400e858b016e001c093801480130004004803700390026003802300160024001c001003a000c007400b8002008c00e800b26a6008400dc15b01aa006a010c04502ea021c09980d7072d002e01181d3001601140c8401581364342005c00b002a056c00dc007000a049c0bf80eb219100560118605002a04cc00bc18b025500560e983b301a9002e0f5802300a2002c00a81d30332039c0808103004d00560008005002a002c00e802326a6007c00c8253002e0c140ad80d301360e74852401780a20c4461a8c8921f50056000800b003a008c0ff83cb073604cc0128605072e4d4c05c400b8002001c00e8023001e3ee40938003804a033c92b4001800a005c002800b0106434400587c50002005403d8021005a043c00180dd02162c6c1f84003800e001409d8003005a00ac00f8a3100361f14000800b010605ac850402d800a001c00d87c5002a049c005808300ea431a015c0070072000a00dc0070006049c06785b9000e0f2401080150f8a000c0938001019e002c00d83cb02720554085401b800e049c09d83c902b6006c9828aea8043001c00280150f8a04ec0058083036a182c08f81a30ce602d453c83810042112c741802b1cf10086002825f0042002c04190c5217200ae1c78124802b001c002800b02e2020c86e400b800a000c12f800b04ce0054011813d036e0eda00ac005000e049c00b800b027a3ee2005d305000e0014011802d0106000c0b88015019e056c00d8a8500162bac0e0813f026a00c200dc005000e1f140008003019e020c2c281710f52075c0bd894f12a649d448b87cb03b61cb4319818502924f7c00c4015800e00140418171024e00540eb817b12a6245c07b4015800e049c011802d000605c43e2800102b6006c015801500c2007c7da402b80f600aa00dc007000a008c12f812700b205c40ad802d0f8a44d48928eab00f609a413b83cd015a006c810402d800a097c01087c5000200b40c78312805b00143e2800104be022a015c5ff0255000e01780070006074c00293891cb618043e2800103021ddc6b1854304be0cbc8c7921b0e9205b44a488c317c649842b787e08047005c00240118406001a005c00701fe06ca004c1271f710016002800700120c8401181f8801300442c580090056051418c4009800e1f9c015831906be01f4008858b0f8a04340408009001645dc14a96d30d06244407b4009800e04340044011800e1f9c03e801d000205c4016835f2d72254c48b8011010206aa008c02b0632007c01981c30d8a069c675819100a60042019c00700560c6400f8127037608ea016c007003a1ea43f3802b06320c840fe8003006600b469f88e3251e064c0fc402d838600b2019c00702f602040f381f505c62442015c033030e074c015832902e607e2015c02b006a1f9c03e914080571b1c01a87e7007e00643b4803b008225444aa925b03f20d7c0bc827f2b3600f41f9848b087600ac30f819704a6072c14b862b20a501063b487e706be076201fc0070fce03149a9801d034605c489f403b800e1da43c1801d02e2015c9f6834c806b001c01987e7024e046402281f902f200d49a9819700321da401d843b007a123c0c5802a807b07e43f380f306be07140d881d88077001c093810d016a0bac30f8137025e013c6158362806b001c09380cf023200740b88035003216c49f6855f0aca02d43638300806b4fb4000803300761d5c01a403b800e0464093832b00760b940508007024e04342ee843b016a0bac0d182d700f100ee0038119024e00fc17c804902d100d60038127055e00fc0e683148067001c01980350073049c15e4035800e1f9c01981f906be01f401a801d02e216143d4819f129e254c93a89170f9603ec39686330d8a) (ReplayFast.packedGroup 3 0x800726fa000c06780068007000c00280090016094c3b480151256237c0ea967314f1002e0038237000100260008007046e000c982802715d5001e05d8187000b00140038a24800b001c0029327000100160008a7d000a139c53d8013003605643968260800b29f41068023049a070c0018a790012001454240098002002c0018a79292a2dec3638a7b149e026c47181e3116e0022005c00314f2003400c8c3911c623a445b89170136032c0468009804218cc1f9808e800f000c0038009146a00ac518400982b60004004800f0056004447188ef03ba225c57580250015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40442 : (runProg 6 (evenMask 217) (s40442,get4 s40442 0) p40442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h27 h64 h78 h79 h84 h87 h90 h91 h93 h104 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u89 := (R u93 (R u91 (R u90 Z1281 90) 91) 93)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40442 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,Z7444,(R u1 Z3 1)⟩,⟨(R u91 Z982 91),(R Z4781 u79 79),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u107 Z1830 107),Z6110,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2550 113),(R Z6869 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z159,Z3559,Z7603,Z159⟩,⟨Z1140,(R (R (R Z5070 u14 14) u78 78) u79 79),Z1140,Z1140⟩,⟨Z2022,(R Z6326 u104 104),Z2022,Z2022⟩,⟨Z2731,Z6978,Z2731,Z2731⟩⟩,⟨⟨Z330,Z3799,(R (R Z7781 u64 64) u128 128),Z330⟩,⟨(R u90 Z1345 90),(R (R Z5188 u14 14) u78 78),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u107 Z2228 107),Z6542,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2852,(R Z7176 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z4152 u14 14) u78 78),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u23 Z1580 23),Z5797,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2334 45),(R Z6725 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R (R Z7347 u16 16) u89 89) u104 104),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3373,(R Z7474 u104 104),(R u65 Z27 65)⟩,⟨Z1004,Z4886,Z1004,Z1004⟩,⟨Z1877,Z6158,Z1877,Z1877⟩,⟨(R u113 Z2603 113),Z6902,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3637,Z7645,(R Z188 u84 84)⟩,⟨(R u23 Z1159 23),(R (R Z5094 u14 14) u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2057,Z6368,Z2057,Z2057⟩,⟨Z2768,(R (R Z7015 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z366,Z3845,(R (R Z7814 u64 64) u128 128),Z366⟩,⟨(R u91 Z1392 91),(R Z5324 u84 84),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u43 Z2245 43),Z6586,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z7280 u104 104),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨Z608,(R (R Z4180 u14 14) u78 78),Z608,Z608⟩,⟨(R (R Z1651 u16 16) u64 64),Z5972,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6773 u16 16) u104 104),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3102,(R Z7368 u16 16),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3437,Z7507,(R u1 Z45 1)⟩,⟨Z1098,(R Z4943 u84 84),Z1098,Z1098⟩,⟨Z1943,Z6222,Z1943,Z1943⟩,⟨Z2649,(R Z6927 u16 16),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z233 65),Z3690,Z7668,(R u65 Z233 65)⟩,⟨(R u23 Z1205 23),(R (R Z5156 u14 14) u78 78),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2073,Z6444,Z2073,Z2073⟩,⟨Z2784,(R (R Z7036 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨Z400,Z3875,(R (R (R Z7841 u64 64) u104 104) u128 128),Z400⟩,⟨(R u91 (R u90 Z1442 90) 91),(R Z5405 u84 84),(R u91 (R u90 Z1442 90) 91),(R u91 (R u90 Z1442 90) 91)⟩,⟨(R u107 Z2277 107),Z6640,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z2971 u26 26),(R Z7307 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z747 u16 16),Z4560,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6016,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2495 49),Z6796,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3501,(R (R Z7565 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1114,Z5030,Z1114,Z1114⟩,⟨Z1986,(R Z6282 u16 16),Z1986,Z1986⟩,⟨(R Z2678 u84 84),Z6955,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z286,Z3756,(R (R Z7687 u64 64) u128 128),Z286⟩,⟨Z1227,(R (R Z5172 u14 14) u78 78),Z1227,Z1227⟩,⟨Z2201,(R (R Z6490 u64 64) u128 128),Z2201,Z2201⟩,⟨Z2821,(R Z7112 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R (R Z4052 u14 14) u78 78),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u93 (R Z1517 u89 89) 93),Z5759,(R u93 (R Z1517 u89 89) 93),(R u93 (R Z1517 u89 89) 93)⟩,⟨(R u109 Z2316 109),(R (R Z6686 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u90 Z2992 90),(R Z7327 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4733 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,Z6062,Z1772,Z1772⟩,⟨(R u113 Z2517 113),(R Z6823 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3208 u128 128),Z7413,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R (R Z7452 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z992,(R Z4795 u84 84),Z992,Z992⟩,⟨Z1849,Z6120,Z1849,Z1849⟩,⟨(R u113 Z2554 113),Z6875,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z163,Z3601,(R (R Z7617 u64 64) u128 128),Z163⟩,⟨Z1146,(R (R (R Z5078 u14 14) u78 78) u84 84),Z1146,Z1146⟩,⟨(R Z2043 u104 104),Z6336,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2748,Z6992,Z2748,Z2748⟩⟩,⟨⟨(R Z349 u87 87),Z3814,(R (R (R Z7786 u64 64) u104 104) u128 128),(R Z349 u87 87)⟩,⟨(R u90 Z1349 90),(R (R Z5192 u14 14) u78 78),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2233 107),Z6554,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2861 u64 64),(R Z7181 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z579,(R (R Z4158 u14 14) u78 78),Z579,Z579⟩,⟨(R u93 (R u91 Z1599 91) 93),Z5818,(R u93 (R u91 Z1599 91) 93),(R u93 (R u91 Z1599 91) 93)⟩,⟨(R u109 Z2357 109),(R Z6732 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3073 u64 64),(R Z7353 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3392,Z7479,(R u65 Z31 65)⟩,⟨Z1008,(R (R Z4906 u14 14) u78 78),Z1008,Z1008⟩,⟨(R Z1884 u104 104),(R (R Z6168 u64 64) u128 128),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u113 Z2613 113),Z6913,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3654,Z7652,(R Z192 u84 84)⟩,⟨(R u23 Z1163 23),(R (R Z5098 u14 14) u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2061,Z6390,Z2061,Z2061⟩,⟨Z2772,(R (R Z7021 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R Z378 u16 16),Z3854,(R (R (R Z7822 u64 64) u104 104) u128 128),(R Z378 u16 16)⟩,⟨(R u91 Z1404 91),(R Z5376 u84 84),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u43 Z2249 43),Z6594,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u49 Z2911 49),(R Z7294 u16 16),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z613,(R (R Z4185 u14 14) u78 78),Z613,Z613⟩,⟨Z1657,(R Z5986 u89 89),Z1657,Z1657⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6778 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 Z3108 45),(R (R Z7377 u16 16) u104 104),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3463,Z7528,(R u65 Z65 65)⟩,⟨Z1102,(R Z4950 u84 84),Z1102,Z1102⟩,⟨Z1955,(R Z6234 u16 16),Z1955,Z1955⟩,⟨Z2653,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2653,Z2653⟩⟩,⟨⟨Z247,Z3707,(R Z7673 u104 104),Z247⟩,⟨(R u23 Z1209 23),(R (R Z5160 u14 14) u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6452 u89 89),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2789,(R Z7058 u16 16),Z2789,Z2789⟩⟩,⟨⟨(R Z404 u104 104),Z3879,(R (R Z7847 u64 64) u128 128),(R Z404 u104 104)⟩,⟨(R u91 Z1449 91),(R Z5411 u84 84),(R u91 Z1449 91),(R u91 Z1449 91)⟩,⟨(R u45 Z2300 45),(R Z6653 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2976 90),(R Z7311 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z821,Z4588,Z821,Z821⟩,⟨Z1731,(R (R Z6026 u64 64) u128 128),Z1731,Z1731⟩,⟨(R u49 Z2505 49),Z6803,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3176,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3521,(R Z7572 u104 104),(R u65 Z125 65)⟩,⟨Z1125,Z5044,Z1125,Z1125⟩,⟨(R Z1990 u104 104),Z6294,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u49 Z2682 49),Z6964,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3761,Z7737,(R Z295 u78 78)⟩,⟨Z1247,(R (R Z5176 u14 14) u78 78),Z1247,Z1247⟩,⟨Z2205,(R Z6498 u89 89),Z2205,Z2205⟩,⟨(R Z2835 u87 87),(R (R Z7136 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z489,Z4120,Z489,Z489⟩,⟨(R (R Z1541 u26 26) u29 29),Z5767,(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R u109 Z2321 109),Z6694,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u43 Z3005 43),(R (R Z7332 u16 16) u89 89),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z883,(R (R Z4753 u14 14) u78 78),Z883,Z883⟩,⟨Z1778,Z6074,Z1778,Z1778⟩,⟨Z2522,(R (R Z6828 u64 64) u128 128),Z2522,Z2522⟩,⟨(R Z3232 u64 64),Z7419,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,Z7456,(R u65 Z19 65)⟩,⟨Z996,Z4868,Z996,Z996⟩,⟨Z1858,Z6130,Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z167,Z3615,(R (R (R Z7622 u64 64) u104 104) u128 128),Z167⟩,⟨(R u23 Z1151 23),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2048,(R (R Z6346 u64 64) u128 128),Z2048,Z2048⟩,⟨Z2752,(R (R Z7000 u64 64) u128 128),Z2752,Z2752⟩⟩,⟨⟨Z353,Z3826,Z7792,Z353⟩,⟨(R u90 Z1353 90),(R (R Z5203 u79 79) u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2237 107),Z6562,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2866 u64 64),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z592,(R (R Z4168 u14 14) u78 78),Z592,Z592⟩,⟨Z1625,Z5843,Z1625,Z1625⟩,⟨(R u109 Z2363 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3078 u64 64),(R Z7358 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,Z7483,(R u1 Z37 1)⟩,⟨(R u23 Z1045 23),(R (R Z4914 u14 14) u78 78),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨(R Z1889 u104 104),Z6186,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2626,(R Z6919 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z199 1),Z3671,Z7656,(R u1 Z199 1)⟩,⟨(R u23 Z1168 23),(R (R Z5148 u14 14) u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2065,(R (R Z6400 u64 64) u128 128),Z2065,Z2065⟩,⟨Z2776,(R (R (R Z7026 u64 64) u104 104) u128 128),Z2776,Z2776⟩⟩,⟨⟨Z382,Z3861,(R (R Z7829 u64 64) u128 128),Z382⟩,⟨(R u91 (R Z1410 u89 89) 91),(R Z5380 u84 84),(R u91 (R Z1410 u89 89) 91),(R u91 (R Z1410 u89 89) 91)⟩,⟨(R u107 Z2269 107),(R (R Z6600 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2949,(R Z7299 u16 16),Z2949,Z2949⟩⟩,⟨⟨Z617,(R Z4218 u79 79),Z617,Z617⟩,⟨Z1665,Z5994,Z1665,Z1665⟩,⟨(R (R Z2482 u104 104) u128 128),Z6784,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R u45 Z3119 45),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R (R Z7551 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1106,Z5012,Z1106,Z1106⟩,⟨Z1962,(R Z6246 u16 16),Z1962,Z1962⟩,⟨Z2662,Z6937,Z2662,Z2662⟩⟩,⟨⟨Z270,Z3713,(R (R (R Z7677 u64 64) u104 104) u128 128),Z270⟩,⟨Z1213,(R (R Z5164 u14 14) u78 78),Z1213,Z1213⟩,⟨Z2155,Z6460,Z2155,Z2155⟩,⟨(R u23 Z2797 23),(R Z7066 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u1 Z414 1),Z3883,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1458,Z5473,Z1458,Z1458⟩,⟨(R u45 Z2308 45),(R Z6664 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2983,(R Z7318 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R (R Z825 u78 78) u79 79),Z4620,(R (R Z825 u78 78) u79 79),(R (R Z825 u78 78) u79 79)⟩,⟨Z1751,(R Z6038 u16 16),Z1751,Z1751⟩,⟨(R u113 Z2509 113),Z6811,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3182 u64 64),Z7401,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,Z7576,(R u65 Z130 65)⟩,⟨Z1131,(R (R (R Z5058 u14 14) u78 78) u79 79),Z1131,Z1131⟩,⟨Z1994,Z6304,Z1994,Z1994⟩,⟨(R u113 Z2712 113),Z6968,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3765,(R (R Z7753 u64 64) u128 128),(R Z299 u78 78)⟩,⟨(R Z1251 u87 87),(R (R Z5180 u14 14) u78 78),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2214 43),(R Z6518 u89 89),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2839 u87 87),(R (R (R Z7162 u64 64) u104 104) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u90 Z501 90),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u93 Z1549 93),Z5777,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2325 109),Z6702,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3028 107),(R Z7336 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4761 u14 14) u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1782,Z6088,Z1782,Z1782⟩,⟨(R u49 Z2526 49),Z6849,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3237,Z7426,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,Z7464,(R u65 Z23 65)⟩,⟨Z1000,Z4878,Z1000,Z1000⟩,⟨Z1863,Z6140,Z1863,Z1863⟩,⟨(R u49 Z2578 49),(R Z6895 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z178,Z3620,(R (R Z7629 u64 64) u128 128),Z178⟩,⟨(R u23 Z1155 23),(R (R (R Z5086 u14 14) u78 78) u84 84),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2053,(R Z6358 u89 89),Z2053,Z2053⟩,⟨Z2759,Z7005,Z2759,Z2759⟩⟩,⟨⟨Z359,Z3830,(R Z7797 u104 104),Z359⟩,⟨(R u90 (R Z1357 u89 89) 90),(R Z5271 u79 79),(R u90 (R Z1357 u89 89) 90),(R u90 (R Z1357 u89 89) 90)⟩,⟨(R u107 Z2241 107),Z6574,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2879,Z7234,Z2879,Z2879⟩⟩,⟨⟨Z602,(R (R Z4176 u14 14) u78 78),Z602,Z602⟩,⟨Z1636,Z5960,Z1636,Z1636⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6767 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3098,(R Z7363 u16 16),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3420,Z7496,(R u1 Z41 1)⟩,⟨(R Z1091 u87 87),(R (R Z4918 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1925 109),Z6206,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2645,(R Z6923 u16 16),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z225 65),Z3683,Z7660,(R u65 Z225 65)⟩,⟨Z1201,(R (R Z5152 u14 14) u78 78),Z1201,Z1201⟩,⟨Z2069,Z6420,Z2069,Z2069⟩,⟨Z2780,Z7031,Z2780,Z2780⟩⟩,⟨⟨Z390,Z3866,(R Z7835 u104 104),Z390⟩,⟨Z1431,(R Z5388 u84 84),Z1431,Z1431⟩,⟨(R u107 Z2273 107),(R (R Z6628 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2960,(R Z7303 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4340,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1674 u128 128),(R Z6008 u104 104),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R (R Z2486 u104 104) u128 128),Z6790,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z7558,Z88⟩,⟨Z1110,Z5021,Z1110,Z1110⟩,⟨Z1969,(R Z6260 u16 16),Z1969,Z1969⟩,⟨Z2671,Z6942,Z2671,Z2671⟩⟩,⟨⟨Z276,Z3722,Z7682,Z276⟩,⟨Z1218,(R (R Z5168 u14 14) u78 78),Z1218,Z1218⟩,⟨Z2177,Z6478,Z2177,Z2177⟩,⟨Z2815,(R Z7101 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z459,(R (R Z3978 u14 14) u78 78),Z459,Z459⟩,⟨(R u93 (R Z1513 u89 89) 93),Z5494,(R u93 (R Z1513 u89 89) 93),(R u93 (R Z1513 u89 89) 93)⟩,⟨(R u45 Z2312 45),Z6676,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u90 Z2988 90),(R Z7322 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z829 u78 78),Z4692,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1768,Z6048,Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3202,Z7407,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z155,Z3548,Z7598,Z155⟩,⟨Z1136,(R (R (R Z5066 u14 14) u78 78) u79 79),Z1136,Z1136⟩,⟨Z2017,Z6314,Z2017,Z2017⟩,⟨(R u113 Z2719 113),Z6974,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3774,(R (R Z7765 u64 64) u128 128),(R u23 Z310 23)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R Z5184 u14 14) u78 78),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2224 43),(R (R (R Z6532 u64 64) u89 89) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2844,(R (R Z7172 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4132 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1556 90),Z5788,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨Z2329,(R (R Z6712 u64 64) u128 128),Z2329,Z2329⟩,⟨(R u107 Z3037 107),(R Z7340 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4765 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u107 Z1818 107),(R (R Z6098 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3261 u128 128),Z7430,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,Z7448,(R u1 Z4 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4789 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1833,Z6112,Z1833,Z1833⟩,⟨(R u113 Z2551 113),(R Z6871 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z160,Z3560,(R (R Z7604 u64 64) u128 128),Z160⟩,⟨Z1142,(R (R (R Z5071 u14 14) u78 78) u79 79),Z1142,Z1142⟩,⟨Z2035,Z6330,Z2035,Z2035⟩,⟨Z2734,Z6979,Z2734,Z2734⟩⟩,⟨⟨Z333,Z3800,(R Z7782 u104 104),Z333⟩,⟨(R u90 Z1346 90),(R (R Z5189 u14 14) u78 78),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2229 107),(R Z6548 u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2853,(R (R Z7177 u16 16) u89 89),Z2853,Z2853⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z4153 u14 14) u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u23 Z1581 23),Z5798,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2335 45),Z6726,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3052,(R (R Z7348 u16 16) u89 89),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3375,(R Z7475 u104 104),(R u65 Z28 65)⟩,⟨Z1005,Z4894,Z1005,Z1005⟩,⟨Z1878,Z6160,Z1878,Z1878⟩,⟨(R u113 Z2604 113),Z6904,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z189,Z3639,(R Z7646 u104 104),Z189⟩,⟨(R u23 Z1160 23),(R (R Z5095 u14 14) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2058,Z6382,Z2058,Z2058⟩,⟨Z2769,(R Z7016 u104 104),Z2769,Z2769⟩⟩,⟨⟨Z369,Z3847,(R (R Z7816 u64 64) u128 128),Z369⟩,⟨(R u91 Z1394 91),(R Z5373 u84 84),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u43 Z2246 43),Z6588,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R Z7286 u64 64) u128 128),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨Z609,(R (R Z4182 u14 14) u78 78),Z609,Z609⟩,⟨Z1653,Z5976,Z1653,Z1653⟩,⟨Z2435,(R Z6774 u16 16),Z2435,Z2435⟩,⟨(R Z3103 u128 128),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3439,Z7508,(R u65 Z62 65)⟩,⟨Z1099,(R Z4945 u84 84),Z1099,Z1099⟩,⟨Z1947,Z6226,Z1947,Z1947⟩,⟨Z2650,(R Z6928 u16 16),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z237 65),Z3691,Z7669,(R u65 Z237 65)⟩,⟨(R u23 Z1206 23),(R (R Z5157 u14 14) u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2074,(R (R Z6446 u64 64) u128 128),Z2074,Z2074⟩,⟨Z2785,(R Z7037 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R Z401 u104 104),Z3876,(R (R (R Z7842 u64 64) u104 104) u128 128),(R Z401 u104 104)⟩,⟨(R u91 (R u90 Z1443 90) 91),(R Z5406 u84 84),(R u91 (R u90 Z1443 90) 91),(R u91 (R u90 Z1443 90) 91)⟩,⟨(R u107 Z2278 107),Z6642,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z2972 u26 26),(R Z7308 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z748 u16 16),Z4570,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6018,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2496 49),Z6797,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7392 u16 16),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,(R (R Z7566 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1115,Z5033,Z1115,Z1115⟩,⟨Z1987,(R Z6284 u16 16),Z1987,Z1987⟩,⟨(R Z2679 u84 84),(R (R Z6958 u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z289,Z3758,(R (R (R Z7704 u64 64) u89 89) u128 128),Z289⟩,⟨Z1241,(R (R Z5173 u14 14) u78 78),Z1241,Z1241⟩,⟨Z2202,(R (R Z6492 u64 64) u128 128),Z2202,Z2202⟩,⟨Z2827,Z7114,Z2827,Z2827⟩⟩,⟨⟨(R Z483 u26 26),Z4108,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1519,Z5762,Z1519,Z1519⟩,⟨(R u109 Z2317 109),(R (R Z6688 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2993,(R Z7328 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4748,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1773,Z6064,Z1773,Z1773⟩,⟨(R u113 Z2518 113),Z6824,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3209,Z7414,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,Z7453,(R u1 Z12 1)⟩,⟨Z993,(R Z4798 u84 84),Z993,Z993⟩,⟨Z1850,Z6124,Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z6876,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z164,Z3602,(R Z7618 u104 104),Z164⟩,⟨Z1147,(R (R (R Z5079 u14 14) u78 78) u84 84),Z1147,Z1147⟩,⟨(R Z2044 u104 104),Z6338,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2749,Z6994,Z2749,Z2749⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z3816,Z7787,(R (R Z350 u79 79) u87 87)⟩,⟨(R u90 Z1350 90),(R (R Z5198 u79 79) u84 84),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2234 107),Z6556,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2862 u64 64),(R Z7183 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4160 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1602 93),Z5819,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 Z2358 109),Z6744,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3074 u64 64),(R Z7355 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3394,Z7480,(R u65 Z32 65)⟩,⟨Z1009,(R (R Z4911 u14 14) u78 78),Z1009,Z1009⟩,⟨(R Z1885 u104 104),Z6174,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u113 Z2614 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3656,Z7653,(R Z193 u84 84)⟩,⟨(R u23 Z1164 23),(R (R Z5099 u14 14) u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2062,Z6392,Z2062,Z2062⟩,⟨Z2773,(R Z7022 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R Z379 u16 16),Z3858,Z7823,(R Z379 u16 16)⟩,⟨(R u91 (R Z1407 u89 89) 91),(R Z5377 u84 84),(R u91 (R Z1407 u89 89) 91),(R u91 (R Z1407 u89 89) 91)⟩,⟨(R u43 Z2250 43),(R (R Z6597 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2942 u89 89),(R Z7295 u16 16),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z614,(R (R Z4186 u14 14) u78 78),Z614,Z614⟩,⟨Z1659,(R Z5988 u89 89),Z1659,Z1659⟩,⟨(R (R Z2459 u16 16) u64 64),Z6779,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u45 Z3111 45),(R Z7378 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3464,(R (R Z7530 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1103,(R Z4951 u84 84),Z1103,Z1103⟩,⟨Z1956,(R Z6236 u16 16),Z1956,Z1956⟩,⟨Z2654,Z6933,Z2654,Z2654⟩⟩,⟨⟨Z263,Z3708,(R Z7674 u104 104),Z263⟩,⟨(R u23 Z1210 23),(R (R Z5161 u14 14) u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6454,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2792,(R (R Z7062 u16 16) u104 104),Z2792,Z2792⟩⟩,⟨⟨(R Z405 u104 104),Z3880,(R (R Z7848 u64 64) u128 128),(R Z405 u104 104)⟩,⟨(R u90 Z1451 90),(R Z5412 u84 84),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2301 45),(R Z6655 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2978,(R (R Z7314 u16 16) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z822,Z4592,Z822,Z822⟩,⟨Z1742,(R (R Z6028 u64 64) u128 128),Z1742,Z1742⟩,⟨(R u113 Z2506 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3179 u64 64),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3522,Z7573,(R u65 Z126 65)⟩,⟨Z1126,Z5049,Z1126,Z1126⟩,⟨(R Z1991 u104 104),Z6296,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u49 Z2688 49),(R Z6965 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z296,Z3762,(R (R Z7740 u64 64) u128 128),Z296⟩,⟨(R (R Z1248 u84 84) u87 87),(R (R Z5177 u14 14) u78 78),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2206,(R Z6506 u89 89),Z2206,Z2206⟩,⟨(R Z2836 u87 87),(R (R Z7144 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u90 Z495 90),(R (R (R Z4122 u14 14) u78 78) u79 79),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u29 29),Z5769,(R (R (R Z1544 u14 14) u26 26) u29 29),(R (R (R Z1544 u14 14) u26 26) u29 29)⟩,⟨(R u109 Z2322 109),Z6696,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3007 43),(R Z7333 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z904 u26 26),(R (R Z4758 u14 14) u78 78),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1779,(R Z6078 u104 104),Z1779,Z1779⟩,⟨(R u49 Z2523 49),Z6843,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3234 u64 64),(R (R Z7422 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z7457,(R u65 Z20 65)⟩,⟨Z997,Z4871,Z997,Z997⟩,⟨Z1859,Z6132,Z1859,Z1859⟩,⟨Z2574,(R (R Z6882 u64 64) u128 128),Z2574,Z2574⟩⟩,⟨⟨Z172,Z3616,Z7623,Z172⟩,⟨(R u23 Z1152 23),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2050,(R (R Z6348 u64 64) u128 128),Z2050,Z2050⟩,⟨Z2754,Z7002,Z2754,Z2754⟩⟩,⟨⟨Z354,Z3827,(R (R Z7793 u64 64) u128 128),Z354⟩,⟨(R u90 (R Z1354 u89 89) 90),(R Z5213 u79 79),(R u90 (R Z1354 u89 89) 90),(R u90 (R Z1354 u89 89) 90)⟩,⟨(R u107 Z2238 107),(R (R Z6566 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2867,Z7215,Z2867,Z2867⟩⟩,⟨⟨Z593,(R (R Z4170 u14 14) u78 78),Z593,Z593⟩,⟨Z1626,Z5956,Z1626,Z1626⟩,⟨(R Z2381 u78 78),(R Z6764 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3087,(R Z7359 u16 16),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3415,(R (R Z7485 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R Z1067 u29 29),(R (R Z4915 u14 14) u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u45 Z1892 45),Z6188,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2628,(R Z6920 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z200 1),Z3675,Z7657,(R u1 Z200 1)⟩,⟨(R u23 Z1170 23),(R (R Z5149 u14 14) u78 78),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2066,Z6404,Z2066,Z2066⟩,⟨Z2777,Z7027,Z2777,Z2777⟩⟩,⟨⟨Z384,Z3862,(R (R Z7831 u64 64) u128 128),Z384⟩,⟨(R u91 Z1411 91),(R Z5381 u84 84),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u107 Z2270 107),Z6610,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2952,(R Z7300 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z618,(R Z4305 u84 84),Z618,Z618⟩,⟨Z1668,Z5996,Z1668,Z1668⟩,⟨(R Z2483 u104 104),Z6786,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨(R u109 Z3134 109),(R (R Z7383 u16 16) u104 104),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R Z7552 u104 104),(R u65 Z70 65)⟩,⟨Z1107,Z5013,Z1107,Z1107⟩,⟨Z1964,(R Z6248 u16 16),Z1964,Z1964⟩,⟨Z2665,Z6939,Z2665,Z2665⟩⟩,⟨⟨(R Z271 u14 14),Z3715,Z7678,(R Z271 u14 14)⟩,⟨Z1214,(R (R Z5165 u14 14) u78 78),Z1214,Z1214⟩,⟨Z2173,Z6466,Z2173,Z2173⟩,⟨(R u23 Z2802 23),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u1 Z420 1),Z3884,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1494 93),Z5477,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2309 45),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2984,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R (R Z826 u78 78) u79 79),Z4624,(R (R Z826 u78 78) u79 79),(R (R Z826 u78 78) u79 79)⟩,⟨Z1754,(R Z6040 u16 16),Z1754,Z1754⟩,⟨(R u113 Z2510 113),(R Z6812 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3184 u64 64),Z7402,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3543,(R (R Z7577 u64 64) u128 128),Z139⟩,⟨Z1132,(R (R (R Z5063 u14 14) u78 78) u79 79),Z1132,Z1132⟩,⟨(R Z1995 u104 104),(R Z6306 u89 89),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u113 Z2713 113),Z6969,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z3769,(R Z7755 u104 104),Z300⟩,⟨(R (R Z1252 u84 84) u87 87),(R (R Z5181 u14 14) u78 78),(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨(R u43 Z2221 43),(R Z6524 u89 89),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2840,Z7163,Z2840,Z2840⟩⟩,⟨⟨(R u90 Z505 90),(R (R (R Z4127 u14 14) u78 78) u84 84),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u93 (R u90 Z1550 90) 93),Z5782,(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u109 Z2326 109),(R (R Z6706 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3031 107),(R (R Z7337 u16 16) u104 104),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4762 u14 14) u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1784,Z6090,Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z6851,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3255,Z7427,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,(R (R Z7467 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1001,Z4879,Z1001,Z1001⟩,⟨Z1866,Z6142,Z1866,Z1866⟩,⟨(R u49 Z2579 49),Z6896,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z180,Z3632,(R (R Z7631 u64 64) u128 128),Z180⟩,⟨(R u23 Z1156 23),(R (R (R Z5087 u14 14) u78 78) u84 84),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2054,Z6362,Z2054,Z2054⟩,⟨Z2762,Z7006,Z2762,Z2762⟩⟩,⟨⟨Z360,Z3831,(R (R Z7802 u64 64) u128 128),Z360⟩,⟨(R u90 (R Z1358 u89 89) 90),(R Z5274 u79 79),(R u90 (R Z1358 u89 89) 90),(R u90 (R Z1358 u89 89) 90)⟩,⟨Z2242,(R Z6578 u104 104),Z2242,Z2242⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z7237 u64 64) u128 128),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z603,(R (R Z4177 u14 14) u78 78),Z603,Z603⟩,⟨(R (R Z1648 u16 16) u64 64),Z5962,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6768 u16 16) u89 89),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3099 u128 128),(R (R Z7364 u16 16) u104 104),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3432,(R (R Z7500 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1095,(R (R Z4919 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u109 Z1930 109),Z6214,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2646,(R Z6924 u16 16),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z226 65),Z3684,Z7663,(R u65 Z226 65)⟩,⟨(R u23 Z1202 23),(R (R Z5153 u14 14) u78 78),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2070,Z6424,Z2070,Z2070⟩,⟨Z2781,Z7032,Z2781,Z2781⟩⟩,⟨⟨Z391,Z3868,(R (R (R Z7836 u64 64) u104 104) u128 128),Z391⟩,⟨Z1432,(R Z5395 u84 84),Z1432,Z1432⟩,⟨(R u107 Z2274 107),(R Z6630 u104 104),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2963,(R Z7304 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4352,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1675 u128 128),Z6010,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2490 49),(R (R Z6792 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3143 109),(R Z7388 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3496,Z7559,(R u1 Z89 1)⟩,⟨Z1111,Z5023,Z1111,Z1111⟩,⟨Z1975,(R Z6264 u16 16),Z1975,Z1975⟩,⟨Z2675,Z6944,Z2675,Z2675⟩⟩,⟨⟨Z277,Z3733,Z7683,Z277⟩,⟨Z1219,(R (R Z5169 u14 14) u78 78),Z1219,Z1219⟩,⟨Z2178,Z6480,Z2178,Z2178⟩,⟨Z2816,Z7102,Z2816,Z2816⟩⟩,⟨⟨Z463,(R (R Z3980 u14 14) u78 78),Z463,Z463⟩,⟨(R u93 (R Z1514 u89 89) 93),Z5495,(R u93 (R Z1514 u89 89) 93),(R u93 (R Z1514 u89 89) 93)⟩,⟨(R u109 Z2313 109),Z6678,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2989,(R Z7323 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4696,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1769,Z6052,Z1769,Z1769⟩,⟨(R u113 Z2514 113),Z6819,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3205 u128 128),Z7408,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z156,Z3550,(R Z7599 u104 104),Z156⟩,⟨Z1137,(R (R (R Z5067 u14 14) u78 78) u79 79),Z1137,Z1137⟩,⟨Z2018,Z6316,Z2018,Z2018⟩,⟨(R u113 Z2720 113),Z6975,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u23 Z314 23),Z3793,Z7772,(R u23 Z314 23)⟩,⟨(R (R Z1278 u26 26) u27 27),(R (R Z5185 u14 14) u78 78),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u43 Z2225 43),Z6534,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2846,(R Z7173 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4149 u14 14) u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 Z1558 90),Z5789,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 Z2330 45),(R Z6715 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7341 u16 16),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨Z936,(R (R Z4766 u14 14) u78 78),Z936,Z936⟩,⟨(R u107 Z1819 107),(R (R Z6100 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),(R Z6863 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3262 u128 128),Z7431,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3322,Z7449,(R u1 Z5 1)⟩,⟨Z990,(R Z4790 u84 84),Z990,Z990⟩,⟨Z1837,Z6114,Z1837,Z1837⟩,⟨(R u113 Z2552 113),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z161,Z3561,(R Z7612 u104 104),Z161⟩,⟨Z1143,(R (R (R Z5072 u14 14) u78 78) u79 79),Z1143,Z1143⟩,⟨Z2038,Z6332,Z2038,Z2038⟩,⟨Z2743,Z6980,Z2743,Z2743⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z3810,(R Z7783 u104 104),(R (R Z347 u79 79) u87 87)⟩,⟨(R u90 Z1347 90),(R (R Z5190 u14 14) u78 78),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2230 107),Z6550,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2856,(R Z7178 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z4154 u14 14) u78 78),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1582,Z5805,Z1582,Z1582⟩,⟨(R u45 Z2337 45),Z6727,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3061,(R (R Z7349 u16 16) u89 89),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3378,(R Z7476 u104 104),(R u65 Z29 65)⟩,⟨Z1006,(R (R (R Z4904 u14 14) u78 78) u79 79),Z1006,Z1006⟩,⟨Z1879,Z6162,Z1879,Z1879⟩,⟨(R u113 Z2605 113),Z6905,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3641,Z7647,(R Z190 u84 84)⟩,⟨(R u23 Z1161 23),(R (R Z5096 u14 14) u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2059,Z6384,Z2059,Z2059⟩,⟨Z2770,Z7017,Z2770,Z2770⟩⟩,⟨⟨Z372,Z3848,(R Z7818 u104 104),Z372⟩,⟨(R u91 Z1395 91),(R Z5374 u84 84),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u43 Z2247 43),Z6590,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2893,(R (R Z7289 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z611,(R (R Z4183 u14 14) u78 78),Z611,Z611⟩,⟨Z1654,Z5980,Z1654,Z1654⟩,⟨(R Z2456 u64 64),(R Z6775 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3104 u128 128),(R Z7372 u16 16),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,(R (R Z7511 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1100,(R Z4947 u84 84),Z1100,Z1100⟩,⟨Z1949,(R (R Z6230 u64 64) u128 128),Z1949,Z1949⟩,⟨Z2651,(R Z6929 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z239 65),Z3694,Z7670,(R u65 Z239 65)⟩,⟨(R u23 Z1207 23),(R (R Z5158 u14 14) u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2075,(R (R Z6448 u64 64) u128 128),Z2075,Z2075⟩,⟨Z2786,(R Z7053 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R Z402 u104 104),Z3877,Z7843,(R Z402 u104 104)⟩,⟨(R u91 Z1445 91),(R Z5408 u84 84),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2294,Z6646,Z2294,Z2294⟩,⟨Z2973,(R (R Z7309 u16 16) u89 89),Z2973,Z2973⟩⟩,⟨⟨(R Z749 u16 16),Z4572,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6020,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2499 49),Z6801,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3158,(R Z7393 u16 16),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3510,Z7569,(R u65 Z117 65)⟩,⟨Z1122,Z5037,Z1122,Z1122⟩,⟨Z1988,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1988,Z1988⟩,⟨(R Z2680 u84 84),Z6959,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z292,Z3759,(R (R (R Z7726 u64 64) u89 89) u128 128),Z292⟩,⟨Z1242,(R (R Z5174 u14 14) u78 78),Z1242,Z1242⟩,⟨Z2203,(R Z6494 u89 89),Z2203,Z2203⟩,⟨Z2830,Z7115,Z2830,Z2830⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4113,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1534,Z5763,Z1534,Z1534⟩,⟨(R u109 Z2319 109),Z6690,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2999,(R Z7330 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4751 u14 14) u78 78) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1774,Z6066,Z1774,Z1774⟩,⟨(R u113 Z2519 113),Z6825,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3210 u128 128),(R Z7417 u104 104),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3327,Z7454,(R u1 Z16 1)⟩,⟨Z994,Z4806,Z994,Z994⟩,⟨Z1853,(R Z6126 u89 89),Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z165,Z3613,(R Z7619 u104 104),Z165⟩,⟨(R u23 Z1149 23),(R (R (R Z5080 u14 14) u78 78) u84 84),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R Z2046 u104 104),Z6340,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2750,(R Z6995 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z3817,Z7788,(R (R Z351 u79 79) u87 87)⟩,⟨(R u90 Z1351 90),(R (R Z5199 u79 79) u84 84),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2235 107),Z6558,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2864 u64 64),(R Z7184 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4164 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1605 91),Z5828,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2360 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3075 u64 64),(R (R Z7356 u16 16) u104 104),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3395,Z7481,(R u65 Z34 65)⟩,⟨Z1012,(R (R Z4912 u14 14) u78 78),Z1012,Z1012⟩,⟨(R Z1886 u104 104),Z6178,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u113 Z2616 113),(R Z6917 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z194,Z3658,(R Z7654 u104 104),Z194⟩,⟨(R u23 Z1166 23),(R (R Z5100 u14 14) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2063,Z6394,Z2063,Z2063⟩,⟨Z2774,(R Z7023 u104 104),Z2774,Z2774⟩⟩,⟨⟨Z380,Z3859,Z7825,Z380⟩,⟨(R u91 (R Z1408 u89 89) 91),(R Z5378 u84 84),(R u91 (R Z1408 u89 89) 91),(R u91 (R Z1408 u89 89) 91)⟩,⟨(R u43 Z2251 43),(R (R Z6598 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2946,(R Z7297 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z615,(R (R Z4187 u14 14) u78 78),Z615,Z615⟩,⟨Z1662,Z5990,Z1662,Z1662⟩,⟨(R (R Z2460 u16 16) u64 64),Z6780,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u45 Z3113 45),(R Z7379 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3465,Z7534,(R u65 Z67 65)⟩,⟨Z1104,Z4960,Z1104,Z1104⟩,⟨Z1958,(R Z6240 u16 16),Z1958,Z1958⟩,⟨Z2659,Z6934,Z2659,Z2659⟩⟩,⟨⟨(R Z268 u14 14),Z3710,(R Z7675 u104 104),(R Z268 u14 14)⟩,⟨(R u23 Z1211 23),(R (R Z5162 u14 14) u78 78),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6456,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2795,(R Z7064 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z406,Z3881,(R (R Z7851 u64 64) u128 128),Z406⟩,⟨(R u90 Z1452 90),(R Z5413 u84 84),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2306 45),(R Z6656 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u90 Z2979 90),(R Z7315 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z823,Z4596,Z823,Z823⟩,⟨Z1743,Z6032,Z1743,Z1743⟩,⟨(R u113 Z2507 113),Z6806,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3180 u64 64),Z7398,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,Z7574,(R u65 Z127 65)⟩,⟨Z1127,Z5050,Z1127,Z1127⟩,⟨(R Z1992 u104 104),Z6300,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u49 Z2694 49),Z6966,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3763,(R Z7748 u104 104),(R Z297 u78 78)⟩,⟨(R (R Z1249 u84 84) u87 87),(R (R Z5178 u14 14) u78 78),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨(R u43 Z2212 43),(R Z6514 u89 89),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2837 u87 87),(R (R Z7157 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u90 Z499 90),(R (R (R Z4124 u14 14) u78 78) u79 79),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u93 (R u90 Z1546 90) 93),Z5772,(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u109 Z2323 109),(R (R Z6698 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3011 43),(R Z7334 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4759 u14 14) u78 78),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1780,Z6084,Z1780,Z1780⟩,⟨(R u49 Z2524 49),Z6845,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3235 u64 64),Z7424,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,Z7459,(R u65 Z21 65)⟩,⟨Z998,Z4872,Z998,Z998⟩,⟨Z1861,Z6134,Z1861,Z1861⟩,⟨Z2575,(R (R Z6883 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨Z174,Z3618,Z7624,Z174⟩,⟨(R u23 Z1153 23),(R (R (R Z5084 u14 14) u78 78) u84 84),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2051,Z6352,Z2051,Z2051⟩,⟨Z2756,(R Z7003 u104 104),Z2756,Z2756⟩⟩,⟨⟨Z356,Z3828,(R (R Z7795 u64 64) u128 128),Z356⟩,⟨(R u90 (R Z1355 u89 89) 90),(R Z5268 u79 79),(R u90 (R Z1355 u89 89) 90),(R u90 (R Z1355 u89 89) 90)⟩,⟨(R u107 Z2239 107),(R (R Z6568 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2870,Z7218,Z2870,Z2870⟩⟩,⟨⟨Z596,(R (R Z4172 u14 14) u78 78),Z596,Z596⟩,⟨Z1627,Z5957,Z1627,Z1627⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6765 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3092,(R Z7360 u16 16),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R (R Z7487 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),(R (R Z4916 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1918 109),Z6194,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2636,(R (R Z6921 u16 16) u89 89),Z2636,Z2636⟩⟩,⟨⟨(R u1 Z206 1),Z3677,Z7658,(R u1 Z206 1)⟩,⟨(R u23 Z1172 23),(R (R Z5150 u14 14) u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2067,Z6412,Z2067,Z2067⟩,⟨Z2778,Z7028,Z2778,Z2778⟩⟩,⟨⟨Z385,Z3863,(R Z7833 u104 104),Z385⟩,⟨Z1413,(R Z5382 u84 84),Z1413,Z1413⟩,⟨(R u107 Z2271 107),Z6618,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2957,(R (R Z7301 u16 16) u104 104),Z2957,Z2957⟩⟩,⟨⟨(R u45 Z631 45),(R Z4307 u84 84),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1672,Z5998,Z1672,Z1672⟩,⟨(R Z2484 u128 128),Z6788,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u109 Z3137 109),(R (R Z7384 u16 16) u104 104),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,(R Z7554 u104 104),(R u65 Z71 65)⟩,⟨Z1108,Z5015,Z1108,Z1108⟩,⟨Z1966,(R Z6256 u16 16),Z1966,Z1966⟩,⟨Z2666,(R Z6940 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R Z272 u14 14),Z3716,Z7679,(R Z272 u14 14)⟩,⟨Z1215,(R (R Z5166 u14 14) u78 78),Z1215,Z1215⟩,⟨Z2175,(R Z6470 u104 104),Z2175,Z2175⟩,⟨(R u23 Z2805 23),Z7077,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1506 93),Z5478,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2310 45),(R (R (R Z6672 u64 64) u104 104) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2985 90),(R Z7320 u16 16),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R (R Z827 u78 78) u79 79),Z4632,(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨Z1755,Z6042,Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z6813,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3189,(R Z7405 u104 104),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z141,Z3546,Z7588,Z141⟩,⟨Z1133,(R (R (R Z5064 u14 14) u78 78) u79 79),Z1133,Z1133⟩,⟨Z1996,Z6310,Z1996,Z1996⟩,⟨(R u113 Z2714 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3771,(R (R (R Z7758 u64 64) u104 104) u128 128),(R u23 Z308 23)⟩,⟨(R Z1253 u84 84),(R (R Z5182 u14 14) u78 78),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u43 Z2222 43),(R Z6526 u89 89),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2841,Z7167,Z2841,Z2841⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4128 u14 14) u78 78) u84 84),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 (R u90 Z1552 90) 93),Z5786,(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u109 Z2327 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3033 107),(R Z7338 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u90 Z926 90),(R (R Z4763 u14 14) u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u43 Z1789 43),Z6092,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),Z6852,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3258 u128 128),(R Z7428 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,Z7469,(R u65 Z25 65)⟩,⟨Z1002,Z4884,Z1002,Z1002⟩,⟨Z1867,Z6152,Z1867,Z1867⟩,⟨(R u49 Z2588 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z182,Z3633,(R (R Z7632 u64 64) u128 128),Z182⟩,⟨(R u23 Z1157 23),(R (R Z5092 u14 14) u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2055,Z6364,Z2055,Z2055⟩,⟨Z2763,Z7007,Z2763,Z2763⟩⟩,⟨⟨Z363,Z3842,(R (R (R Z7807 u64 64) u104 104) u128 128),Z363⟩,⟨(R u90 Z1359 90),(R Z5275 u79 79),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u43 Z2243 43),Z6582,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2889 u104 104),Z7261,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z605,(R (R Z4178 u14 14) u78 78),Z605,Z605⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5968 u16 16),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6769 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3100 u128 128),(R Z7365 u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3433,Z7502,(R u1 Z43 1)⟩,⟨Z1096,(R (R Z4920 u14 14) u78 78),Z1096,Z1096⟩,⟨(R u109 Z1931 109),Z6218,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2647,(R Z6925 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z227 65),Z3686,(R (R Z7666 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u23 Z1203 23),(R (R Z5154 u14 14) u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2071,Z6432,Z2071,Z2071⟩,⟨Z2782,(R (R Z7033 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z393,Z3873,(R Z7837 u104 104),Z393⟩,⟨Z1433,(R Z5402 u84 84),Z1433,Z1433⟩,⟨(R u107 Z2275 107),Z6634,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z2968 u26 26),(R Z7305 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z736,Z4556,Z736,Z736⟩,⟨(R Z1677 u128 128),Z6012,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u49 Z2491 49),Z6793,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 Z3145 109),(R Z7389 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R (R Z7560 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1112,Z5027,Z1112,Z1112⟩,⟨Z1976,(R Z6276 u16 16),Z1976,Z1976⟩,⟨(R Z2676 u84 84),(R (R Z6945 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z283,Z3735,(R (R Z7684 u64 64) u128 128),Z283⟩,⟨Z1220,(R (R Z5170 u14 14) u78 78),Z1220,Z1220⟩,⟨Z2195,Z6484,Z2195,Z2195⟩,⟨Z2818,Z7104,Z2818,Z2818⟩⟩,⟨⟨Z474,Z4016,Z474,Z474⟩,⟨(R u93 (R Z1515 u89 89) 93),Z5503,(R u93 (R Z1515 u89 89) 93),(R u93 (R Z1515 u89 89) 93)⟩,⟨(R u109 Z2314 109),Z6680,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u90 Z2990 90),(R Z7325 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4708,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1770,Z6054,Z1770,Z1770⟩,⟨(R u113 Z2515 113),Z6820,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3206 u128 128),(R (R Z7410 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨Z157,Z3553,Z7600,Z157⟩,⟨Z1138,(R (R (R Z5068 u14 14) u78 78) u79 79),Z1138,Z1138⟩,⟨Z2020,Z6318,Z2020,Z2020⟩,⟨(R u113 Z2725 113),(R Z6976 u104 104),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u23 Z317 23),Z3794,(R (R Z7775 u64 64) u128 128),(R u23 Z317 23)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z5186 u14 14) u78 78),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2226 107),Z6536,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2847,(R Z7174 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4150 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1563 90),Z5791,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 Z2331 45),Z6719,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3042 107),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u23 Z942 23),(R (R Z4767 u14 14) u78 78),(R u23 Z942 23),(R u23 Z942 23)⟩,⟨(R u107 Z1827 107),Z6102,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),Z6865,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3317,Z7432,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3324,Z7450,(R u1 Z8 1)⟩,⟨Z991,(R Z4792 u84 84),Z991,Z991⟩,⟨Z1847,Z6116,Z1847,Z1847⟩,⟨(R u113 Z2553 113),Z6874,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z162,Z3598,Z7613,Z162⟩,⟨Z1145,(R (R (R Z5073 u14 14) u78 78) u84 84),Z1145,Z1145⟩,⟨Z2041,Z6334,Z2041,Z2041⟩,⟨Z2745,(R (R Z6981 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R Z348 u79 79),Z3813,(R Z7784 u104 104),(R Z348 u79 79)⟩,⟨(R u90 Z1348 90),(R (R Z5191 u14 14) u78 78),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2232 107),Z6552,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2859,(R Z7179 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z565,(R (R Z4156 u14 14) u78 78),Z565,Z565⟩,⟨(R u23 Z1592 23),Z5807,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2356 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3067,(R (R (R (R Z7352 u16 16) u64 64) u89 89) u128 128),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3380,(R (R (R Z7478 u64 64) u104 104) u128 128),(R u65 Z30 65)⟩,⟨Z1007,(R (R (R Z4905 u14 14) u78 78) u84 84),Z1007,Z1007⟩,⟨Z1883,(R (R Z6166 u64 64) u128 128),Z1883,Z1883⟩,⟨(R u113 Z2612 113),Z6908,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3653,(R (R Z7651 u64 64) u128 128),(R Z191 u84 84)⟩,⟨(R u23 Z1162 23),(R (R Z5097 u14 14) u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2060,Z6386,Z2060,Z2060⟩,⟨Z2771,Z7018,Z2771,Z2771⟩⟩,⟨⟨(R Z377 u16 16),Z3849,(R Z7820 u104 104),(R Z377 u16 16)⟩,⟨(R u91 Z1403 91),(R Z5375 u84 84),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u43 Z2248 43),Z6592,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u49 Z2902 49),(R Z7293 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z612,(R (R Z4184 u14 14) u78 78),Z612,Z612⟩,⟨Z1656,Z5984,Z1656,Z1656⟩,⟨(R Z2457 u16 16),(R Z6777 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3105,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3462,Z7526,(R u65 Z64 65)⟩,⟨Z1101,(R Z4948 u84 84),Z1101,Z1101⟩,⟨Z1950,(R (R Z6232 u64 64) u128 128),Z1950,Z1950⟩,⟨Z2652,(R Z6930 u16 16),Z2652,Z2652⟩⟩,⟨⟨Z244,Z3696,(R (R Z7672 u64 64) u128 128),Z244⟩,⟨(R u23 Z1208 23),(R (R Z5159 u14 14) u78 78),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6450 u89 89),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2787,(R Z7056 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z403 u104 104),Z3878,(R (R Z7845 u64 64) u128 128),(R Z403 u104 104)⟩,⟨(R u91 Z1446 91),(R Z5410 u84 84),(R u91 Z1446 91),(R u91 Z1446 91)⟩,⟨(R u45 Z2299 45),(R (R Z6650 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2975,(R Z7310 u16 16),Z2975,Z2975⟩⟩,⟨⟨Z820,Z4576,Z820,Z820⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6022,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2500 49),Z6802,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3165,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3517,Z7571,(R u65 Z118 65)⟩,⟨Z1124,Z5040,Z1124,Z1124⟩,⟨Z1989,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1989,Z1989⟩,⟨Z2681,Z6962,Z2681,Z2681⟩⟩,⟨⟨(R Z294 u78 78),Z3760,(R Z7728 u89 89),(R Z294 u78 78)⟩,⟨Z1243,(R (R Z5175 u14 14) u78 78),Z1243,Z1243⟩,⟨Z2204,(R Z6496 u89 89),Z2204,Z2204⟩,⟨Z2834,(R (R Z7117 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u90 Z488 90),Z4115,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R (R Z1540 u14 14) u26 26) u29 29),Z5766,(R (R (R Z1540 u14 14) u26 26) u29 29),(R (R (R Z1540 u14 14) u26 26) u29 29)⟩,⟨(R u109 Z2320 109),Z6692,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3002 43),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1775,Z6068,Z1775,Z1775⟩,⟨(R u113 Z2521 113),Z6826,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3211,Z7418,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3328,(R Z7455 u104 104),(R u1 Z18 1)⟩,⟨Z995,Z4866,Z995,Z995⟩,⟨Z1856,(R Z6128 u89 89),Z1856,Z1856⟩,⟨(R u113 Z2557 113),Z6878,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z166,Z3614,(R Z7620 u104 104),Z166⟩,⟨(R u23 Z1150 23),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z2047 u104 104),Z6342,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2751,Z6997,Z2751,Z2751⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3823,(R (R Z7790 u64 64) u128 128),(R (R Z352 u79 79) u87 87)⟩,⟨(R u90 Z1352 90),(R (R Z5201 u79 79) u84 84),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2236 107),Z6560,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2865 u64 64),(R Z7186 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4166 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 (R u91 Z1611 91) 93),Z5838,(R u93 (R u91 Z1611 91) 93),(R u93 (R u91 Z1611 91) 93)⟩,⟨(R u109 Z2361 109),(R Z6748 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3077 u64 64),(R Z7357 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3399,(R (R Z7482 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1042,(R (R Z4913 u14 14) u78 78),Z1042,Z1042⟩,⟨(R Z1888 u104 104),Z6184,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u113 Z2617 113),(R Z6918 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3660,Z7655,(R u1 Z195 1)⟩,⟨(R u23 Z1167 23),(R (R Z5101 u14 14) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2064,(R (R Z6398 u64 64) u128 128),Z2064,Z2064⟩,⟨Z2775,(R Z7024 u104 104),Z2775,Z2775⟩⟩,⟨⟨Z381,Z3860,(R (R Z7826 u64 64) u128 128),Z381⟩,⟨(R u91 (R Z1409 u89 89) 91),(R Z5379 u84 84),(R u91 (R Z1409 u89 89) 91),(R u91 (R Z1409 u89 89) 91)⟩,⟨(R u43 Z2252 43),(R (R Z6599 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2947,(R Z7298 u16 16),Z2947,Z2947⟩⟩,⟨⟨Z616,(R (R Z4188 u14 14) u78 78),Z616,Z616⟩,⟨Z1663,Z5992,Z1663,Z1663⟩,⟨Z2474,Z6781,Z2474,Z2474⟩,⟨(R u45 Z3117 45),(R Z7381 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3467,(R (R Z7538 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1105,Z4961,Z1105,Z1105⟩,⟨Z1959,(R Z6244 u16 16),Z1959,Z1959⟩,⟨Z2660,Z6936,Z2660,Z2660⟩⟩,⟨⟨(R Z269 u14 14),Z3712,(R Z7676 u104 104),(R Z269 u14 14)⟩,⟨Z1212,(R (R Z5163 u14 14) u78 78),Z1212,Z1212⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6458,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u23 Z2796 23),(R Z7065 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u1 Z411 1),Z3882,(R (R Z7852 u64 64) u128 128),(R u1 Z411 1)⟩,⟨(R u90 Z1455 90),(R Z5414 u84 84),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2307 45),(R Z6660 u104 104),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u90 Z2982 90),(R Z7316 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R Z824 u78 78) u79 79),Z4608,(R (R Z824 u78 78) u79 79),(R (R Z824 u78 78) u79 79)⟩,⟨Z1749,Z6034,Z1749,Z1749⟩,⟨(R u113 Z2508 113),Z6809,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3181 u64 64),Z7399,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,Z7575,(R u65 Z128 65)⟩,⟨Z1128,(R (R (R (R Z5057 u14 14) u78 78) u79 79) u84 84),Z1128,Z1128⟩,⟨(R Z1993 u104 104),Z6302,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u113 Z2708 113),Z6967,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3764,Z7750,(R Z298 u78 78)⟩,⟨(R (R Z1250 u84 84) u87 87),(R (R Z5179 u14 14) u78 78),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R u43 Z2213 43),(R Z6516 u89 89),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2838 u87 87),(R Z7160 u104 104),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z500,(R (R (R Z4125 u14 14) u78 78) u84 84),Z500,Z500⟩,⟨(R u93 Z1547 93),Z5774,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2324 109),(R (R Z6700 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3016 43),(R Z7335 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z906,(R (R Z4760 u14 14) u78 78),Z906,Z906⟩,⟨Z1781,Z6086,Z1781,Z1781⟩,⟨(R u49 Z2525 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3236 u64 64),Z7425,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R (R Z7460 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z999,Z4876,Z999,Z999⟩,⟨Z1862,Z6136,Z1862,Z1862⟩,⟨(R u49 Z2576 49),(R Z6885 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z176,Z3619,(R (R Z7626 u64 64) u128 128),Z176⟩,⟨(R u23 Z1154 23),(R (R (R Z5085 u14 14) u78 78) u84 84),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2052,Z6356,Z2052,Z2052⟩,⟨Z2757,Z7004,Z2757,Z2757⟩⟩,⟨⟨Z357,Z3829,(R (R Z7796 u64 64) u128 128),Z357⟩,⟨(R u90 (R Z1356 u89 89) 90),(R Z5269 u79 79),(R u90 (R Z1356 u89 89) 90),(R u90 (R Z1356 u89 89) 90)⟩,⟨(R u107 Z2240 107),Z6570,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2873,Z7229,Z2873,Z2873⟩⟩,⟨⟨Z599,(R (R Z4174 u14 14) u78 78),Z599,Z599⟩,⟨Z1630,Z5958,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6766 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3093,(R (R (R Z7361 u16 16) u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3418,(R (R Z7488 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),(R (R Z4917 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1924 109),Z6198,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2642,(R Z6922 u16 16),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z221 65),Z3680,(R (R Z7659 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R u23 Z1173 23),(R (R Z5151 u14 14) u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2068,Z6416,Z2068,Z2068⟩,⟨Z2779,(R (R Z7030 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z387,Z3864,(R Z7834 u104 104),Z387⟩,⟨Z1430,(R Z5385 u84 84),Z1430,Z1430⟩,⟨(R u107 Z2272 107),Z6620,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2958,(R Z7302 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u45 Z633 45),(R Z4312 u84 84),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1673 u128 128),Z6002,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R (R Z2485 u104 104) u128 128),Z6789,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨(R u109 Z3139 109),(R (R Z7386 u16 16) u104 104),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z87,Z3493,(R (R (R Z7556 u64 64) u104 104) u128 128),Z87⟩,⟨Z1109,Z5020,Z1109,Z1109⟩,⟨Z1967,(R Z6258 u16 16),Z1967,Z1967⟩,⟨Z2668,Z6941,Z2668,Z2668⟩⟩,⟨⟨(R Z273 u14 14),Z3719,(R (R Z7681 u64 64) u128 128),(R Z273 u14 14)⟩,⟨Z1216,(R (R Z5167 u14 14) u78 78),Z1216,Z1216⟩,⟨Z2176,Z6476,Z2176,Z2176⟩,⟨(R u23 Z2807 23),Z7078,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z455 u89 89),Z3886,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u93 Z1507 93),Z5482,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2311 45),Z6674,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u90 Z2987 90),(R (R Z7321 u16 16) u89 89),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z828 u79 79),Z4648,(R Z828 u79 79),(R Z828 u79 79)⟩,⟨Z1756,Z6044,Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6814,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3201,Z7406,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z149,Z3547,Z7593,Z149⟩,⟨Z1134,(R (R (R Z5065 u14 14) u78 78) u79 79),Z1134,Z1134⟩,⟨Z2006,Z6312,Z2006,Z2006⟩,⟨(R u113 Z2718 113),Z6973,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z309,Z3773,(R (R Z7762 u64 64) u128 128),Z309⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R Z5183 u14 14) u78 78),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2223 43),(R (R (R Z6530 u64 64) u89 89) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2843,(R (R Z7171 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z512,(R (R Z4130 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1554 93),Z5787,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2328 109),(R (R Z6710 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 (R u91 Z3035 91) 107),(R Z7339 u16 16),(R u107 (R u91 Z3035 91) 107),(R u107 (R u91 Z3035 91) 107)⟩⟩,⟨⟨(R u90 Z927 90),(R (R Z4764 u14 14) u78 78),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u107 Z1815 107),Z6094,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3260 u128 128),Z7429,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R (R Z7473 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1003,Z4885,Z1003,Z1003⟩,⟨Z1873,Z6154,Z1873,Z1873⟩,⟨(R u113 Z2602 113),(R Z6901 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z185,Z3635,(R (R Z7637 u89 89) u104 104),Z185⟩,⟨(R u23 Z1158 23),(R (R Z5093 u14 14) u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2056,Z6366,Z2056,Z2056⟩,⟨Z2764,(R (R Z7008 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z365,Z3843,(R (R Z7811 u64 64) u128 128),Z365⟩,⟨(R u91 Z1391 91),(R Z5295 u79 79),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u43 Z2244 43),Z6584,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R Z7264 u64 64) u128 128),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z606,(R (R Z4179 u14 14) u78 78),Z606,Z606⟩,⟨(R (R Z1650 u16 16) u64 64),Z5970,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6770 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3101 u128 128),(R Z7366 u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,(R Z7506 u104 104),(R u1 Z44 1)⟩,⟨Z1097,(R Z4930 u79 79),Z1097,Z1097⟩,⟨Z1939,Z6220,Z1939,Z1939⟩,⟨Z2648,(R (R Z6926 u16 16) u104 104),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z232 65),Z3688,(R Z7667 u104 104),(R u65 Z232 65)⟩,⟨(R u23 Z1204 23),(R (R Z5155 u14 14) u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2072,Z6440,Z2072,Z2072⟩,⟨Z2783,(R (R Z7035 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z396,Z3874,(R (R (R Z7839 u64 64) u104 104) u128 128),Z396⟩,⟨(R u91 (R u90 Z1440 90) 91),(R Z5404 u84 84),(R u91 (R u90 Z1440 90) 91),(R u91 (R u90 Z1440 90) 91)⟩,⟨(R u107 Z2276 107),Z6638,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z2970 u26 26),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z746 u16 16),Z4558,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6014,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2492 49),Z6794,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7390 u16 16),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,(R (R Z7563 u64 64) u128 128),(R u1 Z101 1)⟩,⟨Z1113,Z5028,Z1113,Z1113⟩,⟨Z1979,(R Z6278 u16 16),Z1979,Z1979⟩,⟨(R Z2677 u84 84),Z6954,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z285,Z3738,(R (R Z7686 u64 64) u128 128),Z285⟩,⟨Z1221,(R (R Z5171 u14 14) u78 78),Z1221,Z1221⟩,⟨Z2196,Z6486,Z2196,Z2196⟩,⟨Z2819,Z7110,Z2819,Z2819⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4050 u14 14) u78 78),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u93 Z1516 93),Z5753,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2315 109),Z6682,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u90 Z2991 90),(R (R Z7326 u16 16) u104 104),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4720,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1771,Z6056,Z1771,Z1771⟩,⟨(R u113 Z2516 113),Z6822,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3207 u128 128),Z7411,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z3557,Z7601,Z158⟩,⟨Z1139,(R (R (R Z5069 u14 14) u78 78) u79 79),Z1139,Z1139⟩,⟨Z2021,Z6322,Z2021,Z2021⟩,⟨(R u113 Z2726 113),Z6977,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3795,Z7778,(R u23 Z320 23)⟩,⟨(R u90 Z1344 90),(R (R Z5187 u14 14) u78 78),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u107 Z2227 107),Z6538,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2850,(R Z7175 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4151 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1572,Z5792,Z1572,Z1572⟩,⟨(R u45 Z2332 45),Z6724,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R Z7343 u16 16) u89 89),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R Z960 u27 27),(R (R Z4768 u79 79) u84 84),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u107 Z1828 107),(R Z6108 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2549 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3318,(R (R Z7433 u64 64) u128 128),Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40442 ok40442)
