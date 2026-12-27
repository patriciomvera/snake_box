import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s32626 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 11006804004) (lf 57349)) (node (lf 106113677910169) (lf 9298023783451228373008) (lf 106113677910169) (lf 106113677910169)) (node (lf 1026937276964864197) (lf 116560447045686) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 876647) (lf 950340894765252622) (lf 876647) (lf 876647))) (node (node (lf 92918464454789) (lf 3244337) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447402121) (lf 7822239225953552613400) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947084) (lf 9297978767246163886132) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835670185) (lf 1062965521677123622) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 26939175854089) (lf 3473761) (lf 26939175854089) (lf 26939175854089)) (node (lf 1080969475564830864) (lf 8264952079822667284510) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 123709085556937) (lf 9372080996614564446262) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788374758) (lf 1044957723055947856) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 954862087250813074) (lf 7084261372214724771856) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737953542185) (lf 116559507521576) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007709) (lf 9372081002112122585152) (lf 1007709) (lf 1007709)) (node (lf 17114800375) (lf 801722105317441556) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 4630585349) (lf 3293455) (lf 11811618864) (lf 4630585349)) (node (lf 1315106070263562277) (lf 9298275985030361579536) (lf 1315106070263562277) (lf 1315106070263562277)) (node (lf 1035941177416278150) (lf 109964048269376) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315693637) (lf 950357387842568212) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885804043) (lf 3350935) (lf 2885804043) (lf 2885804043)) (node (lf 15771984011) (lf 9298023787849274884120) (lf 15771984011) (lf 15771984011)) (node (lf 61028331806735) (lf 7527172400960118521908) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846266603) (lf 122607358115888) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520417992841) (lf 3244397) (lf 88520417992841) (lf 88520417992841)) (node (lf 31339638579237) (lf 105563719991326) (lf 31339638579237) (lf 31339638579237)) (node (lf 696403) (lf 116561923440716) (lf 696403) (lf 696403)) (node (lf 13577312605488510992464) (lf 15973736558) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671546515) (lf 8264898028930557345808) (lf 10671546515) (lf 10671546515)) (node (lf 16980091061) (lf 9371765736944066543656) (lf 16980091061) (lf 16980091061)) (node (lf 2056415) (lf 9298276018015710412876) (lf 2056415) (lf 2056415)) (node (lf 13872496542763149099064) (lf 11812470832) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 13221798021) (lf 3522841) (lf 104466221613112) (lf 13221798021)) (node (lf 127005875314855) (lf 6715371531134182948888) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614661) (lf 131955086458956) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798631) (lf 122608298491966) (lf 7986798631) (lf 7986798631))) (node (node (lf 5167521805) (lf 3408201) (lf 5167521805) (lf 5167521805)) (node (lf 15906349233) (lf 9298275989428408090648) (lf 15906349233) (lf 15906349233)) (node (lf 8781650092566125265038) (lf 9372026952319524274228) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788193594314408036) (lf 1062965522482430002) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7674566190327676371080) (lf 3473785) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 103366241173668) (lf 9371810767442782191646) (lf 103366241173668) (lf 103366241173668)) (node (lf 974937) (lf 136354475212896) (lf 974937) (lf 974937)) (node (lf 1085498367650955440) (lf 936852085713534984) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 88520954912905) (lf 6715425569931664982032) (lf 88520954912905) (lf 88520954912905)) (node (lf 139650863194270) (lf 7600959370658021179432) (lf 139650863194270) (lf 139650863194270)) (node (lf 761941) (lf 1004384089891045384) (lf 761941) (lf 761941)) (node (lf 2072701) (lf 1062977066146562152) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1122313) (lf 3260709) (lf 15839232108) (lf 1122313)) (node (lf 57727112241161) (lf 131951596797976) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893214411) (lf 138553498501216) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205487820840) (lf 950373881590972452) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 113809185431691) (lf 3473749) (lf 113809185431691) (lf 113809185431691)) (node (lf 62126769446929) (lf 105563719991326) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192781) (lf 8855337975369133785142) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980484301) (lf 122609506680912) (lf 16980484301) (lf 16980484301))) (node (node (lf 1677893637) (lf 3473791) (lf 1677893637) (lf 1677893637)) (node (lf 855784546461073558) (lf 9150539910550412492830) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023623) (lf 7822338327135587500096) (lf 2023623) (lf 2023623)) (node (lf 66528305913909) (lf 9396191244) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 156136825372684) (lf 9371765723749927010320) (lf 156136825372684) (lf 156136825372684)) (node (lf 106115624304800) (lf 100067638165556) (lf 106115624304800) (lf 106115624304800)) (node (lf 2089183) (lf 1062972116733624328) (lf 2089183) (lf 2089183)) (node (lf 14093884496544365527102) (lf 7674638258362913259556) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 96768163708966) (lf 155659)) (node (lf 123708011454623) (lf 8855337954478412857360) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026937276964839556) (lf 138550679928886) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1892581) (lf 1004399483456716814) (lf 1892581) (lf 1892581))) (node (node (lf 92919001391241) (lf 3195187) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104984289417) (lf 105563317338136) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886871749) (lf 112162266251316) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150634525732254580904) (lf 1004399485335765034) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 44531361882121) (lf 3162467) (lf 44531361882121) (lf 44531361882121)) (node (lf 1378164161762459699) (lf 9371756724247253647390) (lf 1378164161762459699) (lf 1378164161762459699)) (node (lf 123709085556881) (lf 116561118134336) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144045712696983758) (lf 1062977070374420584) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1677910035) (lf 8264852992934283558928) (lf 1677910035) (lf 1677910035)) (node (lf 66524279119913) (lf 138549740404776) (lf 66524279119913) (lf 66524279119913)) (node (lf 1007699) (lf 9371864833728054919240) (lf 1007699) (lf 1007699)) (node (lf 16577880247) (lf 12617678868) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483200005) (lf 3457297) (lf 7231979457584931782704) (lf 2483200005)) (node (lf 12148088997) (lf 6641539518842936737816) (lf 12148088997) (lf 12148088997)) (node (lf 57729259986953) (lf 123158187999296) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 1044951121959649300) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 3473729) (lf 11476770955) (lf 11476770955)) (node (lf 11879669901) (lf 9298059816646293913624) (lf 11879669901) (lf 11879669901)) (node (lf 100949364644900102929432590) (lf 7600977391653600460852) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 950373882396278832) (lf 16040943819) (lf 16040943819))) (node (node (lf 114909770817679) (lf 3285391) (lf 114909770817679) (lf 114909770817679)) (node (lf 64324987412517) (lf 116558836432926) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728659) (lf 138552156323916) (lf 1728659) (lf 1728659)) (node (lf 132507192107217) (lf 846754804398145544) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12282159239) (lf 9371702673355143708688) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956087) (lf 123156577386536) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728667) (lf 9298239990318203011150) (lf 1728667) (lf 1728667)) (node (lf 16712122600) (lf 104464342564920) (lf 16712122600) (lf 16712122600)))) (node (node (node (lf 2617319431) (lf 3473693) (lf 1062953972912341048) (lf 2617319431)) (node (lf 1035927981128999046) (lf 8264898033328603856920) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 114912455598217) (lf 116562057658446) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 129757338665068) (lf 15638257863) (lf 15638257863))) (node (node (lf 112709673787531) (lf 3375437) (lf 112709673787531) (lf 112709673787531)) (node (lf 15906152589) (lf 6715371534432717832222) (lf 15906152589) (lf 15906152589)) (node (lf 53331750412365) (lf 112162400469046) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057873101) (lf 122608297689144) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 9150485867354883948574) (lf 1499191) (lf 1499191)) (node (lf 679959) (lf 138554572243056) (lf 679959) (lf 679959)) (node (lf 16577880243) (lf 114358336749576) (lf 16577880243) (lf 16577880243))) (node (node (lf 87971199107208) (lf 7600869285471334072336) (lf 87971199107208) (lf 87971199107208)) (node (lf 35738356228145) (lf 9371846801737359360040) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305045) (lf 1004393985495842824) (lf 15101305045) (lf 15101305045)) (node (lf 1711436586065690716) (lf 1071986464424575084) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 40134926016521) (lf 3211559) (lf 107764890763326) (lf 40134926016521)) (node (lf 31338833158153) (lf 6715425574329711493144) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893197963) (lf 139654083887216) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803303) (lf 1071972720797663268) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113810124955787) (lf 3408215) (lf 113810124955787) (lf 113810124955787)) (node (lf 1369155863667154960) (lf 116558836432926) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 53331750363153) (lf 8855355989767643299894) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574799) (lf 130856850522222) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3556941829) (lf 6198790635077291409424) (lf 3556941829) (lf 3556941829)) (node (lf 1107989974220062870) (lf 9150666011339979096094) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288981) (lf 7822347334334842257472) (lf 6510288981) (lf 6510288981)) (node (lf 112434676557187077582389300) (lf 9529917454) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10551960965571011592206) (lf 113259361976336) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 112162266251316) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 1004380791624548364) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310388927) (lf 801730901410463780) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 11140530214) (lf 1204357)) (node (lf 123708011454609) (lf 8855355968876922372112) (lf 123708011454609) (lf 123708011454609)) (node (lf 4899528711) (lf 1671244) (lf 4899528711) (lf 4899528711)) (node (lf 1990887) (lf 1044957718626762766) (lf 1990887) (lf 1990887))) (node (node (lf 6198790635083801870468) (lf 3522869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044928033423917192) (lf 116558433779736) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886822541) (lf 136351522422836) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 1004417077522071594) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389073414974177288) (lf 3342691) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 133602945179827) (lf 7527091324072197799966) (lf 133602945179827) (lf 133602945179827)) (node (lf 132505178546321) (lf 138551351017536) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946225) (lf 127558315049064) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080563219) (lf 9371657637358869921808) (lf 2080563219) (lf 2080563219)) (node (lf 66524816023577) (lf 8264952085320225423400) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007643) (lf 9150666034429723279432) (lf 1007643) (lf 1007643)) (node (lf 2039929) (lf 130851816718356) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10000343173) (lf 3195157) (lf 1044931878358679600) (lf 10000343173)) (node (lf 15369412773) (lf 7526983234382605828120) (lf 15369412773) (lf 15369412773)) (node (lf 57729259970569) (lf 139650862661696) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 116008409792532) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 3178821) (lf 13624270987) (lf 13624270987)) (node (lf 15906201765) (lf 9371864807339775852568) (lf 15906201765) (lf 15906201765)) (node (lf 131405666967751) (lf 9150512901047276126260) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023324234301610) (lf 1062972119417978928) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697043081) (lf 3482023) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325255864341) (lf 138549069316126) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762089264516544363790356) (lf 131955220676686) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507191877809) (lf 846767998537875464) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48932092846089) (lf 105562780467216) (lf 48932092846089) (lf 48932092846089)) (node (lf 1432213955031851062) (lf 139649252048936) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 9224371956932425629850) (lf 9150666041026793046100) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389615723) (lf 1310776) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 15570108472) (lf 9597689991)) (node (lf 31338833174565) (lf 98966247473176) (lf 31338833174565) (lf 31338833174565)) (node (lf 936859236700815496) (lf 139651802185806) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577781927) (lf 950350791846445092) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758472325) (lf 3359055) (lf 13758472325) (lf 13758472325)) (node (lf 1062946280492531852) (lf 7600815249972386922526) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 62127843434569) (lf 131953610063926) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091621) (lf 129756532932664) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 9150503881753393463326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974871) (lf 139654889193596) (lf 974871) (lf 974871)) (node (lf 66528306159701) (lf 81373255860236) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 221203) (lf 9371756716550672252944) (lf 221203) (lf 221203)) (node (lf 1441187619047669808) (lf 9371864816135868874792) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353237) (lf 74772361183240) (lf 16980353237) (lf 16980353237)) (node (lf 139105000063164) (lf 6494001601647080685604) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 79791760605869319544422404) (lf 3162411) (lf 13154287684) (lf 79791760605869319544422404)) (node (lf 57728186064937) (lf 8264952076524132401176) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928551710733) (lf 100067638165556) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803301) (lf 950357389050527782) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 927820697673220230) (lf 3539287) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11879653521) (lf 138549069316126) (lf 11879653521) (lf 11879653521)) (node (lf 123709085573325) (lf 9298086854736732602422) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503521126143666995278) (lf 1827004) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 99516071190675) (lf 83572547584016) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772813337) (lf 9372062969021915398174) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 9150539929242110165056) (lf 6510288969) (lf 6510288969)) (node (lf 8523817079) (lf 10738630676) (lf 8523817079) (lf 8523817079))) (node (node (lf 88521357615247) (lf 136349106503696) (lf 88521357615247) (lf 88521357615247)) (node (lf 11953940565910847266820) (lf 131953475846196) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 123709958095056) (lf 1004399483322499084) (lf 123709958095056) (lf 123709958095056)) (node (lf 1148553160883421374) (lf 1044925280483213348) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 80273610948740) (lf 3195149) (lf 8560226090190170095654) (lf 80273610948740)) (node (lf 1008911880453079184) (lf 9298113855443775946768) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503794375) (lf 1966192) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 14966439950) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793767399556) (lf 3227961) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 19998793738) (lf 138548666662936) (lf 19998793738) (lf 19998793738)) (node (lf 8707854109071898132620) (lf 8855301945472603127860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8255299691) (lf 14161362986) (lf 8255299691) (lf 8255299691))) (node (node (lf 79724190736521) (lf 3309929) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089971177462849682) (lf 8855256897381701435422) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8855378520966094717072) (lf 131954818023496) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129722695761) (lf 15839420524) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893331) (lf 92368640737296) (lf 10268893331) (lf 10268893331)) (node (lf 94300641436780481642561560) (lf 7527091329569755938856) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1810635) (lf 8855365009061525962828) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466164280) (lf 11141382182) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 11074117765) (lf 3408153) (lf 12617924658) (lf 11074117765)) (node (lf 1324114369164148775) (lf 9150296712871999160344) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 99135754491495030974873608) (lf 139651399532616) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1892455) (lf 122606956314666) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3293509) (lf 1155085) (lf 1155085)) (node (lf 12685025445) (lf 9298167903037351002136) (lf 12685025445) (lf 12685025445)) (node (lf 131405532684431) (lf 9298167918430513791028) (lf 131405532684431) (lf 131405532684431)) (node (lf 68726792478797) (lf 14161412144) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 114909770817673) (lf 3375481) (lf 114909770817673) (lf 114909770817673)) (node (lf 103915996995749) (lf 7822284265248361283614) (lf 103915996995749) (lf 103915996995749)) (node (lf 990909030104334484) (lf 123159530176596) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1085498367919587536) (lf 103363220275208) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 84628054252196339615170568) (lf 131951059927056) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 140200551833759) (lf 8855301938875533361192) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389402717) (lf 9298276037806919712880) (lf 8389402717) (lf 8389402717)) (node (lf 16980599027) (lf 1540256) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11208351879) (lf 3522847) (lf 12752224318) (lf 11208351879)) (node (lf 26940786663433) (lf 109961363914776) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 138552693194836) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 122606552809508) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43432789794823) (lf 3539279) (lf 43432789794823) (lf 43432789794823)) (node (lf 1450033) (lf 9371702681051725103134) (lf 1450033) (lf 1450033)) (node (lf 62127843434513) (lf 7527136373262611120182) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980517101) (lf 1826872) (lf 16980517101) (lf 16980517101))) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 9150512888952648220702) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728663) (lf 8855337980866691924032) (lf 1728663) (lf 1728663)) (node (lf 68727597867093) (lf 9395699724) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86871821664394) (lf 7527091316375616405520) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115691323553) (lf 9371954888128416448552) (lf 106115691323553) (lf 106115691323553)) (node (lf 1040479) (lf 122608164077576) (lf 1040479) (lf 1040479)) (node (lf 139104060407996) (lf 8560036937906308562980) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 110510650499207) (lf 3309867) (lf 110510650499207) (lf 110510650499207)) (node (lf 92919941079177) (lf 100065759117336) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 7822239241346715402292) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899561) (lf 1004407181648838694) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 7379508364282998194206) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595529) (lf 9298167919530025418806) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735759) (lf 1044957722250641476) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117110136316053) (lf 86871082516496) (lf 117110136316053) (lf 117110136316053)) (node (lf 66524816023607) (lf 105564391079976) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973286937) (lf 9150666030031676768320) (lf 5973286937) (lf 5973286937)) (node (lf 7986896951) (lf 90169885884436) (lf 7986896951) (lf 7986896951))) (node (node (lf 8191210140627843104910) (lf 7527136352371890192400) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377215173) (lf 1490998) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709957996704) (lf 1062972117002059788) (lf 123709957996704) (lf 123709957996704)) (node (lf 3227907) (lf 104464611000356) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90117) (lf 3326211) (lf 792724797640802342) (lf 90117)) (node (lf 123705863954585) (lf 9371810759746200797200) (lf 123705863954585) (lf 123705863954585)) (node (lf 954875284611965060) (lf 123157516910646) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 942183) (lf 122606285078542) (lf 942183) (lf 942183))) (node (node (lf 110510650499205) (lf 3309873) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318121808009) (lf 8264961083723387158552) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939107644646129676) (lf 9371765743541136310324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579048063176) (lf 1062972118746890278) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 44531361898505) (lf 3490145) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466419) (lf 8855247890182446678046) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 109964048269376) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080995317913796814) (lf 1062972121565462608) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 954862087049461892) (lf 7379409277394614468624) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953542169) (lf 123156577386536) (lf 35737953542169) (lf 35737953542169)) (node (lf 761883) (lf 7600977402648716738632) (lf 761883) (lf 761883)) (node (lf 16712130791) (lf 81371645542420) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1409392645) (lf 3326223) (lf 936852088397889584) (lf 1409392645)) (node (lf 1315106069458231300) (lf 9372080975723843518480) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 1646665) (lf 112163071557696) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 116008409301012) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033287691) (lf 3375425) (lf 5033287691) (lf 5033287691)) (node (lf 15704875146) (lf 7527172385566955733016) (lf 15704875146) (lf 15704875146)) (node (lf 100949364644900102929465414) (lf 9150485879449511854132) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 1004407182319927344) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316511015049) (lf 3309933) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339638579221) (lf 109961766567966) (lf 31339638579221) (lf 31339638579221)) (node (lf 679955) (lf 123158993305676) (lf 679955) (lf 679955)) (node (lf 13577312605488242360368) (lf 1728628) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12282159251) (lf 8855193839290336739344) (lf 12282159251) (lf 12282159251)) (node (lf 138551351550132) (lf 105564391079976) (lf 138551351550132) (lf 138551351550132)) (node (lf 1826971) (lf 9372081008709192351820) (lf 1826971) (lf 1826971)) (node (lf 16712122600) (lf 1062947379332612146) (lf 16712122600) (lf 16712122600)))) (node (node (node (lf 7231862348606289805445) (lf 3375389) (lf 12617416760) (lf 7231862348606289805445)) (node (lf 100066833784966) (lf 92369177608216) (lf 100066833784966) (lf 100066833784966)) (node (lf 128106595147973) (lf 136353133035596) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 122608701145156) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167489029) (lf 3424585) (lf 5167489029) (lf 5167489029)) (node (lf 15906250893) (lf 9372080980121890029592) (lf 15906250893) (lf 15906250893)) (node (lf 8781650092016033906830) (lf 9298276004821570879540) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429734148749317144652) (lf 14161428530) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7674638247921714299016) (lf 3506553) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 103366241173652) (lf 7527172388865490616350) (lf 103366241173652) (lf 103366241173652)) (node (lf 729111) (lf 138553498501216) (lf 729111) (lf 729111)) (node (lf 1085497268139327664) (lf 12617580552) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 720660063086346376) (lf 98965710602256) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1144019871287656606) (lf 7822320299542938452008) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8389369933) (lf 122606285029384) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 1071984265401319528) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13745036271623) (lf 3309861) (lf 15973449838) (lf 13745036271623)) (node (lf 31339370061861) (lf 136349643374616) (lf 31339370061861) (lf 31339370061861)) (node (lf 15772262603) (lf 139653010145376) (lf 15772262603) (lf 15772262603)) (node (lf 108807456308923179341512744) (lf 1044951123033391140) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 87420906365063) (lf 3490133) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369129474381381648) (lf 109961766567966) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 53331750395921) (lf 9298059833138968330294) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368016167116) (lf 127557510332520) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3556974613) (lf 3506559) (lf 3556974613) (lf 3556974613)) (node (lf 1107989974220161190) (lf 9298113863140357341214) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1630359) (lf 8855355995265201438784) (lf 1630359) (lf 1630359)) (node (lf 68727329300565) (lf 10738581518) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1279072873453092876) (lf 105562780467216) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 869299194305052832) (lf 1474612) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1826975) (lf 1071979315988381704) (lf 1826975) (lf 1826975)) (node (lf 14093884494345342271550) (lf 8560081973902582349860) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1161938600137375748) (lf 3547567) (lf 103365233541158) (lf 1161938600137375748)) (node (lf 106113677861009) (lf 9298059812248247402512) (lf 106113677861009) (lf 106113677861009)) (node (lf 1630279) (lf 139650191573046) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 122608164126734) (lf 1925349) (lf 1925349))) (node (node (lf 110511187435657) (lf 3227955) (lf 110511187435657) (lf 110511187435657)) (node (lf 792726454291169416) (lf 109961363914776) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130306155323589) (lf 113261777895476) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579047833768) (lf 122608164356138) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 44533509398541) (lf 3195235) (lf 44533509398541) (lf 44533509398541)) (node (lf 11289920813158069854226) (lf 100066161770526) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 132505178579089) (lf 123158187999296) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974385) (lf 1071984268823871592) (lf 1974385) (lf 1974385))) (node (node (lf 2080579607) (lf 8855148803294062952464) (lf 2080579607) (lf 2080579607)) (node (lf 66524279119897) (lf 139649252048936) (lf 66524279119897) (lf 66524279119897)) (node (lf 679963) (lf 8855365006862502707272) (lf 679963) (lf 679963)) (node (lf 17114783975) (lf 7674728321559367811092) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630683653) (lf 3522833) (lf 104465416306736) (lf 4630683653)) (node (lf 11342749829) (lf 6715326495137909162008) (lf 11342749829) (lf 11342749829)) (node (lf 57729796874309) (lf 131954281152576) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 1044957719029415956) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624254603) (lf 3506497) (lf 13624254603) (lf 13624254603)) (node (lf 15906250923) (lf 9371846792941266337816) (lf 15906250923) (lf 15906250923)) (node (lf 100949364644899552838074382) (lf 9150503893848021368884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943787) (lf 1004417077924724784) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559503) (lf 3342703) (lf 114910844559503) (lf 114910844559503)) (node (lf 64324987412501) (lf 123155906297886) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 139651667968076) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 87970057486344) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1253401) (lf 98965710602256) (lf 1253401) (lf 1253401)) (node (lf 69823350956063) (lf 131952670539816) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 9372026966613175435342) (lf 2056395) (lf 2056395)) (node (lf 2040040) (lf 114359947362360) (lf 2040040) (lf 2040040)))) (node (node (node (lf 2617368583) (lf 3490077) (lf 12751192120) (lf 2617368583)) (node (lf 126456052375686) (lf 8855193843688383250456) (lf 126456052375686) (lf 126456052375686)) (node (lf 128106595131529) (lf 123159127523406) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 130856850292846) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731940485) (lf 3391821) (lf 9731940485) (lf 9731940485)) (node (lf 15906349197) (lf 92369580261406) (lf 15906349197) (lf 15906349197)) (node (lf 62127843434573) (lf 113261912113206) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177963) (lf 116011630624824) (lf 16175177963) (lf 16175177963))) (node (node (lf 3422724115) (lf 3375485) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930803) (lf 9298059819944828796958) (lf 34638441930803) (lf 34638441930803)) (node (lf 778263) (lf 139654083887216) (lf 778263) (lf 778263)) (node (lf 16846315699) (lf 130851011411976) (lf 16846315699) (lf 16846315699))) (node (node (lf 87971199090824) (lf 8855247882485865283600) (lf 87971199090824) (lf 87971199090824)) (node (lf 1441187619047669808) (lf 7822338313941447966760) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305037) (lf 1004396184519131144) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347548) (lf 129753110446188) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 40134926082057) (lf 3227943) (lf 114361960628286) (lf 40134926082057)) (node (lf 57728185999397) (lf 98966247473176) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053955576194228362) (lf 138555109113976) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 132506789404873) (lf 14161313828) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113810124955783) (lf 3424599) (lf 113810124955783) (lf 113810124955783)) (node (lf 11216124835161333628944) (lf 123155906297886) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 62127843385361) (lf 9298077847537477845046) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826438324303) (lf 1540179) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5704425477) (lf 83572547584016) (lf 5704425477) (lf 5704425477)) (node (lf 9076653868811560468630) (lf 9298239963929923944478) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 8855365002464456196160) (lf 5973385289) (lf 5973385289)) (node (lf 112434528969722038816768052) (lf 936852086116188174) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10551960982613777399830) (lf 116557896908816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 113261777895476) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348696) (lf 122606285062156) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1148555360443678942) (lf 97867541135396) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 882808892198256678) (lf 1138823)) (node (lf 864779649745617040) (lf 9298077826646756917264) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 6912860231) (lf 1687630) (lf 6912860231) (lf 6912860231)) (node (lf 1990891) (lf 1062972117136277518) (lf 1990891) (lf 1990891))) (node (node (lf 7379382255801213173892) (lf 3359031) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044931881915957384) (lf 123155503644696) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8707854109071898132676) (lf 138550545711156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8255283307) (lf 1044957720505810986) (lf 8255283307) (lf 8255283307))) (node (node (lf 10035389090457605750796) (lf 3178857) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133602945163411) (lf 7600878300367170224158) (lf 133602945163411) (lf 133602945163411)) (node (lf 132506252353681) (lf 139650862661696) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913489) (lf 15570985064) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3691175955) (lf 92368640737296) (lf 3691175955) (lf 3691175955)) (node (lf 66524279021593) (lf 9150395800859894513704) (lf 66524279021593) (lf 66524279021593)) (node (lf 104576584825608356753915930) (lf 9298239987019668127816) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528306077753) (lf 9933062164) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11074084997) (lf 3227925) (lf 127555160834096) (lf 11074084997)) (node (lf 1026919682362613892) (lf 7822131139562495524888) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 57729796874249) (lf 123158724870216) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 14161182740) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476885643) (lf 3195205) (lf 11476885643) (lf 11476885643)) (node (lf 12684976269) (lf 9150512885654113337368) (lf 12684976269) (lf 12684976269)) (node (lf 114912858267791) (lf 9298086853637220974644) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 1071979318672736304) (lf 1941613) (lf 1941613))) (node (node (lf 114909770817677) (lf 3178869) (lf 114909770817677) (lf 114909770817677)) (node (lf 64324987297813) (lf 139648580960286) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 136353267253326) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856721) (lf 91268592222216) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330428896601853558792) (lf 109960827043856) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115691372703) (lf 7527136365566029725736) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810525) (lf 9298239993616737894484) (lf 1810525) (lf 1810525)) (node (lf 8523833459) (lf 104466222415934) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 15838576696) (lf 11208302727)) (node (lf 22542605918217) (lf 100065759117336) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 123159530176596) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15503777959) (lf 1004393987374891044) (lf 15503777959) (lf 15503777959))) (node (node (lf 918813498284261508) (lf 3408207) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062952877965000844) (lf 7822176178857304195102) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 44535523123217) (lf 136351656640566) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057823949) (lf 129757338239032) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013707411) (lf 3473789) (lf 12013707411) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 9298077834343338311710) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038938879508502) (lf 7527172407557188288576) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306159669) (lf 10738565132) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 221195) (lf 100065222246416) (lf 221195) (lf 221195)) (node (lf 175926222979120) (lf 7822347321140702724136) (lf 175926222979120) (lf 175926222979120)) (node (lf 16980353229) (lf 116007603994632) (lf 16980353229) (lf 16980353229)) (node (lf 139104999932092) (lf 747687701855387684) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 79791760605869320014209030) (lf 3195179) (lf 127557308317776) (lf 79791760605869320014209030)) (node (lf 57727649128457) (lf 9150395792063801491480) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162629) (lf 7379517383576880857140) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 122606687027238) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 927828394321764490) (lf 3359067) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16174686377) (lf 139648580960286) (lf 16174686377) (lf 16174686377)) (node (lf 132505178595533) (lf 9371873831031705026614) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735787) (lf 1062972120357503038) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108257235091) (lf 9150269686876188377104) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524279136309) (lf 9372080983420424912926) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120967257) (lf 9298113881832055013440) (lf 8120967257) (lf 8120967257)) (node (lf 8121147495) (lf 6567779561946705330196) (lf 8121147495) (lf 8121147495))) (node (node (lf 105014166282383) (lf 138548129792016) (lf 105014166282383) (lf 105014166282383)) (node (lf 11953940565911115702276) (lf 136351522422836) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1013431976714698912) (lf 950363984375562252) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9408965512754617893054) (lf 90167738564644) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 872488965) (lf 3244301) (lf 12617859114) (lf 872488965)) (node (lf 1008911880453030032) (lf 8855446040869469945872) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490512007) (lf 2031736) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 950349691261059092) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 3277113) (lf 1138699) (lf 1138699)) (node (lf 19999309867) (lf 139648178307096) (lf 19999309867) (lf 19999309867)) (node (lf 8707854107422429315212) (lf 9150449850652492824628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960523) (lf 14966669354) (lf 7449960523) (lf 7449960523))) (node (node (lf 88520417992845) (lf 3342697) (lf 88520417992845) (lf 88520417992845)) (node (lf 133052988022930) (lf 9150404802561591132190) (lf 133052988022930) (lf 133052988022930)) (node (lf 8855446076609906966672) (lf 136352864600136) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129722695729) (lf 15839518828) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671562903) (lf 7084306408210998558736) (lf 10671562903) (lf 10671562903)) (node (lf 12953559221) (lf 7822239234749645635624) (lf 12953559221) (lf 12953559221)) (node (lf 2056413) (lf 9150539935839179931724) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466033208) (lf 1044931881311469616) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 104465550524466) (lf 13221601413)) (node (lf 1324114368224616454) (lf 9297870665461944008728) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 99135754527523827993837576) (lf 113263388508236) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449944167) (lf 122607358967856) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140957195) (lf 3342661) (lf 1140957195) (lf 1140957195)) (node (lf 11879620749) (lf 9371954879332323426328) (lf 11879620749) (lf 11879620749)) (node (lf 8781650092566125297862) (lf 9371954894725486215220) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930661) (lf 14966718512) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 114910844559497) (lf 3408249) (lf 114910844559497) (lf 114910844559497)) (node (lf 103915996995733) (lf 8855301933377975222302) (lf 103915996995733) (lf 103915996995733)) (node (lf 120960574963860) (lf 131955623329876) (lf 120960574963860) (lf 120960574963860)) (node (lf 1085498367919587504) (lf 1044909887320424456) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10330573028832560988168) (lf 136349106503696) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105565935550622) (lf 9150449844055423057960) (lf 105565935550622) (lf 105565935550622)) (node (lf 794717) (lf 1004379691844468744) (lf 794717) (lf 794717)) (node (lf 16980599019) (lf 12751994942) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355835527) (lf 3178789) (lf 13154877508) (lf 13355835527)) (node (lf 57727649128487) (lf 112160387203096) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302231115) (lf 139652204838996) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642281) (lf 116011094540324) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9961376916589078724614) (lf 3375445) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 35737416572945) (lf 98966650126366) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750395977) (lf 7600923349557583544374) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177933) (lf 122608298721342) (lf 16175177933) (lf 16175177933))) (node (node (lf 1677893651) (lf 3383707) (lf 1677893651) (lf 1677893651)) (node (lf 135802505322675) (lf 9298086841542593069086) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827015) (lf 9298059838636526469184) (lf 1827015) (lf 1827015)) (node (lf 68727597867061) (lf 936852085981970444) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 156132396138508) (lf 8264961079325340647440) (lf 156132396138508) (lf 156132396138508)) (node (lf 106115557105825) (lf 9298239969427482083368) (lf 106115557105825) (lf 106115557105825)) (node (lf 778271) (lf 1004417075240370184) (lf 778271) (lf 778271)) (node (lf 2089087) (lf 91270471270436) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92919001325703) (lf 3326251) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402149) (lf 7379517368183718068248) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947140) (lf 8264961099116549947444) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803273) (lf 1004410480183771174) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9346855575561) (lf 3375457) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751733905) (lf 7527082316872943042590) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912858284177) (lf 9371954895824997842998) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773485263) (lf 1071972722945146948) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117110136283269) (lf 6641539514444890226704) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772715033) (lf 109962437656616) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901657) (lf 9298239982621621616704) (lf 8120901657) (lf 8120901657)) (node (lf 8523800679) (lf 93468420816916) (lf 8523800679) (lf 8523800679))) (node (node (lf 8191210140627843072142) (lf 7600923328666862616592) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111478853765) (lf 105565330604086) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 1071979316256817164) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 114360215797796) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 7674638259462424887334) (lf 90119)) (node (lf 106113677910161) (lf 7527172381168909221904) (lf 106113677910161) (lf 106113677910161)) (node (lf 1026932878649892996) (lf 131953610063926) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 942187) (lf 950349690858405902) (lf 942187) (lf 942187))) (node (node (lf 92919001325701) (lf 3326257) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289445) (lf 9297978751853001097240) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114897932) (lf 105565196386356) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063144) (lf 116009617752102) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 44533509398543) (lf 3514795) (lf 44533509398543) (lf 44533509398543)) (node (lf 30240126951443) (lf 9150395795362336374814) (lf 30240126951443) (lf 30240126951443)) (node (lf 114912724066449) (lf 112163071557696) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144046262788374734) (lf 1071979320820219984) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 954862087250813060) (lf 7526983229984559317008) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 66524816023605) (lf 131952670539816) (lf 66524816023605) (lf 66524816023605)) (node (lf 778267) (lf 8855355999663247949896) (lf 778267) (lf 778267)) (node (lf 16712130743) (lf 9932570644) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2483134469) (lf 3375377) (lf 1062952877964492848) (lf 2483134469)) (node (lf 10773348927599102173188) (lf 6198817661073102192664) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 57729259987013) (lf 113262583201856) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 116011094409236) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3408193) (lf 9597722763) (lf 9597722763)) (node (lf 11879669925) (lf 8855337958876459368472) (lf 11879669925) (lf 11879669925)) (node (lf 100948774286038799349235726) (lf 9298059832039456702516) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726059) (lf 950367285326413872) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697059465) (lf 3342701) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864371) (lf 112160789856286) (lf 64325255864371) (lf 64325255864371)) (node (lf 1745107) (lf 131955086458956) (lf 1745107) (lf 1745107)) (node (lf 13577312604388730732592) (lf 846753704886501384) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671546503) (lf 9150341744470226436112) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 109962437656616) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 9298113889528636407886) (lf 1728715) (lf 1728715)) (node (lf 2040054) (lf 11946688562) (lf 2040054) (lf 2040054)))) (node (node (node (lf 1105927) (lf 3391773) (lf 1540152) (lf 1105927)) (node (lf 126456052383911) (lf 7527028270378879615000) (lf 126456052383911) (lf 126456052383911)) (node (lf 114912455614601) (lf 138552156323916) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 122609506451536) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797105876965343236) (lf 3457353) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12684927117) (lf 92369580261406) (lf 12684927117) (lf 12684927117)) (node (lf 1712209) (lf 105565330604086) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314358860) (lf 14161510456) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 7674638256168252850316) (lf 3539321) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 99517749035156) (lf 7822320294045380313118) (lf 99517749035156) (lf 99517749035156)) (node (lf 680007) (lf 139653010145376) (lf 680007) (lf 680007)) (node (lf 7852679219) (lf 104462731952136) (lf 7852679219) (lf 7852679219))) (node (node (lf 87971199107220) (lf 7379508356586416799760) (lf 87971199107220) (lf 87971199107220)) (node (lf 139650796011678) (lf 8855337967672552390696) (lf 139650796011678) (lf 139650796011678)) (node (lf 761933) (lf 950349690455752712) (lf 761933) (lf 761933)) (node (lf 1711436586065756268) (lf 127554087190632) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 22541666230281) (lf 3326245) (lf 1540212) (lf 22541666230281)) (node (lf 26940786647049) (lf 138548666662936) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980235) (lf 136355548954736) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487591464) (lf 1044957720103157796) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 113809185431687) (lf 3539285) (lf 113809185431687) (lf 113809185431687)) (node (lf 1369155863667154984) (lf 112160789856286) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62127843418129) (lf 9371846809433940754486) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 129757338894444) (lf 1957999) (lf 1957999))) (node (node (lf 5704458261) (lf 3539327) (lf 5704458261) (lf 5704458261)) (node (lf 1107989974220161174) (lf 9298167906335885885470) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023575) (lf 9298077853035035983936) (lf 2023575) (lf 2023575)) (node (lf 68727329300533) (lf 90169483231246) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 156136825323532) (lf 109960827043856) (lf 156136825323532) (lf 156136825323532)) (node (lf 106115624206496) (lf 105565196386356) (lf 106115624206496) (lf 106115624206496)) (node (lf 1843297) (lf 122604674252808) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 96768029491236) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1106053) (lf 3178761) (lf 936839987327336486) (lf 1106053)) (node (lf 123705863905425) (lf 9371846788543219826704) (lf 123705863905425) (lf 123705863905425)) (node (lf 5302198343) (lf 1572928) (lf 5302198343) (lf 5302198343)) (node (lf 1990885) (lf 1004410478573158414) (lf 1990885) (lf 1990885))) (node (node (lf 110512261177481) (lf 3277107) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044931881915957412) (lf 112160387203096) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912724033677) (lf 123157382692916) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052578913616040) (lf 1004407181917274154) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 44533509398537) (lf 3228003) (lf 44533509398537) (lf 44533509398537)) (node (lf 1378164161628233746) (lf 7084369466302363254814) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 132506252353737) (lf 131954281152576) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 1071984269629177960) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677910023) (lf 9150296708473952649232) (lf 1677910023) (lf 1677910023)) (node (lf 35737953443865) (lf 98967321215016) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007691) (lf 9150512912042392404040) (lf 1007691) (lf 1007691)) (node (lf 17114783927) (lf 8781587009179482718228) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630814725) (lf 3391763) (lf 8560226095687728234544) (lf 4630814725)) (node (lf 15369314469) (lf 86871619387416) (lf 15369314469) (lf 15369314469)) (node (lf 44535120437257) (lf 136352327729216) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 1062965520469164052) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403045515) (lf 3522881) (lf 10403045515) (lf 10403045515)) (node (lf 12684976293) (lf 9150503878454858579992) (lf 12684976293) (lf 12684976293)) (node (lf 131405666967755) (lf 9298077846437966217268) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250155) (lf 1044957720908464176) (lf 16846250155) (lf 16846250155))) (node (node (lf 88520417976457) (lf 3375473) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339638464533) (lf 131951999451166) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 116562057658446) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 846766899026231304) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 31337759301641) (lf 100065222246416) (lf 31337759301641) (lf 31337759301641)) (node (lf 69823216672799) (lf 136350717116456) (lf 69823216672799) (lf 69823216672799)) (node (lf 1663131) (lf 9298276019115222040654) (lf 1663131) (lf 1663131)) (node (lf 2056315) (lf 127554087092280) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617434119) (lf 3522845) (lf 1044949469739221048) (lf 2617434119)) (node (lf 1384489) (lf 9297915701458217795608) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 131955220676686) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 1728672) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787525) (lf 3457357) (lf 112709673787525) (lf 112709673787525)) (node (lf 846773498378748044) (lf 7379454321087469649950) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 44535523155985) (lf 116560447045686) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127639757) (lf 127557509644344) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 82814444134824463330082835) (lf 3391869) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772796967) (lf 9371846796239801221150) (lf 31339772796967) (lf 31339772796967)) (node (lf 974919) (lf 138555109113976) (lf 974919) (lf 974919)) (node (lf 1126035163082014898) (lf 9127755784) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1269787) (lf 9150395787665754980368) (lf 1269787) (lf 1269787)) (node (lf 175926223028280) (lf 8855355982071061905448) (lf 175926223028280) (lf 175926223028280)) (node (lf 16980386013) (lf 1004399483054063624) (lf 16980386013) (lf 16980386013)) (node (lf 1711436585663037532) (lf 15973220462) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 79790579942186610048679940) (lf 3309863) (lf 130854635290686) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 7527082313574408159256) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 139654620758136) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 14966620196) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 711647915559436422) (lf 3473751) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11216124835161333628944) (lf 131951999451166) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 62128917192721) (lf 9371864823832450269238) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438291535) (lf 1728700) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5704687637) (lf 6641512492847125954576) (lf 5704687637) (lf 5704687637)) (node (lf 35737953558581) (lf 9372026940224896368670) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901717) (lf 9298086860234290741312) (lf 8120901717) (lf 8120901717)) (node (lf 2023543) (lf 12617629710) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399822) (lf 123154966773776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412128261) (lf 116560312827956) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348688) (lf 1004393985764278284) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1148555360443547838) (lf 103365099323428) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 12617826342) (lf 1204359)) (node (lf 1008894837821472912) (lf 8855364976076177129488) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12027736546106405347334) (lf 1736788) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 133056612319460) (lf 1071972719321268238) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 7379454313395251101828) (lf 3424567) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044931881915941000) (lf 131951596797976) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8117504253868195217548) (lf 139650057355316) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742795) (lf 1062972119015325738) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035389090457605750792) (lf 3211625) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 100067639189650) (lf 7822239229252087496734) (lf 100067639189650) (lf 100067639189650)) (node (lf 8855446076609906966728) (lf 116561655005256) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856913457) (lf 1071986468652433516) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080563207) (lf 6641584550441164013584) (lf 2080563207) (lf 2080563207)) (node (lf 94300641436780481776877592) (lf 100066832859176) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 1827037) (lf 9372026963314640552008) (lf 1827037) (lf 1827037)) (node (lf 66528305946681) (lf 1062939682751217700) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 13221568645) (lf 3277077) (lf 97864319959090) (lf 13221568645)) (node (lf 1368103) (lf 8264852997332330070040) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 131954818023496) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 122606553661476) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624500363) (lf 3227973) (lf 13624500363) (lf 13624500363)) (node (lf 15906349227) (lf 9298113859841822457880) (lf 15906349227) (lf 15906349227)) (node (lf 131405666967695) (lf 8855392017465150701620) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930667) (lf 116010288840752) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 114910844559501) (lf 3277173) (lf 114910844559501) (lf 114910844559501)) (node (lf 11363716797751741530132) (lf 7379562407478526738462) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 102762974726246480931749908) (lf 138552290541646) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057856689) (lf 846773496096096264) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10330573011789929414664) (lf 116557896908816) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200686117047) (lf 7822284270745919422504) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 9372026969911710318676) (lf 6510321749) (lf 6510321749)) (node (lf 8523833451) (lf 130854501482606) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13355786375) (lf 3473695) (lf 15972810808) (lf 13355786375)) (node (lf 57727112241189) (lf 1245208) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044949476249747592) (lf 131955623329876) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1908841) (lf 1004399484933111844) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3440975) (lf 1171471) (lf 1171471)) (node (lf 1062952877562298508) (lf 8855193846986918133790) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 62128917192783) (lf 138550679928886) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177957) (lf 14160920632) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403111059) (lf 3506557) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407757334) (lf 9371864810638310735902) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728711) (lf 7600959383852160712768) (lf 1728711) (lf 1728711)) (node (lf 68727329415253) (lf 846773496364531724) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671579283) (lf 7084369458605781860368) (lf 10671579283) (lf 10671579283)) (node (lf 106115691421873) (lf 8855364989270316662824) (lf 106115691421873) (lf 106115691421873)) (node (lf 794719) (lf 122604673761288) (lf 794719) (lf 794719)) (node (lf 1139548160517701820) (lf 846768000416923684) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 79791760605869320014209028) (lf 3244331) (lf 15570206824) (lf 79791760605869320014209028)) (node (lf 57728185999369) (lf 9297969744653746339864) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388872717) (lf 7527091336166825705524) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 116011094556710) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 927828394321764486) (lf 3391835) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12953460881) (lf 6715425577628246376478) (lf 12953460881) (lf 12953460881)) (node (lf 114912858316945) (lf 9298113876334496874550) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735783) (lf 14966833214) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516071190661) (lf 9297843639466133225488) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558569) (lf 100066832859176) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288921) (lf 9371900858127027437632) (lf 6510288921) (lf 6510288921)) (node (lf 8121147447) (lf 738671706507608084) (lf 8121147447) (lf 8121147447))) (node (node (lf 8191075032088930599054) (lf 139647641436176) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747322053) (lf 138550545711156) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709958095008) (lf 1004407179904008204) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162371) (lf 11006312484) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1409359877) (lf 3293453) (lf 936845484885475376) (lf 1409359877)) (node (lf 1351717) (lf 9371954874934276915216) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 2064508) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 950350790772703252) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3162431) (lf 1006739467) (lf 1006739467)) (node (lf 163834346430474) (lf 7527136356769936703512) (lf 163834346430474) (lf 163834346430474)) (node (lf 8707854109071898083468) (lf 9298023803242437673012) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960491) (lf 950357389721616432) (lf 7449960491) (lf 7449960491))) (node (node (lf 97316511015053) (lf 3178861) (lf 97316511015053) (lf 97316511015053)) (node (lf 133053122240658) (lf 9297978755151535980574) (lf 133053122240658) (lf 133053122240658)) (node (lf 8855446076609906933904) (lf 138551887888456) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129722499121) (lf 130856044626030) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268893319) (lf 7527028265980833103888) (lf 10268893319) (lf 10268893319)) (node (lf 139101174472885) (lf 8264961092519480180776) (lf 139101174472885) (lf 139101174472885)) (node (lf 1810587) (lf 9298167931624653324364) (lf 1810587) (lf 1810587)) (node (lf 113643491687329514818043960) (lf 1062946279820984368) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 11074183301) (lf 3473689) (lf 114361155321906) (lf 11074183301)) (node (lf 10847144912192706764806) (lf 9371657641756916432920) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 99135754527527676485877768) (lf 116561923440716) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 14966587448) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167489035) (lf 3342663) (lf 5167489035) (lf 5167489035)) (node (lf 15906250917) (lf 9298239960631389061144) (lf 15906250917) (lf 15906250917)) (node (lf 8191291231262545068174) (lf 9150666023434607001652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722662989) (lf 116010422566962) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 114910844690577) (lf 3424633) (lf 114910844690577) (lf 114910844690577)) (node (lf 99517816152213) (lf 9150449838557864919070) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112082825364) (lf 136353669906516) (lf 117112082825364) (lf 117112082825364)) (node (lf 8892402629997261095088) (lf 1062924286098341896) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10330573028832560971784) (lf 138548129792016) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 139650863194294) (lf 9298023796645367906344) (lf 139650863194294) (lf 139650863194294)) (node (lf 6241820749) (lf 1004380791356112904) (lf 6241820749) (lf 6241820749)) (node (lf 17114816755) (lf 1044949473497514064) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 13960183888) (lf 11208417415)) (node (lf 31338833174537) (lf 113259898847256) (lf 31338833174537) (lf 31338833174537)) (node (lf 7181295691) (lf 131956428636256) (lf 7181295691) (lf 7181295691)) (node (lf 62129453998121) (lf 1004407181514620964) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9961593089371192508422) (lf 3391829) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62126769446953) (lf 100066161770526) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843418185) (lf 9298023804341949300790) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127590605) (lf 122608701374532) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3556941843) (lf 3408255) (lf 3556941843) (lf 3556941843)) (node (lf 105015642742935) (lf 9371873817837565493278) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023647) (lf 9371846814931498893376) (lf 2023647) (lf 2023647)) (node (lf 66528306045013) (lf 12617613324) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1279072873453092876) (lf 9150404794865009737744) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 869299194305052832) (lf 9298275998224501112872) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1843423) (lf 1044957718224109576) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529118) (lf 792723698129174564) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 110511187370119) (lf 3178801) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318121824393) (lf 7527091320773662916632) (lf 97318121824393) (lf 97318121824393)) (node (lf 100344237589254090412032012) (lf 8855256909476329340980) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803241) (lf 1004417077253636134) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 26939175854093) (lf 3408225) (lf 26939175854093) (lf 26939175854093)) (node (lf 132503030800529) (lf 7600869293167915466782) (lf 132503030800529) (lf 132503030800529)) (node (lf 132506252353743) (lf 9372026953419035902006) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773452495) (lf 1071979320014913604) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 810731505810817156) (lf 6715326490739862650896) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279136297) (lf 112161460944936) (lf 66524279136297) (lf 66524279136297)) (node (lf 761939) (lf 9298276011418640646208) (lf 761939) (lf 761939)) (node (lf 8523800631) (lf 96766955749396) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191210140077751713934) (lf 8265006115321614434320) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 112162400469046) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 122604942688268) (lf 876645) (lf 876645)) (node (lf 3260675) (lf 129753378816036) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 8560081975002093977638) (lf 155655)) (node (lf 123705863954577) (lf 7600959357463881646096) (lf 123705863954577) (lf 123705863954577)) (node (lf 1026937276696404100) (lf 136351656640566) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1594336947366314084) (lf 1004396184921784334) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 110511187370117) (lf 3162419) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447385737) (lf 9371765728147973521432) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082885) (lf 109963242962996) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855486620552901755048) (lf 14161330214) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 26939175837705) (lf 3539297) (lf 26939175837705) (lf 26939175837705)) (node (lf 1378131176279400466) (lf 9297969747952281223198) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 132506252353741) (lf 113262583201856) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788341966) (lf 14161674320) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1237015) (lf 7600770206279531741200) (lf 1237015) (lf 1237015)) (node (lf 31339638497305) (lf 136350717116456) (lf 31339638497305) (lf 31339638497305)) (node (lf 680011) (lf 9150503904843137646664) (lf 680011) (lf 680011)) (node (lf 17114783987) (lf 936852086518841364) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630618117) (lf 3408145) (lf 12617908272) (lf 4630618117)) (node (lf 1315106070263537668) (lf 86871619387416) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 40136939708425) (lf 116561118134336) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 950367283447365652) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403029131) (lf 3440961) (lf 10403029131) (lf 10403029131)) (node (lf 12685025451) (lf 9150485864056349065240) (lf 12685025451) (lf 12685025451)) (node (lf 100949364644900102929465358) (lf 9371846808334429126708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846282987) (lf 1004410480854859824) (lf 16846282987) (lf 16846282987))) (node (node (lf 97317584773263) (lf 3162479) (lf 97317584773263) (lf 97317584773263)) (node (lf 29140480991253) (lf 113260301500446) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990867) (lf 136353133035596) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 76974940848136) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282224791) (lf 9297915697060171284496) (lf 12282224791) (lf 12282224791)) (node (lf 35738356211743) (lf 112161460944936) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056403) (lf 9150666037728258162766) (lf 2056403) (lf 2056403)) (node (lf 16712122600) (lf 12617777208) (lf 16712122600) (lf 16712122600)))) (node (node (node (lf 1006706695) (lf 3440925) (lf 882809985133166648) (lf 1006706695)) (node (lf 126455112851590) (lf 7822176175558769311768) (lf 126455112851590) (lf 126455112851590)) (node (lf 128107132035269) (lf 139651667968076) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 127558315409512) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731940491) (lf 3342667) (lf 9731940491) (lf 9731940491)) (node (lf 15906349221) (lf 6641584558137745408030) (lf 15906349221) (lf 15906349221)) (node (lf 44535523156041) (lf 109963377180726) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091627) (lf 14966816824) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7674638256168252833928) (lf 3187075) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103366241058964) (lf 8855337962174994251806) (lf 103366241058964) (lf 103366241058964)) (node (lf 974931) (lf 136355548954736) (lf 974931) (lf 974931)) (node (lf 8255332403) (lf 107761266884616) (lf 8255332403) (lf 8255332403))) (node (node (lf 84122707067016) (lf 7527082309176361648144) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581121) (lf 9298059825442386935848) (lf 1581121) (lf 1581121)) (node (lf 1024093) (lf 1004392885984198664) (lf 1024093) (lf 1024093)) (node (lf 1711436586065756252) (lf 15570567272) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 40133852274697) (lf 3162407) (lf 7674728344649111994430) (lf 40133852274697)) (node (lf 57727649128485) (lf 139648178307096) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772278987) (lf 138554572243056) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205353373736) (lf 1062965521542905892) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 113810124972175) (lf 3359063) (lf 113810124972175) (lf 113810124972175)) (node (lf 1369155862660448272) (lf 113260301500446) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 62128917192777) (lf 8265060179407863906358) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574823) (lf 130856045215854) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46732801155093) (lf 5829855753602429288464) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107986125593821334) (lf 9371954882630858309662) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108007568218308758) (lf 9371864829330008408128) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 68727329169461) (lf 96766553096206) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302559) (lf 112159850332176) (lf 1302559) (lf 1302559)) (node (lf 106115489988768) (lf 109963242962996) (lf 106115489988768) (lf 106115489988768)) (node (lf 12986944728738600517712) (lf 14966390792) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204578889919) (lf 801730897383931940) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 1044926379994841126) (lf 1138821)) (node (lf 123708011454617) (lf 7600977371862391160848) (lf 123708011454617) (lf 123708011454617)) (node (lf 6912811079) (lf 1638472) (lf 6912811079) (lf 6912811079)) (node (lf 1925351) (lf 1004417075643023374) (lf 1925351) (lf 1925351))) (node (node (lf 110512261243017) (lf 3309875) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 113259898847256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306155323533) (lf 131953475846196) (lf 130306155323533) (lf 130306155323533)) (node (lf 1925227) (lf 1004410480452206634) (lf 1925227) (lf 1925227))) (node (node (lf 10035244958226898321416) (lf 3309923) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 100617462112403) (lf 7379517371482252951582) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709085524113) (lf 136352327729216) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946257) (lf 127557509742696) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3691192343) (lf 9297870661063897497616) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023593) (lf 7379508369780556333096) (lf 66524816023593) (lf 66524816023593)) (node (lf 614427) (lf 8855392028460266979400) (lf 614427) (lf 614427)) (node (lf 16577781943) (lf 129752305074196) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9463472261) (lf 3522835) (lf 114361021104176) (lf 9463472261)) (node (lf 12148056197) (lf 7379409281792660979736) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745221) (lf 138551351017536) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241445) (lf 1071972719723921428) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3547567) (lf 11476787339) (lf 11476787339)) (node (lf 11476967565) (lf 9298077831044803428376) (lf 11476967565) (lf 11476967565)) (node (lf 114912858300559) (lf 9371864822732938641460) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 1062965522348212272) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316510998665) (lf 3457393) (lf 97316510998665) (lf 97316510998665)) (node (lf 64325255864357) (lf 136350046027806) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 123159127523406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074417) (lf 90169080578056) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 31337759285257) (lf 1179664) (lf 31337759285257) (lf 31337759285257)) (node (lf 1432179870104207390) (lf 138549740404776) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 2056347) (lf 9298167936022699835476) (lf 2056347) (lf 2056347)) (node (lf 8523849851) (lf 10738368568) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4765048839) (lf 3359007) (lf 13959299128) (lf 4765048839)) (node (lf 26940786663461) (lf 9371702677753190219800) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044949476249747652) (lf 138552290541646) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911015) (lf 1826976) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758505101) (lf 3490125) (lf 13758505101) (lf 13758505101)) (node (lf 1062952877965000868) (lf 7527028273677414498334) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 53331750412361) (lf 123157516910646) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484331) (lf 127558314950712) (lf 16980484331) (lf 16980484331))) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930791) (lf 8855355976573503766558) (lf 34638441930791) (lf 34638441930791)) (node (lf 581655) (lf 139654620758136) (lf 581655) (lf 581655)) (node (lf 68727597867123) (lf 846754804666581004) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 253979) (lf 9297969740255699828752) (lf 253979) (lf 253979)) (node (lf 175926223028272) (lf 9298077839840896450600) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832804045) (lf 950357387037261832) (lf 14832804045) (lf 14832804045)) (node (lf 139105000063196) (lf 1310836) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 79791760605864921497911300) (lf 3326247) (lf 114362363281476) (lf 79791760605864921497911300)) (node (lf 31339370061833) (lf 7600869289869380583448) (lf 31339370061833) (lf 31339370061833)) (node (lf 42336231399437) (lf 139654889193596) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915945) (lf 1004399485067329574) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7600770206283894702214) (lf 3490135) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953460905) (lf 136350046027806) (lf 12953460905) (lf 12953460905)) (node (lf 114912858317001) (lf 7822347328837284118582) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503584177088541573222) (lf 1540191) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 83418980840614172431630340) (lf 6715299469142098378768) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813353) (lf 9298275992726942973982) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973385241) (lf 9371873836529263165504) (lf 5973385241) (lf 5973385241)) (node (lf 8121147507) (lf 855762002311102478) (lf 8121147507) (lf 8121147507))) (node (node (lf 10551960982613777367054) (lf 131951059927056) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11953940561512800755716) (lf 123157382692916) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1585320401457315920) (lf 1004396184787566604) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1148555359906676926) (lf 936838887815708708) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204363) (lf 3178765) (lf 104464745218086) (lf 1204363)) (node (lf 1008911880453079192) (lf 9150539902853831098384) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893181639) (lf 1835104) (lf 13893181639) (lf 13893181639)) (node (lf 7315726437) (lf 14161133582) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454317793767399558) (lf 3506487) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1400875) (lf 136349643374616) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 7822284277342989189172) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742763) (lf 122606955954218) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605734408) (lf 3228009) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133053122248883) (lf 8264961087021922041886) (lf 133053122248883) (lf 133053122248883)) (node (lf 8265082710607389065360) (lf 123158724870216) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856716849) (lf 129757338304620) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3691241495) (lf 6715371526736136437776) (lf 3691241495) (lf 3691241495)) (node (lf 94300641436780481776779288) (lf 7379517376979811090472) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1810643) (lf 9298276015816687157320) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164312) (lf 11007164452) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 10000375941) (lf 3375385) (lf 11945836594) (lf 10000375941)) (node (lf 1324087979945549830) (lf 8855148807692109463576) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 99135164195684672269221896) (lf 136352864600136) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1062977070777794724) (lf 122606687879206) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 7453250302387237781643) (lf 3260741) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906201741) (lf 9371900836136794882072) (lf 15906201741) (lf 15906201741)) (node (lf 113813078204559) (lf 9371900851529957670964) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722712141) (lf 122607358607408) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 97317584773257) (lf 3252619) (lf 97317584773257) (lf 97317584773257)) (node (lf 11363716797751741415444) (lf 7600923336363444011038) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 120960574963908) (lf 139651802185806) (lf 120960574963908) (lf 120960574963908)) (node (lf 132506789224625) (lf 96766150443016) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10330573028832560988180) (lf 123154966773776) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140200686117023) (lf 8265006128515753967656) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321741) (lf 9372081019704308629600) (lf 6510321741) (lf 6510321741)) (node (lf 17114833147) (lf 12617777268) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 950328) (lf 10134610055)) (node (lf 31339370061863) (lf 105563317338136) (lf 31339370061863) (lf 31339370061863)) (node (lf 1044949476249731208) (lf 136353669906516) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129454227529) (lf 116009483042852) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 43432789811215) (lf 3457359) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062952877964951692) (lf 9297915704756752678942) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 53331750412305) (lf 139650191573046) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104396091597) (lf 1728568) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 8855364983772758523934) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 8265042170506912530496) (lf 2023635) (lf 2023635)) (node (lf 68727329415221) (lf 96766418878476) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10671579275) (lf 7379517363785671557136) (lf 10671579275) (lf 10671579275)) (node (lf 106115691421857) (lf 8855446054063609479208) (lf 106115691421857) (lf 106115691421857)) (node (lf 778319) (lf 116011094310920) (lf 778319) (lf 778319)) (node (lf 1139548160517701820) (lf 7674593222366639472676) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 84122371432583) (lf 3260715) (lf 15838642284) (lf 84122371432583)) (node (lf 97318121824421) (lf 9371756720948718764056) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928820162573) (lf 7600878312461798129716) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899593) (lf 122608164323366) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 927828394254614662) (lf 3490139) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16174817457) (lf 98966650126366) (lf 16174817457) (lf 16174817457)) (node (lf 123709085573321) (lf 9371900852629469298742) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058063) (lf 1004417079266902084) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117108257235077) (lf 9371630615761105649680) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558553) (lf 1376296) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901705) (lf 8855446067257749012544) (lf 8120901705) (lf 8120901705)) (node (lf 8523800691) (lf 738671710534139924) (lf 8523800691) (lf 8523800691))) (node (node (lf 8191210140627843104918) (lf 7379562399781945344016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342661) (lf 139650057355316) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714698912) (lf 1044957718492545036) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3187075) (lf 12617809956) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 2483101701) (lf 3162383) (lf 1044931877552980016) (lf 2483101701)) (node (lf 1315079681179164676) (lf 9372026932528314974224) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 13893165191) (lf 2080894) (lf 13893165191) (lf 13893165191)) (node (lf 7852630117) (lf 950356288330924052) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3211583) (lf 2885787659) (lf 2885787659)) (node (lf 163834346430474) (lf 8855301930079440338968) (lf 163834346430474) (lf 163834346430474)) (node (lf 1695823) (lf 9371810779537410097204) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 1004400585250062384) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059469) (lf 3195245) (lf 114908697059469) (lf 114908697059469)) (node (lf 1482805) (lf 9371765731446508404766) (lf 1482805) (lf 1482805)) (node (lf 8855446076609772716176) (lf 139651399532616) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129454063665) (lf 15973638254) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282175639) (lf 7600815242275805528080) (lf 12282175639) (lf 12282175639)) (node (lf 16980123837) (lf 9297978760649094119464) (lf 16980123837) (lf 16980123837)) (node (lf 1827019) (lf 9371954907919625748556) (lf 1827019) (lf 1827019)) (node (lf 13872496543862660726840) (lf 1071953479075741744) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 13221666949) (lf 3490073) (lf 11946328114) (lf 13221666949)) (node (lf 100616656707719) (lf 92369177608216) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485861384) (lf 123158993305676) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 14966816928) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140957189) (lf 3375433) (lf 1140957189) (lf 1140957189)) (node (lf 12685025421) (lf 9372026936926361485336) (lf 12685025421) (lf 12685025421)) (node (lf 8781650092566125297806) (lf 9298239976024551850036) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930637) (lf 116011094655026) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6493974569610265067656) (lf 3449251) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 103915996881045) (lf 9298023791147809767454) (lf 103915996881045) (lf 103915996881045)) (node (lf 729159) (lf 139652204838996) (lf 729159) (lf 729159)) (node (lf 1085498367919390896) (lf 9127264264) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88520954929289) (lf 139647641436176) (lf 88520954929289) (lf 88520954929289)) (node (lf 1144019871287656606) (lf 7527172394363048755240) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8389369941) (lf 950340894362599432) (lf 8389369941) (lf 8389369941)) (node (lf 17114816747) (lf 1071971071261786192) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13356032135) (lf 3227941) (lf 15570796648) (lf 13356032135)) (node (lf 57728185999399) (lf 123155503644696) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328513094859710474) (lf 136354475212896) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 66527500509225) (lf 950367284521107492) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 87420906365067) (lf 3424597) (lf 87420906365067) (lf 87420906365067)) (node (lf 62125695639569) (lf 1294366) (lf 62125695639569) (lf 62125695639569)) (node (lf 44535388905489) (lf 7600959378354602573878) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980484325) (lf 116012436914256) (lf 16980484325) (lf 16980484325))) (node (node (lf 5704425491) (lf 3441023) (lf 5704425491) (lf 5704425491)) (node (lf 135802505322663) (lf 8855392005370522796062) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826967) (lf 7600977398250670227520) (lf 1826967) (lf 1826967)) (node (lf 66528306044981) (lf 114358605185036) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 156136825372692) (lf 9297978747454954586128) (lf 156136825372692) (lf 156136825372692)) (node (lf 106115624304816) (lf 9372080988917983051816) (lf 106115624304816) (lf 106115624304816)) (node (lf 1827023) (lf 1062965519663857672) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902398014) (lf 846773497975144484) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 84122371432581) (lf 3211569) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104984289447) (lf 7600878297068635340824) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344827885064449117683724) (lf 9150404814656219037748) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789159081) (lf 1044957720237375526) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 44531361898509) (lf 3440993) (lf 44531361898509) (lf 44531361898509)) (node (lf 132504104607889) (lf 7822230222052832739358) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085573265) (lf 9298276005921082507318) (lf 123709085573265) (lf 123709085573265)) (node (lf 9372026984762366017742) (lf 14161576004) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 954846693886673028) (lf 86871082516496) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524279136281) (lf 113260972589096) (lf 66524279136281) (lf 66524279136281)) (node (lf 761931) (lf 9372062987713613070400) (lf 761931) (lf 761931)) (node (lf 16712130803) (lf 801722101290909716) (lf 16712130803) (lf 16712130803))) (node (node (lf 88521357598865) (lf 8855301925681393827856) (lf 88521357598865) (lf 88521357598865)) (node (lf 117111747289221) (lf 113261912113206) (lf 117111747289221) (lf 117111747289221)) (node (lf 942181) (lf 14966423564) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 130852890460196) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p32626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1efc3de861490af215c8d783cea3c314942e7853aa3bf149429d51dd87ea14da8edc4f508c212528ecc1e1017204fa8ebc5250a6d47564828902a3a715d48d985eaa3a3077c8e7c845107147360e7818b229e07aa04cd099036d025e04b800d0131472e2e687d2a2db19c48b651138c8a18ac88951c98dca1c8a8e3c5430bd547160338436a38705948bac52122e9470637986f50c2946e62ec91b8a37f256c47d51778bb245da8dec5e3076646ee0d381f6a37317ac47d895b22ef213c4ac9176a32f17648cb51798b8e45e28cfc5dd233d46de0eb80df03e945f62b7852122f946d684191b3879a46c648191af920a22aa8bfc67b0f5123768bf88dca35b23ec8d5c95b12b146a62e986d70fa9469e2ec877d07521f7a8d2c8fb2105468e2ec877d075a1f7a8bcc3ab22f146862ba85eaa33f17242fa519d8fbe466e4ac895b2333228c1e651978b72454c8c0894d0a82253c47e85eaa32b1df41d49180a32717748b05191882e11528c7c94f129946364a888df0a65462e471890512aa1f1a8c4c43f230f23748c2c94f1181237e49f88dea307170429085690a6642e484151818bb21ebc8a987df129a45fe4a7895ca2fb14cc0db917b91ba253c41c51798bb21ebc8a9894d129e21444ae917783d615443ef51758a6645ce46f893f108e077a8b8c6450fd545be3e385eb215b42b44a6516d8f02178433486150f7e1bcc3f5516b833e07128b4c0d70229459e2c887c6a2cb241442b5163a15e077a422c94f108945862e685f4a2bf1e6c8aec903120a250a8adc3a7211645661e69157909e45564ad88a29f530e9c1bc8fa8a2a71ebc3e35151839e422c8a7c1df229b213c8a5c95b1085362e2ee8d8aa2931e043d2514783ae07da8a2c02d0445450e2e783f50a71194e1c8857b0375194632986510acd45063c687eca27f183c89ec053048d44ee31186c2a273250c89bc905107d44d63158684a2670b8c87bd0f710b944861a7863f224144c63259110816702cc2d8512f8d3a44a2896c64b04fe43e2433c04b10ce08ec2fd860110e7088488e912890cf219c43489471292216c43982210bfa44a2895c6450e0144a6050829ca24f172429d51258f0a448e34087a6a243094411c511f8ba21f4a88ec87110b522e647c88b88fb31c343ec441b8836006288dc60f0c26092c00a831ca233217487b82e4a22f004c00b824b0c220c7288ac52d02dd444e3938686922f24dc48b511180b2092a40cc9491031443e43a87fb1b05443630987008feb1fd4005510b81fa0b8a884c34d0611441e4338947220b21f417151038e2a1982356c6ad0b61440649b8920a1ff439417550fd89221022443c6250a5a0fca419c833126e206a420c947110d202e40588408fb31a4431d86c10c0e24744a389088fa31f442cd87d8a1f7017c2b349358c8a1a1a45bc6450d091ffe36082e50fef43dc48f430b82961d1445888b70fee1ffc4438835126a0c2c3b5837f02dd41c634b9070a1f3016412350f7929221fa86bc60710d2252448549258fee435a402c805124943d64a38866a0e3027c23c9071053d43ce0208635046521ae48e86c28ff71fec43549118c0e201448850f180b612e43268420a1df1a5c14d50ed8dc643ae35086a30b6143a61e482e4a1cf0b94872c867128e21f2871c1a906d1438643490df929221ca183c14b060d22363ff888ca1bb21c440b50db808218d42024889808218d42034871928e21c224ec9491111001e003804506160d241244497893a166424b481d91f2207286cc9371169435e438829ca1ab248442fc93710bd00a63118029044d24363fd890d0c0d41c63618d9990e2251c48e4d8b8b9217ca6c1c04b047528864128a1592b6213a507c62d0d05282631887ce81eb154c429893f11d503ce079801301e9281e5038d99141e13742638a14940f28845078a090996281a510ca211b0a13346c54a2189ca13646c14a17939a285c3b38a209b3313ac26f84d31b313d367a6843120e1283e5078a1109a22812869c04921a318f411d50cf85260a2c31786829e9b3cfc3c98f4ca19b02bc865c6a505452026327869f0e11201e3b8879f07a224f449f88a6837325044a188071012231441f843d0a9e06e2864c93111891a362ee850f0be51a2e34686090d15431e2ee90c58a4a159a861c5dd0be913062ef84c09d4f110c2b34ea58d561c0a6facea71d4a159a6f9cdf31bea159a860d09103fa42fe0eb8018a17b18f411e50bb8d521a9c2d850b991fa199e4a788dc8ccb199c2fd8664a16f170429890b583ba42ce46f893f108d42c62dd81dd0bd242be42290ad929e23f2855c45b08f91f9e2f085670fce16c2854c5dd09ee42842cc85f0a14713dc20b90a12146115423386450cfe1c02853c179038d152e2a8854b0fbd42962ef841708c213bc25e50a38bba13dc260c4170981428620b85dd09ee12f284fc5dd0a02172c2f8509d8e960c6a383c6ab05451c16383860f0e09426e0dd9099909e256c41b50978f1a0f0284ac7df2127215c4828962a12306840ea81fca11f0e141e646cd8d9a1b7430a508d85c213940608112a117176c0e79084a1131b3c36f8614a10f15ec1bf879aa10b0e9c84050838baa15a42da85eaa103065c0f5507f8b6e138c23e507d8baa13b42ba85eea0f715d42f340ab814e02ac2d8431982a60c6283cc03701a5) (ReplayFast.packedGroup 6 0x1f8a843c775210d42162ed9084a4e3174493851718bc245c28fbc5dd23ed45861089236910f17848b0402b8056221a97fc64f1d491d36293874c82af14a40ab45f38bba17ca2f8c5dd0be114e629285388a7b149429e44bd8bbe12f22fcc5dd0bf112fe2ef84be8977177c25d44c38bbe130a3f9c5e10fe51fae2f087ea8fdf17843f752fd833e07220fdc5e303f507d62f181f483ef178c0fb41f98bc607e23f6c5e10fd91fc62f087f0a4df1edc93752fb876a491a848c5e321214be60cc81c287ef0fdc24a52f78f4a1eac93b877f23fd45b63de916d0f5507f62f181fca0a71afc82944198832159a97ac1e90b1e1292979c41709f6115283dc18f0aea17540dd91f320f54bc62308498a4e3149493851718f1645c2977c7b7228110ee32f843a8d8f1b1c91552ed8bbe105c2b352eb80c21e9c32a843ea5d307140e4817300ed46de2f191b6a5cf069c1b248c58ece2312972c5dd0b9614042f952758baa0dec93a510185be1c8a45ad10111694b8e3b392e2a58f073c8f6520792aa233e48288ce918b14842e388c4a38f238c4aa51a18bba481a8c2c40d215610dc8c288caa31b18bc3434903833e071a462c7c702da463241fd187086920ee2ea91a1120623fc482893f128620ec96345378baa471a21dc52500d615ec1c9883f0aa215340dd883d1262231421d83e90a6d1e7691a879c81c7037c0718018a48715ec2e39242a58f15ec1c9806b0cbe4b1a971c5c7253d17ae2ea85eaa5c30df43ba879aa5bf47440d9483f8a4a15ec1c9865f25be1e7c2a78941128624c448288c5107e10ec0d983e902b214e296fc57b072601ac32f92dd837644e43cf494d8ee21ebc2e3875b129a1f1a96dc17922d54b662ed818b03d54b5e26792a4a5ab05648ef52d382b20712968d15507954b3e3dd87b90c294b362ce85af0fad230e49f88c2a59747cc0d952c9907624fc45383cc909b22bc42645f78b9a17da963d2ab03754b162e69226a5871e7c49c895992b617644ac87de911724dc44552c1a2ba1e7a95fc84723e206ca95ec0c11e4d46e68dc85430a82425295dc7850f5117de2ee82070bed4ae61be92b78eea1e7a8a0c5e307724502066c0cd003114c62908530a56b03040f052b3a5120f4a958c1630b821d848be45f58bba17d42f892af8a26084a956c16522f9455e2ed9156a55715443cf52a987a6077c953c84511494a96206843ca4a7171492952a3841a1a328bac5c122e94a861ba82dd07a14a7e0b69174a53b05b40ef4801801623e4400529b8b76073c8fcc5db23f14a663158614a52f062c0db5295871e3ec2949c06503754a460ac81dea103176c1d69080a4fb171493e48e3920a238a415c8af105523464ad88d0a51f1734946c5dd040617d20ded28d0e4506ce0de854303654a368d5892ca51716442c081dea51306dc943d1f1114d4a162a1854106a94a0e290856d02da1d842e08532a3bb14948ee52818182133408951438a4a450a93fc8ad07a546c62ea92192362423a497c931125d49f606081e4a4f715943d252798ba61b5c3e752778f0619a43d15275831e47d2939c5d30f9d48a62ea9228a4e30fe429b526f8bc21e043f651fb8a4a47ea936c1cd03bd48762b7921c8a7714942e8853aa4d7066c2f181ff03ea07240e280df02e201da934c903120a499e45583d2a4cb13e42605229a4524862931c16503bd45662ed9158a4c3149429d494d8f360d8e1b1894ca4bf171c0b19205239e06da84ac5d92129497691a879aa33b17648ce525b8f5e4962921c52102ca490a92cc75b22dd495e32c843ca4ab17443eb525381820772928c4610b61457e2b990830ec2457a8d6c5d50b721ebc8d6524f82da17043b0917486c7253c49d436186c215941b1524d909624144aa524b8eb61f1a924d20d0f2d425684a81eaa48f1e34910c5e12441491629092438eb214ca920c5c70af61d648e1515783d6455c1e8523f896a03ca91ed155079d48ee07e83cea37716742ca91baa473022c0e452378bba17da91ac667127501de03f8077003148ce17f83e6a4631dc48c0516f8baa15cc2dc916ea45f14841f5852e9127256c449522d92761e6a473c95b11ce154a915c7870f161852914d1b107a1468e2c891a2a44f177428685f0915b22bc456522592c2235e49888d6a44741fc2c781e0a4431edc3f6521f80ce06ea90ec165036d47b62ed83ad23d9486e1ce83e6a43315cc2dd85eaa42f1ba439051ad8fbe46b42f545f78a2617da29dc1790a7548562bb92138cb21e7a2f3c57109ce179a908c64b0d0d483e3dc87d2a41b153421e520b8f0a1e92904c7af2345481e2e585070be147fe33891ff0c2948160b181dea407153c0da520180ce06d28ffc6c70f761f3a8a5c1df229625628a3c5e30766451c02881faa28f178c1d991bd228e075400c51ed8f5e47b484051fd8ae213a42f451fb8ba214ea8e3c5bb2341213e45188ab12b624144278903238e07aa893c525224d47e68d0818b120e07ac42cc8af10b147de2e585090be5225649f8894a3eb16ec2ba91a1036e47ce47f91f1927e20ea8f7c7830efe18528bbc95b22ed47b684991a2a2b345640f551eb929e25343e451e98f5e466a8f3c8a31156256c482884f120607ac2c185eaa3370ea48cd91a6a2ab45544ac51e591460f2a8e9c5d90b76474a8dfd1bf109d478e25a8702a35f)) (q (ReplayFast.packedGroup 6 0x1dc42ec845b081a1ba425188d511ae50244b085890fb942060e79080a857073c0f554298842159aa13c16d1f11509606b9350a66f16f485593370a5d508e4678962a813230c45e843d030e5022a10c8d910b207b2a0fc05101e1507645e895ea837210c50a88d127af4f5c0f45281a5021c44240443f8a5a10faa0cc0610c69505e42c8944a82b42bc2f55413928650468ea85eaa81f20ac4ab540d86e61e6aa05c8eb0f35502603081c8a80f105c25d52e9a36e4ba2366c6cd280b4b3c3e7540391fa4cb6422918f265950062c68480a7ff073c0ef46c78da21b1a9fec45b11414fee2b281c2a7f31b5c2858742a7ef15940e253f5881a4bd29f9c67d0f514fc62da856909b60fac99a53ef81ca00629f6c67d0f554cee99d8532a7d7101c3188498a7334e643eb486b8c0e21aa9f4c69511414926034865f24914f9e3c087a8a7cb46fc2f453e38112072a9f0c7810fd54f7e04481c8a7bb158c0e3534b8efa4cba33cc6790c2918d646188eb2695102631a8408a7b7235c48053d9833607229ebc54f09494f561f48452a7a71ba425484a70a9e4f462c781e8a79f105c28d53cd874a1fb29e5c3a50dca1fca9e4c05305194f1e1f491d6a78b4dfc41c53c3908a07728ffd1f323fd4f062b084c2a6ff03049bf410f80c2043a9dfc18f06fe48729dec3b903ed4eee2d587d6a773235c4b087e2a76f1914381518987d616f48c48530a4bb497429953b58dca1f729d9c03b080920be2ec818f0efa20bc4b187dca763128c91287dca75f430414a53ad8316035c0da91f1128d4eae4058956a75315940fb53a7881a035c4a393a5918610f29d1c8c3086d480e21f843d0a5a480a9d0c5bf02ce1d9c299539f87d24e760ac8538a6bf15e429c83e9087e4d7c21b539b8a9e06ea9ccc5ab09354e5e3c683b90fe54e5606a81fca7272004441539189024e3e4668848a7071ebc3b89382a71b024c9c5c01502f94e263d787dca70f0e2c0db93858aa21e6a9c1c6e90fb94e061f48492a6ff171442288cb03ba4df62c7847ca6f745ec0d9537988c618529bbd2830ec249729bac78906221d329b9c58d0fb94dc62c887dea6df28548d591a3a34642029b6c57b071625329b5c6910c2e198c9b4c6c311ee24529b3c7af26cb1dc43ee5139a6aa44e495b53638062024a9b0c01702f94c968c3852e8347068c992494790a623544a347c38d761f0a9afc54f0f2606ea9aec7710fbd4ade1bf92b6a6b7105c25e5359a4ee4b3c3e9535788ca12529aac18f06fe06ea9a9c77123594d4620684a4a69f19849a6c8ed12294d2e3ac93498cb249229a3c54d0f2d25260d48948a68b062c0e781e8a68716d43ac9083217214ba9a0c5bb0bd6073c99fc8fb142a07a299ec08d0d024bca99dc66711fa17aa99cc3eb0a6211ec99bc8cd11c14c7e2da8761263d4cd6298866711fa17a241fc5bd07d620fc298533382a207d292bc40d24ad4cc63b8932f8f5e1f7a996d28b0f8d4cae34091fd08a54ca64a887c6a64f19543d35325861e055a991c461097548b62b787590b7e14cc8be86670aa248b287bc22321ee0bb2990c58f09494c7e2f490b90a654c760d08156a637239c46d53198c9e092a98bc6b30fa1470e2e28165243a0fac8e15315900223ba989c78d0fd94c463168404a61f1c3425150e3a3e223ac2bd92ab243908fe11f90e2a6134c243cb530d8cb210fa983d30707d214e2985d15d0bdd4c262a68434a60f230c4758659086a15343cf53038f6e1faa97ac45b09454a7e19e827b06cd4866422890ea3ff16ec98151fd8ac21e9a8fac3a52359479e3d383e90caa10d28e6c03f0809434e86980c4a38745ec29851478dd2128a8a2c62d0801434e3fc881aa0f70dec83d50c1806200d429c50b780aa159a858c3fd23ad256e0ac853c929f17242f8494983460062334c66923fd251e2eb92f4927f170494f493d834e451a49bc5d523e924c62ea91e69257176c8e649298b82470a427c5d5109d0c2e192830a837315e40dc49278bc6430248fc521216d246e2ea90b0921f171c902490b8baa47f2484c629228924162e3915291f3175490c48af84c2434a0f6c5db03d917be2ea85ee894b175c25245338a4214ca297c5210a5d14d629085348bdb17542f647df8bb21f7a0f4c5db03d107be2ed81ee8fc317643f047dd8bb21f723f2c5d90fc912ae2eb84aa8953175c25444a38bae128a253c5d7094d0536457814c912322bc4484593920a164a417c905105d212e482884a8ff324dc3fc4811926e204244cc937113123b64a488ec916725244594831929220c242ec94910b923de4a4891e919b24c44664829926220a245ec93f117923ae49f893c91d3253c4744803929e200a465c94f119522864ad88ea88bf228422f44159142105247ac8a1125523ce450891a9177228445d482191f22082409c8f91025226e494889a906b24a441a4607928e181a3fac9470fe923c64a38926913b251c44e481f928e207a303c9090c0d23be487860691db242c303459391ee164a475c8f30b2523a647a85928aa723b42a948c791e2154a45ec8eb0aa520be4778552905b23a42a9445f918e117a20ac8bd08290536417814c900720b40a6400b9006002a3fec7fd00151fe63fc800a8bcf17542f35305832e07ae2ed81eaa60715d42f4c5d50bd147762e791dca603066c0fb47e38bb2) (ReplayFast.packedGroup 6 0x55be17390e5047555b62fd86010d8522ee037881591762052ab5c09f053955a610691f6aacf083c0e25565805e0464a9555638d3e1b8aab0c5d123ad557e225862d006a101a7e4c17923c23f2429e543f899a50faaaec5332166494aaadc571099e17a2056c151015a0062a8ec5712a3955662b885ee8fb3185c3ec555780b2547aaaac53f0a9e17a48df81eaaaa7135437495530fba15042a685e927b6128aaa9c96112c6235c8ea84a30a7e17a29dcc6e9228e1df49dc555180fe05dc0e1554fa36617aa884c74522113f263c2819f0f4e071c7e1c0350c5a112c2024f9f9f923e7c38d8fc2aa9b18c43e85221873e48843c5878721121f42aa5c9b901823102aa4c4bd0e05551e1a381530639551609e8fb8aa87003400a817eaa831c9c89a41f183e202b4076553f85ae537e35594dea2230bdc888553d85de0f7a1f1c2f507c554ee4158906aa7308040fb55378182045aa41c37d1ee54ce617a83dea2230e7c1ef503589e217c27f4c20f23250cde3b083369fcf0e7c99c4f81a90621427bfd3e503d128262e88a0923ad224642281da866f4a0c0b688e511220cda03dc07b00313dce2b9865b258217aa199c01703050cb6199832d1fd20cc47b9432d865e0cb47c04333a06a3dfc1998fe68f3b1d843ce41e58c9e44420edc1db0b060792a9ac5730bd554ce2e886d10f9d54c6253857f0bd154be2db85e8aa5b00eca95c0a501a5488e47e88cb108a16ec91155298152034a8f9c57509d2019c2f791f326a9549e28b95258e8612d439d534da69a198aa91c03d008214e2a90c6830c161c0aa8fc24b0f16193c3f9549b832e1dd42b983ad29365156a2a85eaaa270e9494d530ba3e2544a909c57309ce4c2c909551d8b7217a2a8dc85511ae214c2ed80d7081a22f4a8cc58709494f0e42880c10b8a4f0aa8bc57b036d51262bd9448aa2715eca8955158b1a128aa89d2d5036d508e22d86e90902508c3ee55118b9254268eb950923bd543e84487d4aa1b0c5c3a587490fd9542e8ef91d702a6542601f817ca1270eb48499080aa0f030426f8110a17f19543cf41f9806e00ec29c40e38342038c0d081fb03f2069485f5505a4561fc2a81c0a501e147fe8ff921caa0315d42f554ff8cc653f64798864a897512c9825087a10e457429b40e5883e039425e54fb8efa46b20d0c1d5034207daa7cc76723054cee2da933aa9ef50d41f754f58a22051a98ec1d526390d8e3cd83630f9953ce2e986e10fa94c5e2b485c109c603042f4891b11fa163c46593170901518605f9460a9e3198c037891990262462a77c8fd0a6d53b60c79488a9d712d428d54e9831e24daa73c02f01a55396264845b094d538e16794e185ae537e05482a29ee305b47b853778ada4ddaa6ec6d90fa9493e2b6924ea9b716ac3f7549f831e527a99cc7b70fa54c3e03381b2a28f137422d840d228d33fe26e845b261e4ce263fccff0ece31fa04cc1650ade073c04c54d987d6535e0609336a753430c2ce859b076e4ea4a6ac3b70fd9534e37287eaa9031acca4054978b96525aa68c50f0bf1533e3ac8fce8f3b15b43ce8532a99b05947b852ad8b82063c95654cb8d661f22a64c1cf25b1531e475879ea98b14342fc54c38af6019c9aa54c1881a03d298dc40d263545f60b3917c8133065c04c9304a75b10349d6518ba31614caa5fc85f103552f636c82d6a9772fe41d68adea973062c04c92d8a75b019c9d654b78b0217aa324c6490c8e159aa5ac5b50a65462626e9188a96742e42f454b181ce07d2a57c5e30bc20f12a56c7710eea2782a55c18f036d52a61f58530a38f471c8a954a78ec2273aa52c79b22ba17a2a51c7710eea2a1aa50c57b11d647c43cf8551036d1f2e4a887caa93f062c58d517d8b7e45f2a4ec0a10531526e2c185812129526617782d6a92f141c2f954958ec21d6c55a549398fe1d6464050dfa1be21faa48c4ed0bd94ffe2dd93fea91f0e9c0cb8931079951b62dd946d11f1523604792fca9170dc492f548982c624da363c7ed0d8e1f42a43c8050d8552161d6929aa8af058ca2b5483908a0782a40c6e50e7551fe8f8921ca8fb490c3d78759231551ee3c2917ea173256447d4185a1724a0a0c0c065036500460c2801103010cd629988e511220cd2a3cc4e30182246aa3bc165126d51d63ac879aa2fb063c3b3917ca8e71e048b687eca8e3192c125546f8b82420ca36c8fd108a4ffaa35c1d3100151a606b8f68a8cf15ac99c546582c60e2c49b546382c60dc449b5461818202ec1f788bb0015517e0578018a8bb195416c8724a8b712d428e489f8f5e23121d7c89f075d458e0b285c122c551660b285c1039e458e8b18536a2fb0dc48be515f8716457aa2bc371036d4a4e1c99292a8ab4dbc47d5453874a0f7aa28c90710560452a27c5b50bd1513637c84baa89746fc8415093a1261f8aa24c0670cb244e244bc897112a45948d1c95f2345511e3b8879aa88b1a7c30a544391de22e41f753d181ae4f44253544183ce0852a1fc0d7022150f606b81e8a87723fc8f888fb1126063c0db81bb02b201841a18293060608d41a95439876a46bc3f6543784ca408283dc06520f550d645d88648df71bf437d8614a867477c8eb87cf02ee50c63188404a85f0fac0b6891ea85b05b441f54218fd61fb437283a5284212a20ebc1d701d207d2a04c6590aee))) (q (q (ReplayFast.packedGroup 6 0x3722077c5df0bc60a9cad782c11bde216c6fc88710d2e44a46f4805102460a7404d80ee9bd737dc0048deb1be20b046fc82a71bde568c18f801f043e37fe42d887121dd37de6f58009057e3aea6f5d5a300120e6c2f085e31bfe37ac6f6c3c11de937ae18f801f043e217443f885b21ea37ac17183c91db137ae2ef85dd0bc603e408082191c060294077804500b238dc11b834f1c7937962ef85e105ce1c2c78d87051e41372678d807185ce03e410c8dea8013564c0048071063e568c00f821f10ba21fc6e4423d809208f26e4cdc905ce376eac48f209b93177c2f180f9020256b2096c48f29d501c6004959305b2568caca831f00e20b3c166812d1dd136f62ef85e32b6504b62ef85e32b5204b47498ddd1b7a56cc7084dbdab52177c2f08867101239fa096c5df0bc21874110885d10fe04b46e58ddb1b7a219c4048dc89bb7177c2f095870bbe178c17380f901e504b62ef85e3025a3794ad98dda9bcb177c2ee848f0e5204c428d4ddb8c3a088442e887f1c160b9c38f8e911c1e219c73e412d8bbe178440440718012568c18f8071056e37ecad48df70c3a088442d90f5025a56446f6412d8bbe178c31e823b008a012c6f480af01ed01c6004959305b2568caca831f05ae04b442e887f00e137662ef85e300a203da096c2210c463b92038c07101f20b9cac48de3025a392a038c5df0bba01c4172870b2b12378c78a871b0e3a3c34782844d0a3901c618f85df0bc2178c1e38de51dca3ba476d86230d56564438483c3044239dc31c834910b643d411c4009ab46564c6ff831f1d2e002415b80711bb2376c7064e138c463c5a705ce0b020a3b826edc0f90262376c1734e0dab26568c6ff800900e23764ad195931bfe0c7c74b8009056e384c70682e49c27177c2ee870b0e221c546ed851d089a3c22706c3c70bba178c10c8e3e9bcb0f247634071856e0c7c74b85df0bc601c46ed82e701f2040408695969bb71c5c3888f0280e30c7c00f821f10ca20144318813117202a415b8e971bb6108c0388de501f2047c173806f0e22011c7094de58bbe177428d870b05ce04042ef85e32b5901c600f85df0bc611b4067848d00e20b9c0378711008a011c7064071803e177c2ee85e30202379410c8215078e06ac17280710e220114706c0ef1c2537967248e430c460fba6edc5df0bba178c6e0846d019e147438582e5078e08647248691227537062ef85dd0a2e391c28a4009863e568cac98dff1d2e0b64aca82cf1b82216c43190f510e222e440980091bb618a40168de51c563a2c2168e8f091e3832747c5df0bc63a4434e912f053a383c04d80052b563ab473e4e8b8bbe178c1f7846d1c1a3a2c07c8101021a383c05280ef008a0164ad58e7c9d170b9c0378717000a3a4473dc69d053938362ef85dd0a2a3834723c70b01f20b9a715c0610bbe156c2ee842308a2114c24787330a3603e4099811f00de011c7014e0d8bbe177424785169bcb177c745869d225e0a7404d8e0b1bb20464a0f4ddb9c1a1a7474740099b820c7c01d84910c6210142118e7b29fe00226e0c31f043e379411040098c6200ec24884051c561a7487e831f0bba178c42d886110e220d414e809b000600246e0817901a603e417182e7078e1c5c10b8e471f86111c6ed4e7b863e108ca7f8e2b0d3a007c73d911d043d38ae7498edd1c5553fe30e87150c7653fc1104e7b88460c7c00f821f10c6219440988f31cf61874adcc7151e2318ec3314e7b9cf63a4c76ec4471d221c5c08682e69cf7108c01d829d0136001403780f901a538362ef85e31d1e44bc14e8e0d01360014ad58ead1cf5002601d849121fa101429580091c57372c2258e92801317742f1829d013600240b781ab01a603e417183c7042e38fa6f2c6270c3a18a400f8edd09223c447e18de49b8337042258e2a9d2f220443e885f10e2087c11080030bfa189c3118f17056e0a7474b4dfd8442189c6fe55939d76564c1548dfeab6f012cad555b58bc2178c1e055b3823203caad8c5e10bc65676565959d1761564e75d95a3063e177c2f195932b5e216c4388e9b225e2ddc70582f101e556be11086270c463c5c1618dfcab273ba4ad785df0bc21c1417c82f32b2556be2ef85e10bc61c1417c95ad81e63862ad5c63f047556a62ef85e10e4e1c12ad3c69d2ae5569634e958aab47565473650d180964342ac8c5df0bc21aacac855a18bbe178435586450e11567e0578706ab3b0eb45ca559b839e16ec0ee5599838e085aacbc0f31c1d2ea62ee8ba8a89f15a4a27559584522dda85cc7af217217b2ac9c9930bbe178c56280d716fd56463278708ab1f2044440558d91e621ba4cfc05101dd26762ef85dd1342267c264899cab170284ab9d57305c556262ef85e12b0f1c2c38255858c9e43e271ac69d063e3c6c2ef85dd0abe178caba809f01f203f4083829d0432380c6e1887500a2217c077800f2b0638d419f8229038a0242ac1c025043d3c6e3888f1b05960ad41638dff1d3639b4012869d013e087c88e829c9d9f177c2f180af1d5b016407b4e659cca3b3c75082671cb139967328ead04d63952732c26304e23992ac0c01f044555fe31195792afb4354361557b8c7655eaabac09f2ae955ee30e94ff2af1478e34f864f0e52478aabcc025044555de22490daaaeb1a741739573a1be0a72ab8c04b0c7a) (ReplayFast.packedGroup 6 0x5502747c5cb20693a360cd95389d17069c9de4e898ade4e82741c5690b6a4cd273fc209275139f62e685f09cf3431c4a784b321e2193428687029cef067cab34e7386f2456a737c6e92a2a1f82736c16d28dd39963d783ab2371397642b81ec9cb3083c8cf4e558f161e1c8d791c10fdd394e267840d0945393e97185911189392e0ff819b039246dc03b4e498ece462a723c4cb284539168c791529c8717248eb4e4185ea38fe1cd83e69c7b0e941f24e3b8b96430a71cd04d205a095c80c4e37865a3e0c1908f769c6b15440f54e2b873e0bd41f34e118f1a384270cc6d91c270e843e84e11833e159a707c19b038938360d383689c1708a417782949c1305b42e091509c0f0af43e84e038722545a6fec77122bd37ee070846909791a86ab186e30d421faa67fc40d0b8a15e41f581650a6220fc46d88d119fd37e637286550e7537de2e485388cf319bc33c49298ade24a23e2c7c50b021f325ddc5810b2247e25dacbbb176a1d645de4df5809655ba6f9c053012137c68aa87e29b870f1c2f085e30782370c77a4def824e03ca6f6c64b048937ae3a2830c8abf0a042af4de59026218a6f1c45b0f5e554a6eec44d0129376e445830881330dec04c42498c9609225d4c62120e1157e32580530491156e34b829c8013178c2f08ef107360f04004831f0ab615742af8c0d1b862ea415382b9057e0b047468e5d1be63bcc04f8697004a0a7443a885f0c46089a5d4c55d0abe36ec5d4833906c937660c592dc989f1ba46274dd58c9e09120d1c1710345373657680d71899372e5708c2501ae26c26e4c6910d85371e1d583ad17f5370e2f085e3183e0eac56f4ba9849a3a8c764825704de09c45d48e789b8300c404a4dbb9cca370c6e08ea104a209a46dd4dc39cca093472a8e5904ae09bc7298a071b8d3706126824f04c609947398a071ba936ee1268e651cde281c6e64ba9848a090c32580531bb92e8e029824296ff437c1744a0780a6267e3258246933b1ba45bf487381f6011c036400980123bc2433c88110be560a2d1c46d0a29167e38a82e485670eac1d48b0a80e316ec2b89454801315742af839b001201c41148339067e56d41b295b10bbe17842ee855f0bc60f040798e41042e04840e340ef875a2c82004c07107420e6c00480b90b46167c11482ad06720cfc05b80ef1751055e1e0836481df178c565855f0b46055c2ae80ef074a0d94ad840ef839e16ec5d1929b109e0f3c6e580ef23721ebc5d740ef8bc2157c4d48a4f00ee071a038ce6d0736002405c831f043a0094ac188631026219c4cf807105660b4435980ef1b823822159c071133e219c18f80092b06218c409881d10b621c4012839b0bbe17842ee85e3058221cc04f82b30432380c023912f01f601bc062842308da145c4ce82f30e0a281c782499d933a3912439c5df0bba3a54703809d008e03ec062806f08da11dc2118e910a2e0be428a40718bbe178c03880f305670bc45bb4071933e219c004821d073602e4168887300e20aca439c061063e560c42d88410bba157c2f188731b92566471d499f90ce0c7c004958310c6204c42d90f5004a08741cd82a7133e36ec7598dbd1cde37047678e089b8317742f1804701f601b40d582171c7536f602495aa9b7701845bb95a12b220a3a4cfc867063e0024ac1810710ba21fc6f24867863e0024ac1885d10fe0e6c2ef85e31b7636f4433809b1b820b9c07c899f1b95370678d8dda9b7b36f42ee85e301f208646e14dbd90ba21fc1738f1b2b12378a433c0090172087443386b307360c7cac18deb1b7a0b446dd885d10fe37040578de51b9717742f180f901fa08647014dc1863e560c431881d004a177c2ee85e31b82031407c80fd0432267c7014dc1863e560c42e887f08da11dc23c8dc11dee3f0c01a8f010e36372c21184050c160a8a6e5d57b0e0e3c126e0c47908da3704211844d08923be438d957b0e0e3bf26ddc0090736009418f958310c620744338deb1b7a177c2ad855d0bba157c6e68dcb1b7611b423b84791d5637d42248517027238ea6ddc5dd0bc636ec0624dcb813602746ec8e089b7b0a9c6e58dbd1c7137aeac1885b10e237a634b956a9bcf09f46f0c0530c9e091a433c39b01de219c7588de11c9236f62ee85e3026e0862433c00901de219c04f831f2b06218c40e80250736156c2ae85dd0abe178c1608dcd1b7a03142368e3b042e086403f808b02723aac23a94311be9372618f833b1d423adc74f834b0e8a0c226dec5dd0bc636ee07c82191c75219e43382b505823a22433ceb1054e3a52077c31f0012560c1cd85dd0bc601c415980ef01f2086472440ef90ba21fc0778f152b120b9a159c2b51d3503be78d82e680e30b6418f80092b06217443f8863103a216c4388025043a0e841cd80b90bba178c14b809f05a238d414e868f00e203e410c8e4e80e3177c2f082e7018a1c2c23686e30c121bfc7904009863e568c004839b1bd601c415f82cb056603bc4334873ab6a3a8a433c5e10bc637b2077c31f01de3a6c18f887310b621c44338dbd1bcd219e4338e1890e708843138e1290cf0c7c43385df0bc244a4897868f0bfa1a5c1108f151d062174327887f0dfe3b4c38590e881df37347588e891b7a188c34b88731c1101c66dd80ef1be237f442e887f0bba178c6e48dfb2b1201c26e4c5dd0bc6)) (q (ReplayFast.packedGroup 6 0x3484b0789ea8f2b131403087911de613fc09d868b1a764d547cd8fad05ba1e545e192a517a558563e28d3b0d7e348291dc1cf0b8e078491d81ec828b0b640a2561387223ec2b08c05901d9564e0fc80d288f7564c23d404387f643040fc95230085215e42b81eaab33566437c84fd0b32166c25d85610fd5583e35f85c7018213940f08f059092213446689571e0958367d893f5872229529c7c4c727e911f622d938f08f9160e47d85832129582e2b995f6abf3073cafc46e38b7e1b8aad8c1e103d20f4c05c95b0ac13197c3cc518785b60f4a6c2c5bf081a15dc0e281c902b20184371918708792f36b048d850cbe2f32b04c65b0cb22efab03c0cf028d58160ac946cac0731dcb00c2e101ae3972affc39114a157f627885f2abf704044d543fd87fa390a9d1d3a311fd160e2c185eaabf3171c0ef55f78b7217aaa52c5b90ae65292afac8a711d61e62af9c3a7181142ee2d890bb08d557c693f8944abdf22b44724f1b8eb60e141e688a711d64e1478d858322b14e162a193849b6756a41708db2abdb0e4494b54c78aa2531aaf5c3c707463ee2af4c5c30f92163423d55e58a221d0a9e3c5770b924f1caf252d3a5a6077aa0dc0d708b6506c0f053d588164f52af3c2e1135957968ef8847252156a632c857711d64f1c2a692149e13150cad441c382b2070a3afc3a31f6d05a616e83d2817b17140e783850ee20eac78495a9211e46743a9875f0322065445188a5114e1ed48d5884511d61f8c0ef81e10f3e18ec0b480bcabc7144c2fc48e189ba238205ec0bd262957762b687612bb94e4606093911d9157860b28a50abbf0eac5fb55dd839e24fa534c379070a0e4453455db8ec22fd2aecc38f1ee5575e16d83d0abab1d8465955d38ae60de4a4755d1874e31c29aac65926a957361f595cc91c316f41f5865911c1573e5d2865b1a3157362b685bd0a5d572e2a781eaab930b8462e55c78c621002470c57711c156c606a95b0ab8b1edcae1c3bb0fd9520e3ba8362a8170be4a414f0987561dc478483cd0a86502c45355c1833e023c0e355bf8aee16f41f5852f0f2610d2adec4fd129d4c2627b85f091c314bc4708667219224ec98455bb8756299aadac2e107a556ce26690aa8907564c241542589be116ca1255b185b204faad7c75b0eb22fb26d9c8a707a532d66d98cb5197d56b621488bca953209408a483f8b7a1964a54883f0cce153449d9214ab531dc478453c791864f1c21a55a385c2319a35cc6b9262956861d58c1e94432884089559989fa17c2acbc78d0fd556560ac9126ab270fa4721559189fe362a724c1671c9156263158682ab0f0eac1d38cfaab07317416e8b82aae308a4a5e556f8eb21f1a24ec869093a0c32ab3c3a71805551e1d587af0fbe258c8b294c88d7b28548d586bca9bb1edca6e5541811a1152a9ec3ab1a8954e60a384b5027d53fe30586d505460b426d9ccb50ec236ca307c6090c1d53d63248682a4bb15b492e54e1814a534e02880ec86c30da41b087890635520e04594f4a8df46ac3f144098892111c14a80418082102201ac4030802436c01a862d0529515e39487eaa8470fac5484f4787d601ac7a3541faa9a1002a06c38b06fe3202a00c897075a0d4264ec06519394fbe226868aa79f05641a153c982b24ef61148346a753551c1a053a1814a03b22bfc78f0f124222242d0db1c85090e121824500ba194205ac0b5054511fe23f857f09093ac6032865b1d614d5632d8bc2a62308a4a4c5245888e4c42371c56d24891a8e31886a30dc51e8647587a08c6718cc11953438d4a1b8a307c60f0dc54cd64fa83ad13a54c960288090a63f19645455313876a4c4a18ec357063941c6146907105294be60c5943ca5bb1e343f846138c1a184c37152b78eb644e2070c0e127dd468e17f83e4912b214c8d1434386fe1dd444a835106060d0a20fc41f09854ad63db87d4a5270b3c3dd94e0a333177c20b90c48127024c14a518b998e019c4e95189a92a29d28bcc2f707bd31e63ac875b18f1457e1da83dea2ab1b2c30a513b9c1608a4049d3c9012544e62b985eb11fe23ac8f8938688a7114c9e78456a23b035ca105109882e37ea87ec775281943be1f5906ea1d312fc26184170a3d32d63ac875b196941c6029824aa09b1d8429950358af606ec3cf80610caa0a4a80cd0c103853dde1d38cd69e430acc5994f1b879a45644528591231e492a78bc00d001e03b278ac4f723213c363b694d2900f0eac7808543100d3c0e1d58f0311db28548d588ec9e130eac8ac859123393c163e4858128013c0e1c891989e031dc41d583d122ae228c2c889589dfb1afc3e248ed87561af69ae859125b11ade35e86b711d937662bd83910f3d32762bd8dd8992f32743ad8759192d327664e87611ae53be6114828a818f031c06580189def05cc97c4ef580a200bc04a4075a64a10d2039c073000201d23ccc7990a821e82779c19f27bd3ba627d935a9dcb13fc2f94ee18b7a52a276ec26729fd3b6e12d95709da716eca2a4ecf8eea520a764c5c525693b1e0c794569d6f15ec9494eb38ad64622758c57b22713ab62b9931e907f15ac41f40ef875203ba755c39b2a793a8e19291089d430994ac04e9f8ad24d0a74dc57b256d148e2bd9354829b148c0a648038a46200a74bc1cf22f13a561ce87d09d271ebc8d34e918c8a) (q (ReplayFast.packedGroup 6 0x28542dd81cf0316194c78081e88f432efc21194d90f221edc3d0870b0cb220c42e68fc7127345c4ac487ce90633c245df87a10cb2073c795824d0aee03e44f58385072224e42dd88f909ce23ec47e88ff142a211447588c32c4e55540f581ed087a10d42a88195032200843cb806d101a203c3fa8831013a4454acd49eb9e122efc3d094d90f6e27ac68a8fad150534560e78d1493d7484c3b689ea9e132efc3d086590e1653643db84230f221e3478485cd0be63f1c3f584ff22e25482784c7a129b21edc5df8f090722297c3c68659039e15dc2dd88f909ce23ec47e88ff120e240450a8845118622b449791c92aaa07b421e80d500c258828e4c3a5079247243f94f09977e1e8432c81cf0aee3624a6c87b70f1a2efc3d0941713d719640e785770b7623e4273921311f623f447f89011e1215442a68a15108a230c49783a503d210f43f980d500c21b948ec87228f43536444387a092730de41c88a828f431e8449c88f911f6285484589ea99a30e44529493998321e3447c8907115a23f442288fb142a16eca6c87b7039e1fb43f583a503da03547d881450e5a3f1c3c98fce91db062c2bb85db0ee20eac4768cd1127220dc2c5859125521e7aa0bd633182d504e50a929589ce4a52961c84f079d4aae27385eea53f0a4c94f828aa553194c9ae842928394a5647d9558a2af23d44374fad8eea422ca0b9214828b07841e780b902893ea626d95be9e574a545bb4f0991f623fc50a88eb255607aa780c0d500c258d26c4cd890799363ea0888aa9b134564a6388a69a431dc4690879f0b02504a690c771258533862e980cf0dc23332668c391031615dc2ed877111da0eac84a8939106e4b642c4879f0ca656b44294bc1a8462a325dfd4d92c1a334444385cd0d1a2efc77981e7077e3ea46634bbf99a253642e6960d0be613fc262868d246e221cab481cf1a422efc1c79569110e48dc2e6868d0be6131427f81cf177e17342f9868d246e221c6704bbf97922f045df8bc50ee20eac37487e312c2258c46b91652b964bd2670cce125fa04ec954902099c3362440383ab0ee2363c7808ce09b13073c6ca8ce505ba3eba690ccd129b21734346960d0a763484b0694d90a763344ab48887246e173434685f3039e3cac09d912702b2362481092a91e113caeb0694d90a763344ab48887246e173434681cf0f221a2c0e581591b120eac7848fad03923cac0c3827322ad3c265df8b8f1e1202f2954c2dd186936265e48d891b2a171416e92a8ac7f39cc67d4f018ada065c44a88971e0223ac1aa825b257103de09f814709f603dab1ec3ab18154d562b99354ab6307140c395b0ac6b47641e9404382ee010a948d29123bd4d5645188ab235647549aa4d21870a0e3c5c744a5827e051c06a84c509493346b06963519a2584c690563b914a21149454cd1ac1a58d4b098cd0ac73422c5fc5637874e2fe27bbc3ab1eed201e16e865b100d58d67d88c332c1a0e3ca36815927c62dea91bc5cd246d58ce44395a0ac63073c0b194b8ac5f05ac98a562d84b236f2b15ca152c53073c0f65627874e294ab12c38514a1588e8ee8a8cac4316ec8ec83ceac3f196c16e8722ac0f1414b0351d985b24762b04c0612c11587647e884527fd586e36d82f905ad5866114923aac2f0e244a65615881a131c21b561381164bf2b04c159039557e631891d6aba71d6c87e48d991b221640f455418ac219fcaa055a3a49a1f22a6cc79518195096a128942a3470ed48d1547587125822a12d1d52c15426e0c5909b03d139262df8e48a3f316e48fc483f89ba20faa0cc56d28e94b863ac92e0a7d70f3c95381e0a1af435cad553cd8316065c5424a19803e0892505ca1914160fac5095355a96e4d7224ad3eb09294a96ad189bca477022417881c9052a0a2c0ce94709f7705d40e54faf874e065c8ab4dfb8a12362a499c6071265361627a8dfa8f2b1e5460e4a21944207b23cacd850f2920ce0b78833018936163ed83ab1f760f1c0f383c09a7f142c24b4d219ce6300a3cacd210f2a305a690ccd12bd6583496d8d21299e34fa690d5eb28da05649fb85b90ae657dc47e884525b6241c456918f11f62854690838f182a1d643e387ad16ee4f8c9e6923b135d34b63d6956e9a4357ac96d8faf0eb2305268ac3910316559c8ac4cd1aba62fe2666c46109ea12625e9c159294127aeb098a788f433ec41c88a928f2b58340e78e730f2a1e842b6875922ea05648b595e3298a17e426284fd292e274c6648cc729b2332a3d0c7952c1a57ac3d08e732c1a2f4caf547a1a5b645ac0ac95f910862344af194c50bf213f4a4b8d211a5a3454a1289ea8f2b39cc0e7960d2bd61e5497285cb2ad217cc26284f10f4215b43ac917502b245ac668856d0eb2073c8ba81591ce6274c6638ccb0cb2103406b8d85030e072ca0c89468f43172c2f984f1098a55a473987a1199a45a60bc91e08f434b6c97e916b00c20564afc8849105231544f58d2d05c245a23cace73039e58343ca856d0eb245d40ac916b0f424a949aa47a19ce64f8c9aa96150d7e1f145ca8951071e196c3d056159ce633229aace7319a14a96664960f13a534ee45683ce8f2b5834af587951ce62f4e6668bc382f2449a3cad60d2bd64b6c97e916b02b257e4423884d1186255c2fc81cf0f2a143c5e14795ac2a073c3ca8bc39a76) (ReplayFast.packedGroup 6 0x4d02b20c20b1c5554ee105808b03951a36103868c822754ec089515d8ae619642f3915d0f2d02b60e481c500a200c4056563f806658ee3178232a03305dc80c5635808e006c07d806e9167186c45783ef116621a2aabd28302da239442681daaa3f150c2a7843c834b547caab81a503f906b62bc854f035a10f2b19c9570f8d25663d783ab039e215c1e7855112b158ae46891ab094d589e13395789fe302740624fdd9fba3fc412d8fd29eeb3dd41958ff2ac431944a1451cb8f6e472a1aac77d06a958760b1892aac23066c10081c8ac1b16dc27185eca7fb175c2db93fcac0b17443db87cea50305440be4f15811e3c5208ac4e902293b963c687f2894f12a4253854d26e5158e0738ee5040e16642ce84bd0ac607d20f7c1ef03da153c2a8858f0b2212ac91287e491b3116c26680d70b8a03040e781e911b2214442a88cb10524a02aeac19b040607eaae5c43107dd355e07c904d1aae13ac6bb523d875248f474955bf874e065caddc1cf10ad49ae93595b183aa392aad6c78127e555761709269292146062a09180aab70594a5c555984163bcaa32c18b28c955562dd85eaaa8305640d7935eaa630594495544d875646ac50a944caa43341c1d58d36aa37344c3748d0ca96b234450a92a89f5321547d488d70a7e12a2884c5b90bd9244606b8a1511a244241d287f10dca244288dcf771e413b961038ee49deb15a4a5a46a38a225502244c4890d453b862b58ee08d5f046477a40b58d5e02d288bc357222e446c151530b86fe4c2aa04c4cb2811480e2bc9202a9b31704aae52498aee492231ac56b0c694e1e2bd9386a8671744a194e658b723992a63c4d32a35522e0c7948aa85b15aca1651c38ade470aa17c56b285d50e63c69438a30b131c8c24cff899633fa9e0d3c10fe14ed6205854d276a130a67ac5b919e952de3b38d3ca91f0eac37493faa7a7065c9e9546f815e584246cc0d711b2129a69dcd3b120d4fd69b793f4a8db19c43d35177875645daa26c1ed03de16442a5542389d25562a0bc38107a550562c588e692b3256445153fb942a46ac3f087e30b2238d2498c3ab114622ac49891ab23aa52dc2a553f98f5e0db48cd463385a618cc16653f591f617b28dfd1bf0bd94f5e3d787c88ed324cc3b44e6f8fc6153473753d58aea0ddca47441f88c2107a83dc4ed20f54f4e3be9094a64319c43d5510991a2285406b81ef03da153c9904bbb82b2570235ec3bb0f4116d62b985b48b072eec0c585730ee21af42c1467389f64422335c6730cd54c361f5930c8cd719ac30a53d19076303a9e7c2e118313696aea8da4a79713b42f753c7a8de23ea9d1c85f2af1413682689f709da3562231c4630c9a1c0a856c49b092e118428e4157833e055a826c4e909ce27fa7a6cf4d20e912fe23084be8b6b16d48264cf5a15a1f2263ccc7919ea1d84640534988c213cc24c52518bbe494229cc8d1142a16442c693d687ff0ffc29c5307a79e23fa969c0d727a52f4e2b986592556139c47f8bd3260d4ac64598914a553035c4884f7387263dca91bc3b514a548d6033934892234f442a784a88e9f1d3c48851d98eb21e5a8e4c46109de501a08ac067022944e626b85b70bd223ec50a88d11f5944563c683b50fe13eb622d80d727ad3ea642a8a1511ae23eca984f2b88c213cca264f098ec24a0c91a87989e03133c9d1955a9cab16ecb0e85e89b6b16eca0a959a883b10742b34185830a420a6c4c6490d093456290853127aa239a67ec65b257133a619881de98fb05942994bbf8172076a407c18b101d23b60b293fe906302e4252480f87164ac23fec3a1277902f605e8c0c8f431edca9985f39caa1fb20e1c5b502ce1d8489c41458eda4f2a05ecbbf017a19643fe8145039e3cac2bb94d91ce61e8440781c30b9a55a42f984c509fe20c41d58d89070a31d4a048c76906339cc0e78c8319da33ccaee85c5081a4f1c67b40bd8ffa05147958bbf0aee53647398831101e070cab4923719d233f405e8c7c838739cc04481cf11da34548ac83cd030e154445591d511f258fc0e189ea9a2b073cac385bb11f251b447d88fd120e056450a8845115a56c24f5d19d106b58ec1e648319ce63cac407883105fa3012418ce73101e301479581450ffa39cca6c888711da0224418883491db0e149f1960518f520d67398145039e2efc2bb94d91b1245641e68655030e229445593f9108a475447c8ce70b8a4b4a418c8870f6e0e94ab387ed28da05649fd480f828a3bcc79547fd8f423cac0a294d91de6079c7bb83bf07423eca3d0c14529b2221c79593e302b251b460b4145a7ea53640a287a1039e2efc2bb96330ffa19646c447fdac6648dc53081cf0aee23b4a5c815902ca449c6da4653875631a20a2c7a11e562efc07c81451f620de41c283912b76297c32c8fc7039e09342bb85bb11f2139c47d88ff2aaa285447588c303d610d421e8551032a00843cb806d0c4a203440790f510ba08947cb827b046e3e620a2c6530722297c5df87a10ca60e44add814482df0bc47d04145872223e447d962b152a0e440e788f911f628540f58191032a153c06a8907115a23fc46188fd0cce21142dd838528da07840a28023013a142c3fe8a8d106a3ea40b746538f42194ca9e8a5f039e062c8ac465391f2241c45683cd2b7623e448388ad11fe47c447e884511f6))))) (q (q (q (ReplayFast.packedGroup 6 0xeac9fd44a790b2259442a88d701ae1ba425343f18c520fc4a1a8908ad6f0164078538fa71e3b82855c78d06d120c6206845b106242aa254c40d09a612a29b8d371289d3c2e388871b1e155ad60e78857079e154445188a52356211494587dead671ee49ba56b184164f8a9b9d3731ca55abe0b28530ad5b0eac94d53c7a78e14dab55c047031a06d2b54c75926754e3e46d88d1271d5a2e0c581cf07564252903d2070f91120e424884d119a255c3e4858d0905536e10283dca56f171c0b192b6a87f05648f04c7d8b8231f2994c8df0b224ca2943c3d3250e06ca9e0c93b128625144229137115a058c1c181db2d1606ca95fd2bf03b52096a6d93c08ac703042b18825287d0fce05d87f511620fcab53c01301a55a961f4937ead4717040b281dcad431a0422a569f8f02448ab4ec20923254d7e9af8159036606d43c981acad3717442d85699839e3992926d24d1209453e2e383ab039e2564b3c8e972d2a03f4198914f03d950162e685f12ac247ec0bb87a50f561e0c922862d09165012b4bc20d2325384e8448e12ad2b073c1d581e1108628548d5942b0aa24cba7d6c4cd1f595a4e3c1877f21115a4604281c68227044c2f6541b839e0304266941aad1f061c0e2568d8112071ab45c10707a511ae354846aa5b3073ca2992d8a733174c3709398ad131234a965687896a1c12aeac19b2ba936263178d88ab97186cae553b98c7e1a749dc5129a1ea21c46c1860122515a1611d958d0cc1426e0e780d721355a0e3b887e2ad03173c1fa8492acff16fc3ac9230acfb06640b881c4abb70e340b2806b16314b2e96585eaa203196c88054b7a36614daa53c0fb036951761ce8e950f560f9c359945c9f5f073c7d740a7814e034a85bcc911b7352dc6a64d719b7235c257fcaf907d62bfa6cdc7671b3538466dc8b049ae335c458340b1816203c26dccdb916de1d9c5b04db98eb61d845b14d7dac6e2b7a6b8c75915fd326e2f08e10992f067485b4a17942e529c4da4a19992e35f46b887671935015622280550841189e3138a189b631d643ad8afe996b32d46dc8cbd0ece36c2ad7d5af2bb63162b3dc19f03360eeaa53c759294d59e61d581cf0f5e46742a89158993b196c1c98c9c8afb063c7638163106e20e447388450b1615f40ef5677841a3bca9aad355079d1a1634287850acd59d62e8964cace70dec8225333a08a3fdc12890148247066c0e48e4b02464ccab38d0650f26417ab37c3d507b23ee27eac26904ba3f52b36c5e1076a1e342b385a70fd91b4636887d0acd70db48ad529d8b824a72b34c2030bf137be0f98deeaccf188cabc566591a246ac97a854d0fb9598e3b8915cacc31e141b2565f8aea46b2afec5cb2bf959768b592fd0062060ab2dc64b0f4d02b605681faacb3412c1ea9020acaf0db41e653538ae64d4aa08cd8f079d24ce2a094108ed70e0c499876a900f0e3c40354dd87425372b2ac7af2c9512fe27884beac9f0b4c19f82d0abab080cb2795d4aca71df41d489eaaca3017c123564f815a07dab15c38102d14dc6b1588fa9263228c498884f235615049b8564d8fa6191e3d587a50c8e4b3a0dbc18f06fe06dab25c377233559263b88391233954be36b87d08da71b4c30a4f018ae2103478053fd899254bc9fe88faac8f0b9444087fb2b6d443e8879128ac8b192c87c44078c5a101ab21c69722515866239842d07dd58462238400ac0f23d4378553b8db6125a970c44b25c13d8e009800f01293d4e7d08f6301fa3d4a048c013001e0242a55c7111b91502e3878dc8a803028489780dd104221e2437c86f10f64ee611d800505394deea96956508a13b960d38ee526af16bc0fe5347875624aa99fc37729554b863168688a43f143c2f8521b841a430a8f5c579243d01f620d801900fa11428a3c3ad27713eee07180771f7544d61db9220a1970144a814f7f83360724725812503aa07d277bc6110635234e35f85c70f5e451c8f588d29a2b083c8614b19a6f63b822b1c8d1142a073c7d6447d8b8a449c721815907d211f40ed450589fe158a021c08b0b9e0fd48a18505008611440b9841b01924d5a569c77d28011f367a1843120b5183e23384c2828f005400b80f0827f432c16b40f782a20762065c60f2269031e77b820b0116031caac81c90396066407b80cb2c32060a07bc0c70416022c17a8ef7039206740cc961103965564b0c80f7001e060a063c20b01160bd4b238187033606640ce80c70b761f345778147098a04fc06a933e8f9b15cc105808b05ea581c77b9647033a066406385bb028e13ec262813f01aa502c0cf819b030e17543e685e911f623f447f866711d62b4c7bf928324362b5458c92b90eea54ec32a81591a29486e1058ac519fa486c57a4ad38ae6590c5698b1519fa2d7a3e6c57305ea051c26285e911fe23acb2487cd163a2b5c67e8b6a8f9b051c26285730bd223fc47588fb11a24b843e68cfd0cb62c4c58a934716211f362b985e911fa463c56996450eb21f32970cad516be4b8458c564985ea04fc06a9642a68f116c3ac934709494cfe0e7933f0bd9591e1059238ac8b2b5c56a86bf159d3bde105808b1dee5914063819d247136762e285c71b393dfe0e785730b763dfab22c08b04160bd40a3850f098a072cb08815915be591460d54a58eb65292b22cc171cab15cc72a56438ae6) (ReplayFast.packedGroup 6 0x1b9488a55c383fe066c91c55b1a13e311aa9dc3912089525e32c9050a807142c067953aa7cb140c36d96809bf7081c6fd53e38a26081c6c553578bca085a772c3b91dc93dd61dc9141034e4d5a196c3b72de10c9e193832d064a0ca47ba53dfa7ca50aa9e1c26f04ba40229cac20d27c54d663c095c2a1bb031486e855a8b2715242c951958ece465298dc1ff27bd17d62e685f4a62f0e340b45311a3a24a5a724c56f1c914c1e1d494fa9fe715ccb544e3787364c42193c32d1c6e0c8c1938ff2a5af0a1cb1f51d98ad64b8a8aac1cf278650aa86ac5a70b42159a85cc57125ad1b0634886230d824354ac0501d83c204440e693949f9b15ec1c5925e91eb172c2f847e38daa4552313c8f510f5162640e8821018a000406d44c3865e189a0e4c53702c6500a0e2c3df07ce04840f994d282470ecc1db83a5024607240e2820904020f5c0f98c171f9a2fe460f8a550efa26bc2ea8575031e306460e84ed20fa16ec47d94b32356158c2c487ad0fc6304c47387d30dca102c2cc84c2838b0dbc0e24fcd8b7226bc5fc8c1f183213b43be90b89f430e7c7dc4e478ad619648ec436f87662fe41db8c1f0efa072460c8123135e0e948cf8c15232617e48618c1d098a16cc2e587af265e30444ae86bf0182232c723847f18260fac27b8c0e8393048c1b78209298a26bc60781c914aa019ca4b8c11233e30542de94c5181e0fac2b585f909fa03048c28c128393525c608919f182a16f4a628c0f07d615ac0cd966909fa07240608c1300c246125bdcfa1147e019c5bd4fa180ca01a452c436f982e07141eb820102460ecc1db836e87ab4754884436f874a26bc5fc8c1f14aa1df4b2f8c1d06de306cb778c1502ca0f521b7c36f201922f61b99044838b305c0e28fb887ab4d6460a93172a5e30420e2c3d5038a20c61cf8c1c838b048c4d783b317f20edc60f877d074a597c9a58fa114aa25744b18e0f108a47540ac81db02164422091c1c5182e048c10283b3076e141441888bd031e578c6348c4d0bb21df48cf8c5529a247dc290856f02ca30d4620931b1dc122f6af18c048aa7175c2a9483187662fe42828831024608141db83a5117a534460748bd831e15e47bf8165117a314467f91f7188d22f629085d90efa4d2c4ae895f0cce22f4770840d23ee30ea7bfd19f182920c60e283b71efe318cb4e8c6e8aa7131c20685210b7a0fac41688e70aa6232c45f88d710613dfe0e28205076e305c60e85050bee304c3828c190dd23f32091c12314a907160918a551efe0714806c53711fe47c4b728be29eff071409183b7074a38e41ce8c1d14aa3dfc60f4fd7874a53ea7bfc57529f538e61028fb886df063c1bf8537260e24da0e2c3b317f1048e935819b040a0ecc9ef81c52b62066c0e48ba300fe2fe45f18b771efe048c1b78fd7203a4034b1d825b1c715c667f48c16ab635c64102819b247256c460784cf182556c60cd820501ce56c40fa5719982e1314b345717a0720d3482256bd84c64022a38c28b28e20a529efc19b27bd518e0c79462aa2b46ac422928b234d4dc626a86e926e1479617083a90ac6479249cc7b7127143260b19286a0ab1ba482a4943881a1344374951526c92506033865909d648544a08943219244dcb5e542d881a50b280fc251203d5c563b8838513d51da663e96af0c4a1da2b89c3931e7d5c463c293f2ae1f144c6c550eba1d65832b86c0c12c1a42be85781daa82f05e429e51a585b6505a737d4352349225e0cb889706a907be26c81ee8ac746ac46886e909b239ba266c4cd0ac507be1d581eeac2b132c35f87af27ae1ba4b32894a83df1ba425380d703dd520e2b68759290548b61c8922ca69b1d743a8934c91b3062c46c4831ac2a0184418570b840e578ab84d4c7117a162ca1e57078706059c94b57058cf61eaa900c57924015c0e1dc92dcae03239c46d95ccadff172c68a53a789a64e9ab7ec4ff2db95bee1c8955aadf3170493156f78b8a03040e78f812109588687d962080eb15ac1f584c7081a01d2956c37725595bd60e78928add3253c8938e430c5a00fc92284470a0e1a1a8a6c1cf27fe45340f550eba15e3b22802c1cf1fdf4204b7488509fc30a045034fd79fae4074806824f1fdd3f5e8028fe104ae3f5a802c25104c640122aec5d10a4a55848fd87ab0f4a18b401f855d0f061dfc9408615259e43aab79c6110f1e0c6c1b256f185fe08141f2538d80624e32b77c5d125ed48ce1059232ab970084ae556ed84164f7a807c0890431400e807826720053cc67ea8f30add707a447d85430bd15ba64228ec8adcf0834af1555b839e15bcaad56e58aea3b1a9acd5610ba255349ac56e38b8e5872a03c4f9280d5b860e792e28f3b1dd40b6879c8b6b059c2da479d8b821e72a54c0d7296a52a2b6fc2051d155b7610685f8adb7141c4a755318b8254c2b6cc5c52835497e0e7818b24bd5b5e42f8908adab073ca5c52afa33e4abc4a756d38aee531ab68c50d129d5b3e206857ca1d743ac3e756cd891a4912b65c62d27655b2638c8793086609d4332558d8c7a198cac68d82ad8f23c437856858c7a012cb42521184fe48426f5c14b1bd55b1631e9684ad87083405e56c180ce0e44275865907a25afe45388c323e25af6a8f91eaa45b059491656bb87065222961c1cf0b764b0ab5cc81d01894c2e0c7930aa86b)) (q (ReplayFast.packedGroup 6 0x39ec438887d044a12ec43a888b0d3a0c2c78744bb84e2167a185c745065638a413887150c7618643c9934e844b38cc04f8e7b10ea245c445885f063e008c0a5832b060e0c341a4834d06ea0de42ff8603044a1fe402291031cd63c3c124c22900570924742400786160b6400382290976377c23c80b9004e3a6404f82d32c9e0ce46df802b1b9d12ee05c8e9905b214942ac810705a6593c19c81c7097609bc50c8e2d0a5a06bc5234a19804e027c23c90dc921b21c42ad44bb804e027c7688e231d7a11e4015c52d0055001e11482c71d8a0c2c25d82c7000e0cf471240078616286474c84bb058e2f2c6eb8107004e027c18f8ee7121a3afc73d90e108ea1d1443a8e751dbe222c408864b000e2ce4211806e979709bc6eb44bb8a5a0b1c0ac8559038e14947628dd7097609bc523490d9432189431785271c4a3b9c19e869d1d7e0a743a2887521b224341f7863908461f8c343430b9dda0a1c1f480b90b4a14942cb82b9067e0ce4163839b09360c2c6b08ebd1d8238847388e9d08f214b412b8bca9ac3155c2ac830b06ce02e42cb83e90b4a126c1438d610a5a388c70f8e2d08f2387412b834d1731358605c859707d2169424d8287004e3a6404f85251bde2f2c6b0802b1c3e38b416e8ba89bdf0a1c29285570ab211e47578ed106160d9c7408257069a2e6a185c287140d00ae312802b11620c2c438855b1da135d695886629acf059454c4b619026220c1714b5f82424c925a7c34b18e12d1630e82550c7a198a5a1c46d29cd2ce631587330d0d28663228a18916710c44594a198a4e18aca224a038e561a7c38147e9808e040403745ad84fa281a25dce25035e375a25cc5cf093112ce31f95b722ae1bc2257d0db23ad0a46304860b0e01015e0f983d9212e07cc1ec83bb03e60f6409382131bde015c259923f033e4354257410f8ad648ba02bc3d9024e07cc10985ad00ae07cc09383d91bde0b641d280d505220f0c95d819f185a086473e894f1d1e17c42d984b90976359c6ba8a031b0203042b68759039e53640f6815910aa071c414810e897730bc998896322ca58a225ccb41167e2ce491842918b5a015c0f981271e2e37bc2ef83d9043239f4b0c9599129e0c0474785f116861f9c20185990b3612ec3f584b91936159c0f281bf052208a450c8c211e9a30b23f3c08f232112ee2b087e9097516b62d6805703e6049c78b83d91bde0b641d280d50426086473e9599129e0c047478f1508061f9c5a1d5cd0f511f9e3f38b43169e2d1426e84eb13092d1683790730cb22d441f58b6096872d0c5a7898296872d3c5a18b49168a2d2c84686bf281e1f123f3cb5f0fce30d25afc98b169f073c72e47e78fce2d3c5af84df21dd1f9e62084df2a96073c51045ad87b207cc1e044b78bbe155425b85b080af0f646f7812703e6015c10c9599078112be1dd959707810cee6ac84df13fd015e1ec812703e60eec1e082192c3607cc0938def07b23c5c89683010512562402b8219212e0eec2ef82132cf60d9c2b3890302a6016c19d909d03e2060c2e485b080af07cc1ec83c1024e37bc2cc85a50b5a11a4076821900ae016c3f384af0be158662d385570b2e0f6409381f3043258643f5558987b2049c0f9821304320c041428def07760f04b3d91492b12586e2cb85a72b2e586691f85f0ab131e342ef8c9b25da192402d958901da029405782d4a12f425c1dd50e18d3a4382ae6c7850f020f0a870cdbd21c20a72ae4c01b021201ba0bfc15302fd33d6ae489b68bdf33d42f755a382ca4d1aaa8c7592b9953de052811f096a5adaa70c73129d524c61d58930a97f35f460654af8b825872459c02111654b4e26e92d29a4315cc6904fd9805a3f62439c01b10e54cee2b4933a836f15ec0db54678b8e4f5a9abc1e726ad01d62de8074a75b15e49d643f1805a0fc2855c19f21554f7e2b796ae9bd71884b0c44c384d2130a1b7c20906dd0cae1958deaa61b047cb4441198232538263ec56f18f936762dd8d9c8f2b1f043ca50b18b9e42c291ac57724690d0e0c78342a2770bbc89d523b9de648ea969c56d2619136626c92d2907f15b441f4ad3832e2b4a204c40900694e462de9466a557033cb0d52258ae24aaa87dc7dd244a12a280fd4af0496017487d50078b764f7a4a9c5c512a6163c2c695a31d91254e2e280c109024e44466859112a61f22801c0c11fc72114aca81da9fbb066caa880e29fb318a4a7b89089fa70ef409183c49fa3188c1114fc19f8252fcb334fc1804a11dc07f80c487ff173c1ff4f9f9f823e7c7ee825704be3f8a7e0cfc12006098c13590069f833f4c7e882711fb13e7e1278255203d366e3ad8d9a9f3b188cac04f9b9f3e3e6c38887151f813e6e7ce870d1f35439640f881686c3069c1b04b3d869e0b94872823896732cfc59c87591679434e04e80d921a507762e080bf02d60772b80c56d0a42175c2069700a75b134c9d6495f91aa257c4a157298eea063c473533b82ca4ceab93c95b036d1f163ac87c4ae4b048422857238422578ab90c21129a146562df9194894f1364253547fa8fe229ab8fc5cb040e430a6f1c5b71bc55c76374877d0fb94dce3749372ae37082c1f256f186ee51dab75c165267d5aa690c88fc9f5316ec0e784d701ae3ea4a5a96eaacbf08448cf52638b76498a8d1c20b234558fe1db8e8cac77) (q (ReplayFast.packedGroup 6 0x43da445c00d271521de27685c70bda12ec47e48258ad24b8a3fcc24106d116160088f88868b12eca774339801e4d820e4c067257d04561a28c0d0392045460c41c9a2da0722196c7672de90726445833917c6171c48681ab02c607242bd838b1f9a24cc595832d0b0a522c43b8cce8b0b24340d581c91f9a171c0b1838b12662cac1db85ab13da161437c9407104a5c0c3f88d1701aa333c2b08067036e3cac41e8d231052541a2c2c90d0b8e058c0d581c907163f3449989ed165616ac69785851a2e1fe466781b722fa20e469c884503b603049f28d228b0b163c2c585850af6019c269840d036620dc4689729094658ec66749338af6166c73f9161244e56644bf8b23164e019c2eb84d3081a4b7c0d9858b0b1e20dcb9488d1161658ec251490d8b8e166c4868a93126645849139599039e25c45458a8f2836476454696db152124362cd8d15182d222e19c8be322da222c60d47c78d561e8a08ad1490672171c1a287ad0b3604546878c850eb61f1c4aa8951109644dc47188eb250634244868b21143249646854a19990a343c2cd91df02b228641019387151128662cd90c2921b171c0e79290822b2f8c19c85c70b5e1eb42cd8115121a58fc68a8d4116561d6c0e787c712aa212c4719283252234e2486c1150b8e1eb40e4875b0f8e25544a8884b226e238c4759283121a24cc0b1938692672a4c73f8a2c921b07242e3859b1f9a073c9488a90839316ac54b8d4102c639fc59781cf0316243c4218847142a47c446f81e91d12035469e965f13e2035c9008d332142346a08ac5c70f6e16bc2d587ad0b3624344458a9702c614dc0e488fd11fe241c6dc8845231e230c8f8882b27fe076c3e496e5165e02e435986bf19a60edc0d38d272dbe07f48ee849913e2035468d84c524020454033871b2a3d24363db85af0f5a166cb1f890d0b8e1eb43e387c90eb636e435f8b2f1a4e073c25d91dd11fa179c68d490d92aa212c92c8b2f1cda4ffc96a8d3c911b15cc3ad942521f9222e3ad87ad22dd21de88a86f90ff30ed43c685af2dbe069c97381fd028e4272384c38b02ce1d847c146ab8c5a475a31bc38b2a2d18a610596128c0b29a48224603aba22bda1a2c34517c517fe4d582e117e10d168a483448b3f40e4822855986463e221a2cc1b0f6e0f1c1d183448aaf1d6c925895512a244dc47593868a4f41943ad8db88977171c2cd88452521102690f8212868b0e1482243398f6e3072186d62106d10c1e1d582ad9c6a4cba14fc71128cd089e1e6919d126622aa112c011284d00a6311957d005100d60f981290431001e77680071d320ad41568225063e089c1868307053e087c43288051e320ce4785862305b20c7c2928f131e3e3b743488249084655fc77f846d00690ab618f8227061a0c1c14f821f10ca201411280071d320ad415683398a4a3c7c78c86230e221a4412486c31dfe11b423b862d2c223c1a156c2d90e763c4c78f871517550a7e1868e6a84cf03f46fa4227844e093c12b8e57044e095c00383451d31089e1138e8684931c4434884790d85089e1268225000e3a6418f8525044e008c12482ad04ce59143258339053e098c1328dd32abe3b44014840910c6385477d881d013a03f423c80c488131494aaf831f0c4600a4388869110ca201436184791d950a7e3258339049a59142928e691c0a0a7c4918e670e221a442048e5f2abe37141378e568813102431086c28673149c19c429f81fa0274011881d053e397c062840988f20ad4733429f9042207407e809d0a4a557c3168dc5008e037425080c51cc211b4b08426784920a7c13182671d990a7e14f8e62855b0924156864b1cb6099c77142ad8492093489e8e5b04ca375a124c2490296001c74c8409055a375a204c0071d3209bc1a2c2ad1d8909260038e99055a192c77180071d320ab41388ec4844f089c3258e2904e2388a113c31f000e3a64113814b1b7e09bc7114227849a149c29283071c36099c1328e291b7e5914325955f1c02389c04e80fd0c52089c431881d018a092419cc6a525310c7612d90d0844b3b5c112830d800e3a641568eec844b0d1c112824d04ae09bc1318e511bc23712112c0071d322ddc293959f0d560b642d285250aaa08941468ef90c8a557c30a86751d4a12f42928f231c66385c77f8e4d01fa14b409c89b4844b001c74c82b5068a2ddc35582d90a4e193c1128615061a18dc2d385250aae1fb438087090e8613cc204430d8d56149c32786150b4e155c33a87ed0e010c2e3278247052f004c38342499c5a11e471340079dae001c77683391cd6027c18f8249052e216a183c0250046386a14fc2711cad001e0038ec28473243442d42258a4e14a418e414b84f244f2015c63f0471001e04f80071c46089476a4007813e0c7c003830b0046052c015832b061a0c1c3028349069a0a7c43a87f9008a4c64742430b813e001c0158e310e8a0c7c04f829710b6092470d8ea3061238741a482291ba90a5e4388298800f001c717809f1e3a0896195802b911a21dc14c4007813e0a5c05c831f0b4a14942cb8e7b10ea21c442f887d044a0c2c0158e250492386c71880071c4e01044448447058e1262124c02504c6087a015c88b10be027c18f802302960cac183830d06920d342ff82270ff20114124824d0055092688582491c0a44c4728430b813e) (ReplayFast.packedGroup 6 0x425e4e78e0913bd3b967478cea8b53066c2f085a906d12e461ba836d172116a62d493971dca169c32890f88b530ee40cd864f2b0a091c0fe805f0b52326a83ed08b15d941ce7368be2a0df0b745bb5057a7fe2b7a81fcadb205a2bc281bc5a903e940d62ce81f49f5f0dd47d7502d82da53e2802c1650ade14dca2c90049feb350c7fa8cd4a02334d468e938f1a51401e370927282d30dd40b4500591fe47c499f8b0a94e32a0cb358a70a00305b45f64ff98a1223d27fac18f2de13fae1bb92c9267d3bf69d587c88a5b463c46586bf1dfa14b4af44fe58b8229e466383eb27bd3f860eb80eb00313f6e36a86750e853efe2eb857b2986134c206883711a25464b944fb7870658c27cfc3a12ae13e6e1c190c89f0311b4ab245578b8e058c2ab4f4da6ce5204a334f2f83fe3bca204c40921853cae3828f909c0356d49538e008b4b13ac4af88c30b490fce27583f29dbf079c10987949d53081c76b45a58af6019c92b44998b4a3aa476f82c1057e1262791c3691e920a0413e902c9e3f082caf14f1d84e64ae23c4c78906c9300662d9005180139061148e372a520b3a5ecc17517b138be1058e4086df0dbc7174f059e0a078a78cc2292475003600696a69e2f143c2658fbe9e2b0bdc7198f138736457a1c3c3870301254e35f84e512a53c3e09183de9e1716642d587d28dbb08547dc43e3876e08141cd83e2873b0e742e98e950dba5932783c0d7081a134ca104eff82c6480255bd2c7156d24ce1d983dc880f1d0c2498407093117ce49985f29df7409c1ec90589dcf1ba487d4ee38f4e071c7f083689dbb07fc76bce8b0b5e450276ac10b0bd93b462dd94909c3f023c70f493d927a524262bcfb72b5e315a766c4f5092d3b2e96791a88ddb1dc47b945478dda1a442a34ec58ba65acc3344ec38ba60e7c37092b49d8304549f0408587721e3411f819b03fa249c2d4808502ea4f7464d46d38dca4c9c39146c98d921b4a75fc38507a53af644991d5250a17aa71ac0610cba42e21eac3d512a919a633487aa9b1f3adc2a88f729a770e6c8bc48a991fa5552066c3932089032606480cc8caf1dd41bf90348b03123416b43d187520ddc2ba83d0886f0ddc21b449d8f66096424e8dbc886f0ea42ba83cd086e592a1e8cebd07a210de2c08d8e87e756d44548829114e47c417080671c6a47ac0d98117086e195c0c4818d02c20fca49ec2e11a751dae10192fd127a00c473b45b98f5e59242dc8575232e57dc8d688fb11fa241c3bb877b2356463c45687e127ae0f3430f86910ed53af68d3837725a13abe9b3839124fe259271ac0672d7e0f4a464ce3517b90d7e16b82cd2bf24d0a1aec35d06be58822c3d523275d15563558dce896f4ec42c3882e88f71ba43d785c30d7e116cb3288c908f502c62e5925080b7016c2aa85b1096e02c2136cf431fee09b482f4e9d9d3a3e7a6efc57525950cbe6ef90371fd60cbc81f45598ab240e26efcddf1fea0ca482b4ea3809218f4a7840b78b32167405b4e9d9d463a742af8eaf2042093c8084eaf84a25af2751cff51fca09bc12b8f2f0abe3f6a74ece9d1e7e098c79b4e9d84d250da410c0dd0b7b2084441410f8b7a043a5e0cbc115153a662e8920e9d1b084460b4e87873e3a1636c87d09d03050cacf873e9ceb16ec0e78f8103d91d36292969a86271e2400c83130e9939c60b685c1216a4a0a23fc4dd07d611fa5f6d5e117d902b609180ac9cd70044a664e69a8ca2952733c69f0e4e44aa11cc09f0472599a199c00f0665398e9058182880f00ec2034e6188b64e4237fc6ff1f35055600a81552851397e1da90aa9cbb59bc1f04e5b86f6301a72bc0612a6d2e0e1778b829ca313b4a28907c9c9b4ed421e4e3597b619645e343618c2244320fdc2ef16ed06860d081a703f60d84b7990f89c6704549894e318f1a38a2717ce8d0b3a4a32716c7811c5304543f64bd9841601fc0e5486b8b9e475a36dc6e10ba642b22a3c61f10d50c1e1d5932f0eee1dec2a387af0bb2171c0e78e97060e5a54428918f11d2519c34a861f08e221aa183c1cf060d02b6100819b015a4c0225cc37312990cfe8f68bd885f704549ac419d8db6500c067850b25560b4c44480b509710666604926f1815060e18b87490f4900f6b3b820d01125bb417d9395033a0664a38803d233e060c19f83e69523139435f8a90828b23e4480892f0b760e3c16e95d92c3e0514914408d811a4caa713c207232538960cb90068f631ec49f487c89c47482c5fc4e1f9c3e071a710c4e3289e05b447e884524f9387e0e5819b043138765fc9081183d386e8f08c109c2f081c4d74e1596ee383e1d093c89c0b58249694e038b8e474470148cf8182212c467937d1d910d0e8f8834302b206da700c5c709ca030435f8a911d9137beb1083669bbf0c84192900082ff00440bf83409baf1e048bf4dd38b8e4cb26e7ce43239a449a6e4c2031c1d37160b6929d1b7f42cc77044378af2230c8f8939b086d36e602884b5024a34ba6b0c70d1b9134f6310802707dd34e6386936a9a5f02bc0784a49949239f45264d178c3a09b41114d15813e094c8704d0b823a540a642cc2915d62fbc6298e0918052f2e2e7925096730404b2190df05cd2a462c78591240e1202523c4e72a822f4a50cd6591ff20c8481d49ed81f6264a499c7bd0f7e4704a82490d805a)))) (q (q (ReplayFast.packedGroup 6 0xf342a8947e82d330640b4819101c643ec0ea859920e62b7a2ccc52b078e2fbc5758c85039e37c494e8cf52b06210ca479125189630cc6708dc5187d07565fb8c631cda2bca0b4c19102d2038c87d85c10a56307c60b8569210623f448388450cce22b40ea819517c605b4b15853103b62ddc4d783e90172030489286db182107565f1923b17f106560cd85e303fe392c6f781d5296106460b490fb182e16641e383c1210623f4333884511f628542b485c1183e1eec3c2819f1dc6056456f91830a62566c0e783ab237239bca26942b0c4a009c04e87b50f661b9c0ca819126291eee56f85a7a8aa2fe22ccc1690336305c8418901125e241c41580e31b8643ec1e3926b183e0e844d782e109da348c5fc87852d661e9c32a85a70e461c9460886e50dd21acc8468c1301aa43a42cc93ba8cf31df484945a7a9e61b842d387bb0c9219e430a83010462538a7bdc4e52a6d05a652a8169182e516456f476995b20d9a0b4ca551ef605a460b85c1034e0f1c10d81650ed226ba0b4d0fb01c605a452a8f7b13a63ebc60b4f7ba1f6038c0b48c1f182e2fe42e0908311fa199c9ef83e9108a241c45681652516077c0ed93170b1e02e45bb9553224a304c607903727e230423b4d49111fa211449e81df074a07340fb46cd8ba61b320b4d0fb126e0d2407187c121f61da40b4408185e208a43fe817f2a860204a38493794ce05941bb818f126e318a657d6f7195d3de61d090589a470b842e083a91a4615a4a084d2387420b841d483cf114622948d58845234e16443d68ec929e6348a7a8cf511ef23e3c11c8f7a9f5f420c48388ad11fe47c447e88450ad203e41e3821b05c217040b48feb282205949319317074a07345ca8faf03ed495e53b8ab11b8a2aaa8edca3d16aa2d3467f8b5ca2db0fac82d4e138f4a1e0c3bf8e12a26f270c4fa923b13a542868458cd69c1f0ea44e94a4396460fac5924169952629e48418907115a23f442288fb235605a454d923b234e29ac5218e0f251540de2e991da9fd7063c1bb8feb28ee0ea46a24aff95fe2bea808c3ab2d69038e0718c189f6715aca63480185b62002071c0e318393c8e10195fc81c7494407182e1247a388a24cc4991e46159c1d2840b226e0f3a7d7c1870aca06d4891918a81c7038c4d74c97a06e325a14fc7af1086213414f4f1992e259544e94eb389d60b841e795bb114e230ca8f4df1875605b4b5a4c4f87d641a25d7c4f126452b662b386512ca1276eadf8c0a9253170449447698bb214840c7856f0efa48bc41b88e707520ddc44983550c864ab41a887451072199c8d585c124761da48d3492992524ca463e4801871a019494340bf901621340ef81db03a6074405f8801031a018c0da498993b64b1c4c4452d93c2422c4c843cbacaa4b1c850908481c743ec62790112ad2083429680e3033e59dc8b592fd247205640308d491a522ebc8b68d1c81c70f1c07183bf22360f2c56c4ad795ae0dd458e4ad99a922cc45d78cd505ba3eba1e5c20d078e3ecc1068f190745038e282931b18de0f2c6a4407fa7b201fc1de80e2879734d45d78cd50dd20b741ba83a90efa37c41e548dd8cba50b2296cc4f202214b492b820d2ad22b643c2819f2cee45ac97e923902b201847598b2d1a4a346418388dd1dc13ace937895905ba1e9c5d38ba50caa3aca937cb25159645b45914ad995be4b1c5fc452da1f6313c8089257041a55a42e0852d033e59dc8b592fd247205640308ad9039e077c42388df1a563b8468f452da1f6313c80892571a96335c2968b32a3370dd48cd4def83361e14935916b2cba570c29481531bdd404660e9011189e495c93792c72d32482c667526f9656420c47d91ab1d2649669058b0aa4af07fc93595eaa02343ec6a890fb189e35148169083192a23ec9358a151666422c78bd20b19ad3b3654a92591459313e9288ecd24ae2a640b28ecd24a2495c87d85c1189e4d1c5984c4f9a9214141038c4f1a6a47dc38290111e2e34a292bd25714a949662828207151e47dcb0a8a8ca4af30642e08165268e2b7c2828207182647dcb0a8c109d9b49447668c1c9feb3fd454c4ecd983229543d785c102ca305c84188fd108a199c8c7926303b64f7ca33858f01720fa435986bf2aa630447668c12853f46ac4ab829f0fc1494687d8c1ea38f347c9f88d2a95b32b645b651818b821d9c8c0889ea21b073c2b7910ca2e745cc7704ad996aa2b648b68b4c8a67471c29940f58efa1764840819701e948ee0b691cea45f15bcb75520787523fac51d51c3831e0ddc8e151eb95ea5954514452d841a55a42e095bf22a20b740ac939503962f44045852d09ba2f223b4c7b50ed1473e1b69652a32f14ac7358a28a10b28d451e8a3b260e28aa7f5c1650ade3faa296c1cf0b8242148a8852d10a145ee1dc95d4a2db19747595161874253ca8abc37522b544de9d288a68ceb182433a9070a26305d4b48512b822a4502886d707239e4a72881c1cf165d43f627892f09fb70bcc7ed50df8f1a0ee40d387ed0b5e3a2c86f81fca1f7452460d50ef8b8248748bd93dea1bf049c10d4e0d8f1a0ee470650dda6061b3c91550d5805e3d8c06950d187020db456450c998ea31dcb6c89c0a00314ac80050b995922c3caed8b10a16b0f1c856c3bb28e542ae1bb8375148542862b4856f146942762ff836d2bcd) (ReplayFast.packedGroup 6 0x5a522afc1cf2116214442c884512ca07847498cad0182273a2a5d6e72342152c2af92c502da25fc592807f1645157e2a5920b2dce46842af816d2dce46848ca8b53131e030433497051695157e0b68b1d16221b6c4be454b8a962c1c2af87b9a4162bd22afc18127da2b1a1f6c3cb0786002c04090fb07da073c1d5855f289619c6736920b18e1157e29583c72416321222ace6d19250fb690583ec882b45ac807890287db446c1f68b2b236a0e041ba8af48803022c288845487db4fb4564923b158d0f2e90590fb0102002c0c883c307960f1c2a5841523425c14b7383bf0f72157c1f687ab075614ac33884010fca277c67182db09be0fac814873720cd1f961d581cf06ea3fbc50590468abf0eac4ac967904de095c3d58f450abe405a3dcd0fb0102002c0c883c30796152c20a81cf2dce46843dc93ed134e2e7c7f78bce8f730f0c87d8081001610549f692c71729105690583c7077e446c20a447581824faa1e5d20b0016020487d84750796386488d8cd5039e512c6a143cb87865a641e54475801643ec88d83c7077e020420acb0b27da2b2c1ba904a87db468462243cba58e300a1e1c19121f6020400583c32dce2ccc90591a119ae34acb7b89f4878743ec00583c32416446c6a281cf2896335a1e1d0fb00162cca1a4ce09195d0b7647d8a15214107565b29655162d0646040800b21f614ac1e381910bea085c0ea83490f0a45fc549908311fa199c16e8ec500223dc45354349878607541a443c383aa0f2c0e787ab07da19ec70c925683ab0f2c1e385f5221a0754b568e19191907560b283c70bea35140ea83c30f0a10521e5ca2d078e17d410b93ed1f620e345654191a416020400587b924a21f9487d852b078e0efc1e585e523425c140c8851327da11d4990840088eb0eac2e08475150a2aa45578a4907d60dd4823447587565a54963906920d611d453e43cb9fea5a641e58a828fcb1704ad147b9a416020400590fb16661ee451593ed0fc91ee60058b3121f62ccc04090052caa333cb8291a127da1ee2400ca8522ae29323dcc7b90fcb481c8f496550f770dd451247b9a17228aa1ded6992d5a2a120fac3ab15d5002e905800a80ff0304334400ba1f6020400581f5183e386403f928f0b820f1c0c183bd0fca305c2b49083120e22b43dc87bb209640ec0b6832523051f969f680808fc30e045d047bb8f762e3416d94108f770ea463847b987522f848d28b748e8b2e445ce838118f501fe03f8e19241644da03fc52b078e07fc0ca807e83eb002c04087450336080c946859d03ea5314b858dc927b201449f68dc08e8b494460b8c1d210623ec8d58e931c45075e0cd85e303ae3f8464b80188dd7138c72b46e78fc60b422ccc375230d02fe328828c8017020405f800b0a97173497b44f3908e076a005c081017e5c2c87d800b14ce5c2c9058191ae0a46849f684f315321ebc2a58599215629e2005d20b01025c1487d8081032246840054191a3425c140b281911a551b6e3b380c1249a076a334cdbf03b516662e091e914f629041f584df05b6233c933454b92de466c4b444f3955e29f452281818f5e466a005c08127da059400584f30a9603040ed884723e2237c7708b97071a06022a5c9d72bb6265a279cb9910022762005d655245e0ddc1d4800b23e22f3c50988a72bad06460c880c103b6211c8f888df245e3b84672419193c2470c50640bf810243ec05f819114a90b762b485c10a562f04298816d05b9126e0b68a6a869329e491d82dd9c3229aa0c8c5c10a56059460b849b210623f447f88450cce47c49ef922f07d20d2427981a70db238640088f8f24c6076c0e680b908f20b740c88c8889e733247f2927d0cf645fc4e985610a22113a1a4c5d30dae0d2493c449b982e07541e1878502ca10568bf91c68787075436b878527da45fc0b285c11762347c1c6806b036620e48f888450cce23fc0ed93df121602e41f48d3f13e907561e1816519ae075469543c38dae0f0c66b43eda4f21ee42e986688787174c0b2818f245e0ddc877883924f20fa442283498b562efc24d400b8ade05942ec85c10a424ab40c7922f06ee1df41d491c321de20dc41c880b118e18941f68893235621141a8835503be4a2c3a2804f0c86074c0e887e500164c54375841483ab063c917837721de47fc41c8475112102fe52a90fb0102307c60b81d5183a4cec2e0908311fa199c9ef862507d221140b288ff23e2463c47d91ab11a2241c2b487af28ce498c0ed86b308f207342c781d30172009c05f81a705ba50442a587e1036a092408396b912450b761e383a503ee304469f821a817f02e4359870b199234fc24b8f1909e6140c05f8ccb198e248c72986eb0d8507561a489371fea5954749896323aa420c5494169870653b2071c37706ea293a040cc1901c605a487d81d505ba384c040969717c626bc1708df115bd0b767098af317ee382478b40819cfa464c2e683c70812084c7fc84ff0e0a020416e852b002240047c886e915ce2fac8868a5c85bb476c0e79257221a2fda040d1931cfa0f1c109813d09fe1734204852b24160f0c6be8599205641b416e899d074202022cccff91872311c60591c314cd0756071816903aa4a3c29580111c4e0f1c8008f89135e0b847be830105820afc15c82a7049a3d420eace1301c506461c1816513d6)) (q (ReplayFast.packedGroup 6 0x2d545b981bb16392d568a487a50d4628bc2ba876d16aa312c1bb91ad163d28be51785712109312ea5b8a2b23d228f25aad14922352ae60ac91e116a92a0e1a8914903aa28d651a876d0f4928d655c81cf146a312c67d95471505312e1bb91ed157528d6b3c915b19f5075651a81d516cd22468ad8c0287072b6c86883cd115647542f585711bae2b8a0a0c40706a205041c18c1715be31549058c5b18125a644488c4b2cd6302a62dcc052cd63304b4c8cbe98ab0d4420381410706305c56f85e10f02315460c8c1d033e14944488c5b02b25a3456c8369074a41bc9614c5ba7fe211460888fd008648946074c5595be3154602966b17e1315662a8c09981259ac5fa4c559122312cb358bf898972fa45f080432116504c5f34c3f969a4fe45874ac796122bd40c08ac6912316ec4484abd96aa2c449fc8afa85f70f1c17d4aa582ee0ffa526cc7b258e32ea491cc8d2cd6300a21accb92cd633e21c1c351028230fa0b7c3830af2497a0a0c4071492305c2dd840706a20f1c10b8141241610d42f788c715862af454283a90cf224c49fa92a10e2e05bc52648c7ad5a4a6c1d38d008bdf482cb4c8a9b2d3216ec29b93d511fa248c4228ced0a2b50fc9ff4435a41631220a0cc1d080e0d4460b84352576312c3c083c7042e050452a43458bda48942709623151505060e785bb0aea062c29b929b068a4d0447e83a526ea1fcc06a884527fe07840ac80b923c214f43168fc30df605042238514886b312c2f78a95118e477452d85bb09c210d453c48c794f2422c50a9295151517beb1b929a86eb17bc4638c052116456c50a837511f6292caaa969f0ae22a92463c5ef0b76294c4638a5b287e45422f7c57527aa14dc60288fd108a232c8c793ff0bde05648f08bfc98972bc45168aed0a6e23f48c788cb108a15d42f78ae5287e415a624cb31145a15d429b88fb11fa285442288cb231e31242f7907d1809312658587e502b247845924ab995720fcc67c483594be559c0e7818b106a4562524d27b149131161a88aea987f0f1c10b95ea98674ffc8a688450a8622a2323c5c7039e59e474b83070662452a222c18b2d7510d68df908a87e70ddc8ad4351801610d41a88c150b9a39f48fd9561007e2aacab090b10916191c3e74351886a002c1a882031efd075e101819b0b9240646c58c330a4a178c3c2916b25fa431c0b981d7088a588402a8ef706cd0d4660e8435080e002c1a88b9f229226bc90583f3279e48f45fc43f39536335c6a583771c0234ac1f991dd1a3d30ce0bc8dc897831df41d4837713d52efe0a39090973f4fb493b96e90f552e66101919e972321148c791671d912e36060847c955749143d5457d8af217242be876d14171f1c6e746db82c6171ca45933f0b223bf221ac35100161b6c5558c17141630544d7956107d214940cd85e3171a1e142b387a72dde102c32a8ea7183216ec276949111fe303c461857108692e3629d8bf923f605641d491cf0b7624f4b778c8e9417305c60a91fb02b2482c5c68a0b0fca0ea43be85bb127a27ac54a93ed21552e364e987e512e12aae36d83510016305460b8aab135e2e7c7114aab982a2e347118aab17312e3660a8b8d17223f244d64b91a4162e425c6cc1515562e325cfcb9f075216ec649836d239e595c5098159115634a48a191d5121634725cfc3a90d7253ec9fc8c890ae22e768ee8c869417282c53c4b99886e2a6421b83a90d7253ec5468571172f47745454b91971a277c4b78e0f0b712e3621b897095930e0c0b18540893b0ea424e83ce9557066c5244a7ba292318a527c0c124465832524c179282e45a40e38fc30f552916a1f8d9e94833064aae836d17c528967e187a6942746ccb0646b981825834b8688fd02b221144658ec90b1e41fc1f4853c8977132435c94e488b314942c78459097616c21e8c0c11522583a1a8c00b0db60d44b8f82071c4e5c2c8cf8505187a31642e28c552c2a31221a8c00b06a20f4249bd00728651276451951511490f4660a893714a90d5642289c686a3284c36d41bb8a6e23fc8f888fb2356224c2ba877d07520ddc0c783d10fca0d548d393c706a206ec0ad849c9427305c9058a0b886e2fe24e3c59d039a4a4241ac37718050c363c28525224a0c322a0c8350a81269e0b1926c8a8346741e685510a824a224cec3a906ee59548e98dae932f058c8e749698a4a57e4876495ba292316a49bc19b03fe4ba235cd3db0bd9030e06186b89123138444885ec92472a1c6808c050a6e1384448c8fd108a232c8c78890918f13842f688fd108a232c8c78a6511231afc44887c88bdf138435f85ef112357a494583e912b51f961bb94e88db7452460f455f8b7614dc2f585711555152e0b18c94880f002c60a43ed8b8245ca1e5c6d72a5e427c28385cb08c24bc415f840687871ba49c7419189e24e02005c00b1835020605c94bc80170204005819107860f2c1f691a12dce152c0e783ab0abe382494e91811086482c50a88d12c52035436d92c51cfa13f46648dc513ae3eb466f46db839e4a7442188d1142a382484b8ceb1f5a371467890a919c5157e2a596e72342157c73e84fd24164b1486481cf0b821df4845819710a221140f086690182270a334cca1138e3ecc654455f8a965b9c8d085c10abe482c334455fadce46842e0855e8cd327046408c750182) (q (ReplayFast.packedGroup 6 0x1c41a883c7233e253c1098169044e072a0b4c1d502d22c720e5ca3d03962dca113c3c7233e084c7fc85c908121e04505416989fe143c284816883ab075451d8997160d07569fc91ea83972c2458f850f0a122d3455e85790d7e1b6a0ddd12702f6390c1e3919f129e084c7fc8aaa81c70d440388407078e038c893815915e62b745e08a2682d32c3c58988d31621050672184ff0a1e14246e79431248a182430586fe81c7449c0bd8e430b92430c9f3894f04263fe4922408b87e62adc55a407180e2022cb778406811701c41a8800b0116038c60a91fb02b2452460b8adf0282194c6194141a3f605643c287a70b7605049ff8c33108a0eac45288fd2c5617b491284e102d22f448ee8bc882d31a0461c4141a3f605640dd8c9481c70d44038800b01163054071814123f605640b481bb875630ca0b4c5bb229247ec0ac8169180a320c9ff8845114a23f4b158ed10bda48945d089e109aa0666672933d19e505a62dd91fb02b245420a0d14923f605645998af7239e2c2a071d14923f605644918b171602473c5b3408ba416022c8a48c150a76038c8fd81590b76050494d8169033245446024199a53614ec53c853b0b764dbc47d834482d316ec8a88a8682831f041d283a707560662071cb0b23f6056429d87e5144d022e9058c5315d614ec41a4071a41601c41a8800b0116038c0dd816905f6072c0a08c092d32302a0e5c1cb2cd608ca0e5c9d12d32273a0ddc169086a06ec1138a4d229e26220ddd5ad0e8a22420b4caeb182a16ec0b48181161616ec0b481bb160e2dcc1b683a9239e595c509815911562d4c8a191d512162d2a0ddc5bb02d206ec9fc8af283772c241d486b929f62bec2b891dd15f106060c0897c82d356b471683a50705038e005835100e2022c0718169037607542dd81cb02823014b1e893c8397072c119c9e12d32277a0eac1150f0216ec0ea8141180a24f4170949109da0e9448087f3125e1b4a0eac9ad039716ec1e3908b2cd6455c8a88a15139626540ac88fb1c3e48944e241bb81160d440388169180633d4adf41819322263c9fc897a82d32b74575897f0b762b6c1b6955d15d9038e07191490301038e0b480e322922c740dd8b1e81c74524071843714524fe451d4169a29207520a0c5bb039e422c428884503c2285447d8ed52b7d022e1a883c700e20864005808b028205a43ed81cb182a08cc2dd83bd2d325ab49fa89750abe138c8ee8aae84671f6c51a41cb82d21f6c0ea8377037706ec3ed81d50396446c2dc41cb8fb60754517896723ba1ae451841bb9466267458a416982d230540dd85bb216a072c6808a2322a25bdc0ac91e11b45072e0e782dd23ba072c1f989e121d633b20e5c97721d62ac20ddd1491b6e2aec67d9587143a171cb7b8a45125505a657481692292264458f8a3d0d722ae43f24169878e42b40ea408b86a20f1c03882190016022c0a0cc1502f245a4a0b81cb27ee2892045c0710016022c0a081cf279a4a94af988568283305441a85ef182a0dd441a408b86a2002c60a8c49188901c61a88407028201c40dd808b02d208ccb8885bb12625a641d583cd17ea0e045c4423397de1c2c3238c6082d305a48a48a7b2e2216ec0cf81cf0a4a08cc42783cd17ee0e045c542338f0a0e94aef836917162b641c08ed8811706ec1a8814100e205a48a4808b0466164c2b2968d02b20bf2119c2330aca0acc200968c811705040dd807101164fcc2c9c5932d3230222c9c7452cf23182119cc6317ee08cc2c983812b39022e1a88141229201c40dd8169044e164c60585bb21160db48a88a1502b223ec04585eb0ae2329a2c9d15b1815100667d8db702b2171c8a842fd875630cc3b683ab039e10d42e3914b265d0ace2b285bb0d465a340ac915127fe33944228571115108ce2dd81cf109e0f345fb836d0fc1089e67d966b197506ee1a88407028201c40dd81690f0a51b40cf9149078e0e8c1e09711044e410429283a506d22b1456c859505f236eca918232844f2b2c1c08af683770d44038814102d245240dd835105662bcc7908af10b762b1c3d790d1044d0ace2dd808905fa19f4149823515e60acc2008593163a0db458345938cfa1e9c3b686a3235a15c461f8af88803089c1e687af114622ac75e8b1c83772c0458b8b6527f22d9a0b4d149241605a40c0c18103765a64b5683bd2cd629d20ddc1bb067f29dcb358a868377062c9ea96bb19050606ac3843514e25b8c526416983aa038c1bb91eb27f22b72071ca3d161205a458f4071a416101c1a881412292038c0bc91691b3a06ec19f808b0302100466a915717be01c45e34401ad32335c8ab8b768303022c0c08b73163a2b5c5a583a90ae2553a0c0c1811615022e045867b27ba10020c0caf31d261df40c083a912c646b456791d50ae217b456684c9011619ec9798ad0867f45240dd9169165636743858d432b0e073c2ed833f19f6339c3d783072d2a25744b1918f22ca519ca1584710b250cfe0e79157067d06ee0bc927b2d19038e1a881412292002c54181bb0abe1eec07188c71001038eb4c80e3150e3ddc94d40e381c6456a3ddc6a30f49157e16e88c715862a140388aa885bb5a6416e855e837745240dd8b7306ef2c7421b8a3a837706ec8a48b5518960ddc58f85b914550dde1bb87ba96ab452479041bb863e45243d286a3145e) (ReplayFast.packedGroup 6 0x4e61c295fe80ab015460e4013ada256648d085c90bba149464d95970dea1084009912701ee42ea02ac5c900aa498402d91a1078e4abc0cc813917f2449c0ac808b0b922954608930b018213ca09cc94f0a2626ba02ac08b00b6253cacc91a10a4a07c410182fb00aa04e40458e7317fa5b645ff4139929e144c09c4055822a144cacc83c70f1a326cacb83a30fda03cc37a8731074a3db402a90271e3657ec7a142fb80b6253c289808b03e2080cacc80f315b6016c4a78513011607c410183c70a4a0bec09c81bd0eb6449c0ac81c11ba63cfc7b488a502023afa17dc1150a26566464d9597074603cc37a87311eda01548138f43020225e20f8c115078e4abc8a083a30c0907561d5808b2b2a5c5202dc05b183106f61bc838515e904f604585c91b65016e60e805b0b92498402d820d135e0b840458be30eb63afc45295951ba504e604589ad1ce625e202dcc1900b604e453285c70116253c2628a9b02d23b344b882e107a22a3484f8e8f151606f4547413980b63074045839103e204e41708e010636311a09cce1703e2022c1b0894f0b920f1c1098409027204f425781d50aaa0a520eacbb103aa2b2a0f8c08b0722253c26285c91ff2427c74781f105c256d418d88a72b52347a0f8c08b072202c64fa89e505fa27a202dc05b14c2016c633805b06da02c404583911a4a03049e783d31fc62292058c08b0722016c1e3836d01f2084c2e4830d03e2301498588a7279e0f4a02dc0b114ca02c41b685c707a20bec52d808b078e03e4109805b14f21dd41bc95b5114e23ac90a8b9680b7089c1fe80f900b50bee2e383d105c22a340458a6b070a1d6c75f88a5114e374c47581590f32450c98f41f1844e0ff402dc5c90bba14943c683b9034e431c02d8ad91c1902c60588c1c80b7069c3c68e0d047e090449391af03e2016a058c08b07220db47008c1101160e441b682e107a6229c19f86590b924c2c1b082fb078e03e410985dd0a4a2e741fe822723ba2e94663878d0772069c706823f0482588449391af01610db652a8e17183a022c56f81cf0316565470143618722196c98b833f114d0d462ff83d2868b35f41e6433fab2a5282194ca5505f62f8a18dc08b0ee2171c1c883d31d5e2294453918f11d64f5c3868dd8863356a44af41bd8cb21ba40de9382861b0bec5f843078e36417a17ec95f0b921344ad442fb81160e443ad855702c616446e98e0312764e1216ec3a123950ace3729264853f0834b8742338d561a0a113c17b07fd076606084e50b8a56d445288ab108a233c9cf81da83ab171caca93468333069c3c683b922825c0c2d787bf1cf207f20b4c5c7039e449c0ac81df108605a40cc41cb910e3fe410941558a4a17342ee87b70f1a326cacb85b10c9a0554210801303b101f6281807d2d0106ee2ef878f083901f6232914307ea140c0b9807c82ef2d642068b4882af1b2c915945681c7163c4874085ae0644ac3c6819f0772149464d8179038e16a404790f10109022e60d807180160d4403880e3173e482c8d08c3d01165b9c4da81570fb63004574415781165b9c4da91a1187a2ba4b7b96d919ee5664677408ba41605dc1e392af0bea055c3ed808b18b105de1e392af12b5022eb3c808b15024fb41c68b9a82af2c54519965516c5050617089be81c7038c3c2840700e205040cf90c71f92172429285dd06a20f1c8938e4322921e9c0bb81730d56110c32484050d0e55a40ab831b0e960f041b0823f061a12fcafe80b183e202c20ccd1ab060d05be2e293108283101c038835101c61e142e483c7233e253c20487c7042614246e740e380e2101c1a880e3028206640b794051a9105be0cc8c05211621644b285c924c23a4c0b7966b198106660cc81bb2292072c17081d503de0eac0e79011079e056445291fb108a33c47648ee483ab501468041cb8b92486ca0289de837706640dd85c924c2072c0ea82e112b2276a0eac9e103aa27020e5c1990376171c2e492612ad206040e58c0b03ab171c0e78e972cf205a467441cb990631d4b0a8c768377073c2e492610f0238b408a87eb129e486c1d289ad05c25804add8187218e12c45ff4199832e0e9c2e492612b76456c90d909c82832bb456e8141280a2bc20c0c20d2b2105060b785c924c2171c3e085c90bba449c721815907d205040c082e107a2127455e8b0907ea0db461f95b51146229445388d1108a463c46189c703b64a2c22c80b90f921acc0cc90fd16b90666275840d26a2128c07d870d08710506893817702b2390c2e49569041a4a8c6e78abd1b16050486d94310c1a1afc16c83191f463e547e5849d06522c220b7c5c924c20bea071c071080e0d4407181bb0aba05bc60282fb033259ac65f4199a11621644b283a71d262afcb718cc082df0bec60481d502de0f1c8938e4302b20fa40cc82130396362a0b7c1d50b8e073c89391dd02b2077c0b48c83067e05bc67241d5a58e0fcc19f41bb880e01c41a881ba8333073c2e381df109221144268169119a22944ab8a8719da4c5c35f8ba12bd2132c26e81988397073c2e381df1086211c50a91f102d22a1c296818b07a24804676850119c905a61d5829f12b1038e038840706a2038c0dd855c81c701c420385c906a20f1c0718169180a28dc58190c3129e10241098b471ff213fc5ab85d7081a15f20b4c0e3080e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e40f896c313ea05540458013070a17240ec95b082ab022c1e3813903e25b0c4fa808b067e004e04583c7027217240f896c300aa004c96282fb2612427c4dc85c900aa17c426287b7039e04e42928361180a326c3c6840b223a3132009c08b078e04e42e481f12d86079c02a852505f61edc2f8815509ba004c0458139078e5b0c0aa832913dd13768d089ee82ab172402a85f10f6e022c1e381392d86079c292815509ba004e0098c9b2b2e12c428c44dd82aa0ca46028361adee3492194c05503ce0f1c35e415580aa1edc0f381390a4a4684747832902aa3012194c08b0eea422c0cb8d312da6346217dc08b078e04e40f896c3137e0bec6238d4b03e25b64ade8c5085f7468463441f18652022c1c285c905f607640f88361213e2b921b0c2fb01160e1409e836085f7015409c82fb08c74b145cc8b2c85f7118cade82fa88c703e409c805509ba2e6426f846315e6004e3db801288c704e45cc846289bf146473e446380aa04e42e483c708e20eec3d08af282ab326c0aa84632b2d13768d082fa88e34a34576436b8dd21c8c49688d12356250a1b0c1f115c50cfe1c2813d18710ca609c81f10b920c6690d897885f72bb40f8cb990271072638a8dd8827304e402a83a1011654ec52a416f80ce137c9e281b282730f1c2e4816f081204e40b781c903e20bec04583910b921a345f481d913550bee26e81c917e107c652881c982de17241e381c90811072e2bf87d68393022c0f885c902de1a341c281c903b226ba0e4c1c902c6022c0f885c902de1a341c2813926123e1419c888b2b263d640788f6913ce0b8407d8f9a839307c42e4816f0d1a04e404585c9070a296c0ec896a82df2f8c0e5808b05f605bc7818ade82df04e402a8319011605bc17d81cb02c60e440e4857b23e20cfc94b86591699072609c8c470b8a058c423832903bd05be17d81cb02c6022c09c84dd03920d840b741c983920bec0e5808b0af6137402a85c90be213fc2818c05248e0e947db8b2c82df022c2bd839116da311c0e7816e85f70154713808b03960e440f8813906d60bec3b889af1282303a1b5c13900aa0c663db8a091b9d0bee04583910b92311c0ec8a0d0cb20cfc45381411d7d07c626e8c188393072c0b1808b072204e426e8c351372552c0e441cb94a207c40e581d5144d072e26e80550b9201c40e58a6712722a2c0458385292d07c652884dd01160e140f882fb14c229641038d8b098a14142e495a912be297217dc055040e221c53341f18272072c4b5808b070a172409e81d91545072e26e8a608273427c0458139078e01541b581cb05f60c645fb81f115ed0c667fc831886c33c0c576431985f60f1c02a836b03960d8426e85c90116084c6c595fd098a11c42968f0313060c644c3452d86c20dac1e38055039627d2238c98b03aa287a17dc36b08e20bec5134471878e01540e58a6686d70d846fd89ae86c3427c1e380f906c2084c8c9805486c31374045854907220d84647813d190d0d862e4854902c614b40458391034e015497785250bba0ff4803950b259e1e3c328836b074a2b2423888a723e20d822a4c08b2c4a137454a8a8b027b13ac09e452d811629a426e80551d1e14b42ab85488a07022c3ba857b1a62140c68c4549811615242aa854b114e0f4cada80fd180a36ac7df8d948a5b137402a852d0aaf1edc803454b81161554423854b03b515562e4930b067e301432c8ce48a9315246458c7123ca323a2a4c08b0ee24f044cb8dd9180a1964663452d811629a4a518a952b6a229c47592151515137602a8e190b920154ade83c7255e137497793e314aa14b45df95088a5b0e9460f8ac917c513762e485f1098a56f41e392af27c6468404584dd06f20e4453f896f171a29f226ec5c900aa468491384dd0f6e54cc6e745038bae5b3a26ec3c700aa4abc9f184dd1c3227d44e98971132e270a26ec0551c320f1c95793e3234207e426e44f3a71a449a26ecf590182311c6448cc9132e2a320fcc5c903f2034c19c9126897f07fc7ee44af875a225a24ec63f0de1120e1bb8e1088e3423c04544658c2e358222cc09d1f8104ae09594e0888748a4045443b803e345a21cc4791a7910de916808a886b17049ef4421804237aa20ece730115101e30e9626880b57740454401a362022a01dc03b2d990e3647c808a80e31e440384149825648fa011c7af0b8e022c1d5933112ba463c3e4838d0bb6073c3b890950a9223a4238895912c645940f680fd108a077c011809d2d16052478d967f10650ffe2bb935e87e715ecb9343cf89d648d21dec7b70d8d071605781c4874f16fca41438d8b8e5a521c1c57b2e51002e3e2800a87030b84b6043778f2235c21bac63b1a710db61bc8cd08637196c46441698bba4b94afe962080b7172416b82cf0152564a02ad19f183a015402d820302d1015602a8c1e815702acac9405b80b6307217dc3ab01161dc4aca89ea80b70bec02a805b14aa0c6c60f816982d22b7a18dc207183e022c1c8857b224e05ec0ac8e430ee2171c4d7836d07ea304480180c1114a24ec4ae81db07a61e7c9b3831b09050db64d7857b0b92303c21d806716ee06cc17982291016024c4a290be86c34c3c68f4329839e2bca18dc6b305b237e2186d415106d0bf6a9182cc85f70ca460e41f1811615ec0e783ab2b2a52e20ccd5df15b5) (ReplayFast.packedGroup 6 0x2f9a09ec1e70c06580a038c071027a05cc3c689b9001605bc73e417393de008c0f3800b078e173496295992b8a1db4a6e808b002626d42b685210046176c02a89c1138a27248458197298104f64fa807180e204f40058e7d0f1a05cc0c882dd0015064602a8bf082e7002c0b7c7b70b9a515c3e74141adb22faa09ecc690046002c73e84fd0a0e311cb6c8d3680e3002c03885cd027a537460c413d8046002c73e80550282301427e85070279050601196f70046065c845808b0eea002c73e80550026323c96284fd0a0e19a461e407180e20f1c01181e7077e3ddc10640718046002c02a8013190632dc6608e7d0a0e0d22011c02315be002c947814100161734038868d181d01c60098c1514aa01c44d782e102e505060a085050116004c60a8a55072201c432c90e312be304a038c071183105060a080710026305404587710016173452a8165072205bc4f78659242a20fc871893b13ce257c1d086670dc253cc4f484350b5606420b7c013182a022c52a839102ca050403887710016250403381b3163220e441e880b0cce20a44a284351bb20e841f4842b1a4a4e6405c93cf022d05ae32c836a828301c4045877100aa05ac1c889c31282323a038c0710282002c9628055190d01c60a0800b0bee004c60a808b00aa01c40ec83eb138629ac0b2839102dd01c600585f700263054045877100aa0f2c03889c314d6322c03381650722376426981b883b3015464440718caa002c2fb8013182a015436b85070e860b640f889c28047002c2e680232436022c0ec82fb06062cb400585cd0046487c0388939144e0e44828865916450c0e57982fb8046002c2e6868d03b201c417d87b7228224e4045800b0b9a1a3410391f7002630541818fc70cb2303a181ca95180a34648e18d2485f7008c103850500161734346801303b230540458d4b1536347c69b839119fe134469585091f550b1e0b283ec83b3008c00585f715bd008e011800b03b20b069478ade83b30764005805505ba270a106cf79001507660ec800b011608342e683c7248e4bbc1d28a2d08122cb41c08b22841b022c1b693cf00161edc2e691cb0f9e0b0481041f182e629aa0ecc00b0b9a0154a6e8be28047008c005928f15e5008e4df805517ee05040118013182a05cc53341419c32002a011c14118d1002e0ec800b0046307207ac679095e18fc44a88eb0ee215b43cd879f01ea1d7412d804f21ad06062b687590a650556b7d808a8017002c60e4139811615b40b295ec8017022c0aa83c702725b0c00589ae827307c409c416b80aa29420aac08b02721d64005815502d606048bd82c72ad20834b73819f165a2c94470923916450b1e09c800b02aa05ac0c0917b12f1060609c800b02aa05ac21b81811d52289a0c0c43712d505ae0f889af2dce022c5fc956906f20e9c60c86bf1821002e60e81d90272307c00593cf2b32468460996d91821002e0c081cf078e03e40458edf033e002c3c6856d0eb245d40ac85db0bba3044481816b0b9646840308b7718325704607865909d63acc24c8635074a13c442988d525ba304c37292a8830310745fc416b81161d642e0838f02d60f4c5c888a48017022c2b6875922ea05642e08b911d92209c423884d11be255c297800b038e11cc72b416b81161d641c782c7011615b43ac917502d6170429083d30302228c45287730ede199c8c7852f00161ec43109442858f0e3c32f95f507a5076660e813903e22b7c045875903b10a7e35990fc843b1b2424941f1886e29520aac1550272022c3ac8af303b3080c7e74181abe21e6a0b9c08b072205942e0856d25660f4c2a88189031a2294453925d108a199c8f890e30eba076c21a81b3086251820aac13918de10dc53341398026305202ac01300aa101460a405581160e14009815502e604e460a856d0b8205b43b08337066a3c249bb821d0606196432d818100aa0764101820d12fd07662e68775110e07649518bc91de633920ecd4ad141a52344d441818116004c60a8761070a0c7c1e383a3208505ce0458385002605ca09cc155027206042e6831903024a3c09c41d5a06a4a320c0c0710026055409c81d5063e0f1c0c082030ebd075618f8a172dce32d20c0c13902aa004c0458c150b824a0c92788df0b222544925898f2dce2daa0aac08b070a004c0aa8c152b6a57bc94141738ee24ddc60a415582aa022c09c81730302555c060928f164906060b98013251e2ba20b9c08b070a0c7c1e383a302e61d848214173878e0c7c1d180131652004c038831f0406315a0aac5cb02724684238413981160e140098c150ada17040b68761066e0cd4181821d00ab0c7c00883268027015400981390a762f8a09ecc752db231da058cc8b2db23222009c01303aa172409c80b1254604f44d740b18162022c0098155027a04e40b9897f164a2c8c0c0820d28122c9a0b9c08b002604e489381592e2a0e9425f89ae8163022c009838502aa04f43ed81392ad225fc79180b082ab04f402a813918320a7c947897e827b022c1c2813900aa172409e846303b2427c608413d81160e140aa813d181d055609c80550b92055460c95bd0be24a3c59384c5171a2c920aad1a11831004e02a81390a76172429280130be205548eb91df239658142208173058e326c18a832e82ab015400987b7126e04e2009c08b078e)) (q (ReplayFast.packedGroup 6 0x6240c68ddf03b6077c139801b03a600a2038c0070356002c1e3821b000e0e3447e8845011616ec1c894b7074a07dc4d38be280ab307400583c70116001c1c881ab00aa085c7d8405580c6069c0458013000e0e44a5b83a5071a241c45683d305b206ac21b8c1500160f1c47e918f0b7601c402a878d0fe21fb476b859b0f5a16bc10d87c903fa1accacf811b2c9e477a02ac08b000e0e44009838d120e22b41e9805511fe23ac47d91ab1832307c3b881c926cd01c60458081000d015660e80550116002c00381ab078e085c3ca8ade80ab021400381ab00c6015400583c700e1021602a80630f1a022c0098007072252dc1d28e2881034adc5f14055983a004c60f808b000e0e441c68907115a0f4c16c88ff11d623f48c788fb23561dc402a86551bb101c61dc81a72282437c76b85af043617cc0fe811b0462037ca7f406380c6004c5fc838d11fe47c400387e5245e05648fd8c1480c72fe40038013071a23fc8f8808b0a460184843857b11d6020432a839111f6224c3ba818f0fca05840ad8071063e241c45683d305b23c745bb8229051e08d41a9832b111e2104409885b10fa087c03182e724261c7c38d87150fd23fec7fe8fff23c63d92031c38d11fa21142dd8007020e018ca3581e080e301c400940818eea0de43cf40238eb2498460a4007800e0f1c0058a550046004c1c688fd108a415c0ac841501e900a69c982e6800f021404080070052004c1d087b701162ddc60c814509c253cc6084085810a022c01183c70782044cad0904a805303d404080072d660e8436c80b10f1a1edc01487ea8163001c3e080850026008c04583c70782044c0e7838d11f6022c60f83ab22ee50d469080b12091001e045800702270e3c5bb400781ea004c04281130f1a0e3447e8845004616ec82b8159039e078452a8081033e370c48388ad079a0f4c1d2800715b20da2089c1cf071a241c456808b02260e3cad083cc82272e247328b8a81eb004c1c688fb142a58e4042408197c60214040801308020e941d58e31183d02160118ade8103004c1c688fb142a02048458c710026008c6be84008103004c1c68907115a022c01181bd068900a636891c0804729540118029002501567a6808a8053022c02a838f06f200a44d78b771e5e2fe2014c081010a015407a8c1d01160de45fc838f16ee0f241d280f9063e0e34483882b11fa211447d91ab0ee2066c00583a10452044c3ee8029183213b482e81391822147c5dd970c82731b843e840298b761c2c36c82f3297a3f7ca71902501721a3c36081db0052138c80e41138b221eb48759161182103d61c688fd231e022c2dd87af2ade305435c81791c3502060458055071e02149a98b77183a08a41d0808b071a23ec8d5935d0b2223f442285bb26aa078416c8081279d0156042819b01ea02fc1d283a9135e2fe40ff91b700aa3eea07ac08b071a23fc47585730ee21e7c32a8085120e22b447e918f11f646ac08980f505b20b6c5bb82290ffa0e8414a81c11f4d044e0458c1d07a64d9ca3382d929024f3a042c08b010a0e145f1408597c6022c1c688ff11d615cca2387710f3e241c45688fd108a23ec8d585bb08024ddc4a68ebf0ea60e9460a8c1d010a26bc2e893cf138e477c980815903821b640ed928b020e1f743ec8f3c81eb49a41c640bfa3660e32058c7b30fb101560b8830f2639008e52a8013183e01540118edd135d008e02a808b135e008c5fc4085871a23f4333808b08024a0c1d284bf1829015602a92ef071a23f48c7808b0b7630740428c151a5a450202ac0b117f2015405f8e19279d02fe3db808b0ae602c41d094f31822030427183790b76066c2218113074a03541de81fd183207347678e1528f10156045838d11fe23ac5fc83790ae61dd43cf8655120e22b40cd85e3183a16641e9941900aa0b6460a822920e2149405f40b1822a45041c688fd0cce16ec045807117f22f8c2009283074a30543d08a4080e3022c5fc8be3111a307202acb8102f2505c8f083e9149e2df2011c37903fe3ec2009cc170017004c0458023078e002cb618a548027004c0118c150b82073c0b291d10271002e09e800b00aa26aa005c02300e20eac04587db039e002c00983c7016207bc4038c1505c205540c880f503b2304c0f881cf03ce0f0452a8c11033e03042729131144203540b98c0f0806313a0f8c023016201c4045880716ed07662b685cd0dc2304c278846121fa124c05c83e91c2a247a0d9c7fd16ed03d60118013182a03d45fc419180aa2f8a0b9c08f214503d629083ab0116073c1bc867915a64f4cadf86990e8e03d2058c13d016105be2e085c5187904f601181e7078e01c41d587db07820832058c13d001601540588c8f09fa39f2058c02300aa02c209ec00b1832141c73e40718046079c00583c702de39f409e87b700e21c2c2e6805502e6565c4d583a11f723bb43ea821319361b3c32684b10e0505ce011841d027a26b20b7c9f5027b04f4011800b0b9a307c3db807105c2004c60a85c1039e05bc0b992472d660e94b0093eb10ae0e8406081871dda1f5461d81bb211105ce03882e1004656fc5fc416f8046073c005805502de491c1d2847517d105be01195bf039e079c02a8c750c0611d209ec0230016307c73e87b700e20b84adf81cf00aa427c27891610f6e04f43c68beb1e0e) (ReplayFast.packedGroup 6 0x2f610481ab017a39ac60a40c38f5e353a05ec209233d00a600980bd005203d202ac57902c61ebc2e3948b1d8e01540e881d3107210442078845231e374c0ed87c90eae1d9406140558bb2063c3be8154805300a402a8138817f15e43be819880ab001c0d5816300aa02fc008813f1ae603445008505040e47dcb858d6d1aca35ec26586e919fe356c28787051f19034605f8007027e35cc2b7852100aa058c0b98cdd01a23594060807f03b6356c4248829224a5c145de8d7b05be01947bd40d1800e02fc09f80551ae614842b7817319ba1e140d381ab0022058c2e5819109e211840ad92ed214a14a407480eb003203441fb415b800e03e40d58d5b00ce0e8c0ad4191a342001c6bd8d6d0dd23caa0b9c5d902c6001c0c7877d1d8e20dc41c91ab11ce2114205928b03b61f7406086e51aca2ebc8d08d6d0dd235ea09fc13f00a9038e20680e2827f1ebc7248007184d02fe05f8055027e05cc0c88055032a001c0d0818d0a0a30920d0c70b093e1ba40c6820707461c147da41958b92001c0ca868d244e27fa0cac7850b92282a0c8c0071bf626c20c6c00713c505ce0d38785218e171c0b18007032205cc0c680f90816171c0038d632006030446081db1092233472183e92b6635ac20b8d59067615e48e24173811647740038c2101f2069c3c290c70816058c0d5800700ce13ac1d1817301c613c468340e389d6058c37481950aa2480441b883911a2211407184a2832b1ebc9d887dd0b1e48644ae41918f0a17248d09227141504fe02a85c9000e04fc0c881950116068434689b08343001c0d089f71aa614146aa84cb08f506863d785c7000e15e40d0850513aa06f44fc41a18af21ebc2e380070342336c6af81bd9d8e1afc77e41a18af21ebc00386e911a6103466c882f0b16522a0cac5c90322001c6fd89d513fe427c4fb857903290666374840d096d06563d785c70b92001c7638837107246ac8c78fe32e3a1f2405c829f13f506462ec80072e1617c491389d509fa27dc0c7877d13f615e420681559d8e0c34a45413f80aa171c003813f02aa022c0c6c3d1184505561d1909f000e340c07c81ab00ce055489341739f0e4e347a0416b8dd21c147c8938d1e9504fe07c85c90356001c38591a10be2489c26284fd09e607e409f80c11e4e019c23e8d54827f1ebc0b180071aa633646af85790efa04fc76341698ade393a05ec013017a04e20adcf8902ab4e347a140bd817a001c64f8d811afe05163ad81631ba624ec41c9386827f171c41b88392356463c6e990030fba1f243ab8546817b001c616936d185d004e05e8c170582004a09ec6590aee13ac3b88ee712be10340b588c3020210f2009ca272d3a004a089c4e515223c1205fc0071a2102f605f80bd14be03d457582010766068417783e4817b044c05e81390ed62b6a09cc00717c902f605e876b15bd02f60038ae1000e30bc09e8055017a04e209ec2030746067c2ee878503ae4bf48b581952cba00c4199852902a60d9c3b4965b02d209f40a580d3027e0b3209cc007185902f610180bd074a46ec94641138026289c10491bd0b3a082486140bf817e305a07ac007185102fe0588a55041e0dbc1e28af3297603d405f8b1b15ea060c1f283e105b20ae450c40bf86de2bcca5d8af7041e02fc59840f5a976044c07a8b06822701c472c8db081eb02f459840df991e1afc71d8c88817f171c8cf934b182a25743b38e44817b1d6c03840b1800e3032045c0071a1902161128c1480e3171c918406386e64dda02ac007186100a60038ae08027001c52b400b8f1e1fe2003c08b000e01541d08070800f2f8c009838d120e22b447e884511f623442dd806301621e3402a87b70016001c0d583c70052085c0458391291211142008163010a3afc2a783a51bbe076c2c782d90fe6018408380b912f21294a9c8b268163002c00381ab078e00a410b808b01620e3447e8845017e02f456d816320ad02fe05880df011602c401480070722066405f40df871a241c45688fd108a022c2dd8029000e0e4422281631d7e377c0ed810712fd02c600580290162001c045857b07222fbc0b196d50a822d9a058d53d03ea2d9a014c05500520e840458071aa76001a014c063034e004c038970307721b940148be3071a23ec468800701160e44a4480850a9e07342c781fd01aa039c2558c128053018c0058029078e01c4009838d120e22b40458007072206ac10d8e8b039a0d44042c38d11fa21142dd9205000d01c6009838d120e22b447f88eb11fa211447d91ab011600a40038c1f0ee2376460c8be302c63afc945871526c900a602a86d900c6069c003808b00520e84009838d11fe23ac96680710ee2376432a808505f202c41d281f703fa04a406f811b0e7a1c1c16940b1800e022c1c688ff11d61dc46ec8655072215eca2388fd0cce23ec8d585bb0e164d74b4187ad0f6a1b9431d92550e7a30542888165086a4f446ef843126990216003808b00260e3447f88eb00e21dc46ec805500520e8436c92cd11fa211447d91ab0b76018c0d383910356002c1e3821b03ee0e94221935d05b216443d69255182a0594b518ddf0172041c1398f9f133101c602a806325de307a014c05500c64bbc38581a70026307c03880f9000e022c1c688ff11d61dc46ec8907115a23f442285bb07220f4c5f1948902c6))) (q (q (ReplayFast.packedGroup 6 0x4c4157901b204e418428f8517093e0b6c7b681ef2c86417c39d88750dee1fec0a581e883df1c2c14383370e5a014c0f79062866f00bc0988ddc866b11cc7ec428fa1b60a3c82d802111761082199d06120be185c813871b023e0abc80d869706564054a7b90630e7656e431d851b1226127cb63432b8c7a198c479886e8653047ca93851e864f147c385831996720c36157901a86073fdc1038f4285fb1c3478842fb8e161cdc398905f20c610c478842b99fee3d0c17d905b040e13143118f43003e3e7443188651026201447982b905fa18b482f90652d92411217ecf432766108c0378045008e01247b69015225a464468542b989c613b415482b90d850bee7fb8f43085a11cc1038fd885c304ac6f38f6d202a0954894885b12110b7687c8f6c824b049404a426384c6411216dc03300a254941438094858b09e46f042c18c8a0a1c8c642b98d2e406a09dc13b0a3d0a7e04f82ab20350a662f2851f20ba042423b8a1109ce281211ad05d20c21d0c2398234852f18c49d9428f886610b482f8235ad96416a112c11b1f71087e09b8fb8842f04cc7dc41f18172418416b847903e1084e23b847920ba112482d420d84d64112103c269208907fe68a901483f33d0c7fb826d04a618ac908901483ef0c0499981fa83eb418480d8697049a0a24141827d20be0b5480a95650c7a443c7b64005a1ea21c4a4e829905363db400286010d3a08ec8319585202907c686d905a83df405434884b2809f190c027823a83d30c7480a41e38ad6154a0ecc4b51d490756082810103a9075e022805301ba04047a141d5a0ba3d0c047851e83a70a5c98c41c9833607520e0d575203506f64d9806b132506865218b2883330fac4c140b38d4a02d405982a2832b2d2c1f58b628323170c9eb4181816a1ab20b9d0451fee4ccc1348de71e8505ae2e086e311ca237c426895103c61644ab741138b8e1afc060811282b7342468787591a2103a61d994da810b05b47c98767292a2b0203ed6d91ad10156552807c80272f8c00980550162307c60b808501d206ac0ad8c1c81d320c40748c1a810b058c04281cf02d25b8c4878fcd182a211c2e4965f23e2390c0b1818b183617c490587ab266a111c9008cc682b70e7c07a4155a612314209cce051dc1015602a8c16810b073c09c936f10864a2a02ac05501623fa41cf808501ea1574008816a810b0e7c7f4815502b60044042816b97da3e220adcfe92cbe25acb2f839f1fd2056c54680c103f23d720adc94f073e3fa48d0850109e253cc3d68a9715162a5409e8a8e82ab3fa4533413f85fa18ca09cc3ad27a502ae29280aa81bf001c6104055802602c409f8a5500aa083c8cf8c15241638ec09c80df192627cc0b697211e3e5bf46a4815519e233ac1e18ce282ab34a468e91471a69037e107919f182a430c2d98e3b02aa056c4e197212dfa037c4ae920918ea301463988d318ed037e3d7820f218616cc8c780df0f91056eb9189c282ab1ebc29081cf0bb605b43b38905129625548d588a11096238c90481e30a6a11bc6644139841e482c71d81cf027205146408fef195901560098e5902aa30540e780551a9a493c64940559cee05642e0818100aa2fca0aac20f182a05547e78c93039e493c94e8c7f26de210a0aac1cf00aa05169638c70827f2fdc00980b1027e299c09c8d511cb230540b6820f0bf21314b7f89f52e423c7cb7e8d4b1a3e34ac69b86bf1cc104e6b7f8e590272210c50a820f1f623ee460a81cf2416060c7d28325064224fc7cb854305720b140f480d51ea504fe0588a670026073c72c8c15249e353a09cc1cf1d924a7461e40558ece493494e4029894e1ba4a1e84d90aa2235c4b093888027004c01480b100aa305a07ac55d0109015602a969d15b503ae1bf8af480ab0e7c0d5816300aa03acb4e8aee81d70e7c074c38b2089038ea8d8d0681a31184b4040bf8182341205ec3fd26f101562ae85848053004c0148055182d01fe2e7950a80ab06ac06880bd00aa2c1c584807f12f60844b2f9197182901fe3d785c700fe2c0c1e88afb213e3a3c47a8af915fa131405f87b880ff468457d970503562be403380e9182a059403f405581a202f402a80e3131e0844b2f972329a247dc2fc8c1516d62d2c5a984ff19fe2d6a071cb7302c603e40758b6b01c6427c5a980c109ca076c4218847109247c446680f516b613dc20b90a926f63d7a07ac8d109ca03042e280070dd2116c2b1966525ea12043d9853f08261adc76383ae81c703ac5b580f916e6058c0d58b4b01c6019c747816b16b503ae0b191a12e0a038e5a980c101f206ac5a5807f00ce305427981f91e4d015606880bd166601543d78e49182a597c4bc405580aa038c84f85c701d5038e2e380e31d1e03ae59283d11659038e5938b2301c62cb202ac7af1c9230542e492272342482c5928b2300aa2c2a068c0bd01a22c145838b090b8e03aca3e8c1481d7171c2e4965f12f603ac9138b0307a2477457d40ebacbe25ec58285c703562be403380e916060f442d28afb1d1e2bf2074d65f12f646840748afa81a302f45788163017a06ac068801109063e4a068c5c7017a1724b2f814516e22634068922716d20f4484f8b5081a3597c4c685c703562d2403380eb16d2038c06840ebacbe26348d08b5101d313cc0fc92bc81a30f445ac8e8f16a1) (ReplayFast.packedGroup 6 0x1d0c3858f4300aa046407c95e50a16436c82d87cd043d0466385800320be1d0c31e902704b601547a18049098a418430b8eeb1dde001c08c8f5d020e006c4d289a11d460bb42dd8573085222042f487fb102223ec85e838300d90466813905f04b6418430b863d0e861c2c08c84230cc60abc47983d320350466813905f04b6418430b863d02323db419482af08da0e0208cc25b071a0c9a02acf4320c2185c81380071fee007c21d90f710ca0b5c08088f31eda198c98687cc8007409c830800704aa000c7a1825d0c8a1cb4970905d20b611cc1738f6d00a61cb482e864525c2416c14e83c100664c9402a83e707be071408c82d280ab1cb482e90610c8a4b8482d8473000e2ecc10e8055176a419214ed0611fee0b5c19a84230d5d0976813870b000e1cfc831844d2c8e3db409286af00660b5a001c70b00920eb4831872d20ba0434176888110fa217c40888711f3a3fdc1e08423061a01bc7ae8003055e156c80d4255870a409a10fc0211d45025687388ae805b00b410f82f50129094e02483bc843f00b4162802d05ee02560038b78805b00b480a825504a609747a19333043e41847ae825d1e8600cc3c8800705b2411412f82a520be406c96b8095013e0c7c82e84771f720c0477d834f0ab621d443c8899072a06ac5af82151eda079c07f858884ab094c0168f5d202a418412e8f43266609549f783c70d160a9482e90630896406c3878ba920b5094e0168f5d20c20be4999901504a609561a9905e84a71c2c00390150e6e1cbc82e9063054a0bdc31f86912036027c14e89b1185221ec26b9606812b0cec01982c1089a147404a8125083d00b601682f5202a001c0978f43071e094c5bc41f7800e35da016c02d057607da016c2a9057600b4397873120c2405480d8ff720be417434b863d04aa08841d4910f20b60be4a968f6c843b3b2c8d485d30c1a55342d5821c805b0bdc83090151fee418c0038b791852094c12a82f91e86417c4d88737005a41742718c228803017434243f78c5e24d21f6c2510c9e56146ea8247076a1e3402f87ed0b561a9caa442518c8a1c1438082910d524d6c49a41fb83f60944798900a84a309441298fd51fd9094679682511e710f4e34b886e87a347f4b5043cd9e823c9407f8f28837b2dec0de896a879749dc0a543c98c7a187433094fd2af10f0e35784f9219506fe0df856687730f0c1dc43c78c5e22da1e1c10d020e3d6a1e0c6450c5e1a221dfc0331be50ef600d806e8393080c0e443b99e4a042c7a443af8202041c7a743ada1ce58b21d4c42b066900061d4891d124243d442f89091fa2404c00095aa8757188cabe8f9c8753188ca554367821a43da0fccff70d3e1cac030825304da07e480a8645225a0d9a1d3c697221d0e463fd88ae844308841c7c2bb1fed0e36236848d1166416a110c2a920361a5c23683371e86379c80a82551bce405431e82a920361a5c30b910f1eda014468584b520ba1c64361891d124243d442f89171fa208843308001117a42f219bc61708da10ec431886511722014ae586c320b61c64246905c861b108c86c88110872572482d844720b90b160fd830080af560442d90f500923ee402b9059069e08da103c63b1e8611b4247849120ba416c3e687130c3635d4ae5402d85123fdc311869108da0aa480d8207202a18fc0168f6d2666443a016c62300a21abc19b84230896417482d940b005a22d41f74207a25a0db47b6905d225e3664a054121a25a3db4897887510be081c7ce405382423ee2026c0fd1db500ae830905f08da12340158617204e1c6c23682c5202a096c31e8379061900ae82d906120be409c7758eef20c6014c80a825b0c761a4430b871b06ea11942178425123a248440290f511e2181c48b8885005608ec37787790f66198417283a9009a50749ae4053826200cc830902700a609e404a842305b60dd2092c05102490b0622682c0870b095c8224381a0360de634b948710dd04660f9811885cf1c740828df505ce1fdcab6424f849e188ca05891d124243d442f95ab00023f421b7cff7005a4184813862306da40541278fd110ca2014a55906329be37fc80d436d80a60a0419b436b893e1c0a1b3d0a50e050d86a55861f20c90b76246905b0c4211b4a55891d124243d443890d92c5a572c80a905f0c9609ec157901b2c860b72093c1271f710d4e12f904486a311e482d844721b50d2613a904484bb097482242c18e5a0b021a2c1291f7104ee02c8d2e805f04ec01742fb85763fdc154901b0bca3d0c15c905d06063e7442d887105f6590c7b642fb85763fdc7ce886511e6216c43890f50c460aa480d952d0256416c83182fb2772147c80a8423225a0bf482f433f84de4112111c61d0c7a2d14489891521ea217411d800104450b8673d8003044508367a1905b0f9a008430d87e9123256e209dc33b041a417a017c2a92036188c34b833b20be00bc211844920b60b84484906310ca23cc17e402f8676417c017812f0552406c09d873120c618ec17986af012a3db4029910f20290cee39b844d027507be12682af203607bc199d05f05b709c482241ef8d2e04c422683370a3e145c35780530e161cb424f8f6d202a418cb218627093907a681390612aee416c31082af203607a4211844d0666417c7b6871b2c86563443a9015122e198c31c814a83d3)) (q (ReplayFast.packedGroup 6 0x4012828d000502563a18db90e75015e00080250526000a029d061204e1c6c0038094804b4184000905f202a18f4001824d00a63d7401282831fee4114b33885b05e60bc416a90f500ae1c3438c906320ba36e46c18f6c80af599c43288050c2e0f240fb801d0f260304abf86c50d2645ba012d0150002417c31e800720c2000c1268f4300ae4114012870b0e1a1c64831905d054a406c1d38f6d05e208a40a484b52d0e051c706831520720d34662405780a63d74000905f20c2000c1268ff72cce219417982f105aa201408c8f6d2b3e418c386846501820072029c00120be4184001805305520bcc0fa822120c61c34045405385763d0c82f9015049a3fdc012870d0e32418c82e82a9044204ac80d80531ed90096179808a8003001c8308003049a000433e866f0d02009481380570e221c74831905d01763d7416b82d3050e07647a18f6d075e006c171887f10323fc408fc46d03e102ee8308025204e015c38e905d0e22418c00180010d0219f412681d5050e3d0c157806d1eda047ca2d406da04e001c830901b0d2e08d202bc003000219f4045402580060004340866f0cfa1e4480a800720c20934142828900ae3fdc7a190451eba599c012804910b6218443182f105aa43d444d881302323db4036825b20ba07646de906280db001c0fb801d1ab202eca1180670fea241c1cb839903a205741828193029900060038003049a094c81380011eba0b5c1438f43020e01b444082e280db001c1299027202a41840008f5d0006093416b82871e86087c83186450036041c02482d310220c3403690cf03561cb47dc8e81043500061299027000e4184001824d00021c2c388871d20c64174322803b20b618840ea82871e86433c0108423049e3db408f81d929d6406c236869707de22c4438829a849f00840808b610fd1075601d905b0c8a409c0038003049a3fdc484885d059e21fc0ec8f6d05c63ee407c810104363d0c12a81d48003001c80a8001050e3d0c8228049024a35e48138007049a0b94114888119321fec1b98236824b0a1c7a1824d0cfe0124813800720c2087c1729063110221fc39687fb11ee417411d810d024a0a3a000d061202a409c12e8f6d049a3fdc16780551e865594236959f20c60004127803b20b901563118007003e087c87b9063021a4174396805484bb093412e8ff7050e0c647a1425d800e188c172888110fe217c3fd88f72b0224246c18f4320b655b42368fc284a7405400390611dd63bbc001824d050a0a247fb8f43208a012402b8f5d2cce216c43182f305e20b5487a881304a604647b6825b20ba0154831912120b200d47dc425b8212572427389fc8233599c4318813103a007c22c811920b9094eb33885b003e001c0fb8d79003a16ec2b980c1021202ec2f483ab0fea23ec34a869303a2228202bc003202a094c83082851fee188c82282891e86093402b4253850a3fdc1448f4320c209347b680530552406a11eca1b1cea262a111c12312f1084e87f962c826344a4882412588da55b208cc09d01f658d4062842308da147a02ac64503b1014e894885b1f3900b60168f5b01f63daa016c10902063d3a00ec00713fd000e0169061202a409c001801d20be1c6c12d8055026200cc08c8f5d05a6014c0268f6d1b720494831842304260dd2029d02704b63d74830871b20ba042c76d89a300a63db208cd02720be096c00190610e3601540988bd70c2e07a4157905d2036046434b8423065504c6813825b20c21c6c0038ff705ae088c172842311021abc3fd831d1ed90156813825b20c21c6c003863d1e86015410f906302623d7416981071db608f2098c25b0092418438d86170c7a0abc80d87d120ca1a5c4378bdb0e9e5b1202acf4320c2185c813871b000e3fdc02a801f06ce417200ec02d202a000c8139061070a00747a18131170a1c74388905d0582418a098c01d1e8641848138003070a3fdc16b825320ba1134098803b21aa416c12ac46d06dd094e38e8bd70232108c225833520b5046638e8bc50d5e136c1738f6c803b000c813838520c2001c08c801d20ba087c83183f70846111c82d82551eba041c12988150871095600e905d000e0e1410f906307ee111c82d80210c42108c157901b0d2e08d47b684b5023e146c23683ef000a22c211ac1012b1500760248385000e1c740868bd7075a0bb4831888107ee2044186842300de01cc00e90af0a6d04668309027070a001c7fb82cf02323e74211885b10c6217487a88b910fe58b48318645126a18b482d842120ba07647b6810105c5087e38883ac8233012481390611fee0b3c00f8f9d10b6218c87a88132c5a01bc3f49063021a3db432281d920b9000e81390610e16000c3c8811920be1d0c39d863d0c2e096cb4286611eda244c87a8871046a087c6dc81e9203637a47ae4235915e3d0a08cd02720c2001c33d838502323d0c12e872d20ba08d47ae82d308ee0b9c11ed59f1ed908d682e902720c21abc7b682e708da08d208cc67b070a1c2c1d690630e5a417408682ed110221fc42f87fb21b223dc7ce84211fee416c86d888921e611b48f0956d067a5c5c11e40038e16409c001905f0e861cec31e825b0232087c0f48f5d05a636e41338f6c83d300ac0f4421fa04e096c00382cf1b723db410ed0e706390466813800320be096c83086170c7a) (q (ReplayFast.packedGroup 6 0x245c47888f71f3a242417e86f1295615c48c2402f849a409c003828107ce0f7c7a1801f21ee03e4080804b1ed900b6002800305ae02a43838005000e418481390630e2230ac8308005204e418c3888025049a3fdc00380010e760a047a191191f3900967fb9061000a000c000802d05ae0094813830b20c61c445c24025a0c2409c311830b20c61c440038024805b3fdc1319026804b1cec39f964500760db47b6905b1e86040448640059fee00148308003004a0aa47ae800104fa3d0c12682f305e2567c08c8f6c804b0bbc000827f20be4184831870d0d2209f47a1824d0006001c1798d7705523d74abf957b08da108c1788298800b0004001830b1fee41848318005005a009482f870d05ee2e12012c0010006418489685ad1eda3d0c17b82a905ea04647ae4005800e00b45bc4003a0c23bc47768001000a1c2c0018025204e1c6c82f827b0089009600180050e1641847788eed000209dc01290631bce56147a180451eda417c38c905d005e0d2417a82bb13da3d72017c2772a8a0c02012c2770e163bc4776870d008a417a001c2cf00060bbc7fb8001000609f47a1901b20c209fc82f8697000e0b54178833705f630a2001d0611fee000401782d505ea0094831864f0006091c82f822100190096002901b20c20094000402d9fee00b4000402fa03641847fb80050e16001c00082d5005e2edc01290631bce0c04067813505724172012c70d0e1e417c82e836d004900be16a802f02e6418a017d061000a0004386870f20be41741b68302804b04847a14005a036001c8308001004a0014126802f04ee09e48138f4307ce0f7c0368f6d03e601347ae809f020e006caba82ed20c621fc40c80c508ee4174094923e809b046c026402f800a009417782ce80570b94440887d10be21c4170401d9102217c7504005803a406c81380070056417c01782e5000a21f2017c2db204d00ae000802f00563bc4776804480570074813802f2036001c830800105a6013cac28f6d2c8621c443e82e505d20414080905d1e861cb4015404f85a6409c39d873f0c960db48228f4321f209bc0368f6c803b0004012802f05ee2e147788eed208a0bd4022905f04ea00747a140458c5e00d601a8dec805f0b3c0128ff700020bdc5c2802da08a09a41358044804b001c0008025049a00b413b827b04f2409c7a1806d05a63db401794f70e864174086822513fd00be39d808a805b0094830901b0d2e001c0008ff705aa0b3c13f827d05e60bc482f8f431aee0cdc17d4025a036001c8308001005e009481382d3005a56147b6964310e221f417282e9020204147a1905d058200ae01581ee805b00bc01282d3203641140039027000200b45dc827104de011682f8a071e8500b68318039204e4184000873b0e7e0db47a1826f05ba2ce410b952b1ed900960178001005a193c6f39585048e09147b6805f00ba41147a180071de23bb40278bb9004a0112027cf43000e1cbc398905f20ba09d408182f9133500b6017901b000e00b4615404584ea417a016d04520c6418434b800700020aec7ae82f900a61e441e58f43005a417c30b863b04ea266c33080c126d100b68968737133e3db482e802d008a013a029c00705f241147788eed0002014c82f801d1e8609d45bc4053a0c6001c325912d0e6e18bc3448f6d20ba13042508c24805f418480d8697000e00047fb82d5059e00bc3278de7048e3d0c0b98054805f406c8308ff7059e0b5431186970002014c361846d208a001c0178bb9060209a40978f4280ab2ee41d582f908da0032017c00720c2000417c800d133e417c39c826b005e0bec5db4053a0c62474490887110be44bc7b6811d225a0c0482f8739078610ec7a1404f89425002026c05903e64e82025c1f328dd00b601683cc806b192c4cf805f0801007600e83be804b18bc342401da27a2e8c0cf8650800709fc896872f1baa267c0d4805f07da04d4006966d05221c1485289348003000c1269061202a001c000801d204e009401a8f5d0096417c38d821d1eda071405d404ba0c2409c7ae8007049a012c7b680af05ae0a1c7a1821f0e0e418a025c0071dd63bbc126804b01fa0274885888110fa217c3fd8811103e599c6c1804f046e036c7fb8641039e065c1438f43208a006c439834d0fea06c40d78803105900d680a8035055e0a3201ac0a9204e418412680350e161c4438e906320ba19140ec8f6d055e409c01d905b000e3fdc484885d10fe3ee4171813302023d0c5a1836e806b409c126825d1eda0abc7fb8055038a3d0a012c01d204e001c8308003049a406c34b80251eba027cab582392ae621c47fb810710fa3d0c1728287060d009600e901b204e001c80a906100060934012905f0c7a185c38d8053043a0de47a18f811ed9009600e82cf017240548138001000e4184001824d050e3d0c1f383df00da087c1d281231eda418c08d923f20ba1c7408681250479007600082ef00050006003901520c2000c126800120be18f430b8025204e1c6c02b8f5d009a3db416b82d3045202ec04a8c99208a00d4176801d1102022448b8a9f0716198201ac007021641747dc8035167a416205dc0071e86041c17683911101015e000905f20c20094813871b202a000c1268057017607a43a1905d03ee0abc83090270e36185c31e901b0d2e0de426d832a8177) (ReplayFast.packedGroup 6 0x3d7424893b280970404023870b000e0004394872720ba02a482f4025805e1c2c8138f43000e000412680250096418c0268107021a3d7482e930d0e66416c15b82c920be186c80d802b1fed01360259063004a0934017870b0099012e126802f0e16409c7a1800700021ca4393905d20be0434219904505da220448b96710cc90096126802f0e16409c0108f43000e00047b681010096417c01290630e82083424582eb00aa220442f881105623fdc00f84070fd23d742118296804b3db481381010096417c126870b000e0004394905d0866009480d82b71eba58d4409888305d500967b690270202012c82f80010e5241742198047049a1c2c00380a105d6220443e89171022207c33296350fd201cc06e80db0af6058424f8db5101200944db404b849a0004393805d20c500be81380211e860004025905f04e600bc04f80d52b0a0f9c831871517ae02ec4d18107021a3d7482e8207005a4c3422940bb840a082c56a8a4b031615d49a04039815e0002017d0271e86012c82f80210002027c017906300724174219810d0e2a18ec139800705d6317461a888110fa115c48b881111e256e403985fd0c321bc499d84c9182a0fd462040398002008404f802f20c6409c7a1804b20be09cc05d80f9020e3d74052820701a600e414a40bba04e000401790630e2a0d144dc402f805e0f7a04fcf430096417c7b6809f20c6409c0808273000e1c54175888110be000402a80af856210ec7fb409f9e863db402580210c9e000434f90270202011c82f8273000e1c0c24f8053056e026e7ae806d813a20848854053a04e001c80d80a101ba207c882404ba04e3d0c19f8021204e3d0c029906300964174086871700da0136813802100020f9c1ef804d1eba43340e0406da04e418c82e8717000218ac3258f6d094201745ea84c10d0d012e029906300da3db402c9027000e0f9c1ef812903e6012c02680ed20363d7404d81072b4d01b60299063000218ac3259027000e040402e806d0d0d01768138007000209ec7fb904507be015415b91171eba40e4885832110cd015681380072b4a406a029c64b204e001c000869f07be014c82e8e670e0600bc08683b5093e3db40e9824b2036028417185bd03ad014e000902723c63db4080800123c61a7c315864b1dda0f7c02a8e6723de50e480f40219e86000480a802100ba1cac39a906300a6417a02ec0210e1640547a18007204e096402e83ad20c5017680a8f430042409c02e905f0c7a0964024800700021ca482e810d0129017612c800700021c9c399906300ba4172029c2ab2036014c02fc2c31eb9014e1308001053e4382010c00100420af40fd404f8c8a280a010d0151e86001c8138259009e418c31f962d00ba21a4436905d10ba204c010905f0e2a0eb2010d02704b201240038001012a03e40838f5d091e0082027d015009e014c7a1902704b20124003805f20be18f404f905d021a1c7c054c43305da563c037409f84b201240038001012a03e4083812d1eb90256883823a80bf409c12c8049000e000402f911320ba108c0868b6100df0004ae4806f1eba007c1648ff680a73d0c8138259000e3db4080809f20be0254029409fa04e3d0c0808259000e441c18e409580021a7c7b690271e8618ac8898645012a1c0c8528417097a3c2cab1409582020964003806d96c2015a027c2ef009e3d0c80a806d012a417202ec10d00b90256813810d204e0934024800700020b8c440887d10be1fec438823b0bf61804ac08ff7219a406cab5808985923d72036c04f202a3d0c1499027049a0124003800100be418cb16886910da43d442e881310fa01b4010848f1eba041c17140218002147c211844720b6008403781071eba0b244848ff680db04a41f3405f8d3e12d49db404f85de013a02ec7170425013e0278f6c80af108c22387e90042416a02ac4c50d3e399c32286830e06429427d9563137626dc97d92210ae626b41d28e250445013e80a90271e860404027828a80a7418c883962c809f093400082b1008b001c098901a805f1a7c3278701076a0792016c48f0a3d009639487270c9e457c83882790592050a00dc0071af100161dc8f351eaa042481140038dbe4372000c00120c2001c0018005054a409c012824d04f609e482f8f430e3600b41578f5d020e0bb4440887f10222064acf8f6d0036409c08396351fe2108c08f402da0c20014000802504f6417c30b8003054a409c38d82791e86093400390630e7600b41f383df005e3db402580f902520bb482e88810866245c17e402f874a040462e89b90246082c0278aec805b0014000802504f6417c8308003054a1cec813871b011500960008003061600040028003054a409c83090630e2200945c28001000600141529027005a3db4b228332805b0014001800120c200b483182af1eba009415290270e22001c07e802f20b643cc02283a5024631744dc8aed1c5e013e94d8a60808b00040018005054a0f7c016402f8c421c4407e82490fee0ba2016c30b054a409c003906120c61c446158025a0c20a9481390630e22001c39d873f2c8a3db41578f5d01fa0ba443f88f706c211b41a8400580060014a9f802d004a09347fb9061000a409c31180030002418c388802f20be1ceca4c80b90c761a443888623000e0b943ff8c5d110221f443f85c710be))))) (q (q (q (ReplayFast.packedGroup 6 0x1c00d8e8f2dfe341c84f85cb2dfe17c42628007039e1edc06b80df1e0e01bc3c68bfa8047006cb7f83a30b96006cb7f921b031a015c038804d000e172c00d8e8f2dfe427c68380d7039e001c2f884c501be15dc32c806f185e171c011804703be0564662878d1206244403088bf2a3e4e9a038c0070036172c94696ff15c101362f280130b96006c90d96ff000e26c402b85e5213e172c00d921b2dfe4a348d08e8f009a0e840038d11004602246b7952100e1022600381cf0052344a039cd5d0052356a02bc01b2dfe4684045404d800e26040268b3716762d0409e80130f5e0e8402b406f881a15dc2ed81970eea5c244a3401b9ff2006a02fc0071ad9015e0038b3e8037006c024c0b12292015a00dce8f00362a5c05885cb0bba0124292919f04120f5c03780568093006c0588c1500ba00ac08a8011262601243ac849b1f2501261cf802f94ea4624024816d1f0500ae1cd80b08037006c4dd801b0162017473f85cb213e017c4a7919f098a0e7c1eb8c6b0b8e0e6c08a93130fda1fbca4f876d0dca477c0ac938d005600bc0e781df1086211ca5a91f124023632017d49f16922d640178177163615e490085d706e220dc6e888e680bf006c058805d1cfe30540b2909f22065be442391f100be36345ac818b2401006e058801b233e0f5c292805d1cfe172c2ee806f873604543f6878b0f0e477c19c80f7017a16c200dc0b100ba0e7c60a8e7f0736045400893130e12006c036cb07281a00d202fd1032df2210c50a92f915dd017605880578bca0e6c0094055817e278a029c6552575013e2b78165036901360038b3480935034024404b80221c22024ca7506e62a12023c843109a14e4b19402d9a26371c016404589d6196403381b9242900ee1458241046500e67218037852a0a2c223864b141d00d60c581cf0b8205948e8921c805f2d24033898c805b03bc586402587d20092015c9cd160a328c9d68cb0804b232c8c795e880431afc0c8401f84064f6200ecd9b1955006e3ac89288003006c000801d000a049c18040019e86008482e802520be10cc00d8f6d003e011c00082bd1fee09b421d8de500dd009601590631e86006c00e8001058600947ae402b804241747a1801b1eda007c00e8005000e000415e802b133627fc4fe81f909c227e2015c6450002444c748869f0c56094438187811dd2429478586a080433d0c00d80011eda007c00e8005000e0084aa2801a804b00043158ef11dda0aac15e901b006a07fc7fb402193360af4181401d803600147a180070002007407c801f1eda0084012905d1aae042422b8f5d092254b2012c02120be006c0008f43003a001400382c31eba030415e8ff70876218c45c95cb20b6122c61140219e86006c00e800100424174084805e80430a147fb8f43003e3db4896901500020aac80d82c31eba345483184b5009d007e0128000803b006c00282f10319006e00d9027000a3d0c003801d20be09cc5bc401d80360004315801d1dda3bc401a401d9e86409c80a8259000a001c5bc801ba04e00147a180070002093400e801b01f2041c0868f5d20ba3ee4052848f261a00b410d821901a6416c211819b059200dc8988ff71f122f940b683f08037008400f905d204e417c38f8005000e3d0c2198d5908ae0fa44ff8d77003a00041e8801b005635ac2648d6307ea305474f86e11af500ae82e902720be1c7c00384331ab2039c3f38b3b26ae3ee2010c24d004209ec8228ff7204e3d0c003913309864192010c24d204e3d0c80a80490056008480d402b8092001c00082e3012a220443e85fb0c02217c4388ea12ad602247fb401f803a00141a2818c803b007482f90271e863db4080824d000e007c831871505d6220443e885f10e200e4897901a803f007c8138f431eda0404023824d000e000401d864f00021a7c8138101008e09341b58052803f007482f90271e863db40808047049a001c80a863d012900767b6824d204e00147a180070056418c017827b003a417438b8c2a803b000400e82b71fee007c8138101008e001c7ae809d221601b4440887f093e204440c80570b460312017d0271eda418c7a18101008e001c80a863f012900ae8138f431eda0404023824d000a001c000802b202a09ec017905d003a4bfc15b814313fe27f482684e1214a27e200ecff7204e0404003901b2b160b8c2fe801c805f00048138007005e00ee97f82b7093e026a017cff7204e001c166803b05c6416cb6b88808057409c7a18f6d0202011c1268021008a409a010c00700020adc158809505c63d747fb85fb27462202002c00505ee00140108f43000200ac155901b005e561489682bd20c6417c7fb869d058610ec7ae885b053e2492017c0051e8600047b68025005e3d0c025834920bd012e01580211de23bb4000862b006900be015800505ea264a015c2ef0009009607d805e800b3d0c0038001204e00bc385802504ca09cc7fb905f05921c9c3998f5d20c60014158901b0d3a2dfcab54025804a00bc385902700423d0c003800100963db4ac29063009a041c0868f5d20ba0b243998ff7056e417c30e802b203501361f395852c8a1d040948992809700bc38590271e86001c00081010096418c02a82eb110221f442f8811103e0134057905e809b011c000862b0e664174250806f01ba108c216809d20b6) (ReplayFast.packedGroup 6 0xffc1e7401380ba4524058839f0162007cb2f8c152e42017473f801b002600ac08a9313003a00b401796fd2dba00f42628047006a330c6cb8dad11ba2f72023c1150a422da465e8cb51b2230146d385db02da15ac0878197081a4e3c46d8f0d11cd00d600f802f2dba131402e80b1007a5bf40168013003600ac00e965f182a05bcb9086bf216e00d40b680891a3500d66518b931962197403a402f80ba02c400f802b2cbe0454989802d182a39fc5978047152d00b6009805d003602c400f802b003a0454989965f182a5c8473f802f2dfa00b401a8cb5180a2dac6c980951b5100d6016801b0162007cb90805d005e00f434596fd002600ac00e81152626597c60a82111cfe0c6c17a907509061d8463c8da5194a1dd40cb81e2805b00b400f402f80ba02c400f802b022a4c4cb2f8c151cfe0044016802f0e1201b2016c0b12cbe305410894ce803b310c08a93132cbe3054b908e7f006a00f43458bcd003a2f3c6568ceb07121e7200ec01d20e9008e3ba8062803f02c41cf805d0162006c009801f1cb2083c0b785f90056008c02489f11a8e39fc60a802d0d7e012a016cb6f005a330a025ce7f182a2cbc0608e7f22065b640f08d33109213dc466847f186d012601180b1003e3964015820f182a012450b8fce809302c42b6805d1cfe006c060804b00922cb4b708c8e80972cc40e78e71192501263ac86bf1ec20b2c83b40238026349c015805d0162007c1078e59182a39fc009802316a657746564023803a3f3a00fc05d016239fc00985dd003e14944a7919f0b920f5c01581150fde477c19c8023095a03dc2d840238672149423585b102a2542200fc05d016239fc00d8013182a00ac08a80112626007c0118047010a2942023c055016d008e0088483004628a451d8a3712ce05b4089402380962dbc582917d1635007e01a8051195636841968aac8037017400995990036007c73f839f00b2011c72c820f2dce3054a62802315de012402689f1039e0304b6c942f1b1901364e696d9196101260e78cab1b4247646c34023808e007c10785f9298a396460a805d2dce016400d811526260e7c73f95990026008c0e78049249e30540578759028227244e08095138901260e7924f17d1008e00f804700ba5b9c73f897f003e011c72c8c1500260174acc801b1cfe5b9c10794c50bf213142b6839f06ee0124026816d00b203040b58022809b25ec57e8aff29ad0126039801e808f017400d8115003e004c2ee8049009a016402e801b022a007c989839f1cfe56640098c150022015c289972100be02dc5568a7315662a9c0b6804680bf5c842898b51160a2d6451c80711691015e00d801f182a013402c805d022a4c4c1cf8e7f2b32015c57780b712e65b645594059803e006c02e87811c5a022c76040578026013404f805c80a32bec518809b16a5013602e801b022a007c1cf80130bba01340288049a33e1724b2f804880a304549898e7f2b323054b91856d0022014402a802f2dc225b4b6c8a6e80ab203c054405180220ddc513804b82ca012c0758f82809b017400d801f073e39fc009804d2cbe00d460a404d80ba006c08a801f073e39fc00985dd006a30548cf85c900935b4405583db07ae17cc8ef8485067253fa01ac56d006a028453696e1155d00d657d804b1461007e02e801b022a021c1d1401b873601240038c2d00260e8402e9599003e00d4b73801b009a2f0c02b404d80ba007c00383a1002600d40d5801b00be5b9c0e79599009a01446aa89fb00de5542028c0072db2278a026c05d003e001c1d08013006a06ac00d805f0eb25b9c0f395991b9603cc02894bf07763dba01ac1e7000e4abc60a804d1512073c0039531006a01f492083a50726356c2f98bbd0a1a3f6a026c1cf000e35949208a9c803f001c0268b212dce007a026c01b009a3054957805d000e5664683894f098a11f400393e300a901360038a89000e2c84b8583a10a56001c009815b0099007eb3480590a1a007a05bc0352dea31fc1b88bf2815f305401189ce8153073c920806c8143073c40792411959012e0d5852b0095015e003805680bf5664003805f15425b64b738a00813f4524621407380ba39fc039401d987a1d6400e409ba2fa2c4204ac775032e5c02045c3d70bf21cb43d440878b9a1b643e74051a44e16742cd85970a1a01742ee878d033e565c64d81a30de6014420d8087011602dc16582bf0e85022e15382b50e85021e33f866b06221da2028c19f02ea021c0e3401f80ba5664009966903924a3400f80510b36559469780f11ec608a4179867502ae0b4202cc05d2b3238348a097031eea193c02c813b21f21ef4a81822905e61b9a044cee12722237c2c687ca80fb073c163407380262b92038c94f182a00440b3804680df42cc764405780fa26d202ac0c113c5013663e88e5109a0594003805503b5011e26383eb0a564e3c7c586e5228a571c39c402d81825b640e7942f1b5a13dc6cb4023818213142b694c509fa008cb6c95571965008e2418195266e2d6a00dc0071846004e0099149000e008c00d96ff1859004e00d85cb2dfe486c0c6800700363a3cb7f8d07213e006cb7f85cb251a468474780230116001c2f28d0f00e200b41d08012805b035c0e78007241600b40f6885511ae01cc07184a88047006c2e596ff24360634026802300e2)) (q (ReplayFast.packedGroup 6 0x28c2c7845d0ef61ddc061916300de28b406c88ef103a01a4acd8e83004e0312061c7630f85012e598804b153102ee2b4806f210623ec47e88ff142a199c8f88a8f164e059421a93451b6a0274b5580270163031487280dc80f7429c898807a815b0fac527407f89b65472037c00700163032034c15f2c5d0126034843e808b353464880c3118900f67d88fa5069a3e6201ac02b1c0d008630880ae801702b400540178f06106200ac16d23061d846a6400b816200f400583b71c5a44d408a8a55002a4c4c0734015807a037c52a800b076e44d47168115002a4c4c4d594d50fde1be400b8c15006a1b943c385650a6e23fc8f888eb0aea008417b815923be16740fe81a501aa03b403791c123e60fcc02480bb07f22e3a01acbbf0b9e542200ac03d191e00f452a800b076e38b429b80150042056489a80df1386005c60a81150bca13b401a83b729aa1fbca86856523be16740fe94eb207a41ac5a7904e806b00f452a800b076e38b4a1f802191fe47c464881b718e1005e29b88ff23e24cec0809493277e330a00ac03d1c66002e005802114aa15d406f803d0b7614dc47e88ff23e203ac0b18ec719ae274c1cf80f519a637f41c58c151bbe462c8ee8cc92ac20fa4271937e8017008474383b301be29540758021241616ec01e81630a6e23fc1cf8015002e0bbc0d3800b006a174460d838b2942377c32a8061052a08b411591df02fa054c96781cb06c900d629b88fd0cce30542da8c1a802f14dc47f91f102c60e1c47e85bb0bca2ec45d58bad09da37f41c587712942011460a8ddf0caa573c03091dd08a65a945d3401591d6069c1d985e513e227d44f78dfd07161dc4a508f73182a48546ef8655133217444f28061001647749388453259e54241fd87d7002a005c18990888043307452a803d00422f8c95b8c1a8043008452a853711fe47c42ba803d01fa00d464a8ec702d201fc66b403594aa14dc47f91f111fa463c422857501be16ec07581631d8e05a49eb970d03b6305435980b9006a33242e7886b23ba4d241f48cc723163c0466540fd81be00f44d58a550a6e23fc8f8857501be3b1c0b489d300ff00d460a402194aa14dc47f91f10aea00f407e80eb02c63b1c0108d49180a4adc0b483b3034e5c346a38c1500fe3492010ca550a6e23fc8f8857501d63b1c07e803d0042335c6a883b3034e4adc0b489531a9e305403f8d2a8043307452a812301d64adc60d80eb14aa05a460a853711fa463c01088ff23e215d4763803d17f230440d3807e820314dc47e86672486324207eca550a6e23fc8f888fd231e15d406f803d13563b1c4f789f513e6274c92d816900420ecc0d389f1182a279c03fc07f2cc103ee2928bca81e30f5401040ef952e223453c4035834e0ecc2f187852e2200d41b4406f98ea01bc63b40ed996201bc65540eb807a2f8a071c5730971037e05880e301be2952073c53711fe47c42ba8ec719a64adc66a40e38766081417a83e481bf00f48068bf881430be4288867b01421f8c3a1403d807a02c206dc02b1f7101c6a0183f500e1035e3db809a817f0c443c440bd8056182c11880a58daa538a01ec1231a7600f2024c5231d360124130900880933c74291403d9832012401e83b724423072024c03d076e02f405f8a5501ae0bbc0248c1b010e2fe2024c22909da442447e866700561e340d38365047e0c3c60d9243182a036c02480a50031036e0bd809481af295405e80bf09da442447f91f10b76306c6c78b76816f08a42dd80d7017238dc35987c9016e4a2a06bc0b703b502fe8a4803c814b249c05282cc817b00f41f189ae810f14dc2ba8775010d018e03189d28177063c32b40b782b20252043c8ff11d60dfc74d8655010d00f62f2803c815f00ac9d440a980560f7a050c77f0f45027e3bf87a4813700ac88f409580560d1a045c02b0681022600991ca810f00aca1d40858056390203ec0d721a501d6015834280e700ac9de407185f20672037c5b70975015e29b88ff23e2230c47588fd0cce23ec2ba85d509ce196490a81ad00ad01b622f882280c73b3c4cc405f80561b84949916080bb302c6368ecf171500f601e82d900563c3a02cc2df147d00f660c806d00b2295401e85bb0246018c02e8eab0a6e23fc8f885bb005601bc83d8b8700be148a037cc070dda2dd2036c05914aa00f460f802b076616ec02e8eab16ee13b40d383b300ca394406a81fd039a167429b88fd108a16ec8b1800103be417460a809708924e7202ec9bb1d561dc47b98992807b00f402e4063981626fc755907b1715017e0308000807b048c93d85e3007901765fc818f0a6e23fc8f885bb005626bc83d8b7704520d1c1a093a902b21d249009123181d00f629b88ff23e2230c2ba878506d216ec01589af09da00f4114823f224a0d1c607815926c6019c0da8e0b1bbe19540d6403d89da14dc483882b11fe47c446188fd0cce15d401a8b77182a019421a81652676394408b8625036a00f4b55818928c101660158e3880af14840b2843511ce109c0da405585fe482c1e2971a80a3091474e404d9da63352025c1cf2a0223f442296f927fe05648f08c148093517c49340478486402201ec06b09ce197490140358a4a2b62017d1e710d500b629085bf11d1007e37c873e803713ac03388eb118647c400d401d948e06bc906915c8037) (q (ReplayFast.packedGroup 6 0xd6057803507bd01de60a8077205a307203bcbe3183a305401680790ad216ec0e7807700fa020c17b83a5017a17ca03bcc150ad216ec2f588fb142a46ac01681cf00f2023403b82f71e26307a046c02b2292028c1d2917880f3023460a85690b7617ac47f88eb00f215a460d8c1917f23fcc67e815900e62dda03cc08d005a01e460a8077183e02c460c8c15000a0bbc16c85690b7617ac47e8845039e0774480892f11fe230c47584ed0ad2306c5bb87591d3e196c92487970e4a1dcc3b786bf0d761ad4a2140b1982a001460c819f0bc2306c7f9875902b2306c04a807316ee0b7c32d8eb51b1240c203bc5690b7617ac47e80771835028e1568c1e811b00b490585bb182a15a48a4807c8107512c5fc407d8b4e307a022d4bb008901e60168005182a15a4841806914d600ac00285e500de03e436e406b8b76515453c406991fe47c447e884511f628540e7816503164d14a5396a2808b4d2c56e402397ee00567698be0800b3054002802300d600547438078802b45240028c1500d601a40118e87210623f40e78569002a01144128077192901a60358c15000a008c7438455000a3054011806b039e20940348c9480ef463c2dd875922a501ae0028c15004626bc01582ff246602a4013c3a525362952011c56900de25fc7438b3100462ccc0138af7022a05b43b393131dea2c2c333893b2292574c597402780de008c5998e8716620bfc0158f131616009c5978759210e48cc516402780de008c8a48b32804701bc7438b3105fe15a444f8af70056008c59787590ee24cec516820b23ea0f72011c06f1d0e2cc42b4889f15ee00ac17f9233015228b41d295f729f605949f691ad11fe2c2c565855123e251ec0da806b1645006610a80da800b006460a800500fa009c01181cf00ee020c91083a5289631c40c28cd281073054002807d0032009c0118079839e00544128be280ef305403e80050032009c0118079039e4bec00a8825138618a410588251922321c3ac8ff30cb205647e296b10d15008e0378b2d12fe2bdc597816d00463ab458584e700ed009e037808325f648841d2802715ee28b40e18b2e8107020c0e7808d002b0054649408d904a0404535408380de40fa03ed1490031009e0e78026800b001471789ae804f4a6ca258a78800b009c015801900de1794002821512e2544c1f0400580fa30540e785e522c63ee40028a79026e514ca25407d876a4ce2013cc1500de420c47f91f1003228b40b29149165e3fcc0db8b3125f62c2a000c3e107be04dc0004019982a0064013805680f3351c0c28c8e80af306c0c28be2804f307c60c8019005a306c0138057182a15a476989af0c522fe202bcc15210623ec47f88c311d623f433389af0ee246ac468820b181e196427393730272391c5ec820b1826304460e85d309ea11840728fbd092a1a2c06481712d61009e60a8019005a306c18f80570846420c47d85691da623fc8f888fd0cce211450a81cf0b7629540b2933b03164d1437696a3086a1d440da96ab013a0ef4013880d10821fd4184880280af305400c8c1b0ee2295402b8c0e80ef18a4591404b80de2bca00ccc150032012c0348e6d192901a660a85691da619c2029d20b13a5012e0258019182a01bc57b897f02da082c905818323063ec41928fa48097006460a80110096420c47e884511da2952025c06f210623f43338a2d15ee05947448b31073e3e2200ccc15003226bc1058e2b041659f45ec8c1f0ad200b48418ed311f623fc4618c192356082c5fc95590c524bf40258c0f183a2ddc030807701c211a4273865d0f5e3932025c20b2ab218a497e8c0f16ee38d4609402d80de2b7a00cc02b182a01bc00c908311f628540168b33153627d417a92d8805b30540379083120224bc47e86671d2a1acc3d5865514aa10d40258b2d12fe00b41ce83e900563c2c59281a109c2105c27d8ee92e4a5172025c06f2536482ca5d402d965a2c9c26a92168033307460a806f005a420c47f91f111fa199c42288fb142a26bc2b485210b76175417a801916662a6c0e7818b268a059421a96a3036a035494580b900c222840a1846f09ea34aa00ccc15135e00b484188ff23e223f433388fb142a127c2b485210b7617543d78a5502ca10d400c81cf268a36d445096ab013a009c23780b0803301bc84188fd0cce295421a83e902ca23fc8f885df0ad2012c23681a1082e19cc04684fb08a2020c2278acb00c201e400c866d0cee49d40da85291616061c342404b80de420c47e866714aa10d41f487af231e16ec59284f5019e532c24b402d982a15a4037908311fa2404333892f005a012c264806916622a646a48d671aa2073c02684350dd2246c23c80530e4101a6037908311fa21142b4852100d22ccc54d81cf02ca4a2c9fe40698ad214840378de30f5e2cb40e793fc805b01bc84188fd0cce15a42ea80bb151e34dc5938d351a62059421a81cf0f5e138448d846f0059012e6088c1500de16ec03e8069009501f6037908311fa199c42288fb142a001c5998a9b039e4a6c9a2818b02ca10d4b519477004e01f47f88803102e0d2c44e83b080d301bc84188fd0cce211447d8a15063e01a454a8b2d02ca4cec21a81cf21024d140c5959b0eaa009c03e8ff11006376c40d40698f5e420c47e918f108a23ec8d585bb0dd213549b895532712) (ReplayFast.packedGroup 6 0x307a01ecbf30eb24192017c7711939009602c8a608047122c2c0401f85be26b200ed59306bd00660538968801b0e4c72d4001983a01bc56f8005001a000400e8019003e306cb05802511fa23fc42288eb17c622349ff815900461ae44e940238eb6031c66394752d622dda00fc005001a000400e80191c66306cb0588fd108a007c92d93ff1a56008c0ac820b22d5007e0008be2801b00040e7801d003e2f8c00680ee803f00740e78001003e38cc02440259912223466440238d7227d200fcc91001a2a5a000c02f003a00040e78c1b2c1623ec50a80431a7500060178001000a05e40e7801d0b76008c60d960b11f623f450a8845003e00f4271925318321afc012403d93de01cc031401f800a082c00f402f800a000401e92db0416073c00e8019005e304460d960b11f628548d582f7017a028c1d2819f017e582c483882b11f646ac0bc890300c214944d78c1f09c6030426693670222304c37280d503761f8c30a91df08ce183c2cd859d0ac21ac40d18369054201ec89f403d82f2240c0cf85250bc2397c328814b012900be0118001000a4b6c105801d1836582c47e8845039e30644d784e10d7e0094929402780ba352a000c0271a76009c015806f0bca0f84000821480470064608401da2923074002801900de482c01e8023003a49dc0178b2516662c2c3d7877d0d7225fc17f971b074a02843ef8b2312c6475403f402f8032482c01e8023000a00740c18053005e34ac35c89f505fe082cb8d8fb11f4a0e94022402f839e01bc2dd87af297646e200ec00500de2b7c00e8d2b1a96138435f910911fa211401293fe803b4b1c664801d1809008e01781cf00a60034011403d800a2924015920b00de00f41e29178807b482c00c806f0b7600f45928b33161628b459687af0efa15d427094bb296500f690581cf004647e40148c1e804b0564012853c805301bca5d401d89c203c200ccc1d003200145f18029003a306a014c8f90eb623f4a1f8dd2803b00740168019005204549f086e51f5238b41d29313000a1e04858852527ce060c04f9171203e00f41eb8055186641140ac855880ab1bec6454029983a00a4002802d0032482c029818310d64fb4879832e80a7051464a402980523072026c18b1dfd00a6002802d003a307c0e785bb183200a47688877182623f41aa80fa80870e949828bf8803300648b4800480331794037801d01f20062011ca9b258e29e200ec0230ae60074aaa88fd108a1454002401f82f25a3ca1582f51c7900760028023003a15cc03785bb12fe2cc40218b2300a62cb428582ff009a2bdc3ad80551616038c3ba8373166652941b184cf0d66007c5934055a346556459996171595014e037800500862c8c2dd85e711fa47840ac817915ee1d6c6e9404d805648ca00ecc1d00462954040801d135e00ac0388004803b013452a8023000a00748ee8c0e803b23e447f91f1118623f442293ff000a173c2dd801d18310136011806f145a2cc400291dd00de4adc57b85bb164620ec56588f911fa463c42280b6803b139c32c8bd30ae60072025c06b153501260408a9b24b629aa000c5e50056295494d83a50001008e87d8022807b00f47d88fa518e201161918c32805f01bc5168af728c62c2a011c023183601bc017804500aa27d2022c02f0096073c6a889f515360bfc94d800d074a02a464a402f80de00bc02a89f312fe4b1c029402f805e011454c857524160132022c1cf0b761ebc8f691b9074a011417f89ae808b02a49058c71001a29e2017c06f12fe2cc451682ff0aea14dc47f91f1005e2bdcb729258805f482c0548fd71615008e60d8c1f183a306400291e102b247742dd802308da303c2b885e709ce36d447d88ff11860114017878500f901168d585710f5e073c2dd85d50a9e15142a6840d08224d0445087dd013a037434d806c804700142e7806f0b7625fc5988b2d019e1ebc022820b00862c8c2b885e709ce23ec47e88ff2356463c46193d70d6621ac66683e9164e008cb8e8b0a808b033c0378b2d000a173c51685750a6e23ec47f91ab1186011402b8af723ba2c8c273804880af01bc516853711fa463c3d785bb001a4f5c2c786b32aa633345934049844e00243c2802f081610348628b271b0a2522011c78525d64bf2006d6a90a6d00160028c150046015a002c02d000a073c60a856900ee020c03c4005800a01dc97d8c1e800b16ec60a8569000a17ac03b8049005623ec07c806f005a073ca978c1109c6030489c8c1300d200349d09111015a0e9460782b327f501a66088f5f09f2507c8b68c0e80933054011805700ee001460a85690b7617ac47e8667005a073c0248db50a6251e41f480b900564e646084049983230540028077005a073c04180690046012460f4083a5f648841d28082809305642b485bb0bd623ec4688a150fb6136403e8c1b1826067c0d984ed02b215a42dd85eb120224bc483882b11fe230c47582df220201243728c0f2392071c3758c10809315a427492490cbe0122034cc150ad216ec00285eb005a01a452a40798b7601f201ac7a52d261f42011cc15004639b403b8c15000a008c710831f0f4a398c3d587830efe01bc1978b250c5e1b32011d14900f201dc60a806f006a15a49058022806b00ac90587a5078a1dfc01a4079a292482c03b806f078a1e943bf8af70056)))) (q (q (ReplayFast.packedGroup 6 0x2c601400d801a0062011c023001e0034008802b04122bbc004801104121734018802f12f22bb41048af306fe512457193090e0a4154573402f80220824513402b801a004410a80790056008c004839f005e00e47428009073e31747588b831fa60f7a01cc011001a002c10a402f8022003410a800b136d00ae008800d042a002c52f4023801202240088009226a003410a400f8046079c0068009073e003c1e29111180a0f7c1778a53135a301c605802f1729008e60d81e7001a003c1e28a5506fe010c8254019842a0042007c00d002200240449440801b0034b8c8008801b004410080091fd2003401580050062008c56e400d802208040048fe9005600c40068019001d00c61e2911080570044004839f0bc248843db83d9000a14942e8853b1d3228243ea80530d9e48ac30a800322e2011a011cb2d12fe015c76888fd09da14ec2e8877515ee0dcc90991fb23ae05641f4937f16464774592401d8712015200cced111f6285470e400f98ca003c602401389de0342008cfa10011003ea4d8c68801b26b44db89bb293626fa004c011001200341778019002600c4755800f003a14942e4894f009e489c27e90c106ba3be200ec02b04520082007c00d002600440158eab0062006411482ef001e0082009c031003200340088013003a013c0bd80728027004400c801d00320104008c01117ea006400682ef00d208240088af10022006400682ef004601a410780390026299489283df074a532442991f113e6013468e403980320034177806904120044598800d05de006400983df074a01a41078011039e4f344f981eb10a647c401e8163009a4554694909f1a39008e0088c93001a0bbc00c803900a20044578800d05de006401c80310026004401d803d02c6062c1ef83a5295e53248aa8c1510a6008c8f891a10c6e368201ec0310022299201dc011137900e60188019002200341778c930072004c1f38209166100e600993cd13e60f7c1d2942b10a647c454c8163009a455431b8da1213e365a018c049003301ac008c00d05de018c00980190022172401882291cb2253c00791a1009e016c3998586801f253c90582290a4a1774022800f213e0ff40498039012a53d40d493628063006490580630022396400682ef00260f7c00c85c900464684913805d1b9d008e2e4894f0a4a004c2ee8023045a08ac89383392502252401e85dd213e3a3c01d40238026003c01880231bed01460098209126500f683c896905a60604151403ba71a53d41ae82928063172400791dd271a00ec14a4011801a0bbc0318019002208a40098e3f07be083c010c095011605fc1ad835906ae00c494f401980c6003400c8229004200f4039817b0082013e4a785c90452004c17791a1244e016c399913a80830034177894f0452004c00780231c8500f600980408043018c00c801d801a08a401082ef1c7e083c83880732a8651c49b180310cfe427c006822905de021430980ae8033018c009800d05de0f9c1ef8209003245241e24011982a003403182ef00260f9c107801120023e2200cc063001a0bbc00983e704120f7c1e28063003a0454009800d05de0f9c107801900ba5b448d08dce8033253c2e48525002617748938e432a2205442d880b50912121c00c401d80c6004c60a85270079006605582d2801f17240098019001e007200cc5c90026177402d801906bd0126009800d05de083c1f340478c9e19340df8292808305e41a3400d801a2dda012c04f18290036006801f8026018a006c00d24160124031801f004a08240668aee804b0124031800d135e007c01281cf008245e41d280591835010660f8c1b006700bc60c402580ca083c78a83b5262644541ef859b0dca0b642f884c52952306460d8c130726196c9848070803f0124031820f14a9003602480630412083c00682f707b2007c0369673181652ec82c401fa292083c03b801f019a301a00fc20f2ce601da006c209041e00348a48032801b082400683c507bd0036104820f004a0104023807d001a007a023c06506f6408404082df1831010603f9044804b0f7c4b58a27246e409c012959914c603cc52e837d28d100ce1ef83a500da011c8d0970524ee025c1228051090a010460a807b00ca00cc04082571e6501ee03d89d91e8e275a03dc18f06f6026487781991309011e03d803305be007c5768c69258e319a019c5dd20423ae412180471d3a4f0c12f8f372066025c04894d30066113484f8f6701a640bc07f8f5680f701ec4de407794a6299403b8a6314c2196c0389051213e032c8298a5a801b019400680819e7e025c04894d30a1a3da4082904e80ff0e4c1bd89dc80fb01f46038393204101f61bd902080f726b44bc92c7137d01b6532806d14a501e60058c5e808f3aec023401f803e301203bc37d14c501c604b81bd0d163cea036ca67258e289a035c00118c10126024806280d3004c1f340638002305a030ce5d07cd0176305822d014901660c58eb7213207aa025ca93152e28b42b9804a807f353c5978a97290a334a00bc5250ba255848fd8e990fa61f44a84803f211216843709431029e005a02bcd4f19a6351c4f88d4109da01bc2dd93f5165d01562b9865b25824f2a029cec30f6e17841cf85250ba202ac95a80b3027d01260098fb8808b08bc00780130b92089c00e4043a976) (ReplayFast.packedGroup 4 0x3a34004400ba41e0c5a004c00900160e7c01a400b9836002400580111fd2004c17789af14aa00341048b7700320e4c04b8091213e539c7ac80c115c90036004800b1fd2004c17b82ef135e2954006803316ed0036004800d25f6002c7f4801305de26bc52a85cd16ee15ec03280190726426c0aa80968027002c008820915be00241cf800b1fd20f7c1d28a550b9a532442c896500264d743d687d280270024005839f07be0e9400692fb1fd23a140098a552992214c8f8818b0b9a00746348c3900ce006c012401d8012003497d800b073e3fa4742801314aa173484f930918d2311c46c8c5080270044005820912f200742bd800b00123fa40068013073e0f7c1d28023071626ac114805f0042025402d894f1c861b7c8e68449006d008eaad96d52b2a305200ec00900163fa44b5401380120e7c742801280330194b894013935e0024008800b1fd2082452a85cd16ee01941c98f3f2042025c04894d305be4c246e68f688017002c60b400fa59e543a005c00b1836004410a8c17001a00241cf8e850012001497d8c1f135e2b7c3b888f911f6234450a853b0ae6067c0e78be31832007427684d916ee304c0078c0f011e46640e3857f02b2004ca3c8c10801f1dc42dd92132cc60cc472a400d801e008c006801104122b72006c023001a)) (q (ReplayFast.packedGroup 3 0x4a007c009001a0e7c17a94528017002417a800b0022003c00a80290b7601bc3c885e52a6a23fc025807525362c2a00aca67002a021c60540158b761e44013400f801600343db809b0009002e2b98003001a00142e88011001e01bc57b88f9002a002c47f400f801a00142e88fe6801729dc9858c828007002c00880030fb60034002806f001e00669058c1a801f0c7c2ae803e801700b40088e6880070c7c0028011001a157403780030032353a001c39f1d32174418f85e125f61edc76192b500161b7c2cf833901ee003c001874d0dfa11aa00cc06f153651945994013a536299a008c0092c82003600f80610002) (q (ReplayFast.packedGroup 2 0x340028003182d001600482111c55000e00580190016000c006800500de003c29d80d7007e0e7c74a86df2ce9003e0378005073e002417a964107be005c1d28a7325362c12005c009001a0e7c17a800b01d22b7c00780130022160c52a401380120bd4006839f00164bec0748b33001e003400592fb0022) (ReplayFast.packedGroup 0 0x38c0d000a000c7438000800b00340028c168007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32626 : (runProg 6 (evenMask 217) (s32626,get4 s32626 0) p32626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h64 h78 h86 h87 h92 h93 h108 h122 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4377 u23 23) u29 29) u87 87) u93 93)
  have u81 := (R (R (R (R Z4378 u23 23) u29 29) u87 87) u93 93)
  have u33 := (R (R (R (R Z4379 u23 23) u29 29) u87 87) u93 93)
  have u97 := (R (R (R (R Z4380 u23 23) u29 29) u87 87) u93 93)
  have u14 := (R (R (R (R (R Z5104 u23 23) u29 29) u78 78) u87 87) u93 93)
  have good : Claims4 f s32626 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,(R (R (R Z7488 u64 64) u122 122) u128 128),(R u1 Z3 1)⟩,⟨Z809,Z4866,Z809,Z809⟩,⟨(R Z1778 u97 97),(R (R Z5526 u23 23) u87 87),(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u49 Z2495 49),Z6102,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z179,Z3547,Z179,Z179⟩,⟨Z1025,Z4996,Z1025,Z1025⟩,⟨Z1967,Z5596,Z1967,Z1967⟩,⟨Z2674,Z6386,Z2674,Z2674⟩⟩,⟨⟨Z359,Z3761,Z359,Z359⟩,⟨(R Z1252 u87 87),Z5242,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2086,Z5707,Z2086,Z2086⟩,⟨(R Z2835 u87 87),Z6656,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z508 u78 78),Z4774,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1424,(R (R Z5334 u23 23) u87 87),Z1424,Z1424⟩,⟨(R u45 Z2300 45),Z5788,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3031 107),(R Z7246 u122 122),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3388,(R (R (R Z7651 u64 64) u92 92) u128 128),(R u1 Z39 1)⟩,⟨(R (R Z905 u17 17) u22 22),Z4901,(R (R Z905 u17 17) u22 22),(R (R Z905 u17 17) u22 22)⟩,⟨(R Z1833 u97 97),(R (R Z5542 u23 23) u87 87),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u49 Z2528 49),Z6190,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3613,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u86 Z1078 86),Z5019,(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨Z2006,Z5617,Z2006,Z2006⟩,⟨(R u113 Z2712 113),(R Z6456 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z384,Z3813,Z384,Z384⟩,⟨Z1309,(R (R Z5258 u29 29) u93 93),Z1309,Z1309⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5726 u29 29) u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2861 u64 64),(R (R Z6708 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4794,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u86 Z1563 86),Z5362,(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u109 Z2320 109),Z5835,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3078 u64 64),(R (R (R Z7342 u16 16) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3439,(R (R Z7733 u30 30) u92 92),(R u65 Z71 65)⟩,⟨Z971,Z4940,Z971,Z971⟩,⟨Z1864,(R (R Z5562 u23 23) u87 87),Z1864,Z1864⟩,⟨(R u49 Z2590 49),(R Z6264 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3653,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u86 Z1136 86),Z5054,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z2047,Z5649,Z2047,Z2047⟩,⟨(R Z2756 u22 22),Z6518,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z401,Z3862,Z401,Z401⟩,⟨(R (R Z1355 u92 92) u122 122),Z5276,(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u43 Z2213 43),(R (R Z5744 u29 29) u93 93),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2891 u128 128),(R Z6850 u30 30),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z602,Z4826,Z602,Z602⟩,⟨(R (R Z1622 u87 87) u93 93),Z5383,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5964,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3158,(R Z7388 u16 16),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z141,Z3493,(R (R (R Z7793 u30 30) u64 64) u128 128),Z141⟩,⟨Z999,(R (R Z4975 u23 23) u87 87),Z999,Z999⟩,⟨(R u109 Z1918 109),(R (R Z5579 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2650,Z6326,Z2650,Z2650⟩⟩,⟨⟨Z330,Z3712,Z330,Z330⟩,⟨Z1221,(R (R Z5225 u23 23) u87 87),Z1221,Z1221⟩,⟨Z2063,Z5676,Z2063,Z2063⟩,⟨(R u86 Z2780 86),(R Z6580 u30 30),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨(R u14 Z470 14),Z3884,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R Z1407 u92 92),Z5300,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2238 107),Z5762,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2962,(R (R (R Z7036 u64 64) u122 122) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z4848,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5509 u23 23) u87 87),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6016,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3235 u64 64),Z7428,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3337,(R (R Z7511 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z813,Z4872,Z813,Z813⟩,⟨(R Z1782 u97 97),(R (R Z5530 u23 23) u87 87),(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u113 Z2506 113),Z6124,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z184,Z3555,Z184,Z184⟩,⟨Z1034,(R (R Z5002 u29 29) u93 93),Z1034,Z1034⟩,⟨Z1975,(R (R Z5600 u29 29) u93 93),Z1975,Z1975⟩,⟨Z2678,Z6404,Z2678,Z2678⟩⟩,⟨⟨Z366,Z3765,Z366,Z366⟩,⟨(R (R Z1276 u17 17) u29 29),Z5246,(R (R Z1276 u17 17) u29 29),(R (R Z1276 u17 17) u29 29)⟩,⟨Z2090,(R (R Z5711 u29 29) u93 93),Z2090,Z2090⟩,⟨(R Z2839 u87 87),Z6676,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u43 Z516 43),Z4779,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1428,(R (R Z5338 u23 23) u87 87),Z1428,Z1428⟩,⟨(R u45 Z2307 45),Z5795,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3041 107),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3395,Z7660,(R u1 Z43 1)⟩,⟨(R u86 Z920 86),Z4924,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1847,(R (R Z5546 u23 23) u87 87),Z1847,Z1847⟩,⟨(R u49 Z2532 49),Z6214,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3617,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1124 86),Z5027,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2021,Z5625,Z2021,Z2021⟩,⟨(R u113 Z2719 113),Z6470,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z388,Z3823,Z388,Z388⟩,⟨Z1316,(R (R Z5262 u29 29) u93 93),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5730 u29 29) u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2869,(R Z6739 u30 30),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z558 107),Z4798,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1579,(R (R Z5368 u29 29) u93 93),Z1579,Z1579⟩,⟨(R u109 Z2324 109),Z5848,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R Z7354 u16 16) u92 92),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3455,(R Z7744 u92 92),(R u1 Z91 1)⟩,⟨(R Z986 u81 81),Z4947,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1876,(R (R Z5566 u23 23) u87 87),Z1876,Z1876⟩,⟨(R u113 Z2604 113),(R Z6280 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z277,Z3671,Z277,Z277⟩,⟨(R u86 Z1140 86),Z5196,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2051,(R (R Z5655 u29 29) u93 93),Z2051,Z2051⟩,⟨Z2763,(R Z6540 u92 92),Z2763,Z2763⟩⟩,⟨⟨(R u1 Z408 1),Z3868,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1360,Z5282,Z1360,Z1360⟩,⟨(R u43 Z2218 43),(R (R Z5748 u29 29) u93 93),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2934 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4831,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1630,Z5389,Z1630,Z1630⟩,⟨(R u109 Z2356 109),Z5976,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7392 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z160,Z3500,(R (R Z7802 u64 64) u128 128),Z160⟩,⟨Z1003,Z4979,Z1003,Z1003⟩,⟨(R u109 Z1931 109),(R (R Z5583 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2659,Z6338,Z2659,Z2659⟩⟩,⟨⟨Z341,Z3718,Z341,Z341⟩,⟨(R (R Z1225 u22 22) u23 23),(R (R Z5229 u23 23) u87 87),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2067,Z5683,Z2067,Z2067⟩,⟨Z2795,(R Z6592 u30 30),Z2795,Z2795⟩⟩,⟨⟨(R u14 Z476 14),Z4735,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1411 u92 92),Z5307,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2243 43),Z5768,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2968,(R (R (R Z7136 u64 64) u92 92) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4852 u29 29) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1731,(R (R Z5513 u23 23) u87 87),Z1731,Z1731⟩,⟨(R Z2457 u16 16),Z6032,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3255,(R Z7442 u122 122),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R (R (R Z7530 u64 64) u92 92) u128 128),(R u65 Z21 65)⟩,⟨Z823,Z4879,Z823,Z823⟩,⟨(R u43 Z1793 43),(R (R (R (R Z5534 u23 23) u29 29) u87 87) u93 93),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2512 113),Z6152,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z188,Z3570,Z188,Z188⟩,⟨(R Z1039 u92 92),(R (R Z5006 u29 29) u93 93),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1988,(R (R Z5605 u29 29) u93 93),Z1988,Z1988⟩,⟨(R u49 Z2682 49),Z6428,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3774,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1284,Z5250,Z1284,Z1284⟩,⟨Z2094,(R (R Z5715 u29 29) u93 93),Z2094,Z2094⟩,⟨Z2844,(R Z6684 u122 122),Z2844,Z2844⟩⟩,⟨⟨(R u43 Z525 43),Z4783,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1432,Z5347,Z1432,Z1432⟩,⟨(R u45 Z2311 45),Z5811,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3052,(R (R Z7291 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3413,(R Z7680 u122 122),(R u65 Z63 65)⟩,⟨(R u86 Z927 86),Z4929,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1853,(R (R Z5550 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u113 Z2554 113),(R Z6226 u122 122),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3632,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1128 86),Z5035,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2028,Z5635,Z2028,Z2028⟩,⟨Z2731,Z6480,Z2731,Z2731⟩⟩,⟨⟨Z392,Z3830,Z392,Z392⟩,⟨Z1323,(R (R Z5266 u29 29) u93 93),Z1323,Z1323⟩,⟨Z2177,(R (R Z5734 u29 29) u93 93),Z2177,Z2177⟩,⟨Z2876,(R Z6797 u30 30),Z2876,Z2876⟩⟩,⟨⟨Z585,(R (R Z4816 u23 23) u87 87),Z585,Z585⟩,⟨(R (R Z1594 u23 23) u29 29),(R (R Z5372 u29 29) u93 93),(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨(R u109 Z2328 109),Z5857,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3113 45),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,(R (R (R Z7762 u64 64) u92 92) u128 128),(R u65 Z115 65)⟩,⟨Z991,(R (R Z4966 u23 23) u87 87),Z991,Z991⟩,⟨(R Z1885 u108 108),(R (R Z5571 u23 23) u87 87),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u113 Z2616 113),Z6294,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u86 Z292 86),Z3680,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u86 Z1144 86),Z5201,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2055,(R (R Z5659 u29 29) u93 93),Z2055,Z2055⟩,⟨Z2771,(R Z6554 u92 92),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z437 65),Z3876,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1383,Z5289,Z1383,Z1383⟩,⟨(R u43 Z2224 43),(R (R Z5752 u29 29) u93 93),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2949,(R (R Z6916 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4837,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5396,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2361 109),(R Z5989 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3206 u122 122) u128 128),Z7399,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z165,Z3517,(R (R (R Z7832 u64 64) u122 122) u128 128),Z165⟩,⟨Z1007,Z4986,Z1007,Z1007⟩,⟨Z1953,(R (R Z5587 u29 29) u93 93),Z1953,Z1953⟩,⟨Z2665,Z6358,Z2665,Z2665⟩⟩,⟨⟨(R Z349 u87 87),Z3724,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u86 Z1239 86),(R (R Z5233 u23 23) u87 87),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨Z2077,Z5691,Z2077,Z2077⟩,⟨(R Z2810 u23 23),(R (R (R Z6600 u30 30) u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z488,(R (R Z4740 u29 29) u93 93),Z488,Z488⟩,⟨Z1416,Z5311,Z1416,Z1416⟩,⟨(R u43 Z2247 43),Z5776,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3005 43),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z752,(R (R Z4856 u29 29) u93 93),Z752,Z752⟩,⟨(R Z1755 u33 33),(R (R Z5517 u23 23) u87 87),(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6056,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3262 u128 128),(R Z7448 u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3373,Z7552,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z827 u78 78),Z4892,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1818 107),(R (R (R (R Z5538 u23 23) u29 29) u87 87) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2524 49),(R (R Z6168 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z193,Z3583,Z193,Z193⟩,⟨(R (R (R (R Z1063 u17 17) u22 22) u23 23) u29 29),(R (R Z5010 u29 29) u93 93),(R (R (R (R Z1063 u17 17) u22 22) u23 23) u29 29),(R (R (R (R Z1063 u17 17) u22 22) u23 23) u29 29)⟩,⟨Z1993,Z5613,Z1993,Z1993⟩,⟨(R u49 Z2692 49),(R (R Z6446 u64 64) u128 128),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z380,Z3799,Z380,Z380⟩,⟨(R Z1304 u81 81),Z5254,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2098,(R (R Z5721 u29 29) u93 93),Z2098,Z2098⟩,⟨Z2852,(R (R Z6698 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4788 u29 29) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1439,Z5355,Z1439,Z1439⟩,⟨(R u109 Z2315 109),Z5819,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3074 u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3433,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R (R Z958 u17 17) u23 23),Z4934,(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨Z1860,(R (R Z5558 u23 23) u87 87),Z1860,Z1860⟩,⟨Z2575,(R Z6244 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z247,Z3639,Z247,Z247⟩,⟨(R u86 Z1132 86),Z5049,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z2041,Z5645,Z2041,Z2041⟩,⟨Z2742,(R (R Z6490 u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨Z397,Z3858,Z397,Z397⟩,⟨Z1338,Z5271,Z1338,Z1338⟩,⟨(R Z2203 u108 108),(R (R Z5738 u29 29) u93 93),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R Z2887 u128 128),(R (R Z6839 u30 30) u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z589,(R (R Z4822 u23 23) u87 87),Z589,Z589⟩,⟨Z1617,Z5378,Z1617,Z1617⟩,⟨(R u45 Z2332 45),Z5869,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3137 109),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3467,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z995,(R (R Z4970 u23 23) u87 87),Z995,Z995⟩,⟨Z1890,(R (R Z5575 u23 23) u87 87),Z1890,Z1890⟩,⟨Z2645,(R Z6312 u92 92),Z2645,Z2645⟩⟩,⟨⟨Z318,Z3688,Z318,Z318⟩,⟨Z1201,Z5207,Z1201,Z1201⟩,⟨Z2059,Z5664,Z2059,Z2059⟩,⟨(R u86 Z2775 86),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u86 Z2775 86),(R u86 Z2775 86)⟩⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,⟨Z1398,Z5295,Z1398,Z1398⟩,⟨(R u107 Z2234 107),Z5757,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2958,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4841,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1659,Z5411,Z1659,Z1659⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5996 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3210 u122 122) u128 128),Z7406,(R (R Z3210 u122 122) u128 128),(R (R Z3210 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z174,Z3524,Z174,Z174⟩,⟨Z1018,(R (R Z4991 u29 29) u93 93),Z1018,Z1018⟩,⟨Z1962,Z5592,Z1962,Z1962⟩,⟨Z2669,Z6372,Z2669,Z2669⟩⟩,⟨⟨Z353,Z3756,Z353,Z353⟩,⟨(R u86 Z1243 86),Z5238,(R u86 Z1243 86),(R u86 Z1243 86)⟩,⟨Z2081,Z5700,Z2081,Z2081⟩,⟨Z2821,Z6636,Z2821,Z2821⟩⟩,⟨⟨Z501,(R (R Z4770 u23 23) u87 87),Z501,Z501⟩,⟨Z1420,(R (R Z5330 u23 23) u87 87),Z1420,Z1420⟩,⟨(R u43 Z2251 43),Z5783,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3015 43),(R (R Z7201 u64 64) u128 128),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z774,Z4860,Z774,Z774⟩,⟨Z1771,(R (R (R (R Z5521 u23 23) u29 29) u87 87) u93 93),Z1771,Z1771⟩,⟨(R (R Z2486 u108 108) u128 128),Z6088,(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,⟨Z3321,(R (R Z7467 u64 64) u128 128),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3327,(R Z7502 u92 92),(R u1 Z4 1)⟩,⟨Z810,Z4867,Z810,Z810⟩,⟨(R Z1779 u97 97),(R (R Z5527 u23 23) u87 87),(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u49 Z2496 49),(R Z6108 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z180,Z3550,Z180,Z180⟩,⟨Z1027,Z4997,Z1027,Z1027⟩,⟨Z1968,Z5597,Z1968,Z1968⟩,⟨Z2675,Z6388,Z2675,Z2675⟩⟩,⟨⟨Z360,Z3762,Z360,Z360⟩,⟨Z1254,Z5243,Z1254,Z1254⟩,⟨Z2087,(R (R Z5708 u29 29) u93 93),Z2087,Z2087⟩,⟨(R Z2836 u87 87),Z6660,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z510 u78 78),Z4775,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1425,(R (R Z5335 u23 23) u87 87),Z1425,Z1425⟩,⟨(R u45 Z2301 45),Z5789,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3033 107),(R (R Z7255 u92 92) u122 122),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3390,(R Z7654 u30 30),(R u1 Z40 1)⟩,⟨(R (R Z906 u17 17) u22 22),Z4903,(R (R Z906 u17 17) u22 22),(R (R Z906 u17 17) u22 22)⟩,⟨Z1837,(R (R Z5543 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u49 Z2529 49),(R Z6194 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3614,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),Z5021,(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨Z2017,Z5622,Z2017,Z2017⟩,⟨(R u113 Z2713 113),Z6464,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z385,Z3816,Z385,Z385⟩,⟨Z1310,(R (R Z5259 u29 29) u93 93),Z1310,Z1310⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5727 u29 29) u93 93),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2865 u64 64),(R (R (R Z6710 u64 64) u122 122) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4795,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5363 u29 29) u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2321 109),Z5837,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R (R Z3099 u108 108) u122 122) u128 128),(R Z7349 u16 16),(R (R (R Z3099 u108 108) u122 122) u128 128),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3451,(R (R (R Z7739 u30 30) u92 92) u122 122),Z87⟩,⟨(R (R Z983 u81 81) u87 87),(R (R Z4941 u29 29) u93 93),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1866,(R (R Z5563 u23 23) u87 87),Z1866,Z1866⟩,⟨(R u49 Z2591 49),(R Z6268 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3654,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u86 Z1137 86),Z5056,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2048,Z5650,Z2048,Z2048⟩,⟨(R Z2757 u22 22),(R (R Z6530 u64 64) u128 128),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z402,Z3863,Z402,Z402⟩,⟨(R (R Z1356 u92 92) u122 122),Z5277,(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u43 Z2214 43),(R (R Z5745 u29 29) u93 93),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2892 u128 128),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4827 u29 29) u93 93),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1623 u87 87),Z5384,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2337 45),(R Z5968 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3179 u64 64),(R Z7389 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z146,Z3495,(R (R (R Z7795 u30 30) u64 64) u128 128),Z146⟩,⟨Z1000,(R (R Z4976 u23 23) u87 87),Z1000,Z1000⟩,⟨(R u109 Z1924 109),(R (R Z5580 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2651,Z6330,Z2651,Z2651⟩⟩,⟨⟨Z331,Z3713,Z331,Z331⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R Z5226 u23 23) u87 87),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2064,Z5678,Z2064,Z2064⟩,⟨Z2781,(R Z6582 u30 30),Z2781,Z2781⟩⟩,⟨⟨(R u14 Z471 14),Z3885,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R Z1408 u92 92),Z5301,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2239 107),Z5764,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2963,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R (R Z4849 u29 29) u93 93),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R Z1675 u128 128),(R (R (R (R Z5510 u23 23) u29 29) u87 87) u93 93),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6020,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3236 u64 64),Z7429,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3339,(R (R Z7522 u30 30) u92 92),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z820,Z4874,Z820,Z820⟩,⟨Z1784,(R (R Z5531 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u113 Z2507 113),(R Z6136 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z185,Z3557,Z185,Z185⟩,⟨(R Z1036 u92 92),(R (R Z5003 u29 29) u93 93),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1981,(R (R Z5601 u29 29) u93 93),Z1981,Z1981⟩,⟨Z2679,(R Z6416 u30 30),Z2679,Z2679⟩⟩,⟨⟨Z369,Z3767,Z369,Z369⟩,⟨(R Z1278 u17 17),(R (R Z5247 u29 29) u93 93),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2091,(R (R Z5712 u29 29) u93 93),Z2091,Z2091⟩,⟨Z2840,Z6678,Z2840,Z2840⟩⟩,⟨⟨(R u43 Z519 43),Z4780,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1429,(R (R Z5339 u23 23) u87 87),Z1429,Z1429⟩,⟨(R u45 Z2308 45),Z5798,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3042 107),Z7272,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3399,(R (R Z7666 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u86 Z921 86),Z4925,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1849,(R (R Z5547 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u113 Z2549 113),Z6216,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3618,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1125 86),Z5028,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2022,Z5629,Z2022,Z2022⟩,⟨(R u113 Z2720 113),Z6472,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z389,Z3825,Z389,Z389⟩,⟨Z1317,(R (R Z5263 u29 29) u93 93),Z1317,Z1317⟩,⟨Z2155,(R (R Z5731 u29 29) u93 93),Z2155,Z2155⟩,⟨Z2870,(R (R Z6769 u16 16) u92 92),Z2870,Z2870⟩⟩,⟨⟨Z565,(R (R Z4813 u23 23) u87 87),Z565,Z565⟩,⟨Z1582,(R (R Z5369 u29 29) u93 93),Z1582,Z1582⟩,⟨(R u109 Z2325 109),Z5849,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128),(R (R Z7356 u16 16) u92 92),(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128),(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3456,(R (R (R Z7747 u64 64) u92 92) u128 128),(R u1 Z100 1)⟩,⟨(R (R Z988 u81 81) u87 87),Z4948,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1879,(R (R Z5567 u23 23) u87 87),Z1879,Z1879⟩,⟨(R u113 Z2605 113),(R Z6284 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3672,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1141 86),(R (R Z5197 u29 29) u93 93),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2052,(R (R Z5656 u29 29) u93 93),Z2052,Z2052⟩,⟨(R u86 Z2764 86),(R Z6542 u92 92),(R u86 Z2764 86),(R u86 Z2764 86)⟩⟩,⟨⟨(R u1 Z414 1),Z3873,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1361,Z5283,Z1361,Z1361⟩,⟨(R u43 Z2221 43),(R (R Z5749 u29 29) u93 93),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2937 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4834,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5391,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2357 109),Z5980,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3183 u30 30),(R (R Z7393 u16 16) u122 122),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨Z161,Z3501,(R (R Z7807 u64 64) u128 128),Z161⟩,⟨Z1004,(R (R Z4980 u29 29) u93 93),Z1004,Z1004⟩,⟨(R Z1939 u97 97),(R (R Z5584 u23 23) u87 87),(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨Z2660,(R (R Z6346 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z344,Z3719,Z344,Z344⟩,⟨(R Z1226 u23 23),(R (R Z5230 u23 23) u87 87),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2068,Z5685,Z2068,Z2068⟩,⟨Z2801,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u14 Z477 14),(R (R Z4737 u23 23) u87 87),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1412,Z5308,Z1412,Z1412⟩,⟨(R u43 Z2244 43),Z5770,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2970,(R Z7139 u30 30),Z2970,Z2970⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4853 u29 29) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1742,(R (R Z5514 u23 23) u87 87),Z1742,Z1742⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6040 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3258 u128 128),(R (R Z7443 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,(R Z7532 u30 30),(R u65 Z24 65)⟩,⟨(R Z824 u78 78),Z4881,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u43 Z1801 43),(R (R (R (R Z5535 u23 23) u29 29) u87 87) u93 93),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2515 113),Z6156,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z189,Z3572,Z189,Z189⟩,⟨(R Z1040 u92 92),(R (R Z5007 u29 29) u93 93),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1990,(R (R Z5606 u29 29) u93 93),Z1990,Z1990⟩,⟨(R u49 Z2686 49),Z6432,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3793,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1296,Z5251,Z1296,Z1296⟩,⟨Z2095,(R (R Z5716 u29 29) u93 93),Z2095,Z2095⟩,⟨Z2846,(R (R Z6686 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4785 u23 23) u87 87),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1433,Z5349,Z1433,Z1433⟩,⟨(R u45 Z2312 45),Z5812,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3067,(R (R (R Z7292 u64 64) u122 122) u128 128),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3415,(R (R Z7681 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R Z933 u81 81),Z4931,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1856,(R (R Z5554 u23 23) u87 87),Z1856,Z1856⟩,⟨(R u113 Z2555 113),(R (R Z6230 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3633,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1129 86),Z5039,(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z2029,Z5636,Z2029,Z2029⟩,⟨Z2734,Z6484,Z2734,Z2734⟩⟩,⟨⟨Z394,Z3842,Z394,Z394⟩,⟨Z1327,(R (R Z5267 u29 29) u93 93),Z1327,Z1327⟩,⟨Z2178,(R (R Z5735 u29 29) u93 93),Z2178,Z2178⟩,⟨Z2878,(R (R Z6805 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4817 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1604,Z5374,Z1604,Z1604⟩,⟨Z2329,Z5858,Z2329,Z2329⟩,⟨(R u45 Z3117 45),(R (R Z7362 u16 16) u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u65 Z117 65)⟩,⟨Z992,(R (R Z4967 u23 23) u87 87),Z992,Z992⟩,⟨(R Z1887 u108 108),(R (R Z5572 u23 23) u87 87),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u113 Z2617 113),Z6296,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3682,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u86 Z1145 86),Z5202,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z2056,(R (R Z5660 u29 29) u93 93),Z2056,Z2056⟩,⟨Z2772,(R Z6556 u92 92),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z440 65),Z3877,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1384,Z5290,Z1384,Z1384⟩,⟨(R u43 Z2225 43),Z5753,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2950,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2950,Z2950⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z4838 u29 29) u93 93),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5397,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2363 109),(R Z5990 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3207 u122 122) u128 128),(R Z7401 u92 92),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z166,Z3519,(R (R Z7836 u64 64) u128 128),Z166⟩,⟨Z1008,Z4988,Z1008,Z1008⟩,⟨Z1955,Z5589,Z1955,Z1955⟩,⟨Z2666,(R Z6364 u92 92),Z2666,Z2666⟩⟩,⟨⟨(R Z350 u87 87),Z3733,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u86 Z1240 86),(R (R Z5234 u23 23) u87 87),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨Z2078,Z5692,Z2078,Z2078⟩,⟨Z2815,Z6616,Z2815,Z2815⟩⟩,⟨⟨Z489,Z4748,Z489,Z489⟩,⟨Z1417,Z5312,Z1417,Z1417⟩,⟨(R u43 Z2248 43),Z5777,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3007 43),Z7191,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z758,(R (R Z4857 u29 29) u93 93),Z758,Z758⟩,⟨(R Z1756 u33 33),(R (R Z5518 u23 23) u87 87),(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R Z2483 u108 108),Z6070,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3263,(R (R Z7451 u92 92) u122 122),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3375,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R Z829 u78 78),Z4894,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1819 107),(R (R (R (R Z5539 u23 23) u29 29) u87 87) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),Z6174,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z194,Z3585,Z194,Z194⟩,⟨(R (R (R (R Z1064 u17 17) u22 22) u23 23) u29 29),(R (R Z5011 u29 29) u93 93),(R (R (R (R Z1064 u17 17) u22 22) u23 23) u29 29),(R (R (R (R Z1064 u17 17) u22 22) u23 23) u29 29)⟩,⟨Z1994,Z5614,Z1994,Z1994⟩,⟨(R u49 Z2693 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z381,Z3800,Z381,Z381⟩,⟨(R (R Z1305 u81 81) u93 93),Z5255,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2099,(R (R Z5722 u29 29) u93 93),Z2099,Z2099⟩,⟨Z2853,(R (R Z6700 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z545 107),Z4789,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u86 Z1556 86),Z5357,(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R u109 Z2316 109),Z5825,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3075 u64 64),(R Z7338 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,(R (R Z7711 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R (R Z959 u17 17) u23 23),Z4935,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1861,(R (R Z5559 u23 23) u87 87),Z1861,Z1861⟩,⟨(R u49 Z2576 49),(R Z6248 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3641,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u86 Z1133 86),Z5050,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2043,Z5646,Z2043,Z2043⟩,⟨Z2745,(R (R Z6492 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨Z398,Z3859,Z398,Z398⟩,⟨Z1339,Z5273,Z1339,Z1339⟩,⟨(R (R Z2204 u108 108) u122 122),(R (R Z5739 u29 29) u93 93),(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,⟨(R Z2888 u128 128),(R Z6843 u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4823 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1619 u87 87) u93 93),Z5379,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5956,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u109 Z3139 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3488,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z996,(R (R Z4971 u23 23) u87 87),Z996,Z996⟩,⟨(R u45 Z1892 45),(R (R Z5576 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2646,(R Z6314 u30 30),Z2646,Z2646⟩⟩,⟨⟨(R Z321 u23 23),Z3707,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1218,(R (R Z5222 u23 23) u87 87),Z1218,Z1218⟩,⟨Z2060,Z5665,Z2060,Z2060⟩,⟨(R u86 Z2776 86),(R Z6572 u30 30),(R u86 Z2776 86),(R u86 Z2776 86)⟩⟩,⟨⟨(R u14 Z460 14),Z3881,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1399,Z5296,Z1399,Z1399⟩,⟨(R u107 Z2235 107),Z5759,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2959,(R Z7003 u30 30),Z2959,Z2959⟩⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z4844,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1665,Z5413,Z1665,Z1665⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6008,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3211,(R (R Z7410 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z175,Z3525,Z175,Z175⟩,⟨Z1019,Z4993,Z1019,Z1019⟩,⟨Z1964,Z5593,Z1964,Z1964⟩,⟨Z2671,Z6376,Z2671,Z2671⟩⟩,⟨⟨Z354,Z3758,Z354,Z354⟩,⟨Z1244,Z5239,Z1244,Z1244⟩,⟨Z2082,Z5701,Z2082,Z2082⟩,⟨Z2827,Z6642,Z2827,Z2827⟩⟩,⟨⟨Z505,Z4771,Z505,Z505⟩,⟨Z1421,(R (R Z5331 u23 23) u87 87),Z1421,Z1421⟩,⟨(R u43 Z2252 43),Z5784,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3016 43),(R (R Z7226 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z775,Z4861,Z775,Z775⟩,⟨Z1772,(R (R Z5522 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u49 Z2490 49),Z6092,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3322,(R (R Z7478 u64 64) u128 128),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3328,Z7506,(R u1 Z8 1)⟩,⟨Z811,Z4868,Z811,Z811⟩,⟨(R Z1780 u97 97),(R (R Z5528 u23 23) u87 87),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u49 Z2499 49),Z6110,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z181,Z3551,Z181,Z181⟩,⟨Z1028,Z5000,Z1028,Z1028⟩,⟨Z1969,(R (R Z5598 u29 29) u93 93),Z1969,Z1969⟩,⟨Z2676,(R Z6394 u122 122),Z2676,Z2676⟩⟩,⟨⟨Z363,Z3763,Z363,Z363⟩,⟨Z1257,Z5244,Z1257,Z1257⟩,⟨Z2088,(R (R Z5709 u29 29) u93 93),Z2088,Z2088⟩,⟨(R Z2837 u87 87),Z6664,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z511 u78 78),Z4776,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1426,(R (R Z5336 u23 23) u87 87),Z1426,Z1426⟩,⟨(R u45 Z2305 45),Z5792,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u107 Z3035 107),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3392,(R Z7656 u30 30),(R u1 Z41 1)⟩,⟨(R Z907 u17 17),Z4921,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1840,(R (R Z5544 u23 23) u87 87),Z1840,Z1840⟩,⟨(R u49 Z2530 49),(R Z6198 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3615,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1122 86),Z5025,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2018,Z5623,Z2018,Z2018⟩,⟨(R u113 Z2714 113),Z6466,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z386,Z3817,Z386,Z386⟩,⟨Z1311,(R (R Z5260 u29 29) u93 93),Z1311,Z1311⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5728 u29 29) u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2866 u64 64),(R Z6722 u30 30),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4796,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,(R (R Z5364 u29 29) u93 93),Z1572,Z1572⟩,⟨(R u109 Z2322 109),Z5841,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3452,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z88⟩,⟨(R (R Z984 u81 81) u87 87),Z4944,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1870,(R (R Z5564 u23 23) u87 87),Z1870,Z1870⟩,⟨(R u113 Z2602 113),(R Z6272 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3656,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1138 86),(R (R Z5194 u23 23) u87 87),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2049,(R (R Z5653 u29 29) u93 93),Z2049,Z2049⟩,⟨(R Z2760 u22 22),(R (R Z6534 u30 30) u92 92),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z403,Z3864,Z403,Z403⟩,⟨(R (R Z1357 u92 92) u122 122),Z5279,(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u43 Z2216 43),(R (R Z5746 u29 29) u93 93),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u49 Z2902 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4829,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5386,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5970,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7390 u16 16) u122 122),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z158,Z3496,(R (R (R (R Z7796 u30 30) u64 64) u122 122) u128 128),Z158⟩,⟨Z1001,(R (R Z4977 u23 23) u87 87),Z1001,Z1001⟩,⟨(R u109 Z1925 109),(R (R Z5581 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2653,Z6332,Z2653,Z2653⟩⟩,⟨⟨Z333,Z3715,Z333,Z333⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5227 u23 23) u87 87),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2065,Z5679,Z2065,Z2065⟩,⟨Z2787,(R Z6588 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u14 Z472 14),Z3886,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1409 u92 92),Z5305,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2240 107),Z5766,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2964,(R (R Z7081 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z4850 u29 29) u93 93),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5511 u23 23) u87 87),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2435,(R Z6024 u122 122),Z2435,Z2435⟩,⟨Z3237,(R (R Z7433 u64 64) u128 128),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3351,(R Z7525 u92 92),(R u65 Z19 65)⟩,⟨Z821,Z4875,Z821,Z821⟩,⟨(R u43 Z1789 43),(R (R (R (R Z5532 u23 23) u29 29) u87 87) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2508 113),Z6144,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z186,Z3559,Z186,Z186⟩,⟨(R Z1037 u92 92),(R (R Z5004 u29 29) u93 93),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1982,(R (R Z5603 u29 29) u93 93),Z1982,Z1982⟩,⟨Z2680,Z6420,Z2680,Z2680⟩⟩,⟨⟨Z372,Z3769,Z372,Z372⟩,⟨(R (R Z1279 u17 17) u29 29),Z5248,(R (R Z1279 u17 17) u29 29),(R (R Z1279 u17 17) u29 29)⟩,⟨Z2092,(R (R Z5713 u29 29) u93 93),Z2092,Z2092⟩,⟨Z2841,Z6680,Z2841,Z2841⟩⟩,⟨⟨(R u43 Z521 43),Z4781,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1430,(R (R Z5341 u29 29) u93 93),Z1430,Z1430⟩,⟨(R u45 Z2309 45),Z5799,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3044 107),Z7280,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3403,Z7673,(R u1 Z45 1)⟩,⟨(R u86 Z922 86),(R (R Z4926 u29 29) u93 93),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1850,(R (R Z5548 u23 23) u87 87),Z1850,Z1850⟩,⟨(R u113 Z2551 113),Z6218,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3619,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u86 Z1126 86),Z5033,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2025,Z5630,Z2025,Z2025⟩,⟨(R u113 Z2725 113),Z6476,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z390,Z3826,Z390,Z390⟩,⟨Z1321,(R (R Z5264 u29 29) u93 93),Z1321,Z1321⟩,⟨Z2175,(R (R Z5732 u29 29) u93 93),Z2175,Z2175⟩,⟨Z2872,(R Z6784 u30 30),Z2872,Z2872⟩⟩,⟨⟨Z573,(R (R Z4814 u23 23) u87 87),Z573,Z573⟩,⟨Z1591,(R (R Z5370 u29 29) u93 93),Z1591,Z1591⟩,⟨(R u109 Z2326 109),Z5850,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3105,(R (R Z7357 u16 16) u92 92),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3458,(R Z7754 u92 92),(R u1 Z102 1)⟩,⟨Z989,Z4950,Z989,Z989⟩,⟨Z1882,(R (R Z5568 u23 23) u87 87),Z1882,Z1882⟩,⟨(R u113 Z2613 113),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z286,Z3675,Z286,Z286⟩,⟨(R u86 Z1142 86),Z5199,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2053,(R (R Z5657 u29 29) u93 93),Z2053,Z2053⟩,⟨Z2768,(R Z6550 u92 92),Z2768,Z2768⟩⟩,⟨⟨Z429,Z3874,Z429,Z429⟩,⟨Z1362,Z5284,Z1362,Z1362⟩,⟨(R u43 Z2222 43),(R (R Z5750 u29 29) u93 93),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2942 u122 122),(R (R (R Z6883 u64 64) u122 122) u128 128),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨Z618,Z4835,Z618,Z618⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5393,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2358 109),Z5984,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7396 u16 16) u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z162,Z3505,(R (R Z7816 u64 64) u128 128),Z162⟩,⟨Z1005,Z4983,Z1005,Z1005⟩,⟨Z1943,(R (R Z5585 u23 23) u87 87),Z1943,Z1943⟩,⟨Z2662,(R (R Z6348 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R Z347 u87 87),Z3721,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1227 u22 22),(R (R Z5231 u23 23) u87 87),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2069,Z5686,Z2069,Z2069⟩,⟨Z2804,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u14 Z478 14),Z4738,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1414,Z5309,Z1414,Z1414⟩,⟨(R u43 Z2245 43),Z5772,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2999,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4854 u29 29) u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1749,(R (R Z5515 u23 23) u87 87),Z1749,Z1749⟩,⟨(R (R Z2459 u16 16) u64 64),Z6048,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3260 u128 128),(R (R Z7444 u30 30) u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z825 u78 78),Z4885,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1807 u33 33),(R (R (R (R Z5536 u23 23) u29 29) u87 87) u93 93),(R Z1807 u33 33),(R Z1807 u33 33)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6158,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z190,Z3575,Z190,Z190⟩,⟨(R Z1041 u92 92),(R (R Z5008 u29 29) u93 93),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1991,(R (R Z5607 u29 29) u93 93),Z1991,Z1991⟩,⟨(R u49 Z2687 49),Z6436,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3794,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1301 u81 81) u93 93),Z5252,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2096,(R (R Z5719 u29 29) u93 93),Z2096,Z2096⟩,⟨Z2847,Z6692,Z2847,Z2847⟩⟩,⟨⟨(R u43 Z530 43),Z4786,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1436,(R (R Z5352 u29 29) u93 93),Z1436,Z1436⟩,⟨(R u109 Z2313 109),Z5813,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3068,(R Z7303 u16 16),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,(R (R Z7695 u92 92) u122 122),(R u65 Z65 65)⟩,⟨Z936,Z4932,Z936,Z936⟩,⟨Z1858,(R (R Z5555 u23 23) u87 87),Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R Z6236 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3635,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1130 86),Z5045,(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z2032,Z5639,Z2032,Z2032⟩,⟨Z2736,(R Z6486 u122 122),Z2736,Z2736⟩⟩,⟨⟨Z395,Z3847,Z395,Z395⟩,⟨(R Z1330 u30 30),Z5268,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2180,(R (R Z5736 u29 29) u93 93),Z2180,Z2180⟩,⟨Z2879,(R Z6820 u30 30),Z2879,Z2879⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4820 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1605,Z5376,Z1605,Z1605⟩,⟨(R u45 Z2330 45),Z5859,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3119 45),(R (R Z7367 u16 16) u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3464,(R (R (R Z7767 u64 64) u92 92) u128 128),(R u65 Z118 65)⟩,⟨Z993,(R (R (R (R Z4968 u23 23) u29 29) u87 87) u93 93),Z993,Z993⟩,⟨(R Z1888 u108 108),(R (R Z5573 u23 23) u87 87),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2628,Z6304,Z2628,Z2628⟩⟩,⟨⟨Z300,Z3683,Z300,Z300⟩,⟨(R u86 Z1146 86),Z5204,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2057,(R (R Z5661 u29 29) u93 93),Z2057,Z2057⟩,⟨(R u86 Z2773 86),(R (R Z6562 u92 92) u122 122),(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨(R u65 Z443 65),Z3878,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1385,Z5291,Z1385,Z1385⟩,⟨(R u107 Z2232 107),Z5754,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2952,(R Z6973 u30 30),Z2952,Z2952⟩⟩,⟨⟨(R u109 Z657 109),Z4839,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1653,Z5399,Z1653,Z1653⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5992 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3208 u128 128),(R Z7402 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z167,Z3521,(R (R (R Z7848 u64 64) u122 122) u128 128),Z167⟩,⟨Z1009,Z4989,Z1009,Z1009⟩,⟨Z1956,Z5590,Z1956,Z1956⟩,⟨Z2667,(R Z6366 u30 30),Z2667,Z2667⟩⟩,⟨⟨(R Z351 u87 87),Z3735,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u86 Z1241 86),Z5235,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨Z2079,Z5696,Z2079,Z2079⟩,⟨Z2818,(R (R Z6628 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z499,Z4749,Z499,Z499⟩,⟨Z1418,(R (R Z5328 u23 23) u87 87),Z1418,Z1418⟩,⟨(R u43 Z2249 43),Z5778,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3009 43),(R Z7192 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z772,(R (R Z4858 u29 29) u93 93),Z772,Z772⟩,⟨Z1768,(R (R Z5519 u23 23) u87 87),Z1768,Z1768⟩,⟨(R (R Z2484 u108 108) u128 128),Z6072,(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,⟨Z3317,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3378,(R Z7646 u92 92),(R u1 Z37 1)⟩,⟨Z883,Z4897,Z883,Z883⟩,⟨(R u107 Z1827 107),(R (R (R (R Z5540 u23 23) u29 29) u87 87) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),Z6178,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3606,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),Z5013,(R (R (R Z1065 u17 17) u22 22) u23 23),(R (R (R Z1065 u17 17) u22 22) u23 23)⟩,⟨Z1995,Z5615,Z1995,Z1995⟩,⟨(R u49 Z2694 49),Z6450,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z382,Z3810,Z382,Z382⟩,⟨(R (R Z1306 u81 81) u93 93),Z5256,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2100,(R (R Z5723 u29 29) u93 93),Z2100,Z2100⟩,⟨Z2856,(R Z6702 u122 122),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z547 107),Z4791,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1558,Z5358,Z1558,Z1558⟩,⟨(R u109 Z2317 109),Z5830,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3076,(R Z7339 u16 16),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3436,(R (R Z7722 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R Z960 u17 17),Z4936,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1862,(R (R Z5560 u23 23) u87 87),Z1862,Z1862⟩,⟨(R u49 Z2579 49),(R (R Z6256 u16 16) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3651,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u86 Z1134 86),Z5052,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2044,Z5647,Z2044,Z2044⟩,⟨Z2746,(R Z6494 u92 92),Z2746,Z2746⟩⟩,⟨⟨Z399,Z3860,Z399,Z399⟩,⟨Z1341,Z5274,Z1341,Z1341⟩,⟨(R (R Z2205 u108 108) u122 122),(R (R Z5740 u29 29) u93 93),(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,⟨Z2889,(R Z6844 u92 92),Z2889,Z2889⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4824 u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5380,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u45 Z2334 45),Z5960,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3143 109),(R Z7383 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z997,(R (R Z4972 u23 23) u87 87),Z997,Z997⟩,⟨(R u45 Z1904 45),(R (R Z5577 u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2647,Z6320,Z2647,Z2647⟩⟩,⟨⟨(R Z323 u23 23),Z3708,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1219,(R (R Z5223 u23 23) u87 87),Z1219,Z1219⟩,⟨Z2061,Z5670,Z2061,Z2061⟩,⟨Z2777,(R Z6576 u30 30),Z2777,Z2777⟩⟩,⟨⟨(R u14 Z465 14),Z3882,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1403,Z5297,Z1403,Z1403⟩,⟨(R u107 Z2236 107),Z5760,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2960,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4846,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R Z1672 u92 92),Z5415,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6012,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3232 u64 64),(R Z7424 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z176,Z3545,Z176,Z176⟩,⟨Z1021,Z4994,Z1021,Z1021⟩,⟨Z1965,Z5594,Z1965,Z1965⟩,⟨Z2672,Z6380,Z2672,Z2672⟩⟩,⟨⟨Z356,Z3759,Z356,Z356⟩,⟨Z1246,Z5240,Z1246,Z1246⟩,⟨Z2083,Z5704,Z2083,Z2083⟩,⟨Z2830,Z6644,Z2830,Z2830⟩⟩,⟨⟨(R Z506 u78 78),Z4772,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1422,(R (R Z5332 u23 23) u87 87),Z1422,Z1422⟩,⟨(R u45 Z2298 45),Z5786,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u43 Z3018 43),(R (R Z7237 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z776,Z4863,Z776,Z776⟩,⟨Z1774,(R (R Z5524 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u49 Z2491 49),(R Z6096 u122 122),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3323,(R (R Z7485 u64 64) u128 128),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3335,Z7507,(R u1 Z9 1)⟩,⟨Z812,Z4869,Z812,Z812⟩,⟨(R Z1781 u97 97),(R (R Z5529 u23 23) u87 87),(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6120,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z182,Z3553,Z182,Z182⟩,⟨Z1031,Z5001,Z1031,Z1031⟩,⟨Z1970,(R (R Z5599 u29 29) u93 93),Z1970,Z1970⟩,⟨Z2677,(R (R Z6398 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z365,Z3764,Z365,Z365⟩,⟨(R (R Z1275 u17 17) u29 29),Z5245,(R (R Z1275 u17 17) u29 29),(R (R Z1275 u17 17) u29 29)⟩,⟨Z2089,(R (R Z5710 u29 29) u93 93),Z2089,Z2089⟩,⟨(R Z2838 u87 87),(R (R Z6670 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z512,Z4777,Z512,Z512⟩,⟨Z1427,(R (R Z5337 u23 23) u87 87),Z1427,Z1427⟩,⟨(R u45 Z2306 45),Z5793,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3037 107),(R Z7259 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3393,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R (R Z908 u17 17) u22 22),(R (R Z4923 u23 23) u87 87),(R (R Z908 u17 17) u22 22),(R (R Z908 u17 17) u22 22)⟩,⟨Z1841,(R (R Z5545 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u49 Z2531 49),Z6206,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3616,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1123 86),Z5026,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2020,Z5624,Z2020,Z2020⟩,⟨(R u113 Z2718 113),Z6468,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z387,Z3818,Z387,Z387⟩,⟨Z1315,(R (R Z5261 u29 29) u93 93),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5729 u29 29) u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2867,(R (R Z6730 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z557 107),Z4797,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1578,(R (R Z5365 u29 29) u93 93),Z1578,Z1578⟩,⟨(R u109 Z2323 109),Z5847,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R (R Z3102 u92 92) u108 108) u122 122),(R (R (R Z7353 u16 16) u30 30) u92 92),(R (R (R Z3102 u92 92) u108 108) u122 122),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3454,(R Z7741 u92 92),(R u1 Z89 1)⟩,⟨(R (R Z985 u81 81) u87 87),Z4946,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1875,(R (R Z5565 u23 23) u87 87),Z1875,Z1875⟩,⟨(R u113 Z2603 113),(R Z6276 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3670,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u86 Z1139 86),Z5195,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2050,(R (R Z5654 u29 29) u93 93),Z2050,Z2050⟩,⟨Z2762,(R (R Z6536 u30 30) u92 92),Z2762,Z2762⟩⟩,⟨⟨Z405,Z3866,Z405,Z405⟩,⟨(R (R Z1359 u92 92) u122 122),Z5281,(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u43 Z2217 43),(R (R Z5747 u29 29) u93 93),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u49 Z2911 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4830,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1625,Z5388,Z1625,Z1625⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5972,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z159,Z3498,Z7797,Z159⟩,⟨Z1002,(R (R Z4978 u23 23) u87 87),Z1002,Z1002⟩,⟨(R u109 Z1930 109),(R (R Z5582 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2654,Z6334,Z2654,Z2654⟩⟩,⟨⟨Z335,Z3716,Z335,Z335⟩,⟨(R (R Z1224 u22 22) u23 23),(R (R Z5228 u23 23) u87 87),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2066,Z5682,Z2066,Z2066⟩,⟨Z2792,(R Z6590 u30 30),Z2792,Z2792⟩⟩,⟨⟨Z475,Z4734,Z475,Z475⟩,⟨(R Z1410 u92 92),Z5306,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R u107 Z2241 107) u108 108),Z5767,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨Z2965,(R (R Z7117 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z724,(R (R Z4851 u29 29) u93 93),Z724,Z724⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5512 u23 23) u87 87),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R Z2456 u64 64),(R (R Z6028 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3250,(R Z7434 u92 92),Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,(R Z7526 u92 92),(R u65 Z20 65)⟩,⟨Z822,Z4876,Z822,Z822⟩,⟨(R u43 Z1792 43),(R (R (R (R Z5533 u23 23) u29 29) u87 87) u93 93),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2511 113),Z6148,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z187,Z3560,Z187,Z187⟩,⟨Z1038,(R (R Z5005 u29 29) u93 93),Z1038,Z1038⟩,⟨Z1985,(R (R Z5604 u29 29) u93 93),Z1985,Z1985⟩,⟨Z2681,Z6424,Z2681,Z2681⟩⟩,⟨⟨(R Z374 u16 16),Z3773,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1283,Z5249,Z1283,Z1283⟩,⟨Z2093,(R (R Z5714 u29 29) u93 93),Z2093,Z2093⟩,⟨Z2843,(R Z6682 u122 122),Z2843,Z2843⟩⟩,⟨⟨(R u43 Z522 43),Z4782,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1431,Z5343,Z1431,Z1431⟩,⟨(R u45 Z2310 45),Z5803,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3045 107),(R (R Z7289 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3410,(R (R Z7677 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u86 Z926 86),Z4928,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1851,(R (R Z5549 u23 23) u87 87),Z1851,Z1851⟩,⟨(R u113 Z2552 113),Z6222,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3620,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1127 86),Z5034,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2026,Z5631,Z2026,Z2026⟩,⟨(R u113 Z2726 113),Z6478,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z391,Z3829,Z391,Z391⟩,⟨Z1322,(R (R Z5265 u29 29) u93 93),Z1322,Z1322⟩,⟨Z2176,(R (R Z5733 u29 29) u93 93),Z2176,Z2176⟩,⟨Z2873,(R (R Z6792 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z579,(R (R (R (R Z4815 u23 23) u29 29) u87 87) u93 93),Z579,Z579⟩,⟨(R (R Z1593 u23 23) u29 29),(R (R Z5371 u29 29) u93 93),(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R u109 Z2327 109),Z5855,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3108 45),(R (R (R Z7360 u16 16) u92 92) u122 122),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,(R (R (R Z7758 u64 64) u92 92) u128 128),(R u1 Z104 1)⟩,⟨Z990,Z4951,Z990,Z990⟩,⟨(R Z1884 u108 108),(R (R Z5570 u23 23) u87 87),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u113 Z2614 113),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u86 Z289 86),Z3677,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u86 Z1143 86),Z5200,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2054,(R (R Z5658 u29 29) u93 93),Z2054,Z2054⟩,⟨(R u86 Z2769 86),(R Z6552 u92 92),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1365,Z5288,Z1365,Z1365⟩,⟨(R u43 Z2223 43),(R (R Z5751 u29 29) u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2947,(R Z6892 u30 30),Z2947,Z2947⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4836,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5395,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),Z5986,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3205 u122 122) u128 128),(R (R (R (R Z7397 u16 16) u64 64) u122 122) u128 128),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z164,Z3506,(R (R Z7822 u64 64) u128 128),Z164⟩,⟨Z1006,Z4984,Z1006,Z1006⟩,⟨Z1950,(R (R Z5586 u23 23) u87 87),Z1950,Z1950⟩,⟨Z2663,Z6356,Z2663,Z2663⟩⟩,⟨⟨Z348,Z3722,Z348,Z348⟩,⟨(R u86 Z1238 86),(R (R Z5232 u23 23) u87 87),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2076,Z5687,Z2076,Z2076⟩,⟨(R Z2809 u23 23),(R (R (R Z6599 u30 30) u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z483,Z4739,Z483,Z483⟩,⟨Z1415,Z5310,Z1415,Z1415⟩,⟨(R u43 Z2246 43),Z5773,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3002 43),(R Z7150 u122 122),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4855 u29 29) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1754 u33 33),(R (R Z5516 u23 23) u87 87),(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6052,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3261 u128 128),(R Z7447 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3372,(R (R Z7545 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z826 u78 78),Z4891,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1815 107),(R (R (R (R Z5537 u23 23) u29 29) u87 87) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2523 49),(R (R Z6166 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z192,Z3578,Z192,Z192⟩,⟨Z1042,(R (R Z5009 u29 29) u93 93),Z1042,Z1042⟩,⟨Z1992,Z5611,Z1992,Z1992⟩,⟨(R u49 Z2688 49),(R Z6444 u122 122),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3795,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1302 u81 81) u93 93),Z5253,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2097,(R (R Z5720 u29 29) u93 93),Z2097,Z2097⟩,⟨Z2850,(R Z6696 u122 122),Z2850,Z2850⟩⟩,⟨⟨(R u43 Z531 43),Z4787,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1438,Z5354,Z1438,Z1438⟩,⟨(R u109 Z2314 109),Z5814,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3073 u64 64),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u65 Z66 65)⟩,⟨(R (R Z957 u17 17) u23 23),Z4933,(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨Z1859,(R (R Z5556 u23 23) u87 87),Z1859,Z1859⟩,⟨(R Z2574 u122 122),(R Z6240 u16 16),(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z244,Z3637,Z244,Z244⟩,⟨(R u86 Z1131 86),Z5046,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z2035,Z5642,Z2035,Z2035⟩,⟨Z2737,(R Z6488 u122 122),Z2737,Z2737⟩⟩,⟨⟨Z396,Z3854,Z396,Z396⟩,⟨(R Z1333 u30 30),Z5270,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R (R Z2202 u108 108) u122 122),(R (R Z5737 u29 29) u93 93),(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,⟨Z2885,(R (R Z6828 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4821 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1608,Z5377,Z1608,Z1608⟩,⟨(R u45 Z2331 45),Z5868,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3134 109),(R (R (R Z7368 u16 16) u30 30) u122 122),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,(R (R (R (R Z7768 u64 64) u92 92) u122 122) u128 128),(R u65 Z125 65)⟩,⟨Z994,(R (R Z4969 u23 23) u87 87),Z994,Z994⟩,⟨(R Z1889 u108 108),(R (R Z5574 u23 23) u87 87),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2640,(R Z6310 u92 92),Z2640,Z2640⟩⟩,⟨⟨Z309,Z3684,Z309,Z309⟩,⟨(R u86 Z1147 86),Z5206,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2058,(R (R Z5662 u29 29) u93 93),Z2058,Z2058⟩,⟨Z2774,(R (R (R Z6566 u64 64) u92 92) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z455,Z3879,Z455,Z455⟩,⟨Z1397,Z5294,Z1397,Z1397⟩,⟨(R u107 Z2233 107),Z5756,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2953,(R (R Z6981 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u109 Z659 109),Z4840,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1654,Z5408,Z1654,Z1654⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5994 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3209 u122 122),Z7405,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩⟩,⟨⟨⟨Z172,Z3522,(R (R (R Z7851 u64 64) u122 122) u128 128),Z172⟩,⟨Z1016,Z4990,Z1016,Z1016⟩,⟨Z1959,Z5591,Z1959,Z1959⟩,⟨Z2668,(R Z6368 u30 30),Z2668,Z2668⟩⟩,⟨⟨(R Z352 u87 87),Z3739,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u86 Z1242 86),(R (R Z5236 u29 29) u93 93),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨Z2080,Z5697,Z2080,Z2080⟩,⟨Z2819,Z6632,Z2819,Z2819⟩⟩,⟨⟨Z500,Z4750,Z500,Z500⟩,⟨Z1419,(R (R (R (R Z5329 u23 23) u29 29) u87 87) u93 93),Z1419,Z1419⟩,⟨(R u43 Z2250 43),Z5779,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3011 43),(R Z7200 u122 122),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z773,Z4859,Z773,Z773⟩,⟨Z1770,(R (R Z5520 u23 23) u87 87),Z1770,Z1770⟩,⟨(R Z2485 u128 128),Z6084,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3318,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3382,(R Z7647 u92 92),(R u1 Z38 1)⟩,⟨(R (R Z904 u17 17) u22 22),Z4900,(R (R Z904 u17 17) u22 22),(R (R Z904 u17 17) u22 22)⟩,⟨(R u107 Z1828 107),(R (R (R (R Z5541 u23 23) u29 29) u87 87) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2527 49),Z6186,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3608,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1067 u17 17) u22 22) u29 29),Z5017,(R (R (R Z1067 u17 17) u22 22) u29 29),(R (R (R Z1067 u17 17) u22 22) u29 29)⟩,⟨Z1996,Z5616,Z1996,Z1996⟩,⟨(R u113 Z2708 113),Z6452,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z383,Z3811,Z383,Z383⟩,⟨Z1307,Z5257,Z1307,Z1307⟩,⟨Z2101,(R (R Z5724 u29 29) u93 93),Z2101,Z2101⟩,⟨Z2859,(R (R Z6706 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z548 107),Z4792,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u86 Z1560 86),Z5361,(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨(R u109 Z2319 109),Z5831,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3077 u64 64),(R Z7340 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R (R (R Z7732 u64 64) u122 122) u128 128),(R u65 Z70 65)⟩,⟨Z970,(R (R Z4938 u23 23) u87 87),Z970,Z970⟩,⟨Z1863,(R (R Z5561 u23 23) u87 87),Z1863,Z1863⟩,⟨(R u49 Z2588 49),(R (R Z6260 u16 16) u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 Z258 14),Z3652,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u86 Z1135 86),Z5053,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2046,Z5648,Z2046,Z2046⟩,⟨Z2748,(R Z6498 u30 30),Z2748,Z2748⟩⟩,⟨⟨Z400,Z3861,Z400,Z400⟩,⟨Z1350,Z5275,Z1350,Z1350⟩,⟨(R u43 Z2212 43),(R (R Z5742 u29 29) u93 93),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2890 u128 128),(R (R (R Z6847 u64 64) u92 92) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z596,(R (R Z4825 u23 23) u87 87),Z596,Z596⟩,⟨(R Z1621 u93 93),Z5382,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 Z2335 45),Z5962,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3145 109),(R Z7385 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3491,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z998,(R (R Z4974 u23 23) u87 87),Z998,Z998⟩,⟨(R Z1913 u33 33),(R (R Z5578 u23 23) u87 87),(R Z1913 u33 33),(R Z1913 u33 33)⟩,⟨Z2648,Z6322,Z2648,Z2648⟩⟩,⟨⟨Z328,Z3710,Z328,Z328⟩,⟨Z1220,(R (R (R (R Z5224 u23 23) u29 29) u87 87) u93 93),Z1220,Z1220⟩,⟨Z2062,Z5673,Z2062,Z2062⟩,⟨(R u86 Z2778 86),(R Z6578 u30 30),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R u14 Z466 14),Z3883,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1404,Z5299,Z1404,Z1404⟩,⟨(R u107 Z2237 107),Z5761,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2961,(R (R Z7026 u64 64) u128 128),Z2961,Z2961⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z4847,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5417,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6014,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3234 u64 64),(R Z7425 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z178,Z3546,Z178,Z178⟩,⟨Z1022,Z4995,Z1022,Z1022⟩,⟨Z1966,Z5595,Z1966,Z1966⟩,⟨Z2673,Z6384,Z2673,Z2673⟩⟩,⟨⟨Z357,Z3760,Z357,Z357⟩,⟨Z1247,Z5241,Z1247,Z1247⟩,⟨Z2084,Z5705,Z2084,Z2084⟩,⟨Z2834,(R (R Z6650 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4773 u29 29) u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1423,(R (R Z5333 u23 23) u87 87),Z1423,Z1423⟩,⟨(R u45 Z2299 45),Z5787,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3028 107),(R Z7238 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z808,Z4864,Z808,Z808⟩,⟨Z1775,(R (R Z5525 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u49 Z2492 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3324,(R (R Z7487 u64 64) u128 128),Z3324,Z3324⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32626 ok32626)
