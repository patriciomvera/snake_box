import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s23154 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 7822320290746845429784) (lf 155655) (lf 155655)) (node (lf 1360147564766560294) (lf 666609714423037964) (lf 1360147564766560294) (lf 1360147564766560294)) (node (lf 8117540287063797563540) (lf 801734195918815274) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727597867061)) (node (node (lf 368653) (lf 136353267253326) (lf 368653) (lf 368653)) (node (lf 34638441930791) (lf 9003074034455920082956) (lf 34638441930791) (lf 34638441930791)) (node (lf 2056415) (lf 134152364916786) (lf 2056415) (lf 2056415)) (lf 16980599027)) (node (node (lf 7969714099905612644488) (lf 950357387305697292) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1441187619047669808) (lf 801722101290909716) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16577798375) (lf 3490079)) (node (node (lf 97318121824393) (lf 134154580099188) (lf 97318121824393) (lf 97318121824393)) (node (lf 7315431437) (lf 1062977066146562152) (lf 7315431437) (lf 7315431437)) (lf 1135039063399416036) (lf 3244397))) (node (node (node (lf 9463472261) (lf 116559775957036) (lf 9463472261) (lf 9463472261)) (node (lf 7583703085) (lf 1071944681640542220) (lf 7583703085) (lf 7583703085)) (node (lf 1777815) (lf 104465013653546) (lf 1777815) (lf 1777815)) (lf 136905641205973)) (node (node (lf 5436219401) (lf 139654889193596) (lf 5436219401) (lf 5436219401)) (node (lf 31339772813353) (lf 96766553161776) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980386013) (lf 936856487249707076) (lf 16980386013) (lf 16980386013)) (lf 139104664395965)) (node (node (lf 15033958561) (lf 116011094409236) (lf 15033958561) (lf 15033958561)) (node (lf 5704851525) (lf 747687708834709540) (lf 5704851525) (lf 5704851525)) (lf 108807456308923179341512744) (lf 3350935)) (node (node (lf 128654404575370) (lf 639588122027458568) (lf 128654404575370) (lf 128654404575370)) (node (lf 131405532717199) (lf 6567833613938326896676) (lf 131405532717199) (lf 131405532717199)) (lf 140203907735759) (lf 3408249))) (node (node (node (lf 11208351879) (lf 113261912113206) (lf 11208351879) (lf 11208351879)) (node (lf 100067639189650) (lf 6567806579146423091212) (lf 100067639189650) (lf 100067639189650)) (node (lf 6510288969) (lf 1098975073886732336) (lf 6510288969) (lf 6510288969)) (lf 7986896951)) (node (node (lf 99516071190661) (lf 109962706092076) (lf 99516071190661) (lf 99516071190661)) (node (lf 66524816023593) (lf 15838855276) (lf 66524816023593) (lf 66524816023593)) (node (lf 1013431976714698912) (lf 129755526299716) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 140204310388927)) (node (node (lf 1026919682631049348) (lf 1004417077119418404) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15503777927) (lf 11141382182) (lf 15503777927) (lf 15503777927)) (lf 136904835670185) (lf 3490121)) (node (node (lf 97318390292621) (lf 1062937482117349384) (lf 97318390292621) (lf 97318390292621)) (node (lf 7583965263) (lf 1098968476816965668) (lf 7583965263) (lf 7583965263)) (lf 62129722695729) (lf 3441023))) (node (node (node (lf 756688309476966532) (lf 113262583201856) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 103915996995749) (lf 855760899175546892) (lf 103915996995749) (lf 103915996995749)) (node (lf 761931) (lf 8781713125362212110384) (lf 761931) (lf 761931)) (lf 13872496543863466164312)) (node (node (lf 12282159251) (lf 123159127523406) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956087) (lf 846766899831537684) (lf 69823350956087) (lf 69823350956087)) (lf 7315693605) (lf 3375377)) (node (node (lf 26940786663433) (lf 14161412144) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455598217) (lf 103366039699506) (lf 114912455598217) (lf 114912455598217)) (lf 16846250155) (lf 3424599)) (node (node (lf 130304812884109) (lf 114358336749576) (lf 130304812884109) (lf 130304812884109)) (node (lf 123159329751240) (lf 8560081975002093977638) (lf 123159329751240) (lf 123159329751240)) (lf 132506789224625) (lf 138548666662936)))) (node (node (node (node (lf 1204357) (lf 105564391079976) (lf 1204357) (lf 1204357)) (node (lf 401453) (lf 81373255860236) (lf 401453) (lf 401453)) (node (lf 729159) (lf 8707664936990316838954) (lf 729159) (lf 729159)) (lf 112434528969722038816768052)) (node (node (lf 11543879818) (lf 136353669906516) (lf 11543879818) (lf 11543879818)) (node (lf 105015642841239) (lf 87970863497236) (lf 105015642841239) (lf 105015642841239)) (node (lf 2056395) (lf 1062953972912341048) (lf 2056395) (lf 2056395)) (lf 1144052860663513322)) (node (node (lf 972865490711117960) (lf 950367282910494732) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1441187619047669808) (lf 103364025581588) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16040911047) (lf 3260709)) (node (node (lf 128104984289445) (lf 1062972120357503038) (lf 128104984289445) (lf 128104984289445)) (node (lf 12249124504285802430476) (lf 16375873652) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 1135037413930598572) (lf 3375473))) (node (node (node (lf 10000375941) (lf 139649520484396) (lf 10000375941) (lf 10000375941)) (node (lf 7583834161) (lf 6493992581253686394892) (lf 7583834161) (lf 7583834161)) (node (lf 1827015) (lf 129753781469226) (lf 1827015) (lf 1827015)) (lf 139104664461493)) (node (node (lf 10134659219) (lf 100066832859176) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 936845489046421552) (lf 35737953558553) (lf 35737953558553)) (node (lf 2089183) (lf 13960183888) (lf 2089183) (lf 2089183)) (lf 1139548161054572732)) (node (node (lf 10773348923201055662084) (lf 116010423418930) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 116561655931012) (lf 90170691354660) (lf 116561655931012) (lf 116561655931012)) (lf 136905372803303) (lf 3506497)) (node (node (lf 26941055131685) (lf 76974940848136) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297806) (lf 8560081973902582349860) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1080995317913796814) (lf 3539321))) (node (node (node (lf 1122313) (lf 138550679928886) (lf 1122313) (lf 1122313)) (node (lf 133053122240658) (lf 7674611223571009454092) (lf 133053122240658) (lf 133053122240658)) (node (lf 5973286937) (lf 8707718983484380266544) (lf 5973286937) (lf 5973286937)) (lf 16712130791)) (node (node (lf 810731505810817156) (lf 9150449850652492824628) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94300641405253634983526424) (lf 765699907515662356) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1594336947366314084) (lf 127557308317776) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 1148553160883421374)) (node (node (lf 127005875298439) (lf 14161313828) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120437257) (lf 103365502828586) (lf 44535120437257) (lf 44535120437257)) (lf 9150634525732254580904) (lf 3490125)) (node (node (lf 103915460059277) (lf 91268592222216) (lf 103915460059277) (lf 103915460059277)) (node (lf 7584096337) (lf 1098981674178215972) (lf 7584096337) (lf 7584096337)) (lf 111225344864161882050265136) (lf 92369177608216))) (node (node (node (lf 900812294652502148) (lf 136352327729216) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 134702322573477) (lf 9395699724) (lf 134702322573477) (lf 134702322573477)) (node (lf 679963) (lf 855781789896474674) (lf 679963) (lf 679963)) (lf 13872496542763149099064)) (node (node (lf 31337759285257) (lf 8265042170506912530496) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 6567806583544469602324) (lf 516151) (lf 516151)) (lf 16443580645) (lf 3522833)) (node (node (lf 31339370061861) (lf 950373882530496562) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262142083443769540) (lf 12617777208) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8389533805) (lf 3375457)) (node (node (lf 8707709976289488486540) (lf 792711609138413580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 696403) (lf 7674647266661679644710) (lf 696403) (lf 696403)) (lf 1085498367650955440) (lf 7084306412609045069848)))) (node (node (node (node (lf 80273610948740) (lf 131952670539816) (lf 80273610948740) (lf 80273610948740)) (node (lf 7583703081) (lf 792721504743063564) (lf 7583703081) (lf 7583703081)) (node (lf 974919) (lf 1062942977796014122) (lf 974919) (lf 974919)) (lf 136905641320661)) (node (node (lf 113259295359110) (lf 136354475212896) (lf 113259295359110) (lf 113259295359110)) (node (lf 135802505322663) (lf 96767761825840) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810525) (lf 1099008059235991608) (lf 1810525) (lf 1810525)) (lf 1711436586065756252)) (node (node (lf 157234323734550) (lf 14966423564) (lf 157234323734550) (lf 157234323734550)) (node (lf 106115691323553) (lf 855787293226024980) (lf 106115691323553) (lf 106115691323553)) (lf 9076870068535266164902) (lf 3457327)) (node (node (lf 1044931881915957412) (lf 1062965523690389572) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1504262754050629706) (lf 91270471270436) (lf 1504262754050629706) (lf 1504262754050629706)) (lf 8523751535) (lf 3482023))) (node (node (node (lf 13221666949) (lf 113261777895476) (lf 13221666949) (lf 13221666949)) (node (lf 132504104607913) (lf 7010501415318493364236) (lf 132504104607913) (lf 132504104607913)) (node (lf 1630359) (lf 7010564485504485965872) (lf 1630359) (lf 1630359)) (lf 9298276040563618513076)) (node (node (lf 12013756563) (lf 7822284270745919422504) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 104463134605368) (lf 66524279136281) (lf 66524279136281)) (node (lf 193520556802136) (lf 16376103028) (lf 193520556802136) (lf 193520556802136)) (lf 2089087)) (node (node (lf 125905692598437) (lf 129756533358700) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 1098968479770247204) (lf 1630279) (lf 1630279)) (lf 136904835915945) (lf 3195205)) (node (node (lf 59926403964965) (lf 720657313366704136) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465225) (lf 801730897383931940) (lf 5436465225) (lf 5436465225)) (lf 1974385) (lf 3391869))) (node (node (node (lf 40134926082057) (lf 1687630) (lf 40134926082057) (lf 40134926082057)) (node (lf 64325255864371) (lf 792710503989641228) (lf 64325255864371) (lf 64325255864371)) (node (lf 16711885013) (lf 8560226095687728234544) (lf 16711885013) (lf 16711885013)) (lf 17114783975)) (node (node (lf 954862087250813060) (lf 123157516910646) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 139100905971885) (lf 103364831641620) (lf 139100905971885) (lf 139100905971885)) (node (lf 1925351) (lf 8781713156148537688168) (lf 1925351) (lf 1925351)) (lf 3285391)) (node (node (lf 1035927981128999046) (lf 14966669354) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99135164195684672269221896) (lf 1098971778305130538) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7315742763) (lf 3457359)) (node (node (lf 97318390243469) (lf 882808890184990728) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223433) (lf 8707800041680603316260) (lf 6510223433) (lf 6510223433)) (lf 132507192107241) (lf 1245208))) (node (node (node (lf 11476770955) (lf 116561655005256) (lf 11476770955) (lf 11476770955)) (node (lf 134702859460757) (lf 8707718963693170966540) (lf 134702859460757) (lf 134702859460757)) (node (lf 12765696388744587329562) (lf 855787295239290930) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 136905708437736)) (node (node (lf 88520954929301) (lf 8855365006862502707272) (lf 88520954929301) (lf 88520954929301)) (node (lf 140200686117047) (lf 9002776801278559600660) (lf 140200686117047) (lf 140200686117047)) (lf 15906676933) (lf 3408153)) (node (node (lf 57728185999397) (lf 116012436029496) (lf 57728185999397) (lf 57728185999397)) (node (lf 647243) (lf 1310776) (lf 647243) (lf 647243)) (lf 110016824881924623630630956) (lf 3490145)) (node (node (lf 4228259883) (lf 936826797214531596) (lf 4228259883) (lf 4228259883)) (node (lf 1728659) (lf 12617826342) (lf 1728659) (lf 1728659)) (lf 16846332147) (lf 7379508360984463310872)))) (node (node (node (node (lf 4630585349) (lf 100067101294636) (lf 4630585349) (lf 4630585349)) (node (lf 35737416605737) (lf 855771899526365196) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777875) (lf 1062952877561839658) (lf 1777875) (lf 1777875)) (lf 134706483601589)) (node (node (lf 113259295359110) (lf 138554572243056) (lf 113259295359110) (lf 113259295359110)) (node (lf 1107986125593821334) (lf 1310862) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761941) (lf 1062953978281427006) (lf 761941) (lf 761941)) (lf 139105067245757)) (node (node (lf 123708011454617) (lf 122608298344510) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115624304800) (lf 107762072190996) (lf 106115624304800) (lf 106115624304800)) (lf 62129453998121) (lf 3506487)) (node (node (lf 1400875) (lf 15571083368) (lf 1400875) (lf 1400875)) (node (lf 114912858300559) (lf 7010528450110397169700) (lf 114912858300559) (lf 114912858300559)) (lf 140203907735787) (lf 3277173))) (node (node (node (lf 10134560903) (lf 139650057355316) (lf 10134560903) (lf 10134560903)) (node (lf 131954281685160) (lf 90169349013516) (lf 131954281685160) (lf 131954281685160)) (node (lf 6510288981) (lf 103365904629808) (lf 6510288981) (lf 6510288981)) (lf 9298276040562678857908)) (node (node (lf 10182836929063844724740) (lf 9372026945722454507560) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638497305) (lf 1540238) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709622460577) (lf 129755123646526) (lf 123709622460577) (lf 123709622460577)) (lf 1720444884563640382)) (node (node (lf 810742502202318980) (lf 122606552809508) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15503794375) (lf 801732003874881574) (lf 15503794375) (lf 15503794375)) (lf 136904835899561) (lf 3375433)) (node (node (lf 59926672416781) (lf 765699906710355976) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843434569) (lf 103365099323428) (lf 62127843434569) (lf 62127843434569)) (lf 62129856913489) (lf 3506557))) (node (node (node (lf 92919001325701) (lf 2031736) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339638464533) (lf 96766418878476) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272217) (lf 8707908134668730171440) (lf 15101272217) (lf 15101272217)) (lf 2039929)) (node (node (lf 450583) (lf 109964048269376) (lf 450583) (lf 450583)) (node (lf 138551150149804) (lf 10738630676) (lf 138551150149804) (lf 138551150149804)) (lf 7315726437) (lf 3547567)) (node (node (lf 31338833174565) (lf 116011094638640) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 936845490254381104) (lf 110514274869385) (lf 110514274869385)) (lf 15906726059) (lf 3391829)) (node (node (lf 130304007577741) (lf 104462731952136) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178595529) (lf 129753378816036) (lf 132505178595529) (lf 132505178595529)) (lf 132507192074417) (lf 116558433779736))) (node (node (node (lf 11476885643) (lf 138551887888456) (lf 11476885643) (lf 11476885643)) (node (lf 1098981675319459988) (lf 107761535320076) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056413) (lf 8707718984583891894322) (lf 2056413) (lf 2056413)) (lf 136905574121688)) (node (node (lf 119307817394325) (lf 950340894631034892) (lf 119307817394325) (lf 119307817394325)) (node (lf 139650863194294) (lf 846773496901402644) (lf 139650863194294) (lf 139650863194294)) (lf 15369543845) (lf 3359007)) (node (node (lf 57728185999369) (lf 1728568) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315480645) (lf 1540256) (lf 7315480645) (lf 7315480645)) (lf 139104396091621) (lf 3178857)) (node (node (lf 7449436199) (lf 6051198665889813790732) (lf 7449436199) (lf 7449436199)) (node (lf 102762089264516544363790356) (lf 846773498377797674) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9224480056519836713138) (lf 123155503644696))))) (node (node (node (node (node (lf 1161938600137375748) (lf 98967321215016) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1450033) (lf 7010429357724455305228) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 846774597889441834) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 66528305913909)) (node (node (lf 94567463469188) (lf 138552290541646) (lf 94567463469188) (lf 94567463469188)) (node (lf 34638307680295) (lf 129751768203276) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826971) (lf 104466221613112) (lf 1826971) (lf 1826971)) (lf 16980599019)) (node (node (lf 972865490711134356) (lf 116007872430092) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1441187619047669808) (lf 8707664924895688933396) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15638257863) (lf 3522847)) (node (node (lf 128104984289447) (lf 1728700) (lf 128104984289447) (lf 128104984289447)) (node (lf 12249124504285802479684) (lf 15570567272) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 9298240007368016167084) (lf 3342701))) (node (node (node (lf 10000343173) (lf 131952938975276) (lf 10000343173) (lf 10000343173)) (node (lf 4362477609) (lf 1098966279404814348) (lf 4362477609) (lf 4362477609)) (node (lf 1728711) (lf 107763548586026) (lf 1728711) (lf 1728711)) (lf 136905641205941)) (node (node (lf 149538950479884) (lf 94569274638376) (lf 149538950479884) (lf 149538950479884)) (node (lf 31339772813337) (lf 103365905334320) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353237) (lf 1044942878306795588) (lf 16980353237) (lf 16980353237)) (lf 139104127525053)) (node (node (lf 123158188531864) (lf 950367283447365652) (lf 123158188531864) (lf 123158188531864)) (node (lf 11953940565910847266820) (lf 765702107344224292) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 108807751456828358694338600) (lf 3375425)) (node (node (lf 128654404575370) (lf 720652915320127496) (lf 128654404575370) (lf 128654404575370)) (node (lf 131405532684431) (lf 792723698129174564) (lf 131405532684431) (lf 131405532684431)) (lf 140203773485263) (lf 3424633))) (node (node (node (lf 13355835527) (lf 116560447045686) (lf 13355835527) (lf 13355835527)) (node (lf 133053122248883) (lf 765688906225369100) (lf 133053122248883) (lf 133053122248883)) (node (lf 8120967257) (lf 11811618864) (lf 8120967257) (lf 8120967257)) (lf 8523800631)) (node (node (lf 117108257235077) (lf 136350985551916) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524816023577) (lf 16375726196) (lf 66524816023577) (lf 66524816023577)) (node (lf 1013431976446263456) (lf 134153572876356) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 1148555360443678942)) (node (node (lf 3691323431) (lf 1044957720103157796) (lf 3691323431) (lf 3691323431)) (node (lf 1035941177416278150) (lf 792727003643379754) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 9150666052579048063176) (lf 3375437)) (node (node (lf 130304007577771) (lf 1098966279136378888) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223433) (lf 11006312484) (lf 6510223433) (lf 6510223433)) (lf 62129722499121) (lf 3473791))) (node (node (node (lf 900803497552822404) (lf 116561118134336) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915996995733) (lf 936825693676175372) (lf 103915996995733) (lf 103915996995733)) (node (lf 1007709) (lf 129754184122416) (lf 1007709) (lf 1007709)) (lf 13872496543863466164280)) (node (node (lf 12282159239) (lf 131956428636256) (lf 12282159239) (lf 12282159239)) (node (lf 532543) (lf 9002749779680795328532) (lf 532543) (lf 532543)) (lf 7852564549) (lf 3440913)) (node (node (lf 57727649128487) (lf 14966718512) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 936846589766008882) (lf 128106595131529) (lf 128106595131529)) (lf 15772246187) (lf 3473751)) (node (node (lf 6936768500368374268044) (lf 8707908112678497615880) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131955422773448) (lf 96768163708966) (lf 131955422773448) (lf 131955422773448)) (lf 1085498367919587536) (lf 139648178307096)))) (node (node (node (node (lf 1138823) (lf 109962437656616) (lf 1138823) (lf 1138823)) (node (lf 7583703085) (lf 738678309214519308) (lf 7583703085) (lf 7583703085)) (node (lf 974937) (lf 9002812842170206535722) (lf 974937) (lf 974937)) (lf 112434676543674628493180980)) (node (node (lf 94567463469188) (lf 138552693194836) (lf 94567463469188) (lf 94567463469188)) (node (lf 135802505322675) (lf 90170692059172) (lf 135802505322675) (lf 135802505322675)) (node (lf 1663131) (lf 12751192120) (lf 1663131) (lf 1663131)) (lf 2072701)) (node (node (lf 1269787) (lf 950373879980359692) (lf 1269787) (lf 1269787)) (node (lf 175926222979120) (lf 1062930883168108564) (lf 175926222979120) (lf 175926222979120)) (lf 16040911015) (lf 3326245)) (node (node (lf 128104447385737) (lf 14161526846) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695823) (lf 6494001601647080685604) (lf 1695823) (lf 1695823)) (lf 1135039063399366828) (lf 3408241))) (node (node (node (lf 11074117765) (lf 100067638165556) (lf 11074117765) (lf 11074117765)) (node (lf 106114751766697) (lf 6567779557548658819084) (lf 106114751766697) (lf 106114751766697)) (node (lf 2023647) (lf 134151828045866) (lf 2023647) (lf 2023647)) (lf 139104664330421)) (node (node (lf 10403094675) (lf 9150404808059149271080) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023607) (lf 1062946278613024816) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843297) (lf 15570796648) (lf 1843297) (lf 1843297)) (lf 1139548160517701820)) (node (node (lf 10773348927599370608644) (lf 14161281080) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 125357748953220) (lf 103365100175396) (lf 125357748953220) (lf 125357748953220)) (lf 132506789404873) (lf 3522881)) (node (node (lf 26941055131661) (lf 87970460794888) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125265038) (lf 8707655926492527198244) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144046262788374734) (lf 3187075))) (node (node (node (lf 2751668233) (lf 139650191573046) (lf 2751668233) (lf 2751668233)) (node (lf 1482805) (lf 8707628891700623392780) (lf 1482805) (lf 1482805)) (node (lf 8120901657) (lf 9002866888664269963312) (lf 8120901657) (lf 8120901657)) (lf 16712130743)) (node (node (lf 954846693886673028) (lf 8855364995867386429492) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115557138605) (lf 792721505279934484) (lf 106115557138605) (lf 106115557138605)) (node (lf 1892581) (lf 8781713142954398154832) (lf 1892581) (lf 1892581)) (lf 9408965512754617893054)) (node (node (lf 100066833784966) (lf 14966620196) (lf 100066833784966) (lf 100066833784966)) (node (lf 57729259970569) (lf 882798996190953514) (lf 57729259970569) (lf 57729259970569)) (lf 9150666052579047833768) (lf 3359055)) (node (node (lf 130304812884139) (lf 96766150443016) (lf 130304812884139) (lf 130304812884139)) (node (lf 794705) (lf 12617809956) (lf 794705) (lf 794705)) (lf 13577312605488510795824) (lf 94568200896536))) (node (node (node (lf 2885787659) (lf 138551351017536) (lf 2885787659) (lf 2885787659)) (node (lf 134702322573461) (lf 855787292689154060) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007691) (lf 1062947375842525234) (lf 1007691) (lf 1007691)) (lf 136905775554793)) (node (node (lf 10330573011789929414664) (lf 8855337980866691924032) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8523341879) (lf 765693304271880212) (lf 8523341879) (lf 8523341879)) (lf 15638241477) (lf 3277077)) (node (node (lf 26940786647049) (lf 1062965522482430002) (lf 26940786647049) (lf 26940786647049)) (node (lf 7969930299079227113608) (lf 114359947362360) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 68727060930605) (lf 3408225)) (node (node (lf 8707709974640019669132) (lf 103363623616524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 942163) (lf 855775192826708006) (lf 942163) (lf 942163)) (lf 1085497268139327664) (lf 9150341748868272947224)))) (node (node (node (node (lf 1089541) (lf 136350717116456) (lf 1089541) (lf 1089541)) (node (lf 532529) (lf 801728703997820940) (lf 532529) (lf 532529)) (node (lf 581655) (lf 1098971775351849002) (lf 581655) (lf 581655)) (lf 136905641320629)) (node (node (lf 113259295359110) (lf 138553498501216) (lf 113259295359110) (lf 113259295359110)) (node (lf 855784546461073558) (lf 10738581560) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321749) (lf 15838576696) (lf 6510321749) (lf 6510321749)) (lf 1711436586065690716)) (node (node (lf 19193643034) (lf 14966587534) (lf 19193643034) (lf 19193643034)) (node (lf 106115557105825) (lf 1098981673104474132) (lf 106115557105825) (lf 106115557105825)) (lf 1908841) (lf 3162419)) (node (node (lf 1044928033423917192) (lf 1098994320709419076) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1504262754050629702) (lf 6494019616045590200356) (lf 1504262754050629702) (lf 1504262754050629702)) (lf 7584211023) (lf 3506545))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (node (lf 105564995944616) (lf 7674584201973245181964) (lf 105564995944616) (lf 105564995944616)) (node (lf 2023575) (lf 8707664940288851722288) (lf 2023575) (lf 2023575)) (lf 9298276040563618382004)) (node (node (lf 7748434236364146507923) (lf 9150449844055423057960) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 134149948997688) (lf 35737953542185) (lf 35737953542185)) (node (lf 193520556802128) (lf 114361960628286) (lf 193520556802128) (lf 193520556802128)) (lf 1720444884832141422)) (node (node (lf 125906229469349) (lf 1826976) (lf 125906229469349) (lf 125906229469349)) (node (lf 5302198343) (lf 11007164452) (lf 5302198343) (lf 5302198343)) (lf 136905372803301) (lf 3260741)) (node (node (lf 59926403964941) (lf 7231790284410349322248) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223439) (lf 8707664933691781955620) (lf 6510223439) (lf 6510223439)) (lf 62129856946281) (lf 3416479))) (node (node (node (lf 79791760605869319544422404) (lf 1736788) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 29140480991253) (lf 846773496364531724) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564368537) (lf 8707800048277673082928) (lf 14564368537) (lf 14564368537)) (lf 17114783927)) (node (node (lf 1237015) (lf 131953610063926) (lf 1237015) (lf 1237015)) (node (lf 105565801316524) (lf 855771900063236116) (lf 105565801316524) (lf 105565801316524)) (node (lf 1990887) (lf 129757942218856) (lf 1990887) (lf 1990887)) (lf 3318163)) (node (node (lf 126456052375686) (lf 1004400585250062384) (lf 126456052375686) (lf 126456052375686)) (node (lf 99135754527527676485877768) (lf 11409817642) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040960235) (lf 3490127)) (node (node (lf 130304007577765) (lf 936852085713534984) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965257) (lf 114360215797796) (lf 7583965257) (lf 7583965257)) (lf 132507192107217) (lf 105563317338136))) (node (node (node (lf 13624254603) (lf 123158724870216) (lf 13624254603) (lf 13624254603)) (node (lf 134702322458773) (lf 9002866868873060663308) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 936852088532107314) (lf 1827037) (lf 1827037)) (lf 136905708437720)) (node (node (lf 84122774184073) (lf 8855446071655795523656) (lf 84122774184073) (lf 84122774184073)) (node (lf 12886466742) (lf 93468420816916) (lf 12886466742) (lf 12886466742)) (lf 15906676901) (lf 3424537)) (node (node (lf 57727112224777) (lf 127558314950712) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772278987) (lf 104466222415934) (lf 15772278987) (lf 15772278987)) (lf 139104396091627) (lf 3514795)) (node (node (lf 7449485355) (lf 1071934786035892236) (lf 7449485355) (lf 7449485355)) (node (lf 1744981) (lf 104464745218086) (lf 1744981) (lf 1744981)) (lf 16443662515) (lf 9150395792063801491480)))) (node (node (node (node (lf 2483134469) (lf 1409068) (lf 2483134469) (lf 2483134469)) (node (lf 3288703017) (lf 882793497290637324) (lf 3288703017) (lf 3288703017)) (node (lf 1827033) (lf 12617859114) (lf 1827033) (lf 1827033)) (lf 139104933028069)) (node (node (lf 3288440841) (lf 139654083887216) (lf 3288440841) (lf 3288440841)) (node (lf 1107989974220062870) (lf 1071947980309643302) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8389369941) (lf 1071961177536184382) (lf 8389369941) (lf 8389369941)) (lf 139105067180221)) (node (node (lf 12886220952) (lf 1728654) (lf 12886220952) (lf 12886220952)) (node (lf 106115624206496) (lf 9003074038853966594068) (lf 106115624206496) (lf 106115624206496)) (lf 66527500509225) (lf 3522871)) (node (node (lf 1342130966025822218) (lf 1099008065611399276) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 131405666967751) (lf 7674611236765148987428) (lf 131405666967751) (lf 131405666967751)) (lf 132507192090831) (lf 3309941))) (node (node (node (lf 11208302727) (lf 1490998) (lf 11208302727) (lf 11208302727)) (node (lf 11289920813158069854226) (lf 846767998806310924) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 5973385289) (lf 855780690384846896) (lf 5973385289) (lf 5973385289)) (lf 2023543)) (node (node (lf 83418980840614172431630340) (lf 98967589650476) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279119913) (lf 12751847486) (lf 66524279119913) (lf 66524279119913)) (node (lf 1013431976714764496) (lf 130854635290686) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 14093884496544902529086)) (node (node (lf 1026919682631073957) (lf 950363985986175012) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 13490512007) (lf 91270202982438) (lf 13490512007) (lf 13490512007)) (lf 136905372803273) (lf 3408201)) (node (node (lf 59926403915789) (lf 792721504474628104) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465225) (lf 855774093315080228) (lf 5436465225) (lf 5436465225)) (lf 62129856913457) (lf 3359103))) (node (node (node (lf 110511187370117) (lf 2064508) (lf 110511187370117) (lf 110511187370117)) (node (lf 64325255864357) (lf 7010564465713276665868) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711885001) (lf 8781695110963702595632) (lf 16711885001) (lf 16711885001)) (lf 66528440295481)) (node (node (lf 10268893331) (lf 116561118134336) (lf 10268893331) (lf 10268893331)) (node (lf 1564735) (lf 6493992585651732906004) (lf 1564735) (lf 1564735)) (lf 7852597349) (lf 3178761)) (node (node (lf 22542605918217) (lf 950373882396278832) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 1062946279820984368) (lf 128107132035271) (lf 128107132035271)) (lf 16846282987) (lf 3424597)) (node (node (lf 103915460010125) (lf 7674728314962298044424) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353743) (lf 134151425392676) (lf 132506252353743) (lf 132506252353743)) (lf 132507191877809) (lf 123155503644696))) (node (node (node (lf 13624500363) (lf 139651399532616) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 8707800028486463782924) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 104465550524466) (lf 1810587) (lf 1810587)) (lf 2056315)) (node (node (lf 119307280490633) (lf 116009215295500) (lf 119307280490633) (lf 119307280490633)) (node (lf 17047216310) (lf 7010555462912068419604) (lf 17047216310) (lf 17047216310)) (lf 7449944167) (lf 3408159)) (node (node (lf 97318121824421) (lf 1826872) (lf 97318121824421) (lf 97318121824421)) (node (lf 7315529797) (lf 1062957274937262148) (lf 7315529797) (lf 7315529797)) (lf 132507057823917) (lf 3211625)) (node (node (lf 7449600043) (lf 6272559594774731063308) (lf 7449600043) (lf 7449600043)) (node (lf 102762974726248130400632852) (lf 7010555475006696325162) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007157) (lf 136349643374616))))) (node (node (node (node (node (lf 1106053) (lf 100066832859176) (lf 1106053) (lf 1106053)) (node (lf 3288703017) (lf 8707529812508821061644) (lf 3288703017) (lf 3288703017)) (node (lf 9002984002601856041108) (lf 7010564482205951082538) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727329169461)) (node (node (lf 9463480452) (lf 139651802185806) (lf 9463480452) (lf 9463480452)) (node (lf 93696104730989123407757334) (lf 130851279847436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728715) (lf 134153036005432) (lf 1728715) (lf 1728715)) (lf 17114816755)) (node (node (lf 972861642219094152) (lf 950363984375562252) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 175926223028280) (lf 9002812830075578630164) (lf 175926223028280) (lf 175926223028280)) (lf 15638257831) (lf 3178789)) (node (node (lf 128104447402121) (lf 1827004) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249052440094292082700) (lf 15839002732) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 1080994218402152620) (lf 3162479))) (node (node (node (lf 11074084997) (lf 136350985551916) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446953) (lf 10738565132) (lf 62126769446953) (lf 62126769446953)) (node (lf 2023635) (lf 8707800044979138199594) (lf 2023635) (lf 2023635)) (lf 136905641074869)) (node (node (lf 149538950479880) (lf 7084360464600666636328) (lf 149538950479880) (lf 149538950479880)) (node (lf 66524279136309) (lf 855780695753605168) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843423) (lf 13154877508) (lf 1843423) (lf 1843423)) (lf 1139548161054703836)) (node (node (lf 123158188531864) (lf 1062965520469164052) (lf 123158188531864) (lf 123158188531864)) (node (lf 125908377215173) (lf 792723705108496420) (lf 125908377215173) (lf 125908377215173)) (lf 108807751488355205487591464) (lf 3408193)) (node (node (lf 15704875146) (lf 7674476113383164837896) (lf 15704875146) (lf 15704875146)) (node (lf 8781650092566125297862) (lf 846773497975144484) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203773452495) (lf 3449251))) (node (node (node (lf 11208417415) (lf 123157516910646) (lf 11208417415) (lf 11208417415)) (node (lf 1089971177462849682) (lf 846770197829599244) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 6510288921) (lf 1062952877964492848) (lf 6510288921) (lf 6510288921)) (lf 16712130803)) (node (node (lf 117110136316053) (lf 100067638165556) (lf 117110136316053) (lf 117110136316053)) (node (lf 66524279021593) (lf 738678309751390228) (lf 66524279021593) (lf 66524279021593)) (node (lf 843877) (lf 8707908152260916215888) (lf 843877) (lf 843877)) (lf 1148555360443547838)) (node (node (lf 10847144912192706764806) (lf 1062965521542905892) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1646665) (lf 801734202898137130) (lf 1646665) (lf 1646665)) (lf 9150666052579048063144) (lf 3391821)) (node (node (lf 103915460059301) (lf 10738532360) (lf 103915460059301) (lf 103915460059301)) (node (lf 7583965257) (lf 855787294299766820) (lf 7583965257) (lf 7583965257)) (lf 62129454063665) (lf 3506559))) (node (node (node (lf 900812293645844612) (lf 123158187999296) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702859460787) (lf 1062926485121597452) (lf 134702859460787) (lf 134702859460787)) (node (lf 761883) (lf 130853695766576) (lf 761883) (lf 761883)) (lf 13872496543863466033208)) (node (node (lf 819738705199775878) (lf 136354475212896) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8523358271) (lf 90169885884436) (lf 8523358271) (lf 8523358271)) (lf 6778560549) (lf 3457297)) (node (node (lf 31338833174537) (lf 116011094655026) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668971721) (lf 1062947379332612146) (lf 128107668971721) (lf 128107668971721)) (lf 9224444023324234301610) (lf 3391835)) (node (node (lf 8707709976289488486564) (lf 127552476479496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131956429430990) (lf 801731996895559718) (lf 131956429430990) (lf 131956429430990)) (lf 1085498367919587504) (lf 6641584554839210524696)))) (node (node (node (node (lf 1204359) (lf 116559507521576) (lf 1204359) (lf 1204359)) (node (lf 4362477609) (lf 747685508469276684) (lf 4362477609) (lf 4362477609)) (node (lf 729111) (lf 97867943788586) (lf 729111) (lf 729111)) (lf 112434676557187076642734132)) (node (node (lf 11543879812) (lf 139652204838996) (lf 11543879812) (lf 11543879812)) (node (lf 100617327796375) (lf 91270203686950) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056347) (lf 13959299128) (lf 2056347) (lf 2056347)) (lf 14020088513050675347548)) (node (node (lf 10403070090) (lf 1062965519932293132) (lf 10403070090) (lf 10403070090)) (node (lf 106115691421873) (lf 1098959680723943444) (lf 106115691421873) (lf 106115691421873)) (lf 16577781927) (lf 3162407)) (node (node (lf 128104984289417) (lf 14966833214) (lf 128104984289417) (lf 128104984289417)) (node (lf 12322920481182758551622) (lf 747687701855387684) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 1957999) (lf 3441009))) (node (node (node (lf 13221601413) (lf 1474612) (lf 13221601413) (lf 13221601413)) (node (lf 132503030833321) (lf 738667308461096972) (lf 132503030833321) (lf 132503030833321)) (node (lf 1826967) (lf 801737494453698608) (lf 1826967) (lf 1826967)) (lf 134705544077493)) (node (node (lf 12013707411) (lf 139649252048936) (lf 12013707411) (lf 12013707411)) (node (lf 31339772715033) (lf 11812323376) (lf 31339772715033) (lf 31339772715033)) (node (lf 1585320401323098192) (lf 15839232108) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 9335178535360133824700)) (node (node (lf 99517413531813) (lf 116011631378500) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276696404100) (lf 936838893184614436) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 132506789404841) (lf 3547567)) (node (node (lf 59926672416811) (lf 792711608869978120) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092016033906830) (lf 9002803831672416895012) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1144046262788341966) (lf 3219847))) (node (node (node (lf 4899151881) (lf 1572928) (lf 4899151881) (lf 4899151881)) (node (lf 31339638579237) (lf 93467883945996) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101272277) (lf 104465416306736) (lf 15101272277) (lf 15101272277)) (lf 17114783987)) (node (node (lf 954862087250813074) (lf 105565330604086) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 139101174472885) (lf 801728704534691860) (lf 139101174472885) (lf 139101174472885)) (node (lf 1925349) (lf 129756331606096) (lf 1925349) (lf 1925349)) (lf 3162371)) (node (node (lf 126456052383911) (lf 14966636582) (lf 126456052383911) (lf 126456052383911)) (node (lf 57729796874249) (lf 1044928582776586282) (lf 57729796874249) (lf 57729796874249)) (lf 9150666052578913616040) (lf 3408207)) (node (node (lf 130303739125901) (lf 855758700152291336) (lf 130303739125901) (lf 130303739125901)) (node (lf 925777) (lf 8707718976887310499876) (lf 925777) (lf 925777)) (lf 13577312605488242360368) (lf 98966247473176))) (node (node (node (lf 9597722763) (lf 139650862661696) (lf 9597722763) (lf 9597722763)) (node (lf 103915996881045) (lf 1062952875548573708) (lf 103915996881045) (lf 103915996881045)) (node (lf 614427) (lf 1098976173398360114) (lf 614427) (lf 614427)) (lf 136905641238745)) (node (node (lf 10330573028832560988180) (lf 8855446067257749012544) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8523341879) (lf 7010528441314304147476) (lf 8523341879) (lf 8523341879)) (lf 15638241445) (lf 3293461)) (node (node (lf 57727649128485) (lf 1062972119552196658) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 129753110380600) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7584194605) (lf 3440993)) (node (node (lf 8707709976289488437388) (lf 855762003921715212) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1745107) (lf 1044926379994841126) (lf 1745107) (lf 1745107)) (lf 7852679219) (lf 98966247473176)))) (node (node (node (node (lf 1409359877) (lf 138549740404776) (lf 1409359877) (lf 1409359877)) (node (lf 7583834161) (lf 87970325921804) (lf 7583834161) (lf 7583834161)) (node (lf 974871) (lf 11408965674) (lf 974871) (lf 974871)) (lf 139104664576213)) (node (node (lf 13825597578) (lf 139653010145376) (lf 13825597578) (lf 13825597578)) (node (lf 1107989974220161190) (lf 12617777294) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 794717) (lf 16375513144) (lf 794717) (lf 794717)) (lf 1711436585663037532)) (node (node (lf 19193643030) (lf 116010289053744) (lf 19193643030) (lf 19193643030)) (node (lf 869299194305052832) (lf 12617678868) (lf 869299194305052832) (lf 869299194305052832)) (lf 66528037642313) (lf 3359031)) (node (node (lf 1044931881915957384) (lf 1062965524495695952) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1504262753983479878) (lf 6567806592340562624548) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 8523735119) (lf 3539313))) (node (node (node (lf 2617319431) (lf 136351522422836) (lf 2617319431) (lf 2617319431)) (node (lf 131953275011240) (lf 8707601870102859120652) (lf 131953275011240) (lf 131953275011240)) (node (lf 9076798002143725928598) (lf 9002812845468741419056) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 9150688575524852891828)) (node (node (lf 1220629) (lf 8855364989270316662824) (lf 1220629) (lf 1220629)) (node (lf 35737953542169) (lf 1163320) (lf 35737953542169) (lf 35737953542169)) (node (lf 193520556769360) (lf 127556100358206) (lf 193520556769360) (lf 193520556769360)) (lf 1720444884832141374)) (node (node (lf 99517413499013) (lf 950356289404665892) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736546106405347334) (lf 765703206855852070) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 132506789388489) (lf 3293509)) (node (node (lf 26941055082509) (lf 738678308946083848) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965263) (lf 9002812838871671652388) (lf 7583965263) (lf 7583965263)) (lf 62129856946257) (lf 3441021))) (node (node (node (lf 92919001325703) (lf 1835104) (lf 92919001325703) (lf 92919001325703)) (node (lf 64324987412517) (lf 7010555458514021908492) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101272265) (lf 8781587024572645507120) (lf 15101272265) (lf 15101272265)) (lf 16577781943)) (node (node (lf 204823) (lf 136351656640566) (lf 204823) (lf 204823)) (node (lf 138551351550132) (lf 1062937482922655764) (lf 138551351550132) (lf 138551351550132)) (node (lf 1990891) (lf 134156257230956) (lf 1990891) (lf 1990891)) (lf 3350935)) (node (node (lf 1384489) (lf 116010288349232) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 801737501433020464) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16846266603) (lf 3539279)) (node (node (lf 103915728511117) (lf 1044938476770623496) (lf 103915728511117) (lf 103915728511117)) (node (lf 7584096337) (lf 127554355527716) (lf 7584096337) (lf 7584096337)) (lf 132507192107185) (lf 109961363914776))) (node (node (node (lf 10403045515) (lf 131954818023496) (lf 10403045515) (lf 10403045515)) (node (lf 846776247694688404) (lf 104463000387596) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810643) (lf 12617924658) (lf 1810643) (lf 1810643)) (lf 1121531563521933528)) (node (node (lf 88520954929289) (lf 8855446074954330406990) (lf 88520954929289) (lf 88520954929289)) (node (lf 139650863194294) (lf 6567833605142233874452) (lf 139650863194294) (lf 139650863194294)) (lf 16443547845) (lf 3490073)) (node (node (lf 31339370061833) (lf 129756532932664) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893197963) (lf 129754989854828) (lf 13893197963) (lf 13893197963)) (lf 132507057873069) (lf 3539297)) (node (node (lf 7449485351) (lf 9530605580) (lf 7449485351) (lf 7449485351)) (node (lf 64327135043605) (lf 6567833617236861780010) (lf 64327135043605) (lf 64327135043605)) (lf 16577880243) (lf 100065759117336)))) (node (node (node (node (lf 2483200005) (lf 109962706092076) (lf 2483200005) (lf 2483200005)) (node (lf 62125695672361) (lf 1044923083876270092) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777863) (lf 8707718980185845383210) (lf 1777863) (lf 1777863)) (lf 139104933028053)) (node (node (lf 5435924489) (lf 138555109113976) (lf 5435924489) (lf 5435924489)) (node (lf 9076653868811560468630) (lf 93468018278442) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1024093) (lf 1098982775300456510) (lf 1024093) (lf 1024093)) (lf 139104664527069)) (node (node (lf 15033704600) (lf 116009215361044) (lf 15033704600) (lf 15033704600)) (node (lf 106115489988768) (lf 129752305074196) (lf 106115489988768) (lf 106115489988768)) (lf 108807751488355205487820872) (lf 3178809)) (node (node (lf 11544125578) (lf 15973736558) (lf 11544125578) (lf 11544125578)) (node (lf 114912858267791) (lf 8707628904894762926116) (lf 114912858267791) (lf 114912858267791)) (lf 140203907735783) (lf 3252619))) (node (node (node (lf 13355786375) (lf 105565330604086) (lf 13355786375) (lf 13355786375)) (node (lf 100617462112403) (lf 91268860657676) (lf 100617462112403) (lf 100617462112403)) (node (lf 8120901717) (lf 1044931877552980016) (lf 8120901717) (lf 8120901717)) (lf 8523817079)) (node (node (lf 99516071190675) (lf 100067101294636) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524279119897) (lf 1098992667818098768) (lf 66524279119897) (lf 66524279119897)) (node (lf 8302034753247350751392) (lf 134153170223166) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 140204578889919)) (node (node (lf 1026915284316102788) (lf 1004407181514620964) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15503843527) (lf 1062940782262845478) (lf 15503843527) (lf 15503843527)) (lf 136905372803241) (lf 3424585)) (node (node (lf 97318390292645) (lf 87970057486344) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192783) (lf 1044925280483213348) (lf 62128917192783) (lf 62128917192783)) (lf 62129856716849) (lf 3383707))) (node (node (node (lf 110512261111941) (lf 2080894) (lf 110512261111941) (lf 110512261111941)) (node (lf 64325255864341) (lf 8707664920497642422284) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564270233) (lf 9003056039848619868208) (lf 14564270233) (lf 14564270233)) (lf 66528306077753)) (node (node (lf 10268893319) (lf 139650862661696) (lf 10268893319) (lf 10268893319)) (node (lf 4362592311) (lf 6567779561946705330196) (lf 4362592311) (lf 4362592311)) (lf 7047258149) (lf 3293449)) (node (node (lf 57727112241189) (lf 1044957720908464176) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 1098975076840013872) (lf 128106595147913) (lf 128106595147913)) (lf 16040943819) (lf 3473749)) (node (node (lf 130304812884133) (lf 8560172030501967134728) (lf 130304812884133) (lf 130304812884133)) (node (lf 132506252353737) (lf 765703199876530214) (lf 132506252353737) (lf 132506252353737)) (lf 132507057856721) (lf 131951596797976))) (node (node (node (lf 7453250302387237781643) (lf 116562057658446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638441930803) (lf 114358605185036) (lf 34638441930803) (lf 34638441930803)) (node (lf 1827027) (lf 9003074055346641010738) (lf 1827027) (lf 1827027)) (lf 8523849851)) (node (node (lf 119307817394313) (lf 950349690724188172) (lf 119307817394313) (lf 119307817394313)) (node (lf 1581121) (lf 8707655917696434176020) (lf 1581121) (lf 1581121)) (lf 7047274535) (lf 3440927)) (node (node (lf 92919941079177) (lf 116011631607876) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436383245) (lf 13154648132) (lf 5436383245) (lf 5436383245)) (lf 139104396091565) (lf 3309929)) (node (node (lf 7449600039) (lf 6493920523659648335884) (lf 7449600039) (lf 7449600039)) (node (lf 134704470204565) (lf 8707655929791062081578) (lf 134704470204565) (lf 134704470204565)) (lf 68727597867123) (lf 139648178307096))))) (node (node (node (node (node (lf 1138821) (lf 1376296) (lf 1138821) (lf 1138821)) (node (lf 4362477613) (lf 9002677717688710758412) (lf 4362477613) (lf 4362477613)) (node (lf 9003002017000365523092) (lf 7674647268860702900266) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 112434676557187077582389300)) (node (node (lf 94567463469188) (lf 131955623329876) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015642841255) (lf 134149814779916) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056403) (lf 1540152) (lf 2056403) (lf 2056403)) (lf 17114816747)) (node (node (lf 972865490711134344) (lf 1004407179904008204) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 175926223028272) (lf 97866467393556) (lf 175926223028272) (lf 175926223028272)) (lf 16577847527) (lf 3227941)) (node (node (lf 97318121808009) (lf 950373883335802942) (lf 97318121808009) (lf 97318121808009)) (node (lf 12249124504285802479628) (lf 15973220462) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 1135039063399415980) (lf 3285391))) (node (node (node (lf 13221568645) (lf 138550008840236) (lf 13221568645) (lf 13221568645)) (node (lf 7583703081) (lf 6272631652368769122316) (lf 7583703081) (lf 7583703081)) (node (lf 1728663) (lf 127554758180906) (lf 1728663) (lf 1728663)) (lf 139104664461525)) (node (node (lf 3422724115) (lf 9150395800859894513704) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558569) (lf 882802293517877296) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827023) (lf 1044949475376562256) (lf 1827023) (lf 1827023)) (lf 1139548161054703804)) (node (node (lf 29140078370853) (lf 14161182740) (lf 29140078370853) (lf 29140078370853)) (node (lf 125358554284229) (lf 801730904363253796) (lf 125358554284229) (lf 125358554284229)) (lf 108807751488355205353373736) (lf 3440961)) (node (node (lf 1417261) (lf 8559919828922833928200) (lf 1417261) (lf 1417261)) (node (lf 8191291231262545068174) (lf 7010555471708161441828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1144046262788374758) (lf 3506553))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (node (lf 133052988022930) (lf 7010528436916257636364) (lf 133052988022930) (lf 133052988022930)) (node (lf 8120901705) (lf 12617908272) (lf 8120901705) (lf 8120901705)) (lf 17114800375)) (node (node (lf 117110136283269) (lf 116560312827956) (lf 117110136283269) (lf 117110136283269)) (node (lf 94298575369917379513745432) (lf 747685509006147604) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 942183) (lf 8781695128555888640080) (lf 942183) (lf 942183)) (lf 1148555359906676926)) (node (node (lf 127005875314855) (lf 1062972118612672548) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874309) (lf 93469226237994) (lf 57729796874309) (lf 57729796874309)) (lf 8855486620552901755048) (lf 3457357)) (node (node (lf 130303739125925) (lf 90169080578056) (lf 130303739125925) (lf 130303739125925)) (node (lf 663625) (lf 1062952877159186468) (lf 663625) (lf 663625)) (lf 13577312605488510992464) (lf 3539327))) (node (node (node (lf 900812294652502150) (lf 131954281152576) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 99517816152213) (lf 1098955282677432332) (lf 99517816152213) (lf 99517816152213)) (node (lf 680011) (lf 134152230699056) (lf 680011) (lf 680011)) (lf 13872496543862660726840)) (node (node (lf 1253401) (lf 139653010145376) (lf 1253401) (lf 1253401)) (node (lf 8523358271) (lf 6494019607249497178132) (lf 8523358271) (lf 8523358271)) (lf 15906709733) (lf 3490065)) (node (node (lf 57728185999399) (lf 950367285460631602) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035209) (lf 11946688562) (lf 128107132035209) (lf 128107132035209)) (lf 1941613) (lf 3318163)) (node (node (lf 8707655931444491223180) (lf 87970460827660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131956429430984) (lf 846774597621006374) (lf 131956429430984) (lf 131956429430984)) (lf 1085498367919390896) (lf 92369177608216)))) (node (node (node (node (lf 1204363) (lf 123156577386536) (lf 1204363) (lf 1204363)) (node (lf 401449) (lf 765699906978791436) (lf 401449) (lf 401449)) (node (lf 680007) (lf 855777391849963562) (lf 680007) (lf 680007)) (lf 139104933028083)) (node (node (lf 9597698182) (lf 131956428636256) (lf 9597698182) (lf 9597698182)) (node (lf 105015642742935) (lf 93469226942506) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956932425629850) (lf 15570108472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1711436586065756268)) (node (node (lf 19193348118) (lf 1098994316951322636) (lf 19193348118) (lf 19193348118)) (node (lf 106115691421857) (lf 9932570644) (lf 106115691421857) (lf 106115691421857)) (lf 15503777959) (lf 3162411)) (node (node (lf 792726454291169416) (lf 950373883738456132) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1504246261309063238) (lf 8560036937906308562980) (lf 1504246261309063238) (lf 1504246261309063238)) (lf 69826572574799) (lf 3457393))) (node (node (node (lf 11074183301) (lf 109963242962996) (lf 11074183301) (lf 11074183301)) (node (lf 132504104607917) (lf 846766899294666764) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023623) (lf 846774598292095024) (lf 2023623) (lf 2023623)) (lf 9298276040563618513108)) (node (node (lf 12013723795) (lf 7379562412976084877352) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 97866064789554) (lf 66524279136297) (lf 66524279136297)) (node (lf 1585320401323098192) (lf 15973449838) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 1139544861982818492)) (node (node (lf 95119098552453) (lf 116012436684880) (lf 95119098552453) (lf 95119098552453)) (node (lf 125358554259588) (lf 1062939682751217700) (lf 125358554259588) (lf 125358554259588)) (lf 136904835915977) (lf 3178821)) (node (node (lf 24741897609229) (lf 103363623583752) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 96768029491236) (lf 1712209) (lf 1712209)) (lf 1144045712696983758) (lf 3375485))) (node (node (node (lf 4899282953) (lf 1638472) (lf 4899282953) (lf 4899282953)) (node (lf 31339638579221) (lf 6567833600744187363340) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564368585) (lf 7674728336952530599984) (lf 14564368585) (lf 14564368585)) (lf 16577880247)) (node (node (lf 954862087049461892) (lf 116560447045686) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 139101174472877) (lf 87970862792724) (lf 139101174472877) (lf 139101174472877)) (node (lf 1990885) (lf 134154378182736) (lf 1990885) (lf 1990885)) (lf 3187075)) (node (node (lf 126455112851590) (lf 14161362986) (lf 126455112851590) (lf 126455112851590)) (node (lf 99135754527527676485877828) (lf 1062942981286101034) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449976939) (lf 3440975)) (node (node (lf 103915728511141) (lf 9127264264) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192777) (lf 104464611000356) (lf 62128917192777) (lf 62128917192777)) (lf 13577312604388730732592) (lf 100065759117336))) (node (node (node (lf 10403029131) (lf 113263120072776) (lf 10403029131) (lf 10403029131)) (node (lf 134702859460773) (lf 12617613324) (lf 134702859460773) (lf 134702859460773)) (node (lf 1007643) (lf 11945836594) (lf 1007643) (lf 1007643)) (lf 1121531563521933528)) (node (node (lf 10330573028832560988168) (lf 9298239982621621616704) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1040447) (lf 8707628896098669903892) (lf 1040447) (lf 1040447)) (lf 16443613413) (lf 3375385)) (node (node (lf 31338833158153) (lf 14161510456) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769480) (lf 134151156957240) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8389500973) (lf 3473761)) (node (node (lf 3288686631) (lf 882783601685987340) (lf 3288686631) (lf 3288686631)) (node (lf 1990867) (lf 11140530214) (lf 1990867) (lf 1990867)) (lf 16577896691) (lf 7084360455804573614104)))) (node (node (node (node (lf 2483101701) (lf 139649252048936) (lf 2483101701) (lf 2483101701)) (node (lf 925745) (lf 103364831576076) (lf 925745) (lf 925745)) (node (lf 12618104419557378146326) (lf 855787294702420010) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 139104664576181)) (node (node (lf 13825597574) (lf 136355548954736) (lf 13825597574) (lf 13825597574)) (node (lf 1107989974220161174) (lf 134151157170292) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389402717) (lf 1044939579771912254) (lf 8389402717) (lf 8389402717)) (lf 139105067245805)) (node (node (lf 157234323734550) (lf 14161510542) (lf 157234323734550) (lf 157234323734550)) (node (lf 106115624304816) (lf 8707718968091217477652) (lf 106115624304816) (lf 106115624304816)) (lf 66528037642281) (lf 3424567)) (node (node (lf 1044931881915941000) (lf 14966980688) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 131405666967755) (lf 846770199440212004) (lf 131405666967755) (lf 131405666967755)) (lf 110621361578709332567834702) (lf 3195253))) (node (node (node (lf 9597689991) (lf 138550545711156) (lf 9597689991) (lf 9597689991)) (node (lf 131954281685164) (lf 9002749775282748817420) (lf 131954281685164) (lf 131954281685164)) (node (lf 1777753) (lf 97868346441776) (lf 1777753) (lf 1777753)) (lf 9298262528114529304756)) (node (node (lf 46732801155093) (lf 9371873823335123632168) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023605) (lf 114361826918480) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709890896033) (lf 9003074061943710777406) (lf 123709890896033) (lf 123709890896033)) (lf 1720444884832075838)) (node (node (lf 125906229502117) (lf 1004399484933111844) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893181639) (lf 792724804620124198) (lf 13893181639) (lf 13893181639)) (lf 136904835899593) (lf 3293511)) (node (node (lf 59926672416805) (lf 747685508200841224) (lf 59926672416805) (lf 59926672416805)) (node (lf 663631) (lf 97867541135396) (lf 663631) (lf 663631)) (lf 62129856946225) (lf 3473789))) (node (node (node (lf 110511187370119) (lf 1966192) (lf 110511187370119) (lf 110511187370119)) (node (lf 64324987412501) (lf 8707655913298387664908) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711950553) (lf 114361021104176) (lf 16711950553) (lf 16711950553)) (lf 9372063017957968363702)) (node (node (lf 3691192343) (lf 139650191573046) (lf 3691192343) (lf 3691192343)) (node (lf 138551351550124) (lf 1098966279941685268) (lf 138551351550124) (lf 138551351550124)) (lf 133056612319460) (lf 3514795)) (node (node (lf 26940786663461) (lf 122607358115888) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614661) (lf 96767761121328) (lf 114912455614661) (lf 114912455614661)) (lf 15906726091) (lf 3375445)) (node (node (lf 130304812916909) (lf 12617580552) (lf 130304812916909) (lf 130304812916909)) (node (lf 123709085573321) (lf 9003074047650059616292) (lf 123709085573321) (lf 123709085573321)) (lf 132507192074449) (lf 113259898847256))) (node (node (node (lf 11476787339) (lf 136352864600136) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675319574692) (lf 7674728317161321299980) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810635) (lf 7674701316454277955634) (lf 1810635) (lf 1810635)) (lf 136905708339416)) (node (node (lf 88520954912905) (lf 116011094310920) (lf 88520954912905) (lf 88520954912905)) (node (lf 17047224511) (lf 792714902036152340) (lf 17047224511) (lf 17047224511)) (lf 16443547813) (lf 3522841)) (node (node (lf 57728186064937) (lf 129757338239032) (lf 57728186064937) (lf 57728186064937)) (node (lf 128656686538890) (lf 134153036365940) (lf 128656686538890) (lf 128656686538890)) (lf 139104127639725) (lf 3162467)) (node (node (lf 4228210727) (lf 720657313635139596) (lf 4228210727) (lf 4228210727)) (node (lf 102762974726248130400632900) (lf 792726996664057898) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846315699) (lf 105563317338136)))) (node (node (node (node (lf 4630683653) (lf 113261241024556) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446957) (lf 1062937482385784844) (lf 62126769446957) (lf 62126769446957)) (node (lf 2023641) (lf 9002866885365735079978) (lf 2023641) (lf 2023641)) (lf 139104933028021)) (node (node (lf 5436219405) (lf 139654620758136) (lf 5436219405) (lf 5436219405)) (node (lf 35737953558581) (lf 882798994982993962) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305045) (lf 12752224318) (lf 15101305045) (lf 15101305045)) (lf 139104664527037)) (node (node (lf 123158188531864) (lf 950356288330924052) (lf 123158188531864) (lf 123158188531864)) (node (lf 1613893) (lf 134150351650836) (lf 1613893) (lf 1613893)) (lf 108807751488355205487820840) (lf 3277113)) (node (node (lf 15704883371) (lf 16376389748) (lf 15704883371) (lf 15704883371)) (node (lf 131405666967695) (lf 93469494558756) (lf 131405666967695) (lf 131405666967695)) (lf 132507192058063) (lf 3375481))) (node (node (node (lf 10134610055) (lf 109963377180726) (lf 10134610055) (lf 10134610055)) (node (lf 133602945179827) (lf 6494019602851450667020) (lf 133602945179827) (lf 133602945179827)) (node (lf 5973385241) (lf 1062946276330897456) (lf 5973385241) (lf 5973385241)) (lf 8121147447)) (node (node (lf 117108257235091) (lf 105564659515436) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953443865) (lf 13959807056) (lf 35737953443865) (lf 35737953443865)) (node (lf 1013431976714764448) (lf 114362363281476) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 140204578824383)) (node (node (lf 1026919682362613892) (lf 950373881590972452) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13893165191) (lf 1098969579281874982) (lf 13893165191) (lf 13893165191)) (lf 132506789159081) (lf 3457353)) (node (node (lf 103915728511147) (lf 1044923083607834632) (lf 103915728511147) (lf 103915728511147)) (node (lf 6510223439) (lf 1062939679261130788) (lf 6510223439) (lf 6510223439)) (lf 62129722695761) (lf 3408255))) (node (node (node (lf 110512261243017) (lf 109964048269376) (lf 110512261243017) (lf 110512261243017)) (node (lf 64324987297813) (lf 97865930522636) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711884953) (lf 127555160834096) (lf 16711884953) (lf 16711884953)) (lf 66528305946681)) (node (node (lf 12282175639) (lf 123158724870216) (lf 12282175639) (lf 12282175639)) (node (lf 4362592311) (lf 738671706507608084) (lf 4362592311) (lf 4362592311)) (lf 7315693637) (lf 3326217)) (node (node (lf 31339370061863) (lf 1098994319367241776) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107132035269) (lf 11812470832) (lf 128107132035269) (lf 128107132035269)) (lf 16040943787) (lf 3490133)) (node (node (lf 130303739076749) (lf 107761266884616) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898670280) (lf 792724797640802342) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507057856689) (lf 136349643374616))) (node (node (node (lf 1155085) (lf 123159127523406) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 127552744914956) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827019) (lf 129754318340146) (lf 1827019) (lf 1827019)) (lf 17114833147)) (node (node (lf 720660063086346376) (lf 1004392886252634124) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356228145) (lf 96766955749396) (lf 35738356228145) (lf 35738356228145)) (lf 16040927463) (lf 3473695)) (node (node (lf 128104447402149) (lf 129756533588076) (lf 128104447402149) (lf 128104447402149)) (node (lf 7315529741) (lf 13959954512) (lf 7315529741) (lf 7315529741)) (lf 139104127590573) (lf 3342697)) (node (node (lf 1360147564766560298) (lf 6567707499954620760076) (lf 1360147564766560298) (lf 1360147564766560298)) (node (lf 9003002018649834406084) (lf 96768432144426) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727597867093) (lf 9150449835259330035736))))))
set_option maxRecDepth 524288 in
private def p23154 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39266d487249c5b38b43324e478bf61aa2722c51506a5390e05f80109c83185426b4e3f856e0c1270bc4970cfa385a3acc49b0eb10a563d987a085270a4c21982948eb319f431e83e9087a17fc3ac4e3d99e6044271dc6531c3538e606f84530205386e2548e1a9c6f0fa42ff83fa9c6b04446bdcd7b061138c62528e309c670e7c04a4e3188b212fa717cd79060d1d661fd87590ebe1ecc3b987a10f7e1ee433086b30b661a32716c5250f4138ae2218d91892e3642714c3e906420fda38ac7bd0e29389e6e1879e9c4b193432884d69c4711bc6df440388a6100a710c4a507ba115425d472b8e5a1caa70fc213061138763e187518f221d4270dc67f0d89386602680ee9c2f1ad46e284b09c2b03142014e13888e14543334e1185de36d2256c441079e12b2707c5050a8d383603980109c1719f46df4e098a66135c703c5730d061a92702c4ed027537e66fc8ce09bc711041e884ae8ee3128c20146f98e461ca43de87730df21dc46f181109c0716442e64d4d87da3532700cdbd01aa1dd408887038e5a1c0a6ffcb6916ee096c59547178f4a1c5a6fec76d0de71e943794dfb8c92191426b4df999e236fa6becd7d022137de3d987b10d2537d639187290f7a1dcc37c8771022211942584db985c236e46e04d799af21eea6eacdd50df1372e343868509ad1c063808dcb060d37ce1f684029be3125c39187690f5e0c1c25985c30d2537be3948d87022537b61f683fe9bd71dcc3b84069815a0902033c067000a01a26f4c4a10d51379e10983069b1f14cc6c74de58b1a17326f1c40d0961378663a8bcb049a321a6efc5130ced3776309862309ad376e10a83089bb316642ce84d69baf117c0814dd58f7a1da26e9c7bd0df21eec6cb4dd188be36326cdc43f07d2366a38dc72d0e35373e6718dcd860a1dc46e5c7730e51372622d853b0ced371e33e8ce31b7e37163b48dc38f7a1eea6e0c64305c21ad26dfc64305da1ad26dec445096136ee35a8db98f761ef46dbc723060936d62c886b69b670b9c6d8c4971ae636743d8840b0f6636be3b584b09b2b12946ca4dad866e0dba6d5cd030d2136a63d987b09b4f1d7c3b987b90d2136961aa8da38eb21cee3d9873a8eb71e943ad4da187d210e41fd8d9f8a4e338a6cec67d1ae61ad43d887b30f7d366e1fd80ed1b331d643d986f09b2f33f40884d9588ae360a6c9c4ff0d85364634884b11a07340c3d84d8f8c8e12a429484d70d0e16643614d8d81be040a6c5c3ed0c42156c26b4d898c1e186c26b4d878ee61c026c2c64b0ce5360e25084be9b0310cc3394d7f8ee21dcc3d34d7d860a35ee37c8d798f7a1c8a6bbc0df0ca60a5a6bac4a90c8e1b126b9c67d0d2112f625284bc9ae3191c6b7c6251adb11443394cfb86ea33ea6b5c50f0a1a10d26b4c0290115359e3d386f58ee61bd26b2c4e70a89068e03881c90345358e2ac8071039a068a6b0c5050d99357e34f84ef0b11023603c848e81130224003808c9abb116c21a4d5b8ab2067a6acc4330209355e27a86309aab14140c18d3a8e7f107420f873e9aa713fc2d34d51815a09ac6964d4f8dd61e1c3844d4d893e100a6a5c45b0a8219d26a4c07703411cd63b387349a8f01c40ce4d3f8b6634fa19dc33b002135161fa83229a87134426a8153001a09226a0c00b001e054c26982489a7f153c2b8479b889e10d233cc4e90a8d1576018855c8ce319c420f86788d9b01040a940038d9a000a3ccc561091d1e5e351869b00e51c4e3cb87ad0ef51bde017826d02811b663d587128da703bc36c86f68d5f1b4c3cd46a78d4e11e43574733808e10d2397c4ff0a8d1b4639987870f311b3e05385ed0e5e1ccc36786d10e261bac3cc823b0c120ac405d4d3d8056076c09c4d3b8082053a3c1c00d019d1b5636a87828e1b1eac3864d39806613e409f4d3780860e8c28483429a6b1604699c5550aae123a684c4f70be6050400482448f3b15640d0471d8e261eac38e46ed806613e419546d38da61bb2387c7ab0e1d00060b3827f1a12000411d4781806613e409e47078f021e743834d318ac601ec0d14d2f815a34b62f982469a5713dc2f98247001205022c5c55f034112f624f844d0979161e2c384cd0b1534a63de86f89a4f13ac2a1409789e21a9204ac0950016025a692c5f304d218d2691c3c7079a0edc4784d21832a063c27685429a3f01ec2474d1d8be613a43174d1b89ae167c2c24d198c7a199c68bc3091a2b1e8c3d287268e7f129425c86c309120e922a6c7910e7d152e2a684cb0a95344e25283ed089a10d2688c4a508ae12fa687c55f0b51343648289070869342e2b081a09a1313f40a2455d87fa13d4197455b8aba156c2474d0788ba0412682c45d020d149e3b585258f661d62262c527098a1492681c7b30ed51d4e15b8300870b0dc41c246bd895210d435e848e8daf1b5c3a94d0188aa12941eb8cfb08ee12ea67fc0c5020933f620a86b499f70cdc25283d7074d33e62fb82468b5b157c0d245ab8b5a13442d54cf78ca60bda67ac45f020d33ce35a8cf18e021dcc3e241098caa135a07fc109084203fa677c079034533b62a8857099d713a42a14ce98aee15fc26b4ce7885e107c02f836c99cb112c158866499c710e424984b099c303640884cdf87aa337622284b499b71114256407380de01cc2474cd9815a091266bc0290109) (q (ReplayFast.packedGroup 6 0x1c6438b8d870f821d7a7c0c02b02813dfe27786349efb13bc7bdc55309ad3de61748c8a9eeb012c7ba82c50f4e1bd40774f779b86362a7bac2c50a2e19a27b9c5410ced3dc60b58c429edf16942d184d69edb37cc6f686a501863dae278832a9ed30d0c21a4747864233021c4c3f70e8e0e221c2c499070a1d1c1fb4f678c0232c27b2c4e919d63d8e26986309ec313d41934f5f8e061ea27aecdeb09613d6e2f886309eb303740324f57854a19927aac0df020d3d4e19b83a488d711ac1c34e978af23a5a7a8c02d06513d3e22f8f4b1e9b10cc0814e738a7a39ca7a5c45f1e9314f433b4ed5892610e41e183211da936be6d783fa9e8f191c33b4f459baa12ba7a1c67f1e83191c3614f3f883a10c40824f3d8c863b3a79dc53909ad3ce622f81049e6f13e41974f3584ea347413c4f338866041a798c7510edd3cbe1c98391082611b40874f2d85b61b1267fc44d19fd3cae01d81909e5311541ee84c29e4f13fc2d44da5864212646d283f89c5b38b41fd4f25805a0caa780cf010f853c8e3d681969e431bcc7504eef87b23bba78fc53d0ce13c761998ea10e7a0d4a075c0b701d63c6e24d80b70c0a0fea78cc03700c53c3633e863d1e193c5e0318f15801a0322789c7510dfd3b6622280b71db13c4615e80ed1e1f10543324f0d8b1e1aca785c4a109753c26327823f0bf13c1e23586b29e0b11bc35a4e239a52370c3afce230ebd3c0e1b9859b07493c063a883909dff3b9c65f4efd85de33ce67981149df7008c0314ef9801e032277bc4d30c5d0d561aa8da39b460fda11ec0e10479162e03b858a9deb1cdc750c6fd0e9e3a82779c2ed1dc236fa778c63d0d693bbe19b83a69ddb035c15180ee9dd718f470b4ee986660e3a773c02706513b9610b80a49dc701b404547a381c61e8a770c7c51b0e045276fc45709753b7620e84ba9db71a6c2474daf8a4a36ba1c6ce1d07191d1e3a3875c9db3124c30185269daf0e4c70e86b69dab0fe4292876b095d3b4e36b87929da318f4767c67d0d693b362b485ca847b08f40594ecb89ea0caa31cc4a1098118ce31c84cf0c653b2622b84c29d8f0dc41c74527895e149c1fd4ec58a16054a761c67f0d8d3b062c886b89d7f194c3624d9989d60caa075cd9901d53ae675c86609d7b127c22684ba9d7700cc27c81409d7310441a74eb78ed212d275ac5a11d6719fc3614e999d321b0a758c3710719398e133817f05313686018832a9b1719f47084d3f89d60c9a68dc64b0ce933fe24f84be99b70ab466d47b38bf61a323d6c023004e10023d5c0e30f4b00f421a47a381c200423c8c6111b150c961f683248f0f154c68d478588be359a371c3bb0dc51b3e12886ce8eff190c7314777892636823b9c4d91a7d1d9e1318d2e8ecb114c67f43fb87d20fea1fbc3e907ed1b9e3b986e68e831dcc3a047318f5a1cc23a3c7910e8d1b963c886e48e6f1e9439b47638f4a1e8a238c7b308e11d163d987448e431c843bf43358ece0cd236ec7670db91c7e3c3871e8dd71e1c37544c98f561322001c7ab00051d863d5878489931ddc26444718eca11c220bc763082d1cde3b08416866b1cdc19a4eaf833e13540ce8ead801e091a672c63f19c9364e2548d929ceb117c73a4d838952360a692c4f71a4934ae1348d2a9a1309a468445f987de17e2059c3f10165130625284c0897f129425f44bb894a12ea203c3ed080d10061f68400880b0fb420243a7894e0e9a261c4a509850ea625383a8874b129c1d243ab894e0eaa1d6c4a707591b2e25486ca8d8712a436146c789521b1a755c0df19e91b1625486c48d9312a43644ea98cfe35d2753c2f11c75382633986711caa19147044ea58d0e1a142ce8d8f1bba19c219cc33908693a8e2b48ccc9d43043c74fc46d071d3a762b48b8499b7035c22280ef1bfa336a369c6d30ee93a6e22d853b0cdd389e71386648f63125c33e863d0f61364e3288d929d33189c30a8dd89ce302dc7384e978ae6389274ac4a7066e10d25dcc25d04be2ee2749c35d0869089e11385cc8e931ee43b987488e5b1cb43dc473b86660e141a8873b0e893a4627685469d1f037c0824d678c8e19cc33b86131b1d1ec622187b08ccf03bc6b386668f631ec43484e8d818a38e2745c0d502213a262a985849d0f35e41814e858e460c1a741c6830d02135a39ec7a50e793a062bc857309ad1ef62508e208f771ef43dd86b49cff12946c14e7d9afe199a73dc64b1cf3187c3394e7788be19ca73ac64b0ced39ce30f86708dc7013c3714e15841e050c59b43ff88a638521fcc3e907f10c961ff83250b0939c63018d9a9cdf129408d84be9cbb154c71246e39cba029439e87a50dc539b63a586e08f1b173c3d187a50f191dc622887709cd719dc28184349cd3191c3394e158c563852733c0d501d9100e1f684a30805338602580ee8ebf0bb4670472d8ee61d7a374c72d0dd11d2e3de874a9ccb00840414e618c7a3982731c2eb1ca139862c885cd0d72370c3c4477187da1dc272fc40d08160a1272ec51b088e013c19983bb06a5396e3ba8e598e560c2a72bc2dd06011e3e3c8878e9b0310846c04e558c9214a43374e538e52083610682e506111dc630e87709c2b0fb42518e149c9f0b047274e5182860a12727c20d061139363e187118f221c42725c3ed1c291ec63328295852a1ec26f7cdef060d) (ReplayFast.packedGroup 6 0x474082805f1a46206c5358089010228ec5318281181d022e13e81a31c3619fc3638ea7153a154c2af8c171f52350c002800b17ba022c18b817b18db2c1440d4a9d9c36389433f8e1b083e025c75381a30ca2193454e814d1f520604002800d18da09240994c6d83460c6470d8433083e3aa47bf80cf020a0472634c007001e032a61bc005001a032a60bc6510299303e04488bd010207dc526407580ea023a535cc99182e06cc5354133826618a413b4be581ee01825eec22b062d149e21c852697af02140f54bbb8dd21dd25dac2af18d12a760d1831694c329bc0d78c1a918b046473f48c389ee04ea13ec1a31d4e321c64f827d10751fb60dd8b96850700ac09c41a39d520b3c54e88c304122f5c54e88c50fda0c4c1678ea91186068c1748c3a8347386c33f86c7059a0b3c0d18ea7203a0a0c46241a397ca303c530855f03452a7646287ed06263a9c16682cf1c3619fc3638089176a310c54e881a94c329840da81b917752a765ee9047148606a40d68a2d153a29925eec1ab036a06e45ee8a9d17852eee5dd8a9d19112ed680e8bb5054a082445d4c1d837230725eed04718210a0e0f88282953b154c2798e248507411c600828317ba1b3454e4be5835206b40d58bbb19123f5c5304bd79d4e0b343f68313118a40745dacc4d04fa30da467c0731ad1231616682cf1d4e40743f68313118a233c51bcc3718860944127824d18ce2bfc7f08bae812f128c31380971bd9233e1678ea7041222f2462cea7059a2312454ca3717ae06e45d647f5975e28e40dc8bd88fdb1fd43f68c6d176a0b3c166867f0d8e3a9c82388c5115234f481f8a25170a06cc5a948a99152049c15d8bc28feb1fb41668ea7118a1fb45da90411c36107c73f82cf059a10cc7538be5063641340c381072086234c46887f5119e0f5476c504d96e2412e1268b32a09334c42af8cef99de123a821c4a3083e409c0a084cd208541166108c4d035206b40d58bcf19723f5c53a4be584620c6a3f6cbb52082386c20f82cd08663a9c822831b2092322c13f87ed17ca2fca824c27d16e141168208e1b0ca23a9c0a6904917e609fc8225049850609f45f750478abe067a822cc8b05062fba821c4a30cfe389431390430d4931b65da82cf059a3a9c45d88bd054a2dc2634c4430a2e39f42584be58302041a5dacea910b12e560c38138960b2c145ca81b1035e29725cacbb3036628aa582cc09172a06ec5204b01801e033a557cc6903ee2f943668aae8fdb1fb415e82b111891fb63f682a50fe92b765808b05176a097456e4b0584b609645824b0198da2c0412f8bb0a087107c6f684f11c49410675382cd203a2d9a81fc4f3027540f601480ce8d9b142c366503b888612c281cc4a30af2189c35250378722118425750358d8e1b243288dca9f8f14fc7e35033892a12ba818c02d205f01b4042502d80e20212815c77d0a4140a62f5839f0bc9409e017803308013ea60a986510a161b2a71ec0d90c7e110c1768e3d1f5212c274bc6ab1d2e1aa27afc497095d33967af8ce488cf1bfc3a886fd06661cdc233838ea04b17cc811c4ef0c614086226849f203737b480d8df2a03f33a4355501d848617dc2fa86c4a03700c40645019800a021274cc029005a10021c6c59506660dc41c686ba9d2f19fc74b8e98a02f38943644fd780563f5a80ac06d012511ae346808108d5404e62b809b14f9404629087210e15403e03b85ac88631084218836ca01b180c5c4500b89aa18d2804c6431c2d36be2498dae852b199414a8694a00f06d40dd8afca00b0e7c1f2500380420212800c37107213ffe0f28ffd83da01c40d24ffb8afa1aaa6cdc0b71b353dfe2508e1b0cfe19343548f7f0d55200621e844710013fe631f863d10953fde2a684169feb0c845be4fad816e3eb27f9c4d50b093fc61bb848e8e33361c38c438989320c841c44d9b8936366a6d3cda707f53fbe5438c67036a2f6a7f6c74b07213fae2be81ec9fcb3f947f68feb17f13fb60d481b514893fae0d78a529fcb2e947f28b969fd306a40db8c189fcf06c46224fe5835628ba7f1c0a901c93f860178fdf89ee05027eec5151cc13f6e17488d486cb118c258435b86ca0d6c21a4fd98a06140421a4faf89d23eba7ebc4f303be0502076c0d701d93f566fe84b09c5b180c24c8e2c9fa71cb46b94e278c0219f471386b49aff19946bf84ae9fa3001c0d04fad89363eb27e7c3db098138f623284631c793f3611581ec8e371c6c3e34fcb88aa12fa7e4c9e71356026c5484fc7866e0f641b74fc587aa12ca7e1c2df01b23f066fa83049f7f017c06f8d049f7b3e841b44fbb8c521a9a7c2c0d91f0903463258dc8819b034400480cc9f5b035c3028fac9d4b191c3628ea50d913ee628281529f6f001c0314fb588ae36127d9cd870f8a3ec617686431d813e4e25084571f25380e28982171c053ebe27386a69f5b0a8c6cd4fab88ee12ea670c2c519c13ea671187689f4f1c543774fa58bbe19c27d1c0d502293e86013832e9f3f08c418b4f9d809e02927cdc7750dd202927ccc2ef02293e5e24984ae9f2b1da46f14f938cfe191c75486c3061e39a433b86ab0c36183c27f8f7a9f2314e43384f8f8c9639a417886770d8a1b247c6c6231f1713fc6e54f898d8a1b2473486770d0e1a147c3c4ff09d2135a7c2c2e902293e0e6e586c28ebf))) (q (ReplayFast.packedGroup 6 0x434633f86aaa05707943418b049c5b0af47164205840a2d5a19ac33520553cae7958196a19f08bc18b50cd85e20c5a865c57509ad4326840812d1e573cac03150c785e20c62235c5ff08d5431610480a29e23110c258876d0ec61bcc7884f578c7e3d5a861c321197d430627b8630a17f0ea41d6833707cd39c615e8e70a17b13bc7ff47458076054a235cda90e8a12742b7846aa01713348054325889e0c9285dc46f022542e61828d7d0e4a11bc6d486010d2139c671684151ce1400610a863d0b220b948374ed3879a164c8008ed31d9940062c990009c93392418350b3800a001c0474dad88aa0f5c6d64d7b85c635ec08a4d1985ce42cc2068d189e270dc40878f13071d42de724830a9b770b9c6be846f1b7539c624c8e70a16b195419e8d12a16718f417383091c6a1c8c23787baa16318042b4868e8ccf112c33350af825a063a43fc1a1099a0502140c87f076621ba13ec2810a3609f243fc3b1078621fa080c419084e04027a6c41f1e9927e650289f9036e27f260ec1ab1839368e1b7836b09d60cba1a7c447093a0c842ff8da3069d198e331840b0cd142b61e28515116d42ae35c8e1d2001092613c82750be60922779c05f01fd367631e82e71b3938b622580b71c592ed631f8bb49b4b020440d4d9b8c0a366a075c43f01d533862258ce091e3036477948b78876369245ac8b711690f261e488f097cb008c5f24bdd85962f72293c4930a4d257612e895c9fcf06a47f350a9859a425a196c4f50659429e33e8dc0972b00945ca480188962002852c0770339428e22b8e689e3710fc78d43fd889a0ff2462c45911893f861398fe0a143128476f4f7f81be3dfa7c9cf931b29427e25683cf0ede1e3c2e7509d823233fa328c6510c9a372c6ec86c68f370fb43cd509b81be017c3b2509984f209d42f9862ea12f187c3535095829e0a626d3c6051b4d424e3df8da90d194246226849f1bd9331e165831c998b191c5e440f381e610d2586ccc518a216dc6634ae395ba2c341268ae2a11f061c09e443188623412846c4150221422e118831ca107194c8414a4394a229940d68a42a113117c73d5087831241aa842c4510801420e06f8434a10304b41158196a0ff187c83ec45f1cd141ee0a0822b027d155663985810aaa1b0a766c3cd1d990ff624f8400865b0ff41964f3b8a623cea34ac4570c8e3e22347c68f08c61a5283cc56b0b9541de22c8d829c03118c2378e00a0eb00b4278832ea0e7054c0c9507186220bda837c3091af21ae2836cdf5061124ce0918932a0d713b472dc02b02793436252842d0836048408149899cb6338a214c429085610b420d89891a1941a64ab81b912ed419e282814ca0cb13b40c580250279418e0c29062931306ec4c441518a0a0542831c5050076054246bc4a905d20bbc46b466781aa199a11ec50b029902f605e823c808301040a550618046019282fc50509ad417601d814ea0b700ec0a55059807622e6282814e916f129c25488b6916b129c25488b90b2a22d245bc593116d22b617788ac916f164445b50578022052414c505585ee0a5a0cdc55100d6066a829c18100764146285814ea09f12940904145806a0512826c4a7095216aa821c5bb208313ec2904f9789520bda557c625155d25ce21c8f969287142c69d40998082026249cc94312e6255c0b689389793117c33b495d84b22f224a1c94312ba05c449b494382d205dc4a14129802e04a26a4c55903863522808c4fb09ba404400dc01b02514076376832b004e065a7fec3610dd93ea62ca86b69eff116408c8102848b17cc1224f5f804240ba76cc4e909fe157c675861109ad373612c824f174131de63b8259049e2eca63bcbbf04a631aa478c3b3078623c2639c5530b0131b656c8b3304b22dc260bc451094618746f64c0f8b3e0cf41d24aaf88be03145578404871310ec1c44c0789ce13bc3374c0388823d7a5f4c44109692f9e6e684b097af294c5d281bb18892c167fe819e955f192c06f8675020a0d8e01384eb06c60caa2c2c55909e6071c2c24a6b834a078a531c78f0edd28ee27884f50d4d0a0643a8517101509f640885151015068e6238bcb036a29ba045c1a301160c5a099c0090109022e0d18e1b0ca21934140808b19d229aa045c08b050228ec5828e1b034619347538a6317ae04cc33f827d0d8e3aa475388bb104a20641528aaf18012f5e0458281160a386c3268ea70486386c0d1864d1d4e04ce31486a709e604cc11a4a638cfe298a582c67f034609f43638ea70baa08bc3538629208e40746018c7103ee2f9a535c6a70c52068c13e8ea7203a31d251dc281034e02240d18a3b09e629ac530ca61179504ce0998a9d84f202b41244a6b8cfe069c531d0470d8d28ee0d3827d034619fc3638ea70d4e18a427b8089208e40745824281811609f40d18e1b0ca21934217841f0cfe1b1c7548ea71c4a3dbc6ec85530abe1aac35384a3094218d41408545147631d4124800f0012298a3f6ca6b0fda29140d88a2e8fdb06cc3f64a6b94da2f1c0d78c1894c72f5c11a4a3b9a4a08d41f28135065e0da46918c7717d207dc60342819c36193475481a30cfe1b1c71285530d56128c3538635094237647b7808b04fa10bc219841f1d4e08ac1f282811a12061c0c4836f1a4631ca140c3190112157c2a98c6d01120f942af855304d6) (q (ReplayFast.packedGroup 6 0x5028cfc52f0ced467633e869293e327c404d8aa89f5337ac72c4ee19dc23ea27e1c44505523f0a1c7cf31071d1dfe156877ea337012c8cd4e8b85de164470086b70f8a37ac6c38dbd08ca3a2a66dc05119b5466e15680eea3330bbc7d451978a6619c274fc74b1a52045408984131d3d07fe10981fea1730b8c85c479f88861e7a295c5350a56135a8cac2ab1cad464e07b81948cc70b04331519187aa12d2475c3d107aa23aa8c7cb9f17b206cc51c505581be41528c6c4971ae5462e02b8d06a313340c349518789260fda8c2c7310ef5460e11085cea1ab43543b451818d861b142c682db206e044c232846d095e3cc41c8517f88ca12ba8bec65305e21b2281bc6ff1a521d443b49036878b180c1e2517b884e03747065179842239828bbc33d08693cce2298f549e23107c7994e518c7e0abc72848a59be6101c22786ec8ca3194436247ef892602dc3018f108fd322943f482bb0fdd229615e82c5114945d600484cf048d45ce0569171805e033a675cd930a8633ac352432d80620cb26bdc3af09791e9e1e784b4843f206c10f88568f3f1e7c6bd87a69cc70654731818ea2df10047658df29ebb3d74394516d85ce21726a7c02f027104ae6a7812aa2d70adc16082c30fc9459e2219166a2d30aac15b882aa2cf1c8c3948d7b9b8637ac6bd516599c6214a8b1c2250a2e34628b0ca630b99223641c80b7111945167b786caa1630bbc08947a1a28a1e846d490b086a30ccc1d883509ca303641748e50a2bf13c42778deca2bb1d54381810ea2a713442c1512d8f4e37ac8ab4bf78ace290c0d981b917ed369e24d8da6a24b18647844fbf806e0042779c5ff07893a3628a87d49117222c19088789af70d94778484385be036471a45818b02216a334c14b02862d022c0c669224a3a348a68ef3088639643b58525092e35ec05a80c50b02210a779c4431cb21da469491489af7110c72c87750dd235ec16080ff009220147799153107d35ee7df84431cb21db43b188430bfe3c3c6bd4fbf888639643b48d2908a6040c06982e302293a36892914d1d1a110c72c87750dd21dac292849716e20b0442988070b023efc05a884f01fe01248a95125a25a1f42334c66910a942b62b488569feb2e245c18e998cba2dc2334ce99229a19a48ae912510760fcc22c8d8d01823ca442783291fe919a674c915d224a20ec22c8f551b1a02d442b85ff009210f42b490ad109e3efc3348806a2bb33fc42951258bfe10f416f80d9224a1e7c69481148cd30f341608668a2b70aac16f80d9093a15a48915159812a2a62894c56b0d1d3a663e882c316e11c0674c808487070e0c894868c82231c04088512ba25616841ed847708f20e9421786c29bdf08546f75157888639628aac49b0b01454e1e891518426029285cc21520d9396624b84b09aff110c6bf47a99cb21ea26cdc0d51b3535f630082b7060a1c9c3b18f0f217211946be4f0f881a3c3a8a7c39b0869453617e82d516f1355e2008d571be5452e17181128f6f1e3c3db4e1f96be27140b58b328daf0b8c70f454d8dae1ca21e2c3c50a9940368068836a2930b7c06c81149d8f0ecc763514788860aac7e151458576198a3c6c3210f1919a611285170cd1153624c83210a2a15323c6c43d09320fda334c78d0cd13f1e02f8fc6a287195419c51418f5a041289fc4f1064d1536223854ca27b19fc17986c4a27718fc14a513581be3ae602f8d068c5318a430b84d69a2f0f6c75e475d88aa0f5c25d432b8dda44d4195454d87ee1d74292854d0f423ae2331c5170cc5199668b8664a273158c1bb50938bfe424a774c3c706e23ba26a6c44d1a9944de22a833707ae0daa89ac4f103c944ce0408a829f7b0f5c19b84551f7a36b2898c4f109ce0da2897c727061144b616180d51af544ae2d083db1f9e1cfc25d4f139ede1b0a37dcdd90d8511c632986c2881f0dc41db8f13021e103c23886faa2530c7c2fd90909b4f02dc6d3512783522f2a892c63f055619922a1c4e70a85086610c830aa2470c146be872508de37da768c2ef1da133ce06a863d05ce19f46794d7b842635ea890c67f1ff5447e01590d69ec7132c7b150f5899643d288ecfd90a85446e82e8106a233061c72d5117806e023a88ac29b0526193c12350fb8a2a43ea79bc0331e6d444e2e986c2a223019c4e2510f94760c9a886c02f027d199e0258666a21700bc86d5109825a09e254eca9d04ed441e0568246a20b3f843769090a207035477e414b829605340228d6aa20311346a68ecb07f943fe1b087ad065543f62b682210102295a87dc2ef1cc143e603d81a49fe7133c7f948b5916a26727e6c197031e14146754e37825a3f326ccc35f1b31160621e8e368aaf13c42ab8580a1ef15642c050f589a21602879c22f0639408e26684d50c613d6e86e90228d1317c434484cd1eb543c601b8060a1d343a48328b80a12719f48494ebf85e23afa877d0e916d943b626684d50c5d396e27b81d11cb543ae1628b70a1d32b5407489c0a1cf074c2c340e185260a6c07082468e8b06443a28196a1a7437486950e5849a2c0a871c6530d91424e8498ed08837106c24750e18be6430286fc4ef09e2101a86ec4cf09aa16027f6c3711fd940ce1d99032a1b713cc0a050d9841e2ab286bc4f7027d239e17788e69c4f18f471350d59a523e12869c4ef0c5d) (ReplayFast.packedGroup 6 0x2d92921c1b324851b7e0aa81a713ee48d450f8a1b1346480c0bd84df143a283450a834b09fa00d407480530dbe1c84925c56d0a412dd65ba8a16a4930fd45be49c1938206cc4dc508f804a423a923cb49035e2caa922cb4f24870e045a54b7b97020d2c5bd4b7596ea06cc5a45241a47e28945af81ab16a548fe0d38088a47b069c91b8089246948ee1308cf8a47309bc7ef5237a46e06e40d98b42a46f2d3c0d58b5aa46b284450f81ad141d1c0e02682c307a6145418487270e7a1bcc2a6d1c31c310c0e2a6830288c31c0c3e386ff0ea2163c230523399e23842918c45507ae3eac7a9522f88b6192c7b9522d881603ba915c64b08be39d433c8672a453194c14d5227a1761b847724ed78b2a3b5a5ddcbbb044548968b38308a4471a047844daf8bfe36ba3a4c7490d2548860108063243f002c042521d81fe3d341b38bc8916f19c473b8513116d486e324864519d115362a68390a25f1bcc8974f1388b6191c73486770c46184c8ae8f12a433116c33b521789d619ba90ac4cb09fe47e2909c45b06dd443627b910ca42318f435c520f8df2178a11dc251047546d6325845f1cea19cc27491b49a0b017c682520d841e080245bcf4d1e2202d402488b699df34c42ac8cee844f145c113406f80de0212905c24d18f948261f78246a2f7063407f515381be0a6c083810320c300ec83051459b96451262ec54b18b9420e25490828f4b03743d24b9383662e4a7f4c4cb22a53f9e06f82f29abb036c8bd46678a2e0b143334bc78ac2411c3614ba58a8e15143258d5c972f2e5c7f48fe717f12e5e5d28bc7035a2e5a903c45109461402902cc87179605645f84c858bb21be25dcccb10cba32aa584cb0917723212901c1891c09461617886531aee33e43624fbb878e0d5619083548af315e47dd471d979213a483e42c988be3dca11dc2c90e3a08ea26dc01509b60d2c1fa8323230a148a5cac1cf1729006e27081bb003548062c783c10cfa3b343c486b38e96370c75884110d6547fe3258296a3fb037c14b51fb9bd636f28fcc6370ce93ea67d487b8a3ef033458a50a988ae128416690a90c3e47a428045a789fe169c2668544a3eb117c06f864b094a3ed408c8f7f1b6e1b445e48eab1aa211d41ad84e91fb20a640c28546a3e70b3c8674bf39316052c5f94db58cfa36d27a2c57d1e893bae2218eeaa2c73d74183474f8582458a08bc74f0eaa1cdc38181169fbb08547ee500185864002782c047029d1be66c786851e810d9639183650df2370c2058f04a35316448d445018d5219c433985011d0536e61548db8a3e332b45e581b1183547be17391a91d0947b63d6916ea3d7127c3d69100a3d3188c8f3c4e70ce1479632386c8a1bf437c2038df3089e3c92306cad116ee09745b444e389c61832368c459098518361fa8d450da21832304c3f51a8a1b4430451e3834e06728f0c5df1ac9477e4fb80bb14254776005800700c94736005800700c108ee2f6823a9eb309fc8e64e31a0623d7c1b540ed855203b270cc4491c3136de08c8e308d5f040c7ac80fe8c170b9c85d8db68177029c1fa85ed01761abc3054b07960e09641298c6e960f2c3c1268b068173029c05c51db84a62d9a8eccbcb162a094c63a51d793ae0d2c652426b84d633628eac3730759024e006800f01250436055810ca3a70b3c35351d183ca1ab434181a48f4318043d051cf9776028a8e6c70d0db20514263823a82c731345f9816302c2055c65a89d9179e472e01291c989da04fa8e3c3f107da033a76dc6a31db547162f982429c83128c81c8e410d494436139910c97af01dc0d24a2f97ae28ba8e1c40d08260d4a725c4531c95470622184b4a37f1d2c6e184609f130bc432984511f1108060a18200a32f192432284d71b12465a842cc57191a05a45e946318c6e421431851bd84c207144758247001e21fa8ddc1c5033946be0b6801a977b2e8c5de816317192b7e56f825717812f5e8d78bd7036a29b28d7c1bb036e294a517cbc7145e2f5a84bcd6b1ed141be33f8de88ac315840cf4f4585a2425a259c495079612ca783cb1f192a09645ed4e1d815603226edc3ed07de18da476c05f1b590b7616e8dda8d970f2c7a28f848d77194c365446187260e442088f06822f11a408b44158b2a0b94109906e872b0efc7f68769235e1182089c1150226104c20a846d08de0e5470e86ba91d7002400381c50342135412348e991d623a41e988eca30f191c7a540e381c60a5a8bfc53b1ce9457629b852f1b953e7608a8113081a45fa111c2231f3940de37f90370ea210241c94461896612d4230915ca1f3125c2594f2f9a521d2c74f82db0d9216347974f758872461a6a1c56321f135061438d411a8606927b6c44b1ee928de2518f6c88cf092c51b43b18776119a1c6c3b107190d5621d83548e770ec439d45c98b1a17228dcc52f0cdd46c622891b0a36f09a48dac5f30c6d46ce3b490bb85de42ea8d8c61d1b09469e04a8abea17734a485d91a6a2bb10348ae51af88ca12ca8aed15d072146b61ea91a39c46468a8d5c18304712fa61e88be88a4f02dc2934eed8dde3bb28d4cd291b861adc35c846f211937c66e18df099fb13dc31b436585ce1c8c3948df51b8637ac1b28cfca34f370c69482ef19fa3e62517c1b9145d46963248676a3471da42594dd59f0a375425951a1805e)))) (q (q (ReplayFast.packedGroup 6 0x1cce8138fde8e633874003810c8e3311240268f1c89eb0da490984f51f411c4e39990968df33af46a690910dbf00c46cc46db830a416236cc0df0d9f354414c426b8be609aa365c0df2235190632485290ced182613788c28bdb192432285ec8c0f10cc673805f0aba341a2f6c5eb1efa17a22d7c0d70efd006625183ed182e18743b886711ada13ac018842b0c92191470e84d71d0600622a8c0231e2d148e25184510c3a382228ec4950d95138e178829a89bf114433b4393809a0ccc1dd80a51cda0e4a26dc64708b6457433b44c797da05b45ef44c58c8e47947c586c48863191c37c8bc8882f1e4433743eb86421cea1c8c4a9047a052c2438f4086f300c419442239d3e1b841114323888a08ee06b919a83ef035c3bf87191f3102ee1ec8f52814f12647dd406ba26217aa029c4a30cfe3a5a00fc3dd1d79006669986a4802b139c2e8858280070e9c2d7400180d62ccc0018b7d0dbe00040d68b5f0066069c27c814104c21e040aa92390dee06cc847818902f602244d18a15143a288c4fb8a13141a09fc32e80e9014e08ea009c0e9002a014a001c06b1666000c00081b3034e004c0448a1c8027007c00c86df09be00040d981ad0ace069c27686f7017648d450a89f7240603a4125826f04c2004c51140bb834e13b437b801909be00ac8358f8124720624125826116ae2b2c5ae8b5501d215bc05d401f800600040d981ad034e131400f89bb1346421c4df401f834e419491f8a1c80071b7c00081b3035a01ac0d380030696007c0fb8a0b00520c8a0fbc1f7011228420fbc26d03ed0cd62298dec803f000c1a583450dbe00040d981ad00d6007c56289b1159e27dc5658187004a2e5488c806700ca1abc1308ad71e9a00ec06e845f159a1974563829902ce09fc455401f80d6007c599428d9e9a2f2200fc00306961b7c00081b30ace069c00f923d03ef2e5404489a2803f000c1a583450dbe00040d981ad034e09bc00f8b5d1386288c0c38025151d007e36f82610496007c001834b068a137c00081b30db248fc4d1818700ce039c009c56f23bd000e36f8001036606b403581a70006004c5928a11005634f491c824b04da2d7456581f716ad004e00186df000213140d981a7002600ac69e8e5b049609b47718a9715122a4c0fbc65d0861004e0098a19061a08ca009c1f703f62834510894313cd000e00081b300d6069c001801300320a3450583239dc62a2a146c28d0366061c1bc428d836606b41c889ba80071b7c00081b3035a01ac0d38323098e13f419a8b2514222cdc015817d24722d5c4dd8b5d0006092c12e82511f022b2c5aa84cf015a336414680cf0192114c0834335864613f426386df000206cc03581a707d6105c262817b167628340159239167e000c125825d04a23e045638b39099e02b466c80cf1e660322191c1550dbe137c00081b3035a01ac0d38323164a28441c8802b06f248e45ab8b5d0cba136c2918acb0ef609b45c04323864600040d981a7098a05ec5068335151913160358b32882f0fac4db817b13690fae0c0818716410e460d38b2514222a440128ee28647055400081b30aa206b403581f906460de45af818716650de60d389b5134626ac19ac02b1dc50c8e26f8035098a1de43bd877d0e1a132439886dd028a0fac1bd832300a6035c320856d06f210fc05186e10dca1d2c1c88335082d131626f924a8863007c26f86cf09c6182439a856b098e1df428e40038cba137c0bc856f0ada181c38984c480032d1c0008b4b09be1fc41a2806b1646159c0d386db00062d4436f85ed027204ec017802509da2b244dc8431169a09740bc80e90fc91b7e2b381a701122dd2001c1a7000613dc2f6813d00562dd236dcb4902aa00045a584df0fe20d140358b230ace069c2f686d90006480c5ca817b16a22d344dc8b350cba13f4922852309b6283c3bd8ac900562e0236cc56724791b3e00f8d448bdb1b3c136801f159100063f8834500d62c8c0d384f900661e040a0815504962d1c36d89b920ca423c0be8b4d16862cd426c85c109fa14845a487792472098438686d916a22d142f680008db72d1c0358b230066069c3c085670db62cd40bd92370dbe48d236dc06b164600cc0d384f90282092c3c081550fe20d1401a8ad51592005407480530db62cf45a2826116912cf60538f5895ab01ac59181a709f21bdc5a447f180d62c8c5bd8b6500d62c8c56a8189169a05ec59a84fd167a13640aa8567169226e41a58019168e069c367800316a21fc432e802f0102148c507877b17031cc45c046cf84da09bc5648b510d9e351256ac06b1646069c3c08b4b1a122d348358ad49a1301ac59181a71a1200bc09c826d1691342659e89b900d62c8c0d3878116960d2c00c8b651592342456a47f1959226e45a380ff01d209743f846cf84de2d441fa86ce9a131e045a584df0056396c09c8b5107ea35145a486cf84c22d143678b46970300641a5832307e6033c0078d6896f71bb45a54b65834e01ac5918567246e48d401586de967b159c91e806b1646069c012908f030e13e45a58a8f15ab0e045074a8fa3ba020a4e0c1831c1d1b7e7718a8e80d706c45a94003834e230c7f084f71fbe3e040aa80130066009436f92371382480c0bd9243169e2b545bd8b8121de2cf403584fd006a014c36d870d00060514053827b1a12) (q (ReplayFast.packedGroup 6 0x135a20bc45f0c8e1a14343867f090e12a488380f701e235146388c83152e0a7c128824d193a2f148868fe109ee3cec8c3863709ae325c46984171ad6326c0ca85b303a632621f9cd090cfe0bf416a848d07e618146d3448d8cfe0bf416a8c87091a378c15a87fa891b378c33f82fd05aa1a1423c8c87053e0acc42388891026194c06f8d3d220e0a642468de102f6311a6f1c67f05fa0b5415b8c869b6b02dc3ed4daf889a355a6d3c6331961351606f9107052d34f62298d569a673cec69c46cd8d9a2fc2690cd3909ee18c267bc02f2391123634382ff091a32bc0f98cf71835123635f8c9e882f1144323848d08f212a428484169a2b19fc8a64d098cfe216a218c6850d0e121c25480df08be39d426d84311e763f649154cf7834a01dc55c499587e248224c7d08d1d9d0df61be898f132933ae2128427052d339e0e58d5a999b0d84773479d827a001c3ce4cc987da3cda639c007034931160d39046987b0fbc7c346c1832205dc451437d86fa1b02608c3ef1ef92fee0be905c97f30fbc1f68425083213dc13785218cee18d227ec3ed07e245c20aec4dd02ba13f42904bf78bae40125f6c5530b51229e32e88a697c30fbc1f88263048d2e7601083f100da3efa47bc92101d223da20dc419083527ee0d381ad148a1bdc4fd4a53988a294c0d98bf894872fdc52181ab1821292e5fb8c3e946b28d40da81b903562e7251aca27146a06a45254a27835a06dc5134945836a06e44a24bdf845a44140c94b1384b6482a4c7c381131d264615f88a68d830dfc4c8439d826e07aa03ac31117820c4417983110236025403a812108b20e7471980df152e1af2194c43b1c510be621786c1074901d6838807521660c4404a811b02422cfc8958ebd047223b41948b1305f22f22589cb1317be0f4c65f8cc90a2a0c844444bdf90f221c41e68569199a434c43b85ff199d2c4e5898874978f0f1c8614b13878e430c4434b0988ee0e92570cae114f232fc1bf8cc095c32b84666837d15052b861bd838114f9257603b808e8e7f0c246bc86b68d7b0bcc23882f689172c244ae8ae104b62c4a03ac095062201d409083a1a2560bda1ccc00d001e023a03ac31105e60bdc090807508322f7a03ac095062242cc6aa8239031a2f1c1cc812117820bcc253811b1fce116414c84351d1e02b4021826319f201d4067849f091d0e6618882f7012a11dc242848b06ea0e840478121007e010c39f86bd073212ea5e3c3110236048422c82390312063411b8d55012a0bcc17b8fe71d1e194c14c8d5121462f1c5efc475090e11c471984ba978f194c25390831d2a3f640218543011e01b403b81ea978333dc1794bbd894231ca17cc64b0c8e0be2065c0ad019512d625a849723112eee0eb8236864f0c9c7b0921697533dbc7a1478d8bfe1e3204cc06d073e02625d3c0f7243e3bea5ccc5db20090d961738364971f085c7694b8d80ee445a5c5c0df24512e0622691ea96f7194c5e3471d8c8e1c725bac1b5235d21fe475887e802b154c00a48eb84c223aa5b2c4a11f9d1606345858080f701ec89c4b5d8456432251bc453146d0a0625582808f4f11043d347e9a2d61fa25aac4a11ff517362e68a6312e52d4632485051791137e26584d30c9214c426f8636969b2eec6f148438452210c184846513731ca46f58fc4816309940588d2c898f2efc0dc8a2c82ef05dc4dc8bbd02be059c5d4417782ee131c0b4817117c105de5c68b8b02ee2e3a4dcc15702ba26e20adc9cf02b62f0a503c13b027213347e849ff9402281c12889fe825313840944b4b94fa33340dd8bd29693200c0a1882a968f0b946da4b4585de3b825a1c12d1e692cfe25084c11e16116408d4b3d883e3aca230c3c108c112be1d98495081610442578f311d6128561758a14967717fc08c8b88967311748414b3797b22a0c0d78c2895c7306c62381ad19592b7e255811e95bb116c7b94a4795c62b74128825515bd1b665238ba7173206ac51846cb88be192c6e886cb0db2361259ac17502ca2f8a207c0d5081d2c9621f8da6880b18942024b23888636ba590c2cb1c6d1016229840495c72b74571824f04a62f0256ac18b23952a5e243848108691c1e23984751fb115c62a784e10ae21c1c0944a47948e06d40d78bfa948f29540d48a46951f473c2574609839e1822546c4a31bd91c6606a8718951715ec8654a8989ee46da084c5f3238a0424070487f838a098443f4a7799ae078a511c06d203240521a8c3331fee0d42510c2db1dd5287672c840b1d9d286629e85e4942b11148044a1398ee2c2a508c16917c5283e0c78fb9032d28360a98d209417163c35949f7842a1f92077c0d7009a1124154912f01dd279e31f82ab0452384c68a9194938738cc54c49bf8cfe33aa4ddc4571cf526e60ac8c3c8c2f185c91149b799e242c24dac11b1b2926961e989a49363115c4d5c64b1e9126961728fdc9347001c0a048c185e2194c26d86c4880b031420248ab88ae3d22413c3c105ce11862c7846102251dfe3bf88c08fe310f42ff913a8fcb38bc35b477f9f961dfc2d884a10b0e3a74413477f9e52208a20ac63d08291dee78683710b1e3c0239bc9a51dce29da1d8c3b10e6e11a408746f98df219c227ac4571c420f7429d8dc9093e19c421784f48e770eec19980d51e4238621bcc3791dce03fa39ac3bb1e39) (ReplayFast.packedGroup 6 0x241452a89071e0107c63cb82cf128e07c44638d47185206dc5cf48c7835206b45ec41f1928e1e5c57a81f1059e356c34f86a3059a253c4a88c2b119e437c579907518460fd446349478f2e0b3c7158adb1ab624f60d481b514991e5e3cb82cd061e0c4c4bb90448f2f24f41898a13032e0c4c4a3897712c20b3c4b187971451284e189894712ee36845098bff03f631923cbc7971cc928a678a8bae9427154c2e88d5292ef251c34d86a306260b3c67749478626318c189894714e23b9a4a9ca5712a606ec5c94953945206c451f4947928e0c4c5d78bff0362384a4a3c2cf1a8d23fe4a3895311fd25b60db8c7721ca284a460cb0711822b924abc1b714ba0934532495392a606dc4b6824d12ed254e4ab824d12a5251e8348af7128e06e449b4af7849a06ec4b64af5859e206c74b8313059a3b9457a825904ba2ebc56d8af717b52bd6167881b1d2e39e4189830f15ea35441778bce95ef020c696493d927a201a57acaff161e2b9434f81b7163924f6166893d10592b6e18982cf1e0e38ac4a4894b1e0124f6167893d0436206a49ec313059e24f40938bae946317ec6c2425394622b6c57b825318592b6e12c824d15e928c65d18dcd15b5020e0078009010524f64518baf08ce310c71b8d51197924ee187893d12760c4c1678a310db23c045e64f1597fe06bc52c4cef92c2258c6774a718376296252aca7114a92c060038b009e1b01c46b44f0794722ebc0d58b9e919f1a6c16788ce9dcb0c4c16789791786310c4bd81a91dca3054780c6a31dfb1a6c6774ef981ee3bde01180c8997b096c0b48c66979f322c5e78cbc92ab06e44aa4e49932a39225dfc1b9177d2c3e7838b0f04b609745724b0f961e097c5e14bcf84b62f3a756cead03412f360da81b917993ac67588c3a9dcf0c4c5d74ee5992606dc5e14ee389ee3e02770c08d03393b4e7f08aec9d63312c1288c309d2f0b3441682cf10360c4c167820908cd39e66d0885c9cdb009409c4e67a026278272dc45f1b093926058848e9c6f2bfc233825904ba2ebc6958c669c5f080c05089f094e329c40db8a309c57080c3fa81b7036a2a0a714c4cb1ded386675e849f089a0fb425287ad00c61d741b083fd095a38747f84e13970a0c4c6314e0f9bda0b2c18c4b8b85e22e2a6ffc64724312cf659e8e7e9a13040c06d824896ef0f547cd8cde96d343548ab40e38526142c0714b6387aa173a099c00f02652d863218b2b8cfa036477e460d95a218346ff8d5116c518363068ad196d22d841268251049e2ddc595910d15a12dae85d85910f12172a5b1cb691656096456840e3829a053c32980e2965b2cb45b5824d16c51836707860d1a5a00246844e0f805e441c267813e9c1308ac4034df382123afa6f6c64702121b126f1c0dd23152ff612191c50bea39da5d5c12101fd295e51a8bab17fa06bc52b4de1860e1c8c3948a1d9b8637ac50e4dab94be2edc0d78c0c9b4f09341288bda8197033406582769b430c3c0454d9ba46e48d261ac2e305d223325d6cd9b1b4230d41268bac9b43096c1288ba09b3731045d1825518593516212855b1bf534f678f82310bda19da699d0911b423532690c3db1d91345622f8e789a1309a486b45f98c1e17e250fc001143e2d3c0d78b2e99f313b40c48546984b10d401f808e97a3309453d81af17a11d2627981dd0ded0e1e236846f0e920e1a66dcf5f13ad32763168df29933348c5bf4c7b979e093463d4c838d0a1a1c6ec90169567001478a48c19786093c5db46f1a21a3482377c147053512b60038ef88547037c389829c821f3d6c7b341099a12043c08482a3105a1f4442a86ef10ae1bc425688c1107512b64168d090212043c3e882a310aa1bbc42b86f110b21804342867f0cf6121c23c865305e2037c6bb8cf9220e00340078d3d0c6612b4427845d1d2a44d4048880705762aca256c601092e36ac25648c190b2180424b863f054a0f546bf46f18d0a1a1c662871d1e761314403905f05e220ec0a182a117dd1bbe34286ef10b2363c66246ef8dde20ec8be858d0b420e5442846ef888618048968f568a4f320c8be42a38212043c23c8db70fa1043e084882d021e149c42a82a310761b961788694854711e422b84bb075e035432382a31f0a1bf437f86f30ea21b9470c8c9d109e215c56e8ee50096201a293cd09092e043c416852710763eb442984510c8e1a1434384db0cee213c79d8d8f100e215c1e78cda8a4f043c4168d0911823e2442788530c0a0f44293410f905a326442a8d09021e216442982bd1b35043e42c84790cfe1a146d780b5057a112c73386f11b521bbc69480d51a12180433d810f08ca1a4264ec4791c4244ac4278c9b9dd22142084c1091099218e05b8862993320b468488590c0219ec715448d891a361264bd15f0bca13ae27584e91bd9320e5c591851aee0c6c0568c71a0a603fa5e2c00900c926e64dc8de68d2739243494b1185e6327a084c10910590fce08f8b78821319fc17e82d505c634541f98109023518c63238457214612362748676886331d46438417849e2c52084c647090e12a422f8109082e03c473b8bc91fb213a46e544178d0a1afc21882430c8e1a1c33f847920fa2f2427486311a664762084c4171622042464e825d190504263428687090e12a422f8c8304b2093c5e28c7109ee090c08480df1ad6))) (q (q (ReplayFast.packedGroup 6 0x15bc5414df985da37e26e2c3ed1b891b6e06f864b1eaa46d436d48cb8c3a03321dac01923ed0e0e2c88595119508461da8382840308441004e878b2a0edc8554e7982321b2c8fa4d3b9a762ab2732c11916f11bbe32a86ee8d9b32bc3668ab89caf04842c04e37824238e2701cf6b03d936fe343847908a603146df49b7936e3bc253ec39b0b511ea665f8f5114f9198e3148e810d49089611282c10f52198a2a8c55117012d3602787e687a30f445a64ba780422e9a3f5c2fd0fd5289e0dc8a26891b192c24644e38ca6138a6fbc2f11aed07260e48f0c8bf319142fc4df184d243825bac4dd16e9379e0168d9897e73d0c2cc859d1b1126364c68bf29bab187490347f189361fc26aec42d1ab9058e0aa81628e0708a4381471987761c626e6c49f089a07b40f280710e013716039870089d713ac88e4415858610526e0c26304ca35326dfcc9d09ad36e6253865522ed1bee6f890a68c2b185451b45338c8e14cc31286110c8e042437d47919d062d52398c7310f21369e3238457180e2ef2421c24f16cd19be30f85288c430b7c421453388a21884299866e880b18946c084049b4304dc0f34a6d85c229b23f2c58d0fc9363e2fd8db0880b189406284051e720d8c3384d798b423d0216ec2a91f6235e416e4d858c9635b210cc2bf043134d61f6915f1a6935be228861d1cd1354e3258d6e9a7b370c7674cef8afa2d54116902a99130b8c6444cbd88ba3f1a65bc6490c8a2a2a64ac53d0c0d32261039162841b0afc1064c838e5632061728de698f3192c8fe4c7798de0a62638c5410c0e0b22574c2a915d106160c2829898df10d46b58f048cf319cc33c8676931f34a46e1898e93ef1644172867d13ed31962c882e513ed312e21c8c39842a458a17fcc9f05fe321a617c09d13ad30b675985771c49308e01091dd0109218e0f2886303d1307e00680db1ed130660f2911f03d114a633885290a66363c6e58f0891c7301c250861b0d4923866e58f4091bf3dbc04a43c988ae3d1a076c2a901da1bcc3938e5687730f2447183c911be0f241dc88e08d2708542b4869281df0b840774b5b85de2d6a609c11b1f95302e08d8580980b046418c4c018c9e0a5a5fac51722f11e0e011878300c92f6e0968b21020f40b40f240dd81ba041a5e7d1b309652bf67bb87ae8a4f037c32982f109c635dc871852706362bf418c477b879a1dea5b5c21716d52f36002921e97870f5c2614bb7845e37cc16590cc9767191c5d8cc070aa92e8e85f83e4974308ec7d385ae97271ebc5b6cdc31da12d6e4db8ec08ca3320c32846db85321b6c73a4b4f988e0c4464f4b31a08e2cbe2b08f40962f47a42c14417990e2c5420b825d1a5a32c2589c3d51ba92bf61318c708d9739d429e845f0c821b2a57cc22f198d2bde6e290f895eb04247a04a4585e2117c7c78dec8347068c6b18a4495e3050c1578bee8bdb17b433844338866108429e867495d30b84222830515d236e2576c2ef23512bae701867695d3118c7ae4adb8a7a34f2539c591042a47ba206c40d1b0e3e62536cdc105523a1a52dc1ed03c6457c87b429185963ffa147c28f05221c4a3a1d0271e451ace24f844d1eca13ac699458f8cfa36fc6fb87be8707163c33e849d0ad20dc435987430f5e0e0a52bc44d1eb6457c6994863805647223e9c8630fa526464eb8bcb02e632aa464cd890d4d1fae3f587f282ef055c0bb47eb8fd20ad415987ea8fe71fa43f9899111912956041903c8caf17bc32b48a9915228ac0db8b129153093412888a894a7294c6378bb704b63202515ca2b174206e45d94417882e31d2529cda71786095464a4a13a1b63f7c353415f82be311a0b4c47708f601f20afca131835055e0af816920c62844621815717dd28460ac8a1082bf2f0c5d7817502be271c8318b90949705a45e18baf02ea271a0b4ca4b139e05a44e54a4b82de3dc2522cc1b224e311a2c5c3a50b1634c41d3432989320ca2521c4a30d0218543544a3f97de07bc60a4a3598722be41278c2e8bcf403c2f34a13835629ba502c489181e3a0a501ca53140628140d58a6c940b3064501c1b9035a29124fec25d166103ee22f86411b12465c73b40f381f6471c07949a3801a0014067497788be361406f8dd11aa247fa4a9cc2d176206dc635494780022db2399c4530e6524ee88a829b015a3d320d4c001127606a45ad493b80022d3a0d4c1a9165d241e51a89528e67128c75d8733151907c6167881b03e239e2203c4a3080d231e0dc8bf4917722ec5758c1304ae300245dc8bb15e2093c60548bb84ba094457441f18db20bbc0f8479784ba29a237bc6f7035606cc57e46f793fa06b450241f183e20c4c18782cf059a241437b89070f2e22ec4638c8b12ee093c7718a5a8def2414189830f1a561bdc4bb89a31276251a4d1c9a3191525de4828c8b12ee268e60f825d15d925de49d88c68def1bdc2679106928f06ac0d98afb0e92312249dc93b035630ec12e8c4a9277322c12e8c4b14e606b47eb8cb6920f322c6028251049e3b4c60f4905833e067426689a2919f290c52548bb9fc21d2475881ad1175231e57d8a03035a3f5c58b48bb98f232241288cb68f2f06ac0d98eb10d3e312236cc2cd105907c616782cd15ea22ec3cb81f1118e24ec0da86d8918f0c4c18782cf059a351c82246d983e20c4c18782cf0db2) (ReplayFast.packedGroup 6 0x43e3438dcb202e051c1794099883a107c2888f8280c300e4030408780ca019c22f87a4806b26044be83f5124100ce1a283e2804f028455b401b8426219a00bc3670131004e0098ca90796043a009c027188e0ed400b801b004a004c2798c47006a3b9c09e8033195d00d600d8013188e043c25581c716e900ce0be8bc08053077c044401b988e0ed45e58c47002e004c08784ab010e29bc00d834506ce32ac26e816c8037043c00b8013010e311c60185d3195e2ae40f98b8d1835005e4eb80291952005c04e8a6e802f005c00d80128053005c013ce230025006e0ec8088802f275c6238017013629ba00bcc470026043c6b183b4802732b400b8a6f00260dfc6544013802e29bc656801300362f2c7fe815c8037043c0148013002e29bc656836109563b9465583e70b62176c657817109f6153c0dd84d900360e04382870b194a1b5439080271d961dcc28f8cb10bfa1322009cab913ae07d4655801302f2321a009c029021e12ac5cc8caf03ea32ac27d8cad09b20b1c1a2816b13ae005c5378c2f0ef21df438686dd0702329427c80330336069c0a0813d02f62fc46438035028a004c13f8b1504ce31d20cdc2c703ea00a408784ab173232bc0b58cab195a13641a28c2f0ef21c3c014819b114605ec5bc8bf100ea07f20cdc029002e29bc65681bd0336306a163c029002e29bc656810f09560e2c1f341f593ae00a400b8a6f195a043c2f08e8d06be05720b5c01714de275c0148cad021e05ac1c58e8c82d7005c5378cad0b2e05761c08ca48133175c5b64029988e0ed401489d7002e29bc656810f09560e041b08ab9194a0f9c1f08363205100a63b08017802e32b40878dbb0112074425589d7079632a47488ab90112069c0e88bcb02521c2c39084e10382306c8188b99194a32bc4c881f907ce2fc41a28d55185e32aa00bcdbb002e00ac66d8084802f275c6568c47179606dc0b581290e161c8408784ab011207940388085005200b458a8ca506f632a400b8caf03ea32ac2e091d702ba2fc404c8ab883eb2fdc55c401793ae06dc0b581290e161c84384871f0dd613840fa8bf11572005c65591d7185d005e0b580171ac209ec643825901d20b1c05c82ff1a8231d2043cc470042021c25581cd16e93b9e2e98e889ac7311c2558ab91dce32bc0f98d63183505c60b88c86810f336c0434ee58bc20d9c1f34e9197963a444eb4c2f8b6641024c8c5b10bc2176c6558caf069641022cbc9d70b2e2f2c0dd8345021e12ac6178ca906be32ac4c88ab9173232bc2d9901096eb306c55c8ee71dc9074e27981d3211d05b65ba816d0e161c848218ab9195e3b9e2e990049c47043c2558ab9173235245bc8caf183601d47114e9182de321a601ca6f188e043c255809f07ce32a25b6c4ff03163a423b0ca6f0b2f026c623438b8b62275c08784ab013a32a42f085db195e165c1c583e08b2f153c65584fb09b2275c0878381194a1bb45e58991037604a42b890110e0a1c2c60187610e421da42cb8b6d0a3d3a3625583e7013a32a2278c4f11e49399610b888e86c30dfc1c08ca906c23292711c1fb193d202e3e4804d101536ee7af8ab883fb07f464f4cdb80da2ae2609c6431b752f0e1cf8d0e876b0ed46544b4d969a1f525e0c1f517e126fe426885d05c220ea4dad16d1099142625090d087e711545e1410f821e0fcc42a8ee722562f021f9c10f10aa14241f98c468a1308bc0448da514dd0fce1da8ca907b62f021dac09f0142336a087c10f0a120ed41f98ee70942304c4da84a1137e32ac42b88590a2a213a366ce8d0fbd11862bb8d88876b142408786cd10aa399422b90a10fa211844dd91b10c963ed442985fb190e19dc1da8513016e03a44eb80a706ce20ba230c4a108c21d7442e883b109e42a47118449009a3bb4416446188c22172732c10f10aa1b34732885d10ae216442783cd042e43ea732c4a10eba2f0604a8ab8910b226c2c9888497630c8443d446190ae20ec42882ed08c12d3e177885c962306bc53746cd821e260c4c2867f10aa12848688a7d1836022c16d8ea716f22d3c0f781f30d9929f62ac8d43115b02340d2450994fa3b9c53e810f0cfe215422c84a11e161aac4c18b1108e2420c28488ac962330d45884a7d821e15564628854821f15540878e6510a91556087885516f2215c42d8ee70ad232b45d890f508b2260c1e68ca9096e155464f8c352106438c456c55314f915562b48cad17821554277915f196222b41148c4700ea2ae2456c8690bfe214a087cf05115a215442d88570fa215a46568bb11e1a21640878f1510760ac46434f1585e22f7464382c5100d043e42c810f10593c362c38ef119593c165bc884d115a047c78287d09e1312743494f0590ae035478282c310b615a424e82e322453c1642d8569195a21645d8c64708ae2ec2456c8ad1dcf21348b68ee69e0312748ce4ee785ee327a456cee7195a2de44568c47042e215a456d0f50b0e080c873822b169e321c5e588ad02de481482e89d699b72ae466d8a6e9de33bc4411856f11313bc62b6881a9dcf42b442d47999a861e62772c1f3195d342e137826d11491ab60d386ad1a162e5a769c0211e552c9633e8b24977f06d45df4ecf834e1b6416c4ec19cda04e401780fe94f32d3c5bc437986f229e2396c72d0f193ac61268a4e91df15b42b788ee9d2f)) (q (ReplayFast.packedGroup 6 0x84442740d786a233fc4298211070e035c06a83eb009a03ac41643eb964a20ba06bc0d706970d2c031835119fe214c6ca821105961ffc0448746870f018c1a888ac81af0d2c031835119fe214c10884571a42035406b840f10de013419080eb10620b2c3ff8089103e020450d40d780c608441a88cff10a634840738d9507d61cb406b4351869604643e88351070e0fce1e6856916d50e1e42b835106960464108806308ae03541c3840f07e63af41ed885087e7115c42987ff089201341e3832101d620c41ed8adb07e5112622b886f105e0f6c0758adb0d99103e06a849d0cfa0edc2078469109e112432d83330c763bd21c3c3510696084403182cb0df2022440d885301020e1c42883db109e01341e383210e6d0e1e040856f093a19f41db8387081d0fce03389da87d7018c1a5887908920b2c37c80891036214c04083ea8423084403184570d661a2c33e88bf1d9233fc1f983af0dbe1dcc3d78dc314161f5c70588ef0db62102477d21d04e219c433983671e2122fe108834b02321f42359c21100c61acc456cd9510b51ace1a5811903e21f821f4c0890b0e43f440d421180c6084476483af07e6365442d867d0dbe1dcc3d78a0b10a1084603186b304221d7491883e907ae0d4436f83cd1d450fa63758bbc84230d441f486df0422214236fc6b310ad0fa61a8834b03e21acc42983e9059622b21f4c0890b0e1dec40d43518dbe0d2a06bc3e90fc2222c43c8849110610fc06b804d0c860d42456cb25105920763668b4c8e8f161c778874710f21dec40e48a39a7e44fc2f5488d894212944c58a75189a06e40d58cb91dfa3082410c2bf100d0fde1fb87cc901b1f8c1b1804b245e205a401c0b50ee21f4a3ffcf611a7e19c21fbc49d07ed1eb61e383b710dd1be631286f88f4b22fc2c388ef22651dee0408e968e5b33fc0738f291362019c396804b13891cb64018815164a2032366c0e70096202a359c4f500c510ee33e885a86bf3f341af43f7864210ec3028fd307ed15b60408a2480c721641a5806319fe07c484e856d0e5a127c75e877b0f4a0f6c52b88570d6615a466986cd19251e963e888510762213a3bdc3dd07ae215c42e877b10a11dfe3e5881f07622072396ccff0dbf07c442d456d8696018c67f81f11d7a0b2c0448da50f460f741ed8a690ada2a1c1389101000a001c04889f48adb3af42fd865d2122353436f8a7e86f32b649248b8880c721641a58063118a15b4319885316760de22b6c34b00c636dc248885306f20b2c04485ff023223143cd87a50e5a1dfa1bcc34b00c6046442988c506f218cc80643798596022440d8081023223143d18f2911160de2031c34b00c60b3416784a103e239fc31c80cd0112206c4298fcb086e0ebc36c80810c060e163d687d506420e241c2856d0fae2d943ee47ad8db20af405b8a0080c7214c03187a50c6622842ff80cd0fc6223458f47a586960b2c4508089105217fc3cd43eb90f2222c02683c707d61cdc1ed888280c7214c31e834b09321eb43d2867d0bfe018a3d6c2cb0112216c2ff879b10351e9641b8e2d0fc11e6e040879a8f47161c7788a828f3b03dc8f6434b869621323cdc56f150e2a0c8768d5e86970d2c42e477d8bfe367239dc64b0e73037c14c47358ca63a3c79780490e72470c39a410f904e214204cc10f01311c6622b86768cb7377c38c43b186660eec22580d50e761c64750865b07610d660408820844b19642c080f501ee1a4c329822510a612941fe8b8106b21e6a112c5ff044a201c77984eb80be213a031cb930d2100e63d683ed00ce018c795803909d51de62238e4481cb20dc072889c8d9b1b3428a82bd105d03961528848807f00fc07242ed85da20ea1afd091032e063c1af85051a4d1c9657e919c8d2721648ad883a8a1b1a2c17e86530ef2143422c80df1d1e02d4062869305b6006c18387250a4a21648aa88528a1b0bf428687de8ef3039c17e8c0b10b11a4e131829682231274171869308de04423b9c5691e010f061e08e9e8ec308dc920472d8e5a35ca1f5c49907d51c8604f89a08b2f02744f4450d98161f821a5d0bb0e4632021a3c3470695137e82e850d007622e42cb84de82d73d2c6e4816a8d7f0d7479f454f883a10bc603424189521afc2a740af815e09021a5cca713a60d2c650470f93d61c3c551471f80163eda0e3c1c709ce14f43ce470f813e2ada386cadd00c51c2629e853b00c91c161d282f9067a3e0a375c4ef23cd1b769238a168aff15fc6164611837629ba2fec1a70465178e0bf84ed008a419a2d8c5ef2181009e0138aa2808b141445c80470089165e73a8b5102a5147e2eb851e8a9f123c03c85ac8a3f13fc5e14511804a435a043c66b0cda3a4c04344fb87c2178a022c045174913e61b3806689bf19dc22d806689bb414c8be905a89b313b4397434d91ee25ba1a3c34719460d344e84347868e0d244ea44c98fd21fac15c87fe87eb158436343b58abe3c9a1c5cdfb15b90dfe86b8c7318310d8e3f1804d10f50d8607e80f50869006e10b801a85ff18446b642c780f622b20fac21303e909fe8c3811c83fb39d408e41f5841e20220efc4ff0a0e19da0dec4d32429066e0d3819e82f7137c338417189fe13b42a44003a01e157c6a18002804f009c4d7416d8322142c3a2416b9da6065a0aec7a30531051621284870d85) (ReplayFast.packedGroup 6 0x191c56e82111e3e19c428985310a72206c3e8885b092636f43b7878f109e215c47083cf0ad6082c2e4422585ae0846165884c8413007442a41e190b6078432c80c1003a395a0f0c659018221320c2cadf0b0105a624a8081151d0306165881b10b62164071801d10aa0304095cb69107503061658df70a4e3afc1328261062611e4725885301120302071c0e3022f0b2c40d40eb86262e22071c7d110b6007408e80d510aa21648ab876d0de6338440380e310ae08c41048b5e81c7455c3b7878f0ed636a42b583d50d1e3a648c140b98ad601ae8c4915680c700045c2405b834e0b5a01cc6bd1d850076031803900b602e4035801d0212038c42c84571bda3d045d9830f061a3b24719885710b615a410b8aaa81c7018c02d80b9003a042442c84570c8e37b47a0830f1d92175c33b40b980c6007402d80b90072042440d80e3167e129442c84570c8e37b47a08d9511c6046c179801b1c663f9c73a8e5b0c1e2ea41f182c906b608e448a40e390b212842be8bf30d4902e600e82d480b700e405c805b00d70b3c40d405b803a018c08480b91d7e0b6402d806b01c60a9431f885710b615a424e86010fe20a54429844b213a1f42071c01d105901ae32c88491056234c30087a10ad22014115821718c63d6c633405b803a02e4031912b01c620b431f80950cb2216c42880d90c020edc174805b00d6213a071c1091d7e20ea05cc84d00c6007416a80b901c645a442b822906161c8c69491491075038e59f83af0942042471d847100360b6c2c68e33105a0adc18087231a523fb442883970736038c22c891b2105038e08d84bf2296042c20d40b9909a2cfc3de912b017230d404a82f31d86176c1098aa481731eb40848e3b08e220b416d858d056e21441b88213060501ae2238333022e3ba202dc3dd003e18cc55e4039803a069c02d803905b212840f88d1110b1016e0d38089003a00e416c8ecf03e233fc42986031b4a007446281f119fe03342508fcb1002214c31c83af070900e60d382d3003b018c252801d0072128433f82cd1cfe0b4483b8b3d0832206c10890490ec100e601c8169109a00e400e806300b6115c5d9834a80b7007442d803d8b02216201cc0632256456400ec01d05a2206c1668089007200f411b82f3186a223201ec063059a0b4440d867f09422dec00d823701d6018c33f847116f6206c74484f3145100e600e82d101120b3459f881b00c644ac01c82f3186a025476189ed208e176c2e98c1d154900e616880630cfe194c5bd835108e1007601e8063003a0b2c189830f0112161c01c84571cd2479440d826f03c100e601e801d0596161c044830f0626046402d8063094a01ac1f68ebd089a127c6858dc100720d7c2a580bd02961b0405c8906817b038c8be406b803a00f41658313017a3bc42c38089061e018c429881b10b217fc03580b9a08e0fd2035c90704de3694540401d80b600f412580630236039c22c806b0c8e0f246b88327176639dc31885fb0c260994137827105ae069c42d801d1e821b1439782f31fce0614747401d8d0e08942b48b1d18fe2f64660801d0172139409542258a26221c43a8f3b014e013c408406b8236116402d8063044a01ac24f80c51c961e7464e86191d1e3dbc179903480d700f442d805b04c60be442c803d0236216c031806b0a19098e13182f990ce217c4348ef310a5098e3498856844b00f402d83e31a46469a02dc05b007a05a616580891b4a1e8a05ec3e91131016e031811b00b6191c1e482c90a6e39dc1388de300c6191c73b82650792131445c82f31fce0a6202dc11b08aa00f403184a510b602f43ae8d0124620cdc1eb85a308ea11dc24f90b31c62420c6d1911700be0d8403b823905f238948988da100363bc402d8c4905c621a205ec03d0036025442d8aad177642b4560406b844a215a02dc7a51de2161c3d18cb906b20b7c2ff879b103100f6031803d08ae359a01ec0632256025402d803d05960464189830f011201ac42780bd075e12dc25c81691a16098c3bf882484c7098c36383f5192e1a1c2c4890684c7174c0f0d047120d05a6429881b0ade21642ff8da5071102f675e88a310a6206c32884cd033e0c8455389ef03562a7a01ec0632256025402d811b007a0ebc42d80bd01be018c3298459094a216448d8ab50e260a641328dc104c62b0c2ff865d0cbe21f439a8870807b046c22c80632256025402d84bb017a11e423a845900c644ac252865301be11c484187130b3a0d0c14c803d04c63cfa060c5ff1fdd01ae44e888310f20ec43f0405b80c644ac04a806b02360b5c02d80bd85e630d455d405b9c4211ec23c847507ba115403184a50ca6037c2389083017a166402d833b01820e1c0b481e103aa17aa1c3c1bf19ce17aa060c53f0a5608fc63b405b81be030402d810480d7388423c806307ba1154189830f0d8a1944217853500d50d46168881b00c619fc25091130bb603ae07586a48697216c74e8856842319fc2508e6f083e3acc89e859d0b32185c33140eb84de241a06bc7e31f5a03ac406884a80c72174108806308ae0d447648cff1a2236541d788530922035c1f583870696103c1fb88b70bf60ca43ad87b50ee6215a207c7d510ea1b6c2b4858f107d0d2e1a583eb81ae018c1a88cff10a63b241d78d2107d61f4445b85fb06521d5c3a58c9a87d7))))) (q (q (q (ReplayFast.packedGroup 6 0x14445d745358b5e0bac38d8f3c8a1f203c28788908a5721244508ba10fc1143e449850f112a1c5c3e08ed08a53110c258915708ca118c4248df91141143e72888448a1b085c1ea8a911c662d62272cb2b0fc1137e3808a5a89bb037c254865318de2e2a037c06f1a69136e2a981e88993111406a86d31b790d0e06284531d1e037c1f684a90ca60bc45c587ab072635ac0a78bfb213609e43168342897f35446968449020912d6593824f1651127607690c6868712a4178865321062e2c74787ab0a1e45141a1449985e237b223dc4451b2111a622f80d10c96396c06f89ab020a137c14c8d2d089300345e244479cee486c3534441a2c212c221cd0ed0c5e349485e44379aa2396a1afc2af06bd10ce1788e0e883f372429d85ec860f443428880fe801722e428285451aca002c5e684cd060d106e12d8ac4882f188c13c417582ea3ec2208c2c9192a3c7a207c4a30c3a381c07d440b88be2fcc7344107820e07b2202d04b16cd0fde1578b7087eb16cc62a4179935229a40bc8a7e87d7134c714834a8673192419c43e9883e19346ab43cf805602121e1c08114dd0ec62cf859b11910e763768e02872708fc600438981da133409b83878af63ffa11ec23d20ce17920b4c3cb02d10e165dc8c8686cb0b141afc20f18850c1e0d2830686b317ec05a827886ab114c3ce435389320d521a8c18109b905560aa84c882f714c40bd4219837208621a5c0ed153909260768248867b43fc666433b81da4422185c01d18090c1e076839c860703b48664301803a43ca17fc3ff0e650be632282fe85c303b42bc42d9803a2d5213cc0ed04f109de076827684eb03b413a42d781da0b62169c0ed05a50b5607682d485a31a042fc42cd81da2e52165c01d20dd0a9e5ef8194854b03b45ed42958496105a138c203115109be6c68d0884db03b45a140b981720c72132c01d0f21098e00e8cee84c30fc460f40f3804603ca10fc2651c9108762158d44843327ec51342078c9239aa00ac01521310806125860c830b127c6d741759c9a0802076c01d10aa05d400a82d1103603b41ff88530872124c64440ed82ea0054168881b059a1f4422280ed186a081c13140ed82ea0054168881b01da061433f861708e219bc6ec8859040e40e41304185802a05d4168881b040e05d40c2821d10b106160768175002a0b347398185137e2174403883b15d20a9c3e88dcf07fe214a0c2c0ed002a39cc0ba82d11cf6422421b849509621dd439587d11036086440340ed81da00541ff817505a209b410f8185060d09b6171817481db0054166817504da30d407682d1043e0c1c3948deb22ca35c442c844304c509b6076817504da216422187d110ae0b0c06a90b884db00541688175043e3aa473d82db086e098e24a916284c31f4442982c3131103b600a82d102ea087c8b68307030a087442c8771016a354c07687d115d220ea076c7e310961114076421da2da0c1c8b3885c830b1ca46f5916482eb0054166884c807319fc01c40c18b2a0e4a035c2e70181005642d8209002a01ac42e411785fa0612035c21d092e02e403582e706ca36cc6f08eeb060a17ec42c81171076371c80482a710a6110440380c5109e10cc75c411785ce3bac42c845f0bf6192c68d8aaf1d36144c29e8853109e201c21c8ce302ea385c3b684110e7a0f0c1a9406b822e087433e849704c201ac42c42618cfa101442984391b8e36442fd8e5b1075045e08b884c843b125c3e891b31b7908460a68176840b067450f41e18fea38ac5388e12823f28a449e8f0682231ebc50e87b881c729340dd8b9e817302e410440c18e460d946948dc308ca118c6cb40b98172216a035c56f00d502e642b81110cfa02e406080e31cb617ec132918d023e3642071c1110cfa038c632884c81c7125c16587d110361114071411f98f21ebc20582db1a790306088867d092e030442c40b98172044442b883b05c219f437d4111802a217205cc0150172217442b82cb092e20ec40d856b0b1d02e600a80b911ba044446684051b8e236a088c8cd142a1fda05cc497002a2134165885d0cfa216408880b911a5044600a885d1c7a216205cc0b91179038e2b58fa9233903062b4806a802b005410440998c463e4200ac0c101321e1400a80990182216c0718aaf092e215c42982e31895038e42b883b042a03640884099802a030407182fd003a047c5b8809910421f4204cc53d0131038e00a885b092e215c3e8844505c630e2060c1e110b1005600e8855109a030400a8785109a030400a840510a6124c5228857017b2c4c41d4015842221340718015040a14a417882650179081642680e3002a0b2c108881b0fa2201c752830f061a20ec1568204802b213407182cb0422206c10487d110b635c442982cb100e09b42c6904704c200542d188570ad6087458b8e12802b191c165801d04c60ee43628dff0a260052136c647003a47947a08b2f061e19ec244800104da0ebc1318f53074a107419e867884db10e425a426389b60ee2130c85710b6201c10e897314c641e2112c3bd0b26173204ccf1f1e8e184c3118dd9013106a631284511a35026604c8f40802b0054165830f0352251c000826d21d106a6187830d03510846104822501c608442fd885b1ae2214c3e884930c8e36f43b58da90d2219ec7968e00842308940718d7110a6) (q (ReplayFast.packedGroup 6 0x42cc6aa90f1052627244e7826902b305644e3416785de2aea0a6c1190fa2053444f889705de035408a8d87113a1f146c5414d80960464162816702ea273a069c14b008e0464020800b029a034c45087e1106e012c17782b9156227340bad0b321e105361078119094a0c444b08c43029a192c22b8fb50cee12340228b35142214dc4e5414d8b1e0532069c14b0016011c252804101a6192c22b8fb50cee12346ed8045052617cc07040d38232034c0a6804b02ea42cc878858f139d05d608c814d02ce20d417782b91561059e1628ab4829b1f343ef82bb0819034e3f1889b1072227c06a8600810f43e472c83d5088a1f72023c14b023a002c02380d3045e053422f8641041e34ec0434157892e213c85d8f94829b216409bc2ef0af1034e0a5800b0082011c06f80d3062204dc22f864b23fe39d472d848d0536270445c8d511bc504de0a68137113222742c88aed07aa1e24113414d911e152c44882ef0a2e32ec2d38cb4826f0bbc85d8eeb0ed2225c07ac3d521f1034e10780d30c96117c06f896312c239d472d848d040e31dc21a8d510d7e151a069c31705b615e442c404780162172020c00b0082052c08c80471096212410787cf0cfa03545a282eb0096440c420822f1ff20f6c4e58847083e019a023c0470c8607dc27240478fc6174c15682e91f0a1bf437987171cbe08ea020c83b0016011c2b780d3045e0102069c137041e034c42588d30f9e164466f862f0edd034e07a80d2826f1f84222852a81eb14d424b91ad0fb9034e450849706450186030843b01a6119424b8df91091034e41d91ad10ad0186450830b1095011e005806108be011c1178641029a021e1078c4317c62ab459a81672166272c62f80370e11011e0238529109205d444c4061855e2d3c14240478a4e2282005c14b00c22edc0058ebf023245f423c858d008e1b9442c808710ad011e75f86870912121c8be86530952138c4a190510a1631bc02385a909720e9a043c42101a612ec04383af044d021e3c986f519c21f42005c14b023a01845228b8b1bee052c5db820f10b2021c6f9917d1d7e0d4411f90510a16121c343804709ae2ce4005813704fa2f54647816f13c9021e5228df7176e021c1a1823f10a610e407a85ff10b503d6522895f09ba117413e8c5c810f2e2c6fb82f10212265435d84dd1286107407e8aa1135a245415d804f167220ba030c14b01ea0184117912b0b99018608c84a9041e172422b8647214619dc1c882010622310c4b08157166a272c0128061010d03d60a5811d10b6052c2548307045e0d7c22f907d198a0e4410780f486bf13e4219835f108913e602088468867455c3b487151ca220ea183c14b095205dc83e8cc520ce083c07a8311060d03d6621815712c22cd44e580f5004a021a183ccc520fa08066ba91e51f1a37b20bbc85510b2215c24b8bb51075052e403820102ee052c18383010fa2012c2d78ec908ae192c33b84f913890c1e183822f086605dc0a5804b0c5a2164162850e8c5b034488843078866080442a804b060d10ce0a587d0840305dc1788201003a0c62100c177176e10cc0a582010fa1163e16282b910690806025820f0b1e080444b458f80960b144de91cd222e2a4a100cb77112105de100801d02ee18e2175c84b11a619f406a92331f3105de0a5883b02ee1f42100c807029608042c788d0840318b40a5820082eb0bac2c881748c5b052c2c7420196e20ab43fc4177855a2dc20a5c8070296080473c8201003a0c640bb82fa8403052c1008eab009210cc3658855060f217442b83d5244d080642d8177040208bc17d831a840314a429341778296117c7348e0f07220804076830d060e05da100c14b08be0e447348201168218b454c8b49026a443404a8f130d5d14a6177867d0a52151647888d28a5316446c587c30f8a1c446f58d87241a21141ea8f9c8a4f212c44a830b8a8a226a0a5c80710b2052c293830106160bc47bf80b510ba216c42b875910a60bbc29445278a4e21621fbc3f710a915e642e88551dd6216a220c443092e1102293c14b10aa216c8ab87691b86149c768885c87ef20b415d85788297201c1fb814b11aa11642528db708ea19a20a5c14b07ed14a66bd8bf4829711642528db708ea052c578883a87ef0fdc294822f0c7f211c44e8891112e151624b8b128a53151442343f787ee20ea287c20f16ad0abe44f884716c22272142c50f0a521da438a8dc3050a2124768884a850b3fe406c82af1c7a174c14246399c120c72317c78f1d9918b65a08b3302b22dc2312ccfb20050e1e2d58817110a174c54d41438aee33a46fd91b88263133409883868083050c02046018c023db22b7c56f101d18666f591c086730fb422884a30c3a305c3b88a430d521a9c80d803119d212047b580a90671185e22185171cfa4642306c57d17e6474a301ce510ff517e63e8883b1f5a20b22f6c5dd1b99174e0a1884a8b9b025486c45c990b21f4441d88570c7e199a2d7c8590fa2217442b863d0ccd0c8e3f184451faa0c8a2c7c7d110b620ec22283231bfa39622bcc85910b6217441686010f6111061ea84408083083c0208be28adf225444988450a6a1f6a020c04115590e76018839c8a971644447443f88aa368a206c7cd0fbe1f843f18ed105de1f142068e2687f710fc1fd45459c2a083c0208a908a6f) (ReplayFast.packedGroup 6 0x17ac2c683af02561ae209ac44310ae05348c8412b8c321f12030c0611075035e31e80d680c304ac00582cf00c204d417d8fdb062e322c11587df055a204a09ac0e500160b3c045867f0622054c25082d921a2225c10b83cd0afe2ab47198c5680c304ac00582cf026a0bec18b822b00c21ff43af86030fcd054e08e80e4826b04ac072800b023a0b2c2fd813519ca1f42095c12b0aaa002a095c1351a521da4259411988c637e2072c00b059e0c6416d831d040629e206ecfb31f09032e1e580ca81af440c2378b5a81970f341e388f2818f0b147878ce081330f5433e8af71c2101be19483591da900ee29283fa803f2fbc4e4816f172100562498b128017002c42d400d89a614c432491f88017002c115803b003a0054226849f001a04b484e8ebd02c605d46e685dd0e850036005822b0076003400a844d213a007c7da89b10c9619dc04c84ad1aa201bc097817f02b9026600f803b002a0034005922f136208ac0a983fc803f00ec00a8ebd213a002c115801d001a37cc24f83ed094a007c710813107b6035c69984ad20461a240868ff0803f113424f83ed003a1294037812f003e12b470e8098803f04bc00f8ebc8133335c69a81e90f32069200fc0dd07ae440200ac00d00760074005822b003e04b404c8301219e26c408c80c721da0e2400a8c69034a29da04cc00b045600ec006801f025a007466383170232031c06584570172377404c827518d203942ac8a7681cb002c66b8b208133002c115803b003a003400f812d198e046418b80c70196115c05c8ddd245e0a1c857871f0132400c59040998ab20262065c00b045604b487690d30521031e13c827701960a2c14482870046398a00fc00d00760074005822b063a0464066801f1f6a115c24686370be605aa00fc8530c6603343e8882d0c0a02dc58f400d8076002c115801f025a00340728ebd0256031c03781759d7a127c096801d045638846e685dd16b9058e096806e8257127c226812d04920ff464e80091b320cf484040e5889a007408c80e4801b002c00f812d007600741158cc7062e0464095800d186e0bec1158647141e2b7477d400d8456331c08c801d062e04b412482fb0012003411586470e1a283a095c03b003e002c09683eb0456331c08c874504da30dc5078efb004614fc005812d04560a9486e90d30695007e01d801d001608ac18b801f02560bec005822b003a0c7408c849f02f6115c25281090c8e428c7a088ab15ba19dc76c81630e620ff20b1cebd003a379c26d816282d710c44164167848647142fa867281af00740c283fd099e1bb42f6901c803f00ec005822b003a0c5c17d803b001608ac084812b093e3af406b83e9030a0ff436184cf09a613540b1801f0bae40720b1cebd0b520f5c0a9c6ed00dd035e24f83ed02120074005822b063a046425284ad15663f8c086848f01ae04c4895801f1a66408c1bb40d79d7a0fb425280d71ec6408c0a98e19031e28340ca85b106b5035e24f844d07da00742528d4d21224084055848f1a86155c06b412b80760074005822b063a04640b140dd893e11341f6801d094a06146a684d50be2437416380d79b8a07a2037c49f089a0074037800709bd02e629891a480df127c00e84a51b9a01bc52d405580aa0372059c0bf0165026680181e28077002c11580b901ae03b409681670a7a3c7c845809921020644309803b025607f4762412b845614f40c885e50aea0e2c5458cb716a205ac38f8a6a8223047442c8a210629035e42a800b0172059c78f85fb0a7a04ac1158111135639d4228811d10a60c6c16d8db110721f8c06a80d68223059c00580b91e3e17ec095885d231a0bb40884167825604de09b8858825702e40058bb702ce2be413f812a82cf02e45db800b0256461c78f853302c717e4429412b90aa04ac42c40b98172215442b83d521f205363b490bb10b904de09b885c8173002c0a682f102c608ac0b3811d017221643e881090d7605d44478833042e0af45ab41758a1a215a0b3c855029a0bc46bb800b02c6059c0ba885682cf0bc46bb80df02c608ac07683430726214c21c816710b105d64ca82f102121aec2c6821710b20e5422088510a2a213c19b8b3882cf2c8c05a833a82c72f746f6414d829a149c42a867d02c60f542a24163a36643e20a6c00b0456053408e8b5f026a34a43b480871cc905360a6800b0c8e2b74662871d0a2614c409a86ff1a521e3c3b48163111e21cc470821707a637920b1cbe921f20f5443a414d8c7e04ac42a414b9a5204d67c2883a81cb0314137406185623de2005c00b100d011e1bf8ffe8017052c005801d061e03b40238ded0626047422f80610c82034c10881dd047a2d3c0b140d388be037c63c8e5b01a212fa030c85508be37b403080df18f2396c73a848d0be6091c88384bf0012041409f836707964212023c00b008e03b400e80d2808f052c005801d01da0c4c187804702121b1c2d085cc808f011c069c3f710b1011e08486c50c7637cc0bb885510b2226407286168083192422d919e8017052c023800b045e04643e8804b041e272c0ba8aac8017052c0238119094a0104005820f01a6053432584571f6a19dc2468167062225846218045166a28444e58baf239a04d4134815c82cf034c020814b0016011c0a68fb508ae192c33b8119062e1f44025885d02ce))) (q (q (ReplayFast.packedGroup 6 0xd5425e40938caa037c0a3829908a60fb46dc84d307fe044404982468223114c02084a322de01ec11b814705fe14b40c980f7153101ee03d865501be114c1ff84a307da04446b5850b028e141409a8939023a19d44bd899f1296266412d88a6823b1a7c2f288b4822301ec06f865509a60ffc14d8299220e38e41878f970caa037c088407b8caa134c268804101be114c1ff83ed00f60bfc08e8299130a450c7ec84350d820d04756845309460fb47f28b9709e20cd42008697017e383208ec9851ad501ee03d84a3023a1204355411d87da114c06f86551ad6044626983ff0532441c06f83ed08a6450c02084a322dd03d607a8c5118b216d462d40f581ea16fc2dc8c6081eb0fd462940eb961a16f42e18cd0813f16ec2e28cca80f7114c1f680df1b7201041ff84a30afa01ec09a8585028e027c8a18fd922de464c1f18c98813f258c4a881ef129901ee02080df08a6128c1f6807b039a027c19a80eb0655027e03d857d0082037c22984a307da1a5c04f80732286335c8b7409f839a258c4a8904d03e6267203dc4a30082078c07a869700f612942be845307da037c6dc83e5013d03d606f845309460fb42018335073a03ae8a184810d51027e02084a30d2e01ec4b18997013e244203dc45307da037c6dc807b0caa450c21a848f22de0d0403c8e428083037c251804081cb120425186aa81a3187472d40c780120222061c41b159d00fe01f8ea7179e2172045cb33024e201a01fc03f10b5021e12d8b888083114c061403f8012206c25580410116047424e84ab0116047404388530082338c3b686f30ec603b43e8803f01a2044442c82310bfe031c40340d181a2422c366862c807f1a2c01f808b808203b4043885301162914072865305e243347cf86c50d92121c2d085db09ba32a422e828081cb2164671876b10ae0f54235408b81ea022c068815710b9022e34584ab026e021c4298ce30ede1e3c3b58da9092e117c42b856b04422d8c42e85130cfa1ecc68d4041810e214c6f9808b19c61da43b5852521760102045c0eb1be6021c42980e501161ddc05a913519c61dac2928f751b5246345d840eb9be6021c429868b19c61dac6d480e50c66022c0a980eb1961054e045918d113e205c41c82bb04363102072c08710a6338c3b58da91be6117c5188166811717fc3028834810f022c04380e501da05ac118830302a60446255811110b905ae0a9808b0956047442c880721d61f420b3d18d10b903963458df3011603920b1c1b317fd05762d58564810f002440d81530012021c3ba86e910ae0f546d290c482a7054c1a18df282a7022c07ac68b01cb12ac09b40d396662e140dd8a248117192c0458d6d1aa6002422889ab118612ac06980d1023a2dc4599862d02de202a069cd530c9611444d58d6d0012230c06f80d101a6201c25f84690d960c445258099a0c20a62045c08b09320262061c0c322810266072809911360bbc6c78e5a813302640a985fb01e9054e04c856b08a2192c24b868b001219d4289815d0416427c43d8d4b046a161c04490fc8133002404c882881cb00246c285fb02a6058c3ee80e51135058e24b856b225205743dc91fb0fc5057624b872482a71f2c4118e8b105103d68948d0301e9039633e847a81171a2c5578d71007d018606f893b052501160f78bee807f00fc24b885a807f1f4422284b10ed200fc42e40418fc63c6c41c403f95da215a005c68522490026005806101ca0b3c0a984a508ae002432589bb1f6a123433b860f007e08bc1888044807f002c03082cf062e054c0048fb50c1e46c446289bb019a115c24684a1094a05ac1448995040e0532004c15300160184854806102a603940bb822f00160c44045822b0942115c46282cf067203340b382d102f6186c004814d0c92010433b81630e5e140c0ba803f0d56070c41c82ef02ba263201fc489152e0eb41cc803e82eb06141778174830b02541c34009852a2304004907a82f7002c0308457059e19c435386731f5e15dc6fd417788ae002c25082cf062e0bec7a182cb21a23d1c27f846082c73ebc4e0415380c2054c325800b2362039408e845f2112037c72d816301a23d2c2348641097e268c84a416380c2002c167817b08be037c73a848d02c6396c3079089059e01049178ce902ee1aaa0bdc3e7019632a20bbc47508be192c06f8473086a39d43838c772456441c1ae8d0682c7121c2408fd91d05057665d81f91841054e0728163062205740058061059e04740bb861d02a6239c64f417780160184167844682eb0e0c65d416382ba002c16782fb062d0576005806101ca0b3c753808b0cfe191c08e83111a2a2ff473b8bc90e3a18341688d9302ba1a740b18ba907c9058e7a188df0cfe364c3238d151752343c60c82c91a462afa0aec67f059e407a0a9c85319c61da469490bb1f0a212a095c0db0489011618b80e1045601144ca8cea80c3216400580611d4e04ac4628153045e08ac2d7880682a7002c16780611d4e04ac462831702a605743e8885701ae21720aec4a50afa0b643de826302621a9c2438681025e04b431a844d1a2e0a3c13291010aa214b41534153801604ac46287d106ca201a0a6ce83203d04d62298d39204e435c19a412b80160184753885910aa002c1678443026a08bc2be91f30d4e0b6c2fd885d0c7a1e7c33085130bca) (ReplayFast.packedGroup 6 0x436a116c1a7221508ae0d38d5a844f069c2334221834e3f8210dcfeb103508160d38eae8403069c69841ed834e1e1a0f3c1a71a55078e2bb881a83bb077440d412f825e206a0a0c1a70281075e0eb881a839f073c40d41db83b6206a0e8c1d1103507560ea881a83b3076440d41cb8396206a0e2c1c5103507060e0881a837f06fc40d412d825a206a09ec1a7027906860d38234833f15d440d417b845a206a0bcc1a70b11056e0f6881a829b079c40d41438af6206a09dc1e3103504e60d382d68187069c1694031893e113400e87710c3a305c52180c302d61a9c01886831ed6050c19240d3829a206a061c01d1476189c84840b79b6a20ca009c0130117020c0f886d901da02dc004808b103502de004881b207e0a0c5038d9a810702dc04180c70db2034c52940b7810607c436c80ed027217cc05b8069018502de09c85f309aa134c04180c7061a07c4004801d007e04ec4bb819f016e47847fa88e4827704e42f984d50106031c0f880090db203b406184ad0342056a09cc083018e07c4004881b0db203b41239107001e030c34f82048107031c0768009027604e48ba8082816f0024100408383e2002440d86d901da1e043048083207e38147368d4f1d82101c45d817b10a606cc4ff80b702f21f220c2c009030a206a10cc55f09ad06160c28ae481c72cdc8c781b101c5084624d909281a71a7c0694137940e04da107c0c9019a00c4546420b915e0f144584207868a151a100ca1f1035030e061820104b227f2100cb6f04be2ca20fec1fd23b612d20fecacd159e093456240c381862b5a0fbc10b05a907ce66c8a5283d703240aa8023032e07a63f487eb116507860f0897a83cb079440482a110790796159829f100907864a5825b133d07365e9825b199d05965d78c4304b6319a043cb71010e2cca0adc3130012054c40d41599ada39dc066401f803e056c0b2815883933fa42c1855311c1049e1868009024e206a0cecb11179505d65e586111959020e00489048003020c00480ed120a064c004881b000205d20cac195033a093c10c8ae6833b231c52041958dee06b40d9824f149d063e4678195049e063a0bdc17b033a31ac12b8c90833b05ec12e824f18f906566198a5d035630220bac19302ea2e120c9c1f10215063e37b8aee82f72c6c5818251161504465158c33036a2972041c08300121b6416b408382f604440ba80ed00120b5c04182471a5a17dc35284a314aa2c3a0c2d00713f105ee0ba80d2822305d4004881b02f6031c088890682f7063c0048d31030a065440d81750326429482381c9039a0c4c0bd801d033a067c03c82d70d42123c21191d5174605bc49741cd885a10ac14b81cc8393072458341cd82ea002440d88d7085106560048d31003a42948238194838724fc4a0848e832b42fc5d1816f17a506160bd800902ea206c18682d70d421a640c98195030a351c004881b032328ac0c88ae4830b002440d830d032634c40e488ff030a3b820cac0091a6224d449b8ee08327064c0e48195038606ec7588a50838730cc1268c3e832b06d44ab419392da094a0c8c24f098d063e0048560830b24d44a288fc82f700240ba82d702f6128c2b086a482f7291c00480ed160206720bbcbad04e2254c5df8a6704aa28b20bac2090012161c076817510a605dc3a48ebb03e21a7c1bc417781da00247f9803f0486161c36c869f14a505d600485870d461a7c0ba80ed1fe600fc1218a530db105d63a488a482df0f341db83cb11e905ae00e8de882cf15f440d4157888a0ad45f3415396a62ccc0d78a24829307945cb881a828f310c60a81ad192504de81f8139005602ca09ac0091ab5049e18886dc823b1a9c37584a108ae1402069c0091036047418980d2823b00240f0881a82273d1440d41118626287a085c00905ad03960848d7881a3117c6ac8bc88167280c0f4881a813f236c19088d8813307ac3f6881a80d701ac1738e3e812f01ac1738304812728ec6ea4089a33233c4089407d877e11148df8eb680f70b9433e8ed68083080c04f80ea807319fc25186531d660fb4229908300823a9c01c807d0952156c08585a30d8a0b6c068808900f637bc432886910c2110c1de918080fb16a419b807c811319fc251801d0d56290c04b8f7b1d6501f622980970c2a135a03dc04110ae00e633f8ea70072014c2cc82d30afa3902020c093013200fc00483ed08a6037c8a1848308fe12a4252807b1b72134402083ff033e0254473808900fa02cc71c8311123102ce32a84d301be02fc883905681330fb422980df0126450c254865509a60ffc04c910720a902661f6845301be450c8278e388127114c269804107fe128c049910722dd024e04c809300f6114c1f680df1b721954020811105460a7423f8483029202540598233002203940ea81bf00f90396049807b0132037c32a8111046608e42be83ed08a636e407282a28223026432a80df08a60fb414c8f971ad50266049807b0caa134c02080df08a60ffc08e831102223d5404c86ae823b024c229865522a607c400941118622441c357409380f6195426980df07fe051c377829901260c448838e388127037c1ff84d30caa051c14c8093220e38da049c07b0caa037c0a3829909a60ffc6898093030e441c79f409388a60fb406f8db9012601ec11684a51fb2051c251819307c6)) (q (ReplayFast.packedGroup 6 0x21f442083210c9626ac193806713bd03d600182fd02363482001c089003a05441ed8003021a1f643ea8321078e1ea465f807f227e03d2086c15107b6022400e810d02aa0b0c225863d07b6022400e815b10f221c42508e71105e0b841728213140a391c332415b878e323209dc15f0275055644e888910ee443c5e3410d82a20f6c0448cf31112043443b415190a21f4420a885881130bf47948089023503d679b80988113022407a867d1c42124423b83dd05fa13d40a88f53197a0b8c0fa87e482a321f43be8880811303d433e82e3011103d61ee87bd01ea220c1db91a681eb3ca43de82fd023632f427a80f50c1504e64d586cc825f115c00e84a10272183c30d8641025d02262ca80888273115c00e816b0d4e39543408e80825f3a04095ce830d5503fe517815a81eb227416088148193253c4ac81ad12fd023e001884d07b6023a050d23f02e9023e004820104ee0cfc4ae80f48087028406489ac8007000c1ed8077011e010c7818bd68007000c10083db01eb31141d44003a256217417183db0332000c068858d24221f0c38881fe80070b8c42c83db01a21634095833701ea3484217800305fa44ac08d8ebd05fa3d2c0fa812f114603fc43c888b078e313a097c87b078e2aa207ac12b066e0bf41ed912b038205ec6a182e305ee0ea42d691dd01e904ae1ed8d43074d043602683c706423bfc4f0400387b644ac78580d1083a167c00140ff8cfa1adc64187c6812302443f940f59966276404e8a7481e7084442940d187560ea420e8faa8193034471789e0800f04e40648263000e03b413880eb04421a7c0f391bb031d03260798567019203b413880eb044213dc0f3819481e7098c003887f019203b4138822101d603d40dc80f281eb089c07540f394be093c50440e1949a06b454140db920625544ba40d19c5e1c82064c0c90d3e04e2064c263000e478c0768271119d02fe00080c2815313fc10c4091849605540f44055803a0432008c6a5094609f2007cd290ed21bfc3a8903308123b1a002c00905aa186c076800f238a00340758011039e4434288813f01a200140a882f3186a01546188c3b049e2bea02ac0c901d607944e6816117d50046076800f238a00241798c35191631ec075400f801a002416a860f0c3a056473a864b01da374488389a311721ce2006c06b0012003443380a902b2025c5c18b850b7e16cc5bf89c3170d0036004800d02b203b407582970c3a2fcc4da82f7019a2b4c0358802801b0564075801101b6375c05681c50022056406d8dd7017e02ac682800f08be01540bd80a9012e03b427b80e1012203cc67e800d0bde244c13040f38d423d2c10e85e481c3025c14b80fb0b361792008c15908be01540bd80a901da0024070819700b20042070c15908be01540768009025e004600882d5081e2c047a740a98012150429e80a901ea00742988cf902b203ac07083e716590386054818301e619ac00485f31e7602c42f980ed05aa090c07086a10d3205fc17b40a982b2002405480ff0ece0b5407580ed0032059207fc0ed034e19b46eb8d8d025502a60b7815901da03ac07f82970c3a02a207fc0eb01da03fc56a88c0815302a40e2c40516e102a60978ad5019e02a467a416f8a8203b4004816f019a0cb460b82d482ff12a42ad8f4082df056407581fd038a05fc0b7884316e105be5658ac703de2b220b2c06b0fa62b62079c66b02b203ac076847507da11f42428487043e03cc066892b1252093c48e40f388fa108c2138dd701e633d20acc01d00120482086c0f70249025e04b8167052d02864f880a10b2d03e634f82d481eb007403588e8819301ac404409783ee072c0ee81d701d603b400e80090d3e1a6c0f18b0f14a607844ca910700d2134c32781590192037c07a843501f22a3451b8e9506ae05bc04b40f981d61a7c58780ed14a6441c26980690c9e056407a80df132a02b40f081651602033c0118a4b01f23a541bb810d1db503e62a181971022085410588b281eb2c3c07c8086819303ac34f8a53161e02b40b280ed041e033455980c9089e008c2a1819703d6053c51f40d9894e453a04bc1cd191901ae06c883b01ea025c22f806b04120a6c2058f471cd235bc42b851309d2183c4298215044a2ea4428409780d6082407a82fd01d6216416a8039056e214c1718dce80d7082407a80d901d601ac41d885910ba117c04b82b3100e26ac539885680d70824075806b10b903d617180f485370bf416a40f584121f44075844501aa0ad47e040d981ea03ac14f80d9012e217206cc0f501d60a7c06c801d1826225207ac01d10aa03d48a3885881eb03ac14f82df05fa0b5400e8d6f10aa373c42940eb81da20b2020c0f5008217040754299831617aa14bc00905a90846434886b042221b2149ca5f1412095c5434291863e367c7ba41a7886e01a209bc1a7026d07260d381c8808f011c40d41318262206a083c10710350026004881a851f069c598428b834e4682144c1a71ad10a1e65b881a850b15fc40d428390c6206a140cc19103509fe0d38a1284fb069c52a4277834e162a138c1a71dc509be0d3890484db069c6a342699516206a132c1a71c09098e0d3923884bf069c7444255834e480a124c1a7118509160d38f80847b069c2b0423ba3a2206a11bc1a71fbd08d616c881a8467448440d422f834e) (ReplayFast.packedGroup 6 0xaa442e882d10b21f4483f885b092e26e2009c01310b2059442a8443007e147441d401382ca215400a885b092e004c42b803f01790056088801310ae059442a803f1076024c00a88528223004c0004103811607da009c009026a020491f877b006a216c0098a5881e3468c2328118815f007409080eb1aa2071203cc10301be02ba039c07300f20532069c0d304a50386075801d02422cb206cc0ed16020a240ea40359c56036410181b9035632b461480eb000e3354070802f11d600d2070c1b9195a03b4101800719aa03ac0d58c290282133c8de8c7f04a2324a06cce2b0406038453780ed01d6001c54380d90282133c8de8a5f04a229a206cc0eb005e23ac14940d3832206d40db8a65049a044200dcbd101a606ec00d40d3946629ec0d88a488083010442b40c9894a24ca03cc0791a3d02e658780ea8153117c05c40958942115c00e80b9023a183c0694089a3b209d441640778c961c6201acc7f04ae2c7200dcb9b036628ca00bc01d08ae191c04a8017003600247c981a1051e04f431881c923e1006e22b8647002e025411c813d003600d47a085a3214616946ee818f003a18c433b8f6f021a150417c832700ee20b48ec8b0119ae2b8203bc64708ae005c04a8239006a3d0400d86312146168c2d28ddd031e06546ed810d027a007406c839f00ee007454a4077823603c48ec882c8037025422b8017047200d46ba90a30c8e01dc11c801b05e6046c7478e7501be46ac367407788ae130c7b983e2806b191c34286871e7619da00dc18d0ced005e85180950c8e115c00e84a902fe060c0ca801708ea11e424f8d751e8200d430986231ede04bc5448677076a178c0598a2305e61cec08d801b152100d622b8647006a051400b849f0306065423c8f41011211d404a801d095202a40598d0f00ee03220a2cad50ced032602184b71f9101de1d18077184902a600b849f006a00ac0428b012146060c0ca8a89003a05fc04a801b146a20b201ac183002e11e40ce8f40802f060c00e8017025e060c00e8017029203fc0388f410d0e069200bc4570c8e19dc85184f7006a115c25d8183012a007425484c5002e14c44708dcb015202cc0158073010902a61da83970481005e00b90a309ee115c25d8183032a0254323801d0de2092414184d311c219e41da851f1a01005e85184f70c26007422b817f0306344425d803504e6005c26b84c50952066200bc4d10d0e238400b80a9016600ac08d8d5d020900d60c181952146025400e83ef028a0f242748c3d0152376c0ba80c9025a00d426c419d803a04ba0cac01d0a11060e0c1818f88ae191c60390a3012a2ecc3078ba88307060c22b818f1a22191c603817f095219dc34a81951b9606667ec8fe70235065622b86470cee02547a08d9317d9063e04a84791b4e3d020c1c457214605140ef8c1082ff0254323845700123e4c0bf8c07039105fe004828f003a2b8a097c12f02eb157c2a98148812b44ac04a801d157105ae6428f468203157c2f240db86fa2424486837b121500d6664803501da260a05fd23f03a100d60ba818309fa00d401280bf046e08bc41680db034e067447c825d121d02fe0ba803515aa02fc5fc84fd031d02fe01a8ad507de0fb42128419017e13dc29040bf89fa05aa01ac0350832108c1b680bf038100d60ca8175006a025c0bf40358832108c1b684ed07de0fb423a81bd09fa06540808034832b06540cc81c18832108c1b684ed09fa0fbc1f6842704ca15046838635006906660ca841908460db427683ef07da11d40cc81bd9bb618d429780d2833313f42138d07032a00d61f68035069a1f620b5c3f107de091c0b541958832108c1b684fd017e00240de418f812e03ac1f783f1048e063c0ca8381033106f600e84271a0e049205fc2650a7e02fa0d3c0db124a09744cd419d8ace06e406d891f04ba257a0ccc8f9121e095c4804195924a266c12b896a831f264c491825712cd060e1f683f122e2108c20c818306da0dac2f082550312002411c416b82d620b20c1c2cd07e20a54416417f91f624c41c0892c82eb108c20c817506da13b412281db130505d691f8b9d03b6245a0b5c9211302095c4b2413d831219da09ac1350102002209ac13502ea031c004817f030604f42ea855302f207c40af413d82ea064c00480c7026a057c09a80c7149a0024063816b030605d4188823102fe04f485989f303f627b20c1c009000204d40ba80c703060c440af4183801205fc12f8135018e293454281fb14e905ae09a8175018e00240b580c7026a047c004417f89e604d40638009023e0024279813502ea031c0b5c31302d505d600480c70ad905be13c848b1059004e118801282d706745264165801248fc00e83c2811b080411e808d23c501f62ca807c82c30bbc85d87692076119423189b682b7167c2cd8d8882ab059c0bd8a18814b35e424485a1241e0e942a780a4801f0dc41d982e3001e04547ce8413071d054606a82e7061238d4391872708de370c379922d0d6904e6343817e8127024c60b413182f604c2097cb05029104362f984d681eb1ab411d40a58e0a40d2005c00b1b7d022628381bc80f7022400180f5014a1f543eb83c7025e0ccc03d87e081830b9476b40a581ea000c22b80890426030443783b70b2a0b948df8e870dc2190c0528139107d030602680ef0182)))) (q (q (ReplayFast.packedGroup 6 0x9fa057c001043502b600081368157000411940478002011a054c001026102860008106813b00041d8409b80020e1204cc0010e1d025e000815e81270004140409180024342046c00115a1022e00080b280a700040294087800203d2041c00101fd01fe000910e80e7000409d406b80021aa2034c0011949018e000809880c300040a4405f80022dca008c1b70021016e0008b7880ab48fc00083c2808b0004530403f8002068a01ac00113ad00860008c46803b00045e5401b89d20432008c001195900360008ca880130004353400780020282002c3b3095e35fa000c0010326001a000c001002203ac07681f7000a002403181530d3e08b45b88b8904ba2b62002c1f701862a643458005138a0044512800d039e026c5af400d812e2e1400289c500022d4c008800d1666006c5c38005138a0044512801d173202745bf401b83f22d046aa8b8302e616cc2b84011800a000400e80c70036004406181f703aa025c3458b53138a2ccc5af8e1f170a04a4270870b0daa33b454c85c10b6e170c5c18b8717ee2dfa00dc0c303b5006669688c08023031c04540058036001402a801101d6021c008801b015e0016002801b003100160758011161e00144bc8044800b006c02d82d50022001401a81d5129203ac587809700421a8434c803e80b700440758b0f04b2249c022c1f70d3203ac0088b0f006a025c00281d500421a8401fc073010900d600d80c2803334340644011800a000407681db059a3f5c0a3800503b603b47eb82cd04e2006456a800101d6097401f8011006a06b4613401181da00147eb82cd03b609c400d80eb15fe0044113403f81d600140ed80ed1fae0b34138801904ba094400d8b1d18fe004602d80ad2476004201ac0eb000a076c0768fd7059a09c400c825d04a2091426684cb003600040d685c115e6303402d80ad2476024c7208856800b006c002800101da2934534803f059a009456a8a5903de28f40be90d7150e19c401a809101ee289201fc00514d203ac0768a3904b209345048a5f015a3be4512401b800a000407680eb0012031c534801b1472096c12c824d150e28246978daa8037031c00482cd004a006a00cc001185633540d68c66801b000408f803e800b0064004800501d6003446080550389003600c8159008a001400640458032002400280eb161e01540434019800a000403f80e301d6011407c8019161e06bc02a8b32808b01fc0028001023e038c022818101d603b4093831302161a7c5878a5300d202b40308ef6808b17f4041810a807f025c0a6401980022e7c0758c2b04b63052002c0ed000a009486b8ad50ce2006402f802501da001469c807f059a006c0048045007d006603f82cd004a006c004805f00aa03b400290d7012e03ac66a80191639017e16680ed00fe009400d8097000a34e45c2838116f9006612e803e800b01fc16680250036002400080eb007e01ac5a9805515e609741278c2b181a002402a801d024a001407e805f1a4a00646f8406b859a01fc012801b00d605645af401b81da08bc00d406b83de06ac0be81591681011601280ed0122435c07b838101d6330c12e8b18807f00040768c43182a06ac04b814d004a00fc09f84cb03de41745f7403f82fa011201ac0eb0f2e282200dc001006a318c0b18a588033128c8f6400180020024003c06b1099000600380c3000208c40814007818608ac054826d011a001c00280eb01da00740fb801b0032034c0c28853238a00fc05b40a9811a040c78f8000811b02340fb80ed0336081411e826f201602a2046c1f7018e03ac07683ed0946081413788ff011902a60758a4701da00440bb408b803a048203cc01d00ee3ebc04a4041820202ca017c01d094204aa011c0b902dd006e00280ed119607da006c0eb1aa231b2002c1f7001a022c00d80c30009006e0068e5b08be03b40758e770ce23604322801b19ee07ca00dc0eb01da041456a8243148d003622f80eb003600343388d81020a062c587400d8046030c00640238036008c189917b0519008e004801b08be03ac076800703ee1a7c0f88079247e034a00dc023003607da011c04101d603b472d8e770ce219140c481f2803703b400e861d1346006c05580b1019e00bc0118c7101523d2c00080bd07ce038205ec01b0c3a03b405589a3019e00bc01180a91e9631c400e80ca815302a4325866b20e5006e02086a10c3a1a6406c861b0d3e02a46c480eb003a157463880bd031214f406d83df077203c400d81c302722f844b4824d12e1036e2538373091e0f9c06d40f198e2010400e83df0772006c5a581bf02b9006e0768563003502f663880410d42187422f869901b2186c34f80a901da362400e8677084a10ac10e848f0ac60dcc05e83df0772006e006828b003502f600e84fa808302a407881f7022202f43358197005e181c02040bd81da19c42a080a903ee14e47418a3716023c7c088801d19ae02f2088c1f701e21914076864b19b202a4075805f00b20104338818b14a50106215842501da0074335861d0d42362434f80cf0156156c2f283e7008103c60fb82c908be19cc19680ed182e2c0466b845f0ce603b4164832d182e3d2c00e80f100b205141f380cf0002032c05680e081e30b247a5801d017b0f9c0658e668127099c8b9401590ae004c42683d50c420b7c078829f0556) (q (ReplayFast.packedGroup 6 0x42ec73089a516b61d5c1d7802508ca0fe418f805c807b00a442a80011d0e214201cc63d0e9e393c42b8723006a1eea014c7d10956011c014885d011205840658859002a017a014c0cb0956005441d803d0072214c671876b0a4a022402a80471d5621647aa808501b200a201ec4ab0196005441d808910b6011c755803c811704b40374089809212cc1e587750dd24544065408599c61dd4395882d01960adc36b40699e6e105c197400788a6001a02fceab1075005613d88551f860b7c8a387d110b2005402380690172017a041c3bb044501fe28980a700b101e628985fb0b9e1edc3464077808a010468d4005892a001203ac05500f100c6291803080e70154057400980ce0022036c055015501ae02a811280cf01540b3406586de213a031c369109d01761b5884e80b70f6442740598a76213a02bc05d109d011622d884e8087015414280908047145c01140418a82213a01fc3dd109d00de0008850806b19ec33e885b005f015411a40238046201a016c49702ad00ae1eb884e80371d4c416401988ae0f4c57540118032015400d802b0022187c0168093223e201c0389003149500b600c8055005614f40aa85eb013a0f84208805a8033015400d80110c3e20b430e81d1026640f400c402b8ae603ec02d40118012059c91f80091f4a00240b38011012e071c338402988ba213a013c0d5088a0afc8364025866e213a011c5130a2a23b4427400d88aa213a003c0c51d1d000e0ca82cb09de386c72e8ec28003001c427800d0002000c1ed802708aa0cdc7188624800f0d14006800100060f6c0118007004a308c013c08f00c5009602c817b0141008e1a2922100ce020c1e38022801b023c0064023969605ea006c3db1d7a0004001806307b600347a8802d066e10fa006d137109e00040018061006a001c0bd80c2800f000400180068003009c1ed800d093e3cdc011884f004a00040bd8807009e00d2000c02903120002013c025004e0f6c00180430bce022a012c00d08ee0f6c01583a7067e0092015c037004b0094011800307b601940c581870bd5008e013800d093e3cdc23b800307b60cdc22a8eef01760da42ec8022804f003424f8f3708ee009c7778f5f226d009e1ed8027000648fc61181d10531009e01583db247e02140e8806d004d004e0098fe68053004c2fe400d805202fc00980291c421bb4427800d07b600bc2fe8187000100be0148e210dda00341ed8edf000605ec4278807009e216428d84bb08b2019c4ee89e30702269a014c00d07b6000c2f5400d87b63b7c710800d00520dd4017818b03120f3c021402f89da15240b88503075500a61ed8edd074d008e807808a803f004c08d400d811e003471083db0006022c0c484bb08b2019c40e8034801b00ac817400380260e841ed801f1d7a000c01185d12462213c89f800c8047007c2e883db08ee0e9419f84a1005248c475e803f004603dc77d4023831600bc011403f87b6007c2e880d11ebe11dc1d2833f2462177c0328025011e01ca017c53d03163474044400387b6007c2e8923101a2139c25d841d08b23c0c001803700ce3bec296818b004604340444003894a0f6c00f84bb0832174420e83a5091229f422c8edf24623af42ef912b0026159c01789b501e6000c1b189d8805f059c91f80968053130c260841d1611007e1ed801f1b5a213c75e913f0001007e017803f0052007a01fd23f028500be1ed802f033e050c75e8fbd007e010438f806702f617a42d6807280830f6c22c86d1097603dc23b80230112303c086403f805e050c1ed8ebd1f7a44ac25281d30bd2167c13483ef007e1b4404c8d3706c2191432786570136216201fc0251e320262017c3db007e00bc0e980250bd2154c2cf81ed008205e2017c03f008a17542a9802f00e501161ed8044807f0f6c279803f008b03442f48d49008900fe27985d5007d01060b380b10d021284314806a805f05e41158166803f0f6c75e8fbd247e059c0cf81d90bd2167c00f86d118462e9c0b680c909ae022403b823f2049007e1ed8ebd1f7a488200dc01f00b6004c017816700121874089801f019a20b43de807f00ce207400d87d3013e26ca00dc01b00f62172017c16702f600240aa815b0a7a17ac30d8075012a37241f0401f803e059c0898041001220b4288802f22fe015a017c1670012044c288808c803f004c020845f02ce002430e861b02261904403802f175644344d1814f003d02360b380090c3a044c224878302ce002408980191059015e02b808d238a2302046c26b17ca0232020c1670a7a03ec0bd804081b3124c1e8806f025a201a069c2e3077a164c81b811522963e74209846d071d033e00581088197004c42640c9832e03dc01140c78e564652061c04f100d02f61718fa28173004c17a401d884612144978987003a256a05bc7891bbe173a059c2e504264892056c013024901a63c2801a808f004c090400d80d200d41a4800c803702dc0598647002e12a441680e515ea16742cc8dc91e8e19cc29e85d1003614cc05c80cd118202b402340b98ce6006c13080b9118240f404140b9802633dc0a28baa80b7004c02d40b782d602ce009845f002e016e091805a80eb0a1c0208dfa8043004c179401d80ea0e9a008c03f0042004400e400180020d1a020c001008102260008088804f000401340b18002) (ReplayFast.packedGroup 5 0x2164018885b08763c22000c0cb0016215c00088511d7a00fc19983b70006217401a80c08017215c001885d000e039c03d80ca8007005c42c800701ce032c00f858110b612840018d8300da0b6c006870310ad001e01488550066217400388570016216c33f802e80171f440148855000e215c019885d0002214400b88590196084c01b91a7007e1b8c4038ee90eaa1ba405180810152194400982db22a20124395874d0a4a1e3400d876510a5001e3e8802910aa11640108f0b10b600e406587d100522154019885d002e2164003883b004611640108f0b10b615a401b82290b9e031c3ca40078fa200a442a803310ba005c42c802308b20084785885b0ad200dc005802b0b1a085c2e380cb0f121e4c1718d7d1a521b9c00e882d022a45448418413009200941a7800710a5002e32987d101be00dc0148855002e216422c848702122a5c1988025069e36e4005885280571f4406f802910aa00cc42e801710b2008c22c80211e16216c2b480370d760b6c10b80cb0b9e00746be878b0f26420c41685250e820cc4012878d0ef2214c024876480431f4401488550066217400b8859007a2144015802110b63bcc4298043008e20ec06f90b5019e11c2023c85913ce032a021c7d10052215401e8851005600cc42e801710b2008442d8ef310a60fb42b48023006e11642c6839b0b8e420c0a587888043116425080030596065402185a5073600846089082807b00a442a8037006621745c7885b0942000c0ca804305b6159c2c683c10f12032c11485ca80732e3c4284037805221541e683b7006e215a019c033107600e40148855006620ec01a88f08073037442b40338fa200a442a803910b2192c01980470052215401c885910ae00cc85083f310b500ce01e846f08ca1f4401488550d62032c01c8859075e017442b8229104e2144015803300ea216c2b48e7500f2396a01ec0cb0052215401c88590d6200f402e8857009e017e015810e809f1f4406586b10052215401c8859007a017442b8229075e192c22c803300ea216c2b48b4f131e02da019c033075e215c3e8802910aa201c28c804f01be39d472d84e90bf6081c1a990b510a50176325802910aa0004455803f10a2201c5a78082807b1f44014885500722164325803d10ae011e4558fb51cea3af440385fb00b2214c027807e807b032c114802910aa00e442c90a108761ac45a78dd31d0900e606587d10052215431e82e30072201c01e84eb008e000401a838d10a1011e3e8803d005221541718039100e13ac4d28856807b1f44014885505c618f422c8e8f016a00f442b8827045221440118d19056e20b40038853087a))) (q (q (ReplayFast.packedGroup 4 0x32c0008855000e0ebc66e87691a5202f2002c00101962154002805b001e2142002c00110aa001c0058851000a01f442e40058016214400080cb002a20ec42a80070026216400882c310b619fc00484710bf616340024013808a01647a34011800e000442a80cb01ce045c42c400b8002032c00a883b10aa001c073800b014a194c42c8eb5001b045c42d400b90ba032c003800110aa1114073849509621dd4395820d100e02b410983cb02d205ec5ac40038022216a000c00d000e032c00082290006217400990a1087629b441d800b0c96216c5a387c30f1e0062005c001019608a4001885d000e004c850843b14da20ec42d845724022144012801700160afc403804100ee019403181a90aba015c034400b8002032c114800310ba001c0058150802f004c850885b0002032c114800310ba001c41682b5216e1dca009c0010196000c42e805f0002032c114800310ba001c077883b0026201c03a89f710b5004e065800310ba000400383af00160afc28c8e530dea1d042a6400d8196000c42e885900024004003400b8002000c42e80070016035c42c400b800e012c403804d0082003400588530002000c42e8591042e032c5a782dd107601d4325885b087619d424d8b470e7e17ec3df80e90075002e000800310ba001c0658b4f2002) (ReplayFast.packedGroup 3 0xa004c00b000a000406580151076001c42a844500122164035853d10b606a472c88530ed6149404580070002032c004885910aa01ac42d8497088a3222004c00700022154004885b0196039c08b4009800e0004005800510aa111402a812d001212c43b58525002201bc4294011801601540bd812d00e6019c03080710c56128c043400b8016201a007c82d0196000442a800705c600b2005c00701960afc00280510002215426480098002125442a40058012001442b80cb042a000400a883b000e215422280d501a60b8c4288df50612009c01282c3056a201c42c882d008a010468d81a900c617ec14888528013)) (q (ReplayFast.packedGroup 1 0x34a405e80068007000c42c800110aa002441680070fde214c005805310ba032c15a80b28017000c42c80070196000442a80e70019000e0048001001e) (ReplayFast.packedGroup 0 0x32c00188570002215400287a70ed2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23154 : (runProg 6 (evenMask 217) (s23154,get4 s23154 0) p23154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h14 h15 h16 h23 h29 h30 h64 h72 h78 h79 h87 h92 h93 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u23 (R u15 (R u8 Z308 8) 15) 23)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4145 u14 14) u29 29) u78 78) u93 93)
  have u81 := (R (R (R (R Z4146 u14 14) u29 29) u78 78) u93 93)
  have u33 := (R (R (R (R Z4147 u14 14) u29 29) u78 78) u93 93)
  have u97 := (R (R (R (R Z4148 u14 14) u29 29) u78 78) u93 93)
  have u38 := (R (R (R (R (R Z5140 u14 14) u29 29) u78 78) u93 93) u102 102)
  have good : Claims4 f s23154 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z5023,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u23 (R Z1173 u7 7) 23),(R Z6907 u92 92),(R u23 (R Z1173 u7 7) 23),(R u23 (R Z1173 u7 7) 23)⟩,⟨Z2203,(R Z7578 u92 92),Z2203,Z2203⟩,Z2959⟩,⟨⟨(R u38 (R u8 Z263 8) 38),(R (R Z5175 u14 14) u78 78),(R u38 (R u8 Z263 8) 38),(R u38 (R u8 Z263 8) 38)⟩,⟨Z1365,Z7032,Z1365,Z1365⟩,⟨(R u109 Z2320 109),(R (R Z7732 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z613,Z6058,Z613,Z613⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z7238 u92 92),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u113 Z2603 113),Z3465⟩,⟨⟨Z1021,(R Z6594 u30 30),Z1021,Z1021⟩,⟨(R u38 Z1962 38),(R Z7388 u16 16),(R u38 Z1962 38),(R u38 Z1962 38)⟩,(R Z2781 u102 102),Z3813⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5096 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u8 Z1217 8),(R Z6929 u16 16),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u107 Z2230 107),(R (R Z7611 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2986⟩,⟨⟨(R u8 Z372 8),(R (R Z5192 u14 14) u78 78),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1415,(R (R Z7108 u7 7) u92 92),Z1415,Z1415⟩,⟨(R u109 Z2358 109),(R Z7776 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3203⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u79 79),(R Z6198 u30 30),(R (R (R Z827 u72 72) u78 78) u79 79),(R (R (R Z827 u72 72) u78 78) u79 79)⟩,⟨(R u38 Z1742 38),(R Z7293 u16 16),(R u38 Z1742 38),(R u38 Z1742 38)⟩,Z2651,Z3613⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R Z6713 u7 7),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z2038,Z7423,Z2038,Z2038⟩,Z2821,Z3859⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5131 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1301 u81 81) u93 93),Z6960,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R u43 Z2247 43),(R Z7650 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u43 Z3015 43)⟩,⟨⟨Z499,(R (R Z5455 u29 29) u93 93),Z499,Z499⟩,⟨Z1431,(R (R (R Z7169 u7 7) u64 64) u128 128),Z1431,Z1431⟩,⟨(R Z2485 u128 128),(R (R Z7829 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3255⟩,⟨⟨(R Z934 u81 81),Z6328,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u107 Z1830 107),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2674,Z3658⟩,⟨⟨Z1124,(R Z6775 u16 16),Z1124,Z1124⟩,⟨(R u8 Z2059 8),(R Z7451 u92 92),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2853,Z3883⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z5150 u14 14) u78 78),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1338,(R Z6993 u92 92),Z1338,Z1338⟩,⟨(R u45 Z2299 45),Z7682,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u107 Z554 107),(R (R Z5733 u29 29) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1579,(R Z7193 u30 30),Z1579,Z1579⟩,(R u49 Z2529 49),Z3392⟩,⟨⟨Z995,(R (R Z6490 u64 64) u128 128),Z995,Z995⟩,⟨Z1876,(R (R Z7344 u16 16) u30 30),Z1876,Z1876⟩,(R u113 Z2725 113),Z3719⟩,⟨⟨Z1141,(R (R Z6873 u64 64) u128 128),Z1141,Z1141⟩,⟨(R (R Z2097 u72 72) u102 102),Z7507,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,Z2885,(R (R Z4919 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5078 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 (R u8 Z1204 8) 23),(R (R Z6916 u64 64) u128 128),(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨(R u43 Z2212 43),Z7584,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2970⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R Z5180 u14 14) u78 78),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1398,(R (R Z7037 u7 7) u16 16),Z1398,Z1398⟩,⟨(R u109 Z2325 109),(R Z7744 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3153 u93 93)⟩,⟨⟨(R Z617 u92 92),Z6074,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7248 u30 30) u92 92),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2613 113),Z3493⟩,⟨⟨Z1028,Z6616,Z1028,Z1028⟩,⟨(R u38 Z1969 38),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u38 Z1969 38),(R u38 Z1969 38)⟩,(R Z2785 u102 102),Z3826⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5101 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1221 8),Z6934,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u107 Z2235 107),(R (R Z7629 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2990⟩,⟨⟨(R u65 Z434 65),(R (R Z5352 u29 29) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1419,(R Z7112 u7 7),Z1419,Z1419⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z906 u17 17),(R Z6250 u16 16),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R Z1779 u97 97) u102 102),(R (R Z7297 u16 16) u92 92),(R (R Z1779 u97 97) u102 102),(R (R Z1779 u97 97) u102 102)⟩,Z2659,Z3618⟩,⟨⟨Z1096,(R (R Z6730 u64 64) u128 128),Z1096,Z1096⟩,⟨Z2046,Z7429,Z2046,Z2046⟩,(R Z2836 u87 87),Z3864⟩⟩,⟨⟨⟨Z141,(R (R Z5136 u14 14) u78 78),Z141,Z141⟩,⟨(R (R Z1306 u81 81) u93 93),Z6965,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u43 Z2251 43),Z7663,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z506 u78 78),Z5614,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1437,(R Z7175 u16 16),Z1437,Z1437⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7836 u64 64) u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R Z3262 u128 128)⟩,⟨⟨Z982,(R (R Z6346 u64 64) u128 128),Z982,Z982⟩,⟨Z1850,(R (R Z7323 u16 16) u30 30),Z1850,Z1850⟩,Z2678,Z3677⟩,⟨⟨Z1129,(R (R Z6805 u64 64) u128 128),Z1129,Z1129⟩,⟨(R u38 Z2063 38),(R Z7459 u30 30),(R u38 Z2063 38),(R u38 Z2063 38)⟩,Z2863,(R (R Z4905 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z5154 u14 14) u78 78),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1342,(R (R (R Z7000 u64 64) u92 92) u128 128),Z1342,Z1342⟩,⟨(R u45 Z2308 45),(R Z7689 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3078 u64 64)⟩,⟨⟨Z579,Z5756,Z579,Z579⟩,⟨(R u23 (R u15 Z1589 15) 23),Z7216,(R u23 (R u15 Z1589 15) 23),(R u23 (R u15 Z1589 15) 23)⟩,(R u113 Z2550 113),Z3399⟩,⟨⟨Z1000,Z6510,Z1000,Z1000⟩,⟨Z1884,(R (R (R Z7353 u16 16) u30 30) u92 92),Z1884,Z1884⟩,(R u38 Z2748 38),Z3758⟩,⟨⟨Z1145,(R Z6889 u7 7),Z1145,Z1145⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7516,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2891 u128 128),Z4942⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5084 u14 14) u78 78),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u23 Z1208 23),(R Z6920 u16 16),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u43 Z2222 43),(R Z7593 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2975⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z5184 u14 14) u78 78),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1404,(R (R Z7056 u7 7) u16 16),Z1404,Z1404⟩,⟨Z2329,(R Z7764 u92 92),Z2329,Z2329⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R (R u15 Z747 15) u16 16) u47 47),(R (R Z6100 u64 64) u128 128),(R (R (R u15 Z747 15) u16 16) u47 47),(R (R (R u15 Z747 15) u16 16) u47 47)⟩,⟨Z1659,(R Z7257 u30 30),Z1659,Z1659⟩,Z2626,Z3540⟩,⟨⟨(R Z1037 u92 92),Z6638,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R (R Z2020 u7 7) u47 47),(R (R Z7410 u64 64) u128 128),(R (R Z2020 u7 7) u47 47),(R (R Z2020 u7 7) u47 47)⟩,(R u23 Z2796 23),Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5120 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1245,Z6938,Z1245,Z1245⟩,⟨(R u107 Z2239 107),Z7635,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2994⟩,⟨⟨(R u65 Z449 65),Z5376,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1423,(R (R Z7129 u7 7) u92 92),Z1423,Z1423⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z7796 u30 30) u64 64) u128 128),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3211⟩,⟨⟨Z922,(R Z6278 u16 16),Z922,Z922⟩,⟨Z1784,(R Z7305 u16 16),Z1784,Z1784⟩,Z2663,Z3633⟩,⟨⟨Z1102,(R Z6748 u16 16),Z1102,Z1102⟩,⟨(R u38 Z2050 38),(R Z7434 u92 92),(R u38 Z2050 38),(R u38 Z2050 38)⟩,Z2840,Z3874⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z5141 u14 14) u29 29) u78 78) u93 93),Z161,Z161⟩,⟨Z1311,(R Z6972 u92 92),Z1311,Z1311⟩,⟨(R u107 Z2271 107),Z7673,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z511 u78 78),(R (R Z5658 u29 29) u93 93),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1563,(R (R Z7179 u16 16) u30 30),Z1563,Z1563⟩,⟨(R u113 Z2511 113),Z7843,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3324⟩,⟨⟨(R Z986 u81 81),(R (R Z6448 u64 64) u128 128),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1859,(R Z7330 u16 16),Z1859,Z1859⟩,(R u49 Z2688 49),Z3684⟩,⟨⟨Z1133,(R Z6849 u30 30),Z1133,Z1133⟩,⟨(R u8 Z2067 8),Z7475,(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2867,(R (R (R (R Z4910 u14 14) u29 29) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5159 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1352,Z7012,Z1352,Z1352⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z7697 u30 30),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z592,Z5798,Z592,Z592⟩,⟨Z1605,Z7225,Z1605,Z1605⟩,(R u113 Z2554 113),Z3433⟩,⟨⟨Z1004,(R Z6546 u92 92),Z1004,Z1004⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,Z2756,Z3762⟩,⟨⟨(R u23 Z1150 23),(R Z6895 u7 7),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2924 113),Z4982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5090 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1212,(R Z6924 u16 16),Z1212,Z1212⟩,⟨(R u107 Z2226 107),(R Z7601 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2982⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z5188 u14 14) u78 78),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R Z1410 u92 92),(R (R (R (R Z7067 u7 7) u16 16) u64 64) u128 128),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z7772 u30 30),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3191⟩,⟨⟨Z822,(R Z6140 u7 7),Z822,Z822⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z7277 u64 64) u128 128),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,Z2647,Z3578⟩,⟨⟨Z1042,(R (R Z6688 u64 64) u128 128),Z1042,Z1042⟩,⟨Z2026,Z7415,Z2026,Z2026⟩,Z2815,Z3847⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5126 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z6945 u64 64) u128 128),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u43 Z2243 43),(R (R Z7643 u30 30) u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2998⟩,⟨⟨(R Z480 u14 14),Z5414,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1427,(R (R (R (R Z7144 u7 7) u30 30) u64 64) u128 128),Z1427,Z1427⟩,⟨Z2479,(R (R Z7814 u64 64) u128 128),Z2479,Z2479⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R Z930 u81 81),(R Z6312 u92 92),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u107 Z1818 107),(R Z7309 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2669,Z3652⟩,⟨⟨Z1111,(R Z6766 u16 16),Z1111,Z1111⟩,⟨Z2055,(R (R Z7444 u30 30) u92 92),Z2055,Z2055⟩,Z2846,Z3878⟩⟩,⟨⟨⟨Z181,(R (R (R (R Z5145 u14 14) u29 29) u78 78) u93 93),Z181,Z181⟩,⟨Z1321,(R (R Z6981 u64 64) u128 128),Z1321,Z1321⟩,⟨(R u107 Z2275 107),Z7678,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3052⟩,⟨⟨(R u43 (R u15 Z531 15) 43),(R (R Z5708 u29 29) u93 93),(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R (R Z7187 u16 16) u64 64) u128 128),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,(R u49 Z2523 49),Z3339⟩,⟨⟨Z991,(R Z6458 u30 30),Z991,Z991⟩,⟨Z1867,(R Z7337 u16 16),Z1867,Z1867⟩,(R u113 Z2714 113),Z3708⟩,⟨⟨Z1137,(R (R Z6862 u64 64) u128 128),Z1137,Z1137⟩,⟨Z2081,(R (R Z7485 u64 64) u128 128),Z2081,Z2081⟩,Z2873,(R (R Z4915 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5163 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1359 u92 92),(R (R Z7021 u64 64) u128 128),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2316 109),Z7708,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z604,Z6034,Z604,Z604⟩,⟨(R (R Z1623 u79 79) u87 87),(R Z7229 u30 30),(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,(R u113 Z2558 113),Z3460⟩,⟨⟨Z1009,(R (R (R Z6566 u64 64) u92 92) u128 128),Z1009,Z1009⟩,⟨(R u38 Z1949 38),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u38 Z1949 38),(R u38 Z1949 38)⟩,Z2771,Z3793⟩,⟨⟨(R u23 Z1161 23),Z6902,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2177,(R Z7569 u30 30),Z2177,Z2177⟩,Z2942,(R (R Z5007 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5075 u14 14) u78 78),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1201,Z6909,Z1201,Z1201⟩,⟨Z2204,(R Z7579 u30 30),Z2204,Z2204⟩,Z2962⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5176 u14 14) u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1371,(R (R Z7033 u64 64) u128 128),Z1371,Z1371⟩,⟨(R u109 Z2321 109),(R (R Z7733 u30 30) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z614 u92 92),(R Z6062 u92 92),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1647 u30 30) u64 64),Z7244,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u113 Z2604 113),Z3467⟩,⟨⟨Z1022,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1022,Z1022⟩,⟨(R u38 Z1964 38),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u38 Z1964 38),(R u38 Z1964 38)⟩,Z2782,Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5098 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1218 8),(R Z6930 u16 16),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u107 Z2232 107),(R (R Z7617 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2987⟩,⟨⟨(R (R u8 (R Z377 u7 7) 8) u16 16),(R (R Z5316 u29 29) u93 93),(R (R u8 (R Z377 u7 7) 8) u16 16),(R (R u8 (R Z377 u7 7) 8) u16 16)⟩,⟨Z1416,(R (R Z7109 u7 7) u30 30),Z1416,Z1416⟩,⟨(R u109 Z2361 109),(R Z7777 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3204⟩,⟨⟨(R (R Z828 u72 72) u79 79),Z6206,(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨(R Z1755 u33 33),(R Z7294 u16 16),(R Z1755 u33 33),(R Z1755 u33 33)⟩,Z2652,Z3614⟩,⟨⟨(R (R Z1093 u81 81) u93 93),(R Z6715 u16 16),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z2041,(R Z7424 u92 92),Z2041,Z2041⟩,Z2827,Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5132 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1302 u81 81) u93 93),(R Z6961 u92 92),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u43 Z2248 43),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u43 Z3018 43)⟩,⟨⟨Z500,(R (R Z5461 u29 29) u93 93),Z500,Z500⟩,⟨Z1432,(R (R (R Z7172 u7 7) u64 64) u128 128),Z1432,Z1432⟩,⟨(R Z2486 u128 128),(R (R Z7832 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u23 Z941 23),Z6332,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R Z1833 u97 97),(R Z7320 u16 16),(R Z1833 u97 97),(R Z1833 u97 97)⟩,Z2675,Z3671⟩,⟨⟨Z1125,(R Z6777 u16 16),Z1125,Z1125⟩,⟨(R u38 Z2060 38),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u38 Z2060 38),(R u38 Z2060 38)⟩,Z2856,Z3884⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5151 u14 14) u78 78),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1339,(R Z6995 u92 92),Z1339,Z1339⟩,⟨(R u45 Z2300 45),(R (R Z7684 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u107 Z558 107),(R (R Z5743 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u23 (R u15 Z1580 15) 23),Z7200,(R u23 (R u15 Z1580 15) 23),(R u23 (R u15 Z1580 15) 23)⟩,(R u49 Z2530 49),Z3394⟩,⟨⟨Z996,(R (R Z6492 u64 64) u128 128),Z996,Z996⟩,⟨Z1879,(R Z7347 u16 16),Z1879,Z1879⟩,(R u113 Z2726 113),Z3721⟩,⟨⟨Z1142,Z6874,Z1142,Z1142⟩,⟨(R (R Z2098 u72 72) u102 102),(R (R Z7511 u64 64) u128 128),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,(R Z2887 u128 128),(R (R Z4920 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5079 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1205 23),(R Z6917 u16 16),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u43 Z2213 43),Z7586,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2971⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5181 u14 14) u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1399,(R (R Z7053 u7 7) u16 16),Z1399,Z1399⟩,⟨(R u109 Z2326 109),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3158⟩,⟨⟨Z618,Z6078,Z618,Z618⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z7253 u92 92),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2614 113),Z3496⟩,⟨⟨Z1031,(R (R Z6626 u64 64) u128 128),Z1031,Z1031⟩,⟨Z1996,Z7399,Z1996,Z1996⟩,(R Z2786 u102 102),Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5115 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1238,Z6935,Z1238,Z1238⟩,⟨(R u107 Z2236 107),(R (R Z7632 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2991⟩,⟨⟨(R u65 Z437 65),Z5360,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1420,(R Z7114 u7 7),Z1420,Z1420⟩,⟨Z2435,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2435,Z2435⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z908 u17 17),(R (R Z6254 u16 16) u92 92),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1780 u97 97) u102 102),(R (R Z7298 u16 16) u30 30),(R (R Z1780 u97 97) u102 102),(R (R Z1780 u97 97) u102 102)⟩,Z2660,Z3619⟩,⟨⟨Z1098,(R (R Z6732 u7 7) u16 16),Z1098,Z1098⟩,⟨Z2047,Z7430,Z2047,Z2047⟩,(R Z2837 u87 87),Z3866⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z5137 u14 14) u78 78),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1307,Z6967,Z1307,Z1307⟩,⟨(R u43 Z2252 43),Z7665,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z507 u78 78),Z5634,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1556,(R Z7176 u16 16),Z1556,Z1556⟩,⟨(R u113 Z2506 113),Z7837,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3263⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z6348 u64 64) u128 128),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1853,(R Z7325 u16 16),Z1853,Z1853⟩,Z2679,Z3680⟩,⟨⟨Z1130,(R (R Z6828 u64 64) u128 128),Z1130,Z1130⟩,⟨(R u38 (R u8 Z2064 8) 38),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u38 (R u8 Z2064 8) 38),(R u38 (R u8 Z2064 8) 38)⟩,(R Z2864 u64 64),(R (R Z4906 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5155 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1343,(R Z7001 u30 30),Z1343,Z1343⟩,⟨(R u45 Z2309 45),(R Z7693 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3080⟩,⟨⟨(R Z587 u16 16),Z5757,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u23 Z1590 23),(R Z7217 u92 92),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u113 Z2551 113),Z3417⟩,⟨⟨Z1001,Z6518,Z1001,Z1001⟩,⟨Z1885,(R (R Z7356 u16 16) u92 92),Z1885,Z1885⟩,Z2749,Z3759⟩,⟨⟨Z1146,(R (R Z6892 u7 7) u30 30),Z1146,Z1146⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7523 u92 92),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z2892 u128 128),Z4949⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5085 u14 14) u78 78),Z35,Z35⟩,⟨(R u23 (R u8 Z1209 8) 23),(R Z6921 u16 16),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨(R u43 Z2223 43),(R Z7595 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2976⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5185 u14 14) u78 78),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1407 u92 92),(R (R (R Z7058 u7 7) u16 16) u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2330 45),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R (R u15 (R Z748 u7 7) 15) u16 16) u47 47),(R (R Z6108 u7 7) u16 16),(R (R (R u15 (R Z748 u7 7) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u7 7) 15) u16 16) u47 47)⟩,⟨Z1665,(R Z7263 u30 30),Z1665,Z1665⟩,Z2628,Z3553⟩,⟨⟨(R Z1039 u92 92),Z6646,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R Z2021 u7 7) u47 47),Z7411,(R (R Z2021 u7 7) u47 47),(R (R Z2021 u7 7) u47 47)⟩,(R u23 Z2797 23),Z3831⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5122 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1248 u72 72) u87 87),Z6940,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u107 Z2240 107),Z7639,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2995⟩,⟨⟨Z455,Z5379,Z455,Z455⟩,⟨Z1424,(R (R Z7135 u7 7) u92 92),Z1424,Z1424⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7807 u64 64) u128 128),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z924,(R (R (R Z6292 u16 16) u64 64) u128 128),Z924,Z924⟩,⟨(R u43 Z1789 43),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2665,Z3637⟩,⟨⟨Z1105,Z6757,Z1105,Z1105⟩,⟨(R u38 Z2051 38),Z7440,(R u38 Z2051 38),(R u38 Z2051 38)⟩,Z2841,Z3875⟩⟩,⟨⟨⟨Z165,(R (R (R (R Z5142 u14 14) u29 29) u78 78) u93 93),Z165,Z165⟩,⟨Z1315,(R Z6973 u30 30),Z1315,Z1315⟩,⟨(R u107 Z2272 107),Z7674,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z512,(R (R Z5659 u29 29) u93 93),Z512,Z512⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z7180 u16 16),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u113 Z2512 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3326⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z6452,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1862,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1862,Z1862⟩,(R u113 Z2708 113),Z3686⟩,⟨⟨Z1134,(R Z6850 u30 30),Z1134,Z1134⟩,⟨(R u8 Z2068 8),(R (R Z7478 u64 64) u128 128),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2869,(R (R Z4911 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5160 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1353,Z7014,Z1353,Z1353⟩,⟨(R u109 Z2313 109),(R Z7699 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z593,Z5807,Z593,Z593⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R Z7226 u64 64) u128 128),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,(R u113 Z2555 113),Z3434⟩,⟨⟨Z1005,(R Z6552 u92 92),Z1005,Z1005⟩,⟨(R u109 Z1930 109),(R (R Z7362 u16 16) u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2762,Z3763⟩,⟨⟨(R u23 Z1152 23),(R Z6898 u7 7),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2155,(R (R Z7545 u64 64) u128 128),Z2155,Z2155⟩,(R u113 Z2928 113),Z4988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5091 u14 14) u29 29) u78 78) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u8 Z1213 8),(R Z6925 u16 16),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u107 Z2227 107),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2983⟩,⟨⟨(R u8 Z365 8),(R (R Z5189 u14 14) u78 78),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1411 u92 92),(R Z7092 u7 7),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2335 45),(R Z7773 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3193⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u79 79),(R (R (R Z6166 u7 7) u64 64) u128 128),(R (R (R Z824 u72 72) u78 78) u79 79),(R (R (R Z824 u72 72) u78 78) u79 79)⟩,⟨(R (R Z1676 u92 92) u128 128),Z7288,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,Z2648,Z3579⟩,⟨⟨(R (R Z1067 u17 17) u29 29),Z6694,(R (R Z1067 u17 17) u29 29),(R (R Z1067 u17 17) u29 29)⟩,⟨Z2028,Z7417,Z2028,Z2028⟩,Z2816,Z3848⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z5127 u14 14) u29 29) u78 78) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1278 u17 17),(R Z6950 u30 30),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u43 Z2244 43),(R Z7644 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2999⟩,⟨⟨Z483,(R (R Z5432 u29 29) u93 93),Z483,Z483⟩,⟨Z1428,(R (R (R Z7151 u7 7) u64 64) u128 128),Z1428,Z1428⟩,⟨(R Z2482 u128 128),(R (R Z7816 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3237 u47 47)⟩,⟨⟨(R Z931 u81 81),Z6318,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u107 Z1819 107),(R (R Z7310 u16 16) u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2671,Z3653⟩,⟨⟨Z1114,(R Z6767 u16 16),Z1114,Z1114⟩,⟨(R u8 Z2056 8),(R Z7445 u92 92),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2847,Z3880⟩⟩,⟨⟨⟨Z182,(R (R (R (R Z5146 u14 14) u29 29) u78 78) u93 93),Z182,Z182⟩,⟨Z1322,Z6984,Z1322,Z1322⟩,⟨(R u107 Z2276 107),Z7679,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3061⟩,⟨⟨(R u107 Z542 107),(R (R Z5711 u29 29) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1572,Z7190,Z1572,Z1572⟩,(R u49 Z2524 49),Z3351⟩,⟨⟨Z992,Z6470,Z992,Z992⟩,⟨Z1869,(R Z7339 u16 16),Z1869,Z1869⟩,(R u113 Z2718 113),Z3710⟩,⟨⟨Z1138,Z6863,Z1138,Z1138⟩,⟨Z2083,(R (R Z7488 u64 64) u128 128),Z2083,Z2083⟩,Z2876,(R (R Z4916 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5164 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1360,Z7023,Z1360,Z1360⟩,⟨(R u109 Z2317 109),(R (R Z7711 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3105⟩,⟨⟨Z606,(R Z6038 u16 16),Z606,Z606⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),Z7230,(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,(R u49 Z2576 49),Z3462⟩,⟨⟨Z1016,(R (R (R Z6568 u64 64) u92 92) u128 128),Z1016,Z1016⟩,⟨(R u38 Z1955 38),(R Z7379 u16 16),(R u38 Z1955 38),(R u38 Z1955 38)⟩,Z2773,Z3794⟩,⟨⟨(R u23 Z1163 23),Z6904,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2178,Z7570,Z2178,Z2178⟩,Z2946,(R (R Z5009 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5076 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1202 23),Z6913,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2205,Z7580,Z2205,Z2205⟩,Z2965⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z5177 u14 14) u78 78),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1385,(R (R Z7035 u64 64) u128 128),Z1385,Z1385⟩,⟨(R u109 Z2322 109),(R (R Z7739 u30 30) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z615 u92 92),Z6070,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z7246,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2605 113),Z3488⟩,⟨⟨Z1025,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1025,Z1025⟩,⟨(R u38 Z1965 38),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u38 Z1965 38),(R u38 Z1965 38)⟩,(R Z2783 u102 102),Z3818⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5099 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1219,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1219,Z1219⟩,⟨(R u107 Z2233 107),Z7619,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2988⟩,⟨⟨(R (R u8 (R Z378 u7 7) 8) u16 16),Z5342,(R (R u8 (R Z378 u7 7) 8) u16 16),(R (R u8 (R Z378 u7 7) 8) u16 16)⟩,⟨Z1417,(R Z7110 u7 7),Z1417,Z1417⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z6218,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1771,(R Z7295 u16 16),Z1771,Z1771⟩,Z2653,Z3615⟩,⟨⟨(R (R (R Z1094 u81 81) u87 87) u93 93),Z6725,(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨Z2043,(R Z7425 u30 30),Z2043,Z2043⟩,Z2830,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5133 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1304 u81 81),(R Z6962 u30 30),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u43 Z2249 43),(R Z7656 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u107 Z3028 107)⟩,⟨⟨Z501,(R (R Z5587 u29 29) u93 93),Z501,Z501⟩,⟨Z1433,(R Z7173 u16 16),Z1433,Z1433⟩,⟨(R u49 Z2490 49),Z7833,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z960 u17 17),Z6334,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1837,(R Z7321 u16 16),Z1837,Z1837⟩,Z2676,Z3672⟩,⟨⟨Z1126,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1126,Z1126⟩,⟨(R u38 Z2061 38),(R Z7453 u30 30),(R u38 Z2061 38),(R u38 Z2061 38)⟩,Z2859,Z3885⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z5152 u14 14) u78 78),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1340,(R Z6997 u92 92),Z1340,Z1340⟩,⟨(R u45 Z2301 45),(R (R Z7686 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z559 u79 79),(R (R Z5744 u29 29) u93 93),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u23 Z1581 23),(R (R Z7201 u64 64) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u49 Z2532 49),Z3395⟩,⟨⟨Z997,(R Z6498 u30 30),Z997,Z997⟩,⟨Z1880,(R Z7349 u16 16),Z1880,Z1880⟩,Z2731,Z3735⟩,⟨⟨Z1143,(R (R Z6877 u64 64) u128 128),Z1143,Z1143⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z7512 u92 92),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,(R Z2888 u128 128),Z4939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5082 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1206 23),(R Z6918 u16 16),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u43 Z2214 43),(R (R Z7587 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2972⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R Z5182 u14 14) u78 78),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1400,(R (R Z7054 u7 7) u16 16),Z1400,Z1400⟩,⟨(R u109 Z2327 109),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),Z6086,(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨Z1653,(R Z7255 u92 92),Z1653,Z1653⟩,(R u113 Z2616 113),Z3498⟩,⟨⟨Z1034,(R (R Z6628 u64 64) u128 128),Z1034,Z1034⟩,⟨(R Z2017 u47 47),(R Z7401 u92 92),(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z2787,Z3828⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5116 u14 14) u29 29) u78 78) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1240,(R Z6936 u92 92),Z1240,Z1240⟩,⟨(R u107 Z2237 107),(R Z7633 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2992⟩,⟨⟨(R u65 Z440 65),(R (R Z5372 u29 29) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1421,(R (R (R Z7117 u7 7) u64 64) u128 128),Z1421,Z1421⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R (R Z7793 u30 30) u64 64) u128 128),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3209⟩,⟨⟨Z920,(R Z6266 u16 16),Z920,Z920⟩,⟨(R Z1781 u97 97),(R Z7301 u16 16),(R Z1781 u97 97),(R Z1781 u97 97)⟩,Z2661,Z3620⟩,⟨⟨Z1099,(R Z6736 u7 7),Z1099,Z1099⟩,⟨Z2048,Z7432,Z2048,Z2048⟩,(R Z2838 u87 87),Z3868⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R (R (R Z5138 u14 14) u29 29) u78 78) u93 93),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1309,(R (R Z6970 u64 64) u128 128),Z1309,Z1309⟩,⟨(R u107 Z2269 107),(R (R Z7666 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z508 u78 78),(R (R Z5653 u29 29) u93 93),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1558,(R Z7177 u16 16),Z1558,Z1558⟩,⟨(R u113 Z2507 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3317⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z6400 u64 64) u128 128),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1856,(R Z7327 u16 16),Z1856,Z1856⟩,Z2680,Z3682⟩,⟨⟨Z1131,(R Z6840 u92 92),Z1131,Z1131⟩,⟨(R u38 (R u8 Z2065 8) 38),Z7464,(R u38 (R u8 Z2065 8) 38),(R u38 (R u8 Z2065 8) 38)⟩,(R Z2865 u64 64),(R (R Z4908 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5156 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1350,(R Z7005 u30 30),Z1350,Z1350⟩,⟨(R u45 Z2310 45),(R Z7695 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3092⟩,⟨⟨(R Z588 u16 16),Z5779,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u15 Z1591 15),Z7219,(R u15 Z1591 15),(R u15 Z1591 15)⟩,(R u113 Z2552 113),Z3418⟩,⟨⟨Z1002,Z6520,Z1002,Z1002⟩,⟨Z1887,(R (R Z7358 u16 16) u92 92),Z1887,Z1887⟩,(R u38 Z2750 38),Z3760⟩,⟨⟨Z1147,(R Z6893 u7 7),Z1147,Z1147⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7526 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u49 Z2902 49),(R (R Z4980 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5086 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1210 23),(R (R Z6922 u16 16) u92 92),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u43 Z2224 43),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2978⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (R Z5186 u14 14) u78 78),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R Z1408 u92 92),(R (R (R Z7059 u7 7) u16 16) u30 30),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R (R Z7768 u64 64) u92 92) u128 128),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R (R (R u15 (R Z749 u7 7) 15) u16 16) u47 47),(R Z6122 u7 7),(R (R (R u15 (R Z749 u7 7) 15) u16 16) u47 47),(R (R (R u15 (R Z749 u7 7) 15) u16 16) u47 47)⟩,⟨(R Z1672 u92 92),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z1672 u92 92),(R Z1672 u92 92)⟩,Z2645,Z3572⟩,⟨⟨(R Z1040 u92 92),Z6658,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R (R Z2022 u7 7) u47 47),Z7412,(R (R Z2022 u7 7) u47 47),(R (R Z2022 u7 7) u47 47)⟩,(R u23 Z2807 23),Z3832⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5124 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1250 u72 72) u87 87),Z6942,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u107 Z2241 107),Z7641,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2996⟩,⟨⟨Z459,Z5399,Z459,Z459⟩,⟨Z1425,(R (R (R (R Z7136 u7 7) u64 64) u92 92) u128 128),Z1425,Z1425⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7811 u64 64) u128 128),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z926,Z6302,Z926,Z926⟩,⟨(R Z1807 u33 33),(R Z7307 u16 16),(R Z1807 u33 33),(R Z1807 u33 33)⟩,Z2666,Z3639⟩,⟨⟨Z1107,(R Z6764 u16 16),Z1107,Z1107⟩,⟨(R u38 Z2052 38),Z7442,(R u38 Z2052 38),(R u38 Z2052 38)⟩,Z2843,Z3876⟩⟩,⟨⟨⟨Z175,(R (R (R (R Z5143 u14 14) u29 29) u78 78) u93 93),Z175,Z175⟩,⟨Z1316,Z6974,Z1316,Z1316⟩,⟨(R u107 Z2273 107),Z7675,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R (R Z5660 u29 29) u93 93),(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z7184 u16 16),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 Z2515 113),(R (R Z7851 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3328⟩,⟨⟨Z989,(R Z6454 u92 92),Z989,Z989⟩,⟨Z1863,(R Z7332 u16 16),Z1863,Z1863⟩,(R u113 Z2712 113),Z3688⟩,⟨⟨Z1135,(R Z6851 u30 30),Z1135,Z1135⟩,⟨(R u8 Z2069 8),(R (R Z7482 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2870,(R (R Z4912 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z5161 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1354 u92 92),(R (R Z7015 u64 64) u128 128),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2314 109),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3102 u92 92)⟩,⟨⟨Z596,Z5843,Z596,Z596⟩,⟨(R (R Z1620 u87 87) u93 93),Z7227,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,(R u113 Z2556 113),Z3437⟩,⟨⟨Z1006,(R Z6554 u92 92),Z1006,Z1006⟩,⟨(R u109 Z1931 109),(R (R Z7366 u16 16) u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2764,Z3764⟩,⟨⟨(R u23 Z1155 23),(R (R (R Z6900 u7 7) u64 64) u128 128),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2175,Z7567,Z2175,Z2175⟩,(R u113 Z2934 113),(R (R Z4991 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5093 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1214,(R Z6927 u16 16),Z1214,Z1214⟩,⟨(R u107 Z2228 107),Z7608,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2984⟩,⟨⟨(R u8 Z366 8),(R (R Z5190 u14 14) u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1412,(R (R Z7097 u7 7) u92 92),Z1412,Z1412⟩,⟨(R u45 (R u38 Z2337 38) 45),(R Z7774 u30 30),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,Z3201⟩,⟨⟨(R (R (R Z825 u72 72) u78 78) u79 79),(R Z6170 u16 16),(R (R (R Z825 u72 72) u78 78) u79 79),(R (R (R Z825 u72 72) u78 78) u79 79)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z7289 u64 64) u128 128),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,Z2649,Z3581⟩,⟨⟨(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R Z6708 u64 64) u128 128),(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,⟨Z2029,Z7419,Z2029,Z2029⟩,Z2818,Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5128 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1283,(R (R Z6958 u64 64) u128 128),Z1283,Z1283⟩,⟨(R u43 Z2245 43),(R Z7647 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u43 Z3005 43)⟩,⟨⟨Z488,(R (R Z5443 u29 29) u93 93),Z488,Z488⟩,⟨Z1429,(R Z7161 u7 7),Z1429,Z1429⟩,⟨Z2483,(R (R Z7817 u64 64) u128 128),Z2483,Z2483⟩,Z3250⟩,⟨⟨(R Z932 u81 81),Z6320,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u107 Z1827 107),(R Z7316 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2672,Z3654⟩,⟨⟨Z1122,(R (R Z6769 u16 16) u92 92),Z1122,Z1122⟩,⟨Z2057,(R Z7448 u92 92),Z2057,Z2057⟩,Z2850,Z3881⟩⟩,⟨⟨⟨Z183,(R (R (R (R Z5147 u14 14) u29 29) u78 78) u93 93),Z183,Z183⟩,⟨Z1323,Z6988,Z1323,Z1323⟩,⟨(R u107 Z2277 107),Z7680,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3067⟩,⟨⟨(R u107 Z547 107),(R (R Z5716 u29 29) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u23 Z1577 23),Z7191,(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u49 Z2526 49),Z3357⟩,⟨⟨Z993,Z6476,Z993,Z993⟩,⟨Z1873,(R Z7341 u16 16),Z1873,Z1873⟩,(R u113 Z2719 113),Z3712⟩,⟨⟨Z1139,Z6864,Z1139,Z1139⟩,⟨Z2092,(R Z7491 u92 92),Z2092,Z2092⟩,Z2878,(R (R Z4917 u14 14) u78 78)⟩⟩,⟨⟨⟨Z244,(R (R Z5172 u14 14) u78 78),Z244,Z244⟩,⟨Z1361,(R (R Z7026 u64 64) u128 128),Z1361,Z1361⟩,⟨(R u109 Z2318 109),Z7728,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z609,Z6042,Z609,Z609⟩,⟨Z1625,Z7234,Z1625,Z1625⟩,(R u49 Z2579 49),Z3463⟩,⟨⟨Z1018,(R Z6574 u30 30),Z1018,Z1018⟩,⟨(R u38 Z1956 38),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u38 Z1956 38),(R u38 Z1956 38)⟩,Z2775,Z3799⟩,⟨⟨(R u23 Z1166 23),Z6905,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2201,Z7574,Z2201,Z2201⟩,Z2947,(R (R Z5011 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5077 u14 14) u29 29) u78 78) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1203 23),Z6915,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2206,Z7582,Z2206,Z2206⟩,Z2968⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z5179 u14 14) u78 78),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1397,(R (R Z7036 u64 64) u128 128),Z1397,Z1397⟩,⟨(R u109 Z2323 109),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z616 u92 92),Z6072,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7247 u64 64) u128 128),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2612 113),Z3491⟩,⟨⟨Z1027,Z6606,Z1027,Z1027⟩,⟨(R u38 Z1967 38),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u38 Z1967 38),(R u38 Z1967 38)⟩,(R Z2784 u102 102),Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5100 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u8 Z1220 8),Z6933,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u107 Z2234 107),(R (R Z7626 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2989⟩,⟨⟨(R u1 Z414 1),Z5349,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1418,(R Z7111 u7 7),Z1418,Z1418⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7782 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z894,(R (R Z6230 u64 64) u128 128),Z894,Z894⟩,⟨(R (R Z1778 u97 97) u102 102),(R Z7296 u16 16),(R (R Z1778 u97 97) u102 102),(R (R Z1778 u97 97) u102 102)⟩,Z2654,Z3616⟩,⟨⟨Z1095,Z6726,Z1095,Z1095⟩,⟨Z2044,Z7426,Z2044,Z2044⟩,(R Z2835 u87 87),Z3863⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5135 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1305 u81 81) u93 93),Z6963,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R u43 Z2250 43),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3031 107)⟩,⟨⟨Z505,(R (R Z5602 u29 29) u93 93),Z505,Z505⟩,⟨Z1434,(R Z7174 u16 16),Z1434,Z1434⟩,⟨(R u49 Z2496 49),Z7834,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3261 u128 128)⟩,⟨⟨Z971,Z6336,Z971,Z971⟩,⟨Z1849,(R (R Z7322 u16 16) u92 92),Z1849,Z1849⟩,Z2677,Z3675⟩,⟨⟨Z1128,(R (R Z6792 u64 64) u128 128),Z1128,Z1128⟩,⟨(R u38 (R u8 Z2062 8) 38),(R Z7457 u30 30),(R u38 (R u8 Z2062 8) 38),(R u38 (R u8 Z2062 8) 38)⟩,(R Z2861 u64 64),Z3886⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z5153 u14 14) u78 78),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1341,(R Z6999 u92 92),Z1341,Z1341⟩,⟨(R u45 Z2306 45),(R (R Z7687 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3077 u64 64)⟩,⟨⟨Z565,(R (R Z5746 u29 29) u93 93),Z565,Z565⟩,⟨(R u15 Z1582 15),Z7215,(R u15 Z1582 15),(R u15 Z1582 15)⟩,(R u113 Z2549 113),Z3397⟩,⟨⟨Z998,Z6506,Z998,Z998⟩,⟨Z1882,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1882,Z1882⟩,Z2734,Z3756⟩,⟨⟨Z1144,(R (R Z6885 u7 7) u16 16),Z1144,Z1144⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z7513 u30 30),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,(R Z2890 u128 128),(R (R Z4941 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5083 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 (R u8 Z1207 8) 23),(R Z6919 u16 16),(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨(R u43 Z2216 43),(R Z7589 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2973⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R Z5183 u14 14) u78 78),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1403,(R (R Z7055 u7 7) u16 16),Z1403,Z1403⟩,⟨(R u109 Z2328 109),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),Z6094,(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47)⟩,⟨Z1654,(R (R (R Z7256 u64 64) u92 92) u128 128),Z1654,Z1654⟩,(R u113 Z2617 113),Z3517⟩,⟨⟨(R Z1036 u92 92),Z6630,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R (R Z2018 u7 7) u47 47),Z7406,(R (R Z2018 u7 7) u47 47),(R (R Z2018 u7 7) u47 47)⟩,Z2795,Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5118 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1242,(R Z6937 u30 30),Z1242,Z1242⟩,⟨(R u107 Z2238 107),(R Z7634 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2993⟩,⟨⟨(R u65 Z446 65),Z5373,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1422,(R (R Z7118 u7 7) u92 92),Z1422,Z1422⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R (R Z7795 u30 30) u64 64) u128 128),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,(R Z3210 u128 128)⟩,⟨⟨Z921,(R Z6270 u16 16),Z921,Z921⟩,⟨(R (R Z1782 u97 97) u102 102),(R Z7303 u16 16),(R (R Z1782 u97 97) u102 102),(R (R Z1782 u97 97) u102 102)⟩,Z2662,Z3632⟩,⟨⟨Z1101,(R (R Z6739 u7 7) u30 30),Z1101,Z1101⟩,⟨Z2049,(R (R Z7433 u64 64) u128 128),Z2049,Z2049⟩,(R Z2839 u87 87),Z3873⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R (R (R Z5139 u14 14) u29 29) u78 78) u93 93),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1310,Z6971,Z1310,Z1310⟩,⟨(R u107 Z2270 107),Z7667,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z510 u78 78),(R (R Z5657 u29 29) u93 93),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1560,(R (R Z7178 u16 16) u92 92),Z1560,Z1560⟩,⟨(R u113 Z2508 113),(R (R Z7842 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3318⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z6446 u64 64) u128 128),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1858,(R Z7328 u16 16),Z1858,Z1858⟩,(R u49 Z2682 49),Z3683⟩,⟨⟨Z1132,(R (R (R Z6847 u64 64) u92 92) u128 128),Z1132,Z1132⟩,⟨Z2066,(R (R Z7467 u64 64) u128 128),Z2066,Z2066⟩,(R Z2866 u64 64),(R (R Z4909 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5158 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1351,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1351,Z1351⟩,⟨(R u45 Z2311 45),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z590 u16 16),Z5784,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u23 (R u15 Z1592 15) 23),Z7223,(R u23 (R u15 Z1592 15) 23),(R u23 (R u15 Z1592 15) 23)⟩,(R u113 Z2553 113),Z3432⟩,⟨⟨Z1003,(R (R Z6534 u30 30) u92 92),Z1003,Z1003⟩,⟨Z1888,(R (R Z7360 u16 16) u92 92),Z1888,Z1888⟩,(R u38 Z2754 38),Z3761⟩,⟨⟨(R u23 Z1149 23),(R Z6894 u7 7),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2921 113),Z4981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5087 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 (R u8 Z1211 8) 23),(R (R Z6923 u16 16) u30 30),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z7597 u30 30),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z2979⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R Z5187 u14 14) u78 78),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R Z1409 u92 92),(R (R Z7066 u7 7) u16 16),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2332 45),(R Z7771 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3189⟩,⟨⟨(R (R u15 (R Z750 u7 7) 15) u47 47),(R (R Z6134 u7 7) u30 30),(R (R u15 (R Z750 u7 7) 15) u47 47),(R (R u15 (R Z750 u7 7) 15) u47 47)⟩,⟨(R (R Z1673 u92 92) u128 128),Z7268,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,Z2646,Z3575⟩,⟨⟨(R Z1041 u92 92),(R (R Z6672 u64 64) u128 128),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2025,(R Z7414 u30 30),Z2025,Z2025⟩,Z2808,Z3843⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5125 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z6944,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2242,(R (R Z7642 u64 64) u128 128),Z2242,Z2242⟩,Z2997⟩,⟨⟨Z475,Z5402,Z475,Z475⟩,⟨Z1426,(R (R Z7139 u7 7) u30 30),Z1426,Z1426⟩,⟨Z2476,Z7813,Z2476,Z2476⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z927,Z6304,Z927,Z927⟩,⟨(R u107 Z1815 107),(R Z7308 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2668,Z3649⟩,⟨⟨Z1108,(R Z6765 u16 16),Z1108,Z1108⟩,⟨(R u38 (R u8 Z2053 8) 38),(R (R Z7443 u64 64) u128 128),(R u38 (R u8 Z2053 8) 38),(R u38 (R u8 Z2053 8) 38)⟩,Z2844,Z3877⟩⟩,⟨⟨⟨Z176,(R (R (R (R Z5144 u14 14) u29 29) u78 78) u93 93),Z176,Z176⟩,⟨Z1317,Z6978,Z1317,Z1317⟩,⟨(R u107 Z2274 107),(R (R Z7677 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3047⟩,⟨⟨(R u43 Z522 43),(R (R Z5662 u29 29) u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z7186 u16 16),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3337⟩,⟨⟨Z990,(R Z6456 u92 92),Z990,Z990⟩,⟨Z1864,(R (R Z7333 u16 16) u92 92),Z1864,Z1864⟩,(R u113 Z2713 113),Z3707⟩,⟨⟨Z1136,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1136,Z1136⟩,⟨Z2080,Z7484,Z2080,Z2080⟩,Z2872,(R (R Z4914 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5162 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1355 u92 92),Z7016,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2315 109),Z7706,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z602,(R Z5994 u30 30),Z602,Z602⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),(R Z7228 u92 92),(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,(R u113 Z2557 113),Z3439⟩,⟨⟨Z1007,(R Z6556 u92 92),Z1007,Z1007⟩,⟨(R (R Z1939 u97 97) u102 102),(R (R Z7368 u16 16) u30 30),(R (R Z1939 u97 97) u102 102),(R (R Z1939 u97 97) u102 102)⟩,Z2769,Z3765⟩,⟨⟨(R u23 Z1159 23),(R Z6901 u16 16),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2176,(R Z7568 u92 92),Z2176,Z2176⟩,(R u113 Z2937 113),(R (R Z5002 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5095 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1216,(R Z6928 u16 16),Z1216,Z1216⟩,⟨(R u107 Z2229 107),Z7610,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2985⟩,⟨⟨(R u8 Z369 8),(R (R Z5191 u14 14) u78 78),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1414,(R Z7100 u7 7),Z1414,Z1414⟩,⟨(R u109 Z2356 109),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3202⟩,⟨⟨(R (R Z826 u78 78) u79 79),Z6186,(R (R Z826 u78 78) u79 79),(R (R Z826 u78 78) u79 79)⟩,⟨Z1731,(R (R Z7292 u64 64) u128 128),Z1731,Z1731⟩,Z2650,Z3585⟩,⟨⟨(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R Z6712 u64 64) u128 128),(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,⟨Z2032,(R (R Z7422 u64 64) u128 128),Z2032,Z2032⟩,Z2819,Z3858⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5129 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1284,Z6959,Z1284,Z1284⟩,⟨(R u43 Z2246 43),(R Z7648 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u43 Z3009 43)⟩,⟨⟨Z489,(R (R Z5454 u29 29) u93 93),Z489,Z489⟩,⟨Z1430,(R (R (R Z7162 u7 7) u64 64) u128 128),Z1430,Z1430⟩,⟨(R Z2484 u128 128),(R (R Z7822 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3252⟩,⟨⟨(R Z933 u81 81),Z6326,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u107 Z1828 107),(R Z7318 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2673,Z3656⟩,⟨⟨Z1123,(R Z6774 u16 16),Z1123,Z1123⟩,⟨(R u8 Z2058 8),(R Z7449 u92 92),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2852,Z3882⟩⟩,⟨⟨⟨Z187,(R (R Z5148 u14 14) u78 78),Z187,Z187⟩,⟨Z1327,(R (R Z6991 u64 64) u128 128),Z1327,Z1327⟩,⟨(R u107 Z2278 107),(R (R Z7681 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3068⟩,⟨⟨(R u107 Z548 107),(R (R Z5720 u29 29) u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u15 Z1578 15),(R Z7192 u92 92),(R u15 Z1578 15),(R u15 Z1578 15)⟩,(R u49 Z2528 49),Z3359⟩,⟨⟨Z994,Z6486,Z994,Z994⟩,⟨Z1875,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1875,Z1875⟩,(R u113 Z2720 113),Z3713⟩,⟨⟨Z1140,(R (R Z6868 u64 64) u128 128),Z1140,Z1140⟩,⟨(R Z2096 u102 102),(R Z7502 u92 92),(R Z2096 u102 102),(R Z2096 u102 102)⟩,Z2879,(R (R Z4918 u14 14) u78 78)⟩⟩,⟨⟨⟨Z247,(R (R Z5173 u14 14) u78 78),Z247,Z247⟩,⟨Z1362,(R (R Z7030 u64 64) u128 128),Z1362,Z1362⟩,⟨(R u109 Z2319 109),(R (R Z7729 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z612 u92 92),Z6044,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1630,(R (R Z7237 u64 64) u128 128),Z1630,Z1630⟩,(R u113 Z2602 113),Z3464⟩,⟨⟨Z1019,(R Z6586 u30 30),Z1019,Z1019⟩,⟨(R u38 Z1959 38),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u38 Z1959 38),(R u38 Z1959 38)⟩,Z2778,Z3800⟩,⟨⟨(R u23 (R Z1172 u7 7) 23),Z6906,(R u23 (R Z1172 u7 7) 23),(R u23 (R Z1172 u7 7) 23)⟩,⟨Z2202,(R (R Z7577 u64 64) u128 128),Z2202,Z2202⟩,Z2958,Z5018⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23154 ok23154)
