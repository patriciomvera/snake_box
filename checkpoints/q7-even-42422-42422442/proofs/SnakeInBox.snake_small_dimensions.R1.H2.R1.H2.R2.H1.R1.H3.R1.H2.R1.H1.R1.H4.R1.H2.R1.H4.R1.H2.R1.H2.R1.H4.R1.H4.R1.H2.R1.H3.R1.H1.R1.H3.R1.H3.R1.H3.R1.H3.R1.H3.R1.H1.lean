import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s23488 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087719478) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 936823495659749384) (lf 1368103) (lf 1368103)) (lf 1990867) (lf 7852564565)) (node (node (lf 10268844169) (lf 83572547584016) (lf 10268844169) (lf 10268844169)) (node (lf 133602945163411) (lf 1098966279941685268) (lf 133602945163411) (lf 133602945163411)) (lf 2056415) (lf 3252619)) (node (node (lf 10035389073414974177288) (lf 113260301500446) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7822338331541218279556) (lf 1153055660864077932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16443580645) (lf 3211583)) (node (node (lf 88520954912905) (lf 13691781196) (lf 88520954912905) (lf 88520954912905)) (lf 8707854109071898083468) (lf 1080994218402152652) (lf 3375473))) (node (node (node (lf 7158066364012550996100) (lf 14227767331) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416491657) (lf 140753326932051) (lf 12416491657) (lf 12416491657)) (lf 729159) (lf 17114783975)) (node (node (lf 11476787339) (lf 109960827043856) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669491) (lf 129753110380592) (lf 135802102669491) (lf 135802102669491)) (lf 1843423) (lf 3457297)) (node (node (lf 82814444134824463330082835) (lf 15033794656) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 57729796874311) (lf 7986798631) (lf 3490121)) (node (node (lf 221205) (lf 123158993305676) (lf 221205) (lf 221205)) (lf 62127843434573) (lf 140203907735783) (lf 3219847))) (node (node (node (lf 11074183301) (lf 17047249022) (lf 11074183301) (lf 11074183301)) (node (lf 15772115115) (lf 7674674271766769500168) (lf 15772115115) (lf 15772115115)) (lf 2023623) (lf 17114816755)) (node (node (lf 918828891648401546) (lf 927836091439497240) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 102816283967642) (lf 1062963872007028816) (lf 102816283967642) (lf 102816283967642)) (lf 9445746397716005126304) (lf 3440927)) (node (node (lf 83572884127876) (lf 954873083708735560) (lf 83572884127876) (lf 83572884127876)) (lf 1663051) (lf 16175145189) (lf 3490133)) (node (node (lf 999886538786652302) (lf 16107110512) (lf 999886538786652302) (lf 999886538786652302)) (lf 62127843385361) (lf 62129856913457) (lf 9664225296))) (node (node (node (lf 1122313) (lf 116561320345684) (lf 1122313) (lf 1122313)) (node (lf 15973302438) (lf 76969975087116) (lf 15973302438) (lf 15973302438)) (lf 14564368537) (lf 1153061709118619870)) (node (node (lf 113810124955787) (lf 102264782913560) (lf 113810124955787) (lf 113810124955787)) (node (lf 614467) (lf 140751447654448) (lf 614467) (lf 614467)) (lf 1892547) (lf 3178801)) (node (node (lf 12282175639) (lf 113261912113206) (lf 12282175639) (lf 12282175639)) (lf 44535388872717) (lf 16040943787) (lf 3162467)) (node (node (lf 303139) (lf 116561118969940) (lf 303139) (lf 303139)) (lf 123709085556881) (lf 1085498367919587536) (lf 954870333587488792)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1597626) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1499303) (lf 91270203203622) (lf 1499303) (lf 1499303)) (lf 12544308436063486623812) (lf 134706416615636)) (node (node (lf 7379382255801213173892) (lf 11543904272) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1089971177395601554) (lf 9002893894868871446548) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 2056395) (lf 3326211)) (node (node (lf 79724190736521) (lf 10604183582) (lf 79724190736521) (lf 79724190736521)) (lf 1630279) (lf 15906676933) (lf 3350935)) (node (node (lf 7969822190145161576596) (lf 16107700336) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 100949364644900102929465358) (lf 1080994217999302828) (lf 3506545))) (node (node (node (lf 4630585349) (lf 15033172003) (lf 4630585349) (lf 4630585349)) (node (lf 127555698213028) (lf 7674485120582419595272) (lf 127555698213028) (lf 127555698213028)) (lf 679959) (lf 66528440295481)) (node (node (lf 5167489035) (lf 123154966773776) (lf 5167489035) (lf 5167489035)) (node (lf 1107986675685179542) (lf 1098976176351641650) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1843297) (lf 3375385)) (node (node (lf 12013756563) (lf 102266796605494) (lf 12013756563) (lf 12013756563)) (lf 57729796874249) (lf 15638257863) (lf 3457357)) (node (node (lf 1302559) (lf 116562057658446) (lf 1302559) (lf 1302559)) (lf 44535523123217) (lf 17114734831) (lf 3441021))) (node (node (node (lf 1105927) (lf 1144021519950659638) (lf 1105927) (lf 1105927)) (node (lf 130303739125901) (lf 8707800026287440527368) (lf 130303739125901) (lf 130303739125901)) (lf 6510288981) (lf 16846250171)) (node (node (lf 17043571204103) (lf 100065759117336) (lf 17043571204103) (lf 17043571204103)) (node (lf 69823216672799) (lf 1099005863165591656) (lf 69823216672799) (lf 69823216672799)) (lf 876647) (lf 3178789)) (node (node (lf 116558434312324) (lf 112161729740876) (lf 116558434312324) (lf 116558434312324)) (lf 7181295691) (lf 1925227) (lf 3424599)) (node (node (lf 106113677910161) (lf 102266796179510) (lf 106113677910161) (lf 106113677910161)) (lf 132505178595533) (lf 13577312605488510795824) (lf 900827137522073616))) (node (node (node (lf 40133852209157) (lf 139650862964862) (lf 40133852209157) (lf 40133852209157)) (node (lf 20401496080) (lf 1153029266142167052) (lf 20401496080) (lf 20401496080)) (lf 778315) (lf 141304358904033)) (node (node (lf 13892706439) (lf 819749700785061918) (lf 13892706439) (lf 13892706439)) (node (lf 1613893) (lf 9002947964452679057476) (lf 1613893) (lf 1613893)) (lf 1990851) (lf 3326257)) (node (node (lf 12282224791) (lf 12214796342) (lf 12282224791) (lf 12282224791)) (lf 12248998395249496195084) (lf 7584194667) (lf 3309923)) (node (node (lf 1351843) (lf 918844288031883336) (lf 1351843) (lf 1351843)) (lf 132505178546321) (lf 7852679219) (lf 10940039198)))) (node (node (node (node (lf 1597573) (lf 1597632) (lf 1597573) (lf 1597573)) (node (lf 15503646887) (lf 114359947386960) (lf 15503646887) (lf 15503646887)) (lf 134705007206597) (lf 8523817079)) (node (node (lf 5033271307) (lf 918828891647868944) (lf 5033271307) (lf 5033271307)) (node (lf 31339772796967) (lf 1153055654958497812) (lf 31339772796967) (lf 31339772796967)) (lf 15101305045) (lf 3547567)) (node (node (lf 114909770817677) (lf 8265096195010743402526) (lf 114909770817677) (lf 114909770817677)) (lf 15503794375) (lf 15369543845) (lf 3260741)) (node (node (lf 1269787) (lf 113263120072776) (lf 1269787) (lf 1269787)) (lf 8781650092566125297862) (lf 69826572574799) (lf 3375481))) (node (node (node (lf 4630683653) (lf 16107724912) (lf 4630683653) (lf 4630683653)) (node (lf 163830118498314) (lf 1062937482117349384) (lf 163830118498314) (lf 163830118498314)) (lf 103367511432038938879508502) (lf 113643491687329514818043960)) (node (node (lf 95117487743115) (lf 105562780925968) (lf 95117487743115) (lf 95117487743115)) (node (lf 171527639580696) (lf 1071957877122252856) (lf 171527639580696) (lf 171527639580696)) (lf 193520556818512) (lf 3490073)) (node (node (lf 5704425491) (lf 100067101835318) (lf 5704425491) (lf 5704425491)) (lf 99135754527527676485861384) (lf 66528037642343) (lf 3440975)) (node (node (lf 10551960982613777367054) (lf 139651802185806) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 53331750395977) (lf 17114718439) (lf 3408255))) (node (node (node (lf 2617368583) (lf 109964250529864) (lf 2617368583) (lf 2617368583)) (node (lf 129753983303820) (lf 6789041407241773760524) (lf 129753983303820) (lf 129753983303820)) (lf 6510288969) (lf 208915397509228)) (node (node (lf 87420906365067) (lf 112160387203096) (lf 87420906365067) (lf 87420906365067)) (node (lf 141300197695649) (lf 1099009161700474990) (lf 141300197695649) (lf 141300197695649)) (lf 106994141370981130044981282) (lf 3162407)) (node (node (lf 1677910023) (lf 1080980470345105492) (lf 1677910023) (lf 1677910023)) (lf 13758980235) (lf 7449960523) (lf 3318163)) (node (node (lf 123705863905425) (lf 954868686333313078) (lf 123705863905425) (lf 123705863905425)) (lf 114912858284177) (lf 141303419363565) (lf 10200834072))) (node (node (node (lf 9740205143287027277828) (lf 1080973874818842696) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 167133284016144) (lf 1153051256375050252) (lf 167133284016144) (lf 167133284016144)) (lf 1007691) (lf 141304291786976)) (node (node (lf 9346855575561) (lf 1080958479173025822) (lf 9346855575561) (lf 9346855575561)) (node (lf 97926681115943859833552900) (lf 1153052359644790852) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315726437) (lf 3277107)) (node (node (lf 31337759285257) (lf 13691732044) (lf 31337759285257) (lf 31337759285257)) (lf 114912724033677) (lf 13429734148749317144652) (lf 3309929)) (node (node (lf 160531180961796) (lf 954876383585796174) (lf 160531180961796) (lf 160531180961796)) (lf 8855378520966094717072) (lf 16443662515) (lf 1409059)))) (node (node (node (node (lf 1204363) (lf 13690830883) (lf 1204363) (lf 1204363)) (node (lf 12416508069) (lf 17181179987) (lf 12416508069) (lf 12416508069)) (lf 9003002018649834406036) (lf 8523800679)) (node (node (lf 10403029131) (lf 1144008873016803344) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407855638) (lf 140748898172970) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 794719) (lf 3326217)) (node (node (lf 936836693155233928) (lf 13423181896) (lf 936836693155233928) (lf 936836693155233928)) (lf 8486430125394151096454) (lf 7986815079) (lf 3293511)) (node (node (lf 10671579275) (lf 13422755912) (lf 10671579275) (lf 10671579275)) (lf 8781650092016033906830) (lf 13503521126143666995278) (lf 3473785))) (node (node (node (lf 13221568645) (lf 1597560) (lf 13221568645) (lf 13221568645)) (node (lf 11611234443) (lf 7674611221371986198536) (lf 11611234443) (lf 11611234443)) (lf 2023635) (lf 1040507)) (node (node (lf 112711552835717) (lf 819749700382408728) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416639129) (lf 1044942876427747396) (lf 12416639129) (lf 12416639129)) (lf 141302345375905) (lf 3440925)) (node (node (lf 5704425477) (lf 131953878990960) (lf 5704425477) (lf 5704425477)) (lf 8560226109437932765320) (lf 13282196226605860044900) (lf 3375445)) (node (node (lf 8191075032088930599054) (lf 139652204838996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 53331750395921) (lf 1974385) (lf 3539327))) (node (node (node (lf 10134610055) (lf 13087752312) (lf 10134610055) (lf 10134610055)) (node (lf 16040419495) (lf 87970325856268) (lf 16040419495) (lf 16040419495)) (lf 5973286937) (lf 14093884494345342271550)) (node (node (lf 10671497359) (lf 131951596797976) (lf 10671497359) (lf 10671497359)) (node (lf 17181450400) (lf 9002776811174164250662) (lf 17181450400) (lf 17181450400)) (lf 1876163) (lf 3162411)) (node (node (lf 3691241495) (lf 12483739702) (lf 3691241495) (lf 3691241495)) (lf 1679437) (lf 15906726091) (lf 3473761)) (node (node (lf 1008894837821472912) (lf 9372026953419035902006) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 123709085556937) (lf 141303419347153) (lf 107214867202072))) (node (node (node (lf 110511187370119) (lf 1144026468625399884) (lf 110511187370119) (lf 110511187370119)) (node (lf 11289920813158002606098) (lf 7674674275065304383502) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1810643) (lf 3162371)) (node (node (lf 44533509398543) (lf 12483543070) (lf 44533509398543) (lf 44533509398543)) (node (lf 117111478853765) (lf 1153051260938453072) (lf 117111478853765) (lf 117111478853765)) (lf 7315693605) (lf 3178809)) (node (node (lf 84628054252196339615170568) (lf 16107651184) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 8117504253868195217548) (lf 132507057823949) (lf 3244397)) (node (node (lf 11611185285) (lf 9371954912317672259668) (lf 11611185285) (lf 11611185285)) (lf 942163) (lf 8121131123) (lf 131954482970736))))) (node (node (node (node (node (lf 90119) (lf 1523747) (lf 90119) (lf 90119)) (node (lf 1324087979878400006) (lf 140746615840776) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 1728659) (lf 134706416615636)) (node (node (lf 110511187435657) (lf 864774701002719248) (lf 110511187435657) (lf 110511187435657)) (node (lf 133603213598867) (lf 140748226986004) (lf 133603213598867) (lf 133603213598867)) (lf 1826971) (lf 3260675)) (node (node (lf 10035389090457605750796) (lf 116558836432926) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8412634141899923931268) (lf 1153055660998295662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638241477) (lf 3244351)) (node (node (lf 101715631349909) (lf 13825998926) (lf 101715631349909) (lf 101715631349909)) (lf 61028197523471) (lf 1080994218402152620) (lf 3441009))) (node (node (node (lf 1089541) (lf 14228414548) (lf 1089541) (lf 1089541)) (node (lf 15637880997) (lf 720652915320127496) (lf 15637880997) (lf 15637880997)) (lf 974937) (lf 17114783927)) (node (node (lf 13624270987) (lf 112159850332176) (lf 13624270987) (lf 13624270987)) (node (lf 828762948696850582) (lf 134151156957232) (lf 828762948696850582) (lf 828762948696850582)) (lf 1827023) (lf 3522833)) (node (node (lf 10403094675) (lf 16107536496) (lf 10403094675) (lf 10403094675)) (lf 57729259986953) (lf 6912794663) (lf 3375437)) (node (node (lf 221197) (lf 131955086458956) (lf 221197) (lf 221197)) (lf 44535523155985) (lf 132507192058063) (lf 3375485))) (node (node (node (lf 13221666949) (lf 107214867447862) (lf 13221666949) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 936823494652968968) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1630359) (lf 17114816747)) (node (node (lf 918828891447050372) (lf 1080958478770372632) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 137451504287914) (lf 1098992669026058320) (lf 137451504287914) (lf 137451504287914)) (lf 9445746397715736690848) (lf 3473695)) (node (node (lf 954846693886673028) (lf 1080973873275338824) (lf 954846693886673028) (lf 954846693886673028)) (lf 5302231115) (lf 15638241481) (lf 3539285)) (node (node (lf 88521357598865) (lf 139654083887216) (lf 88521357598865) (lf 88521357598865)) (lf 62128917192721) (lf 62129722695729) (lf 13087408144))) (node (node (node (lf 13745036271623) (lf 123158390112352) (lf 13745036271623) (lf 13745036271623)) (node (lf 130853293572238) (lf 140746883989516) (lf 130853293572238) (lf 130853293572238)) (lf 15101272265) (lf 1153061709118554334)) (node (node (lf 13892706443) (lf 7822320290746845429784) (lf 13892706443) (lf 13892706443)) (node (lf 1614019) (lf 140753326932016) (lf 1614019) (lf 1614019)) (lf 1990891) (lf 3211569)) (node (node (lf 10671546515) (lf 116560447045686) (lf 10671546515) (lf 10671546515)) (lf 59928820162573) (lf 15772246187) (lf 3195235)) (node (node (lf 319523) (lf 12886425720) (lf 319523) (lf 319523)) (lf 132505178579089) (lf 1153054011731837136) (lf 1080971123154092056)))) (node (node (node (node (lf 1138821) (lf 1572899) (lf 1138821) (lf 1138821)) (node (lf 1368199) (lf 10738098224) (lf 1368199) (lf 1368199)) (lf 12544182333624451366932) (lf 16443539668)) (node (node (lf 1138699) (lf 819749699845537808) (lf 1138699) (lf 1138699)) (node (lf 1089973376418857106) (lf 9002947938064399990804) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1663131) (lf 3350935)) (node (node (lf 88520417992845) (lf 139648580960286) (lf 88520417992845) (lf 88520417992845)) (lf 5302198343) (lf 15906676901) (lf 3547567)) (node (node (lf 7969822186296669536392) (lf 1572984) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 100949364644900102929432590) (lf 1957999) (lf 3391859))) (node (node (node (lf 2483134469) (lf 15033720928) (lf 2483134469) (lf 2483134469)) (node (lf 127554490237064) (lf 1152999579059339272) (lf 127554490237064) (lf 127554490237064)) (lf 974919) (lf 66528306077753)) (node (node (lf 1140957189) (lf 131951059927056) (lf 1140957189) (lf 1140957189)) (node (lf 1107986125593821334) (lf 936849888300892216) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1585320401457315920) (lf 3408153)) (node (node (lf 7748434236364146507923) (lf 900819992575541302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 99135754527527676485877828) (lf 16577847527) (lf 3490125)) (node (node (lf 10551960965571011592206) (lf 123159127523406) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 62128917192783) (lf 16175194319) (lf 3506557))) (node (node (node (lf 1006706695) (lf 12886425635) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 8781587002582412951560) (lf 130303739076749) (lf 130303739076749)) (lf 5973385289) (lf 1007733)) (node (node (lf 43432789811215) (lf 12483493912) (lf 43432789811215) (lf 43432789811215)) (node (lf 174826577117214) (lf 140753058922600) (lf 174826577117214) (lf 174826577117214)) (lf 942183) (lf 3195173)) (node (node (lf 1237015) (lf 1144026467081896012) (lf 1237015) (lf 1237015)) (lf 5302214667) (lf 7449976939) (lf 3490135)) (node (node (lf 123705863954577) (lf 900825490804768822) (lf 123705863954577) (lf 123705863954577)) (lf 114912858316945) (lf 13577312605488242360368) (lf 918841536031588368))) (node (node (node (lf 40133852274697) (lf 139651064529022) (lf 40133852274697) (lf 40133852274697)) (node (lf 20402012209) (lf 8707800028486463782924) (lf 20402012209) (lf 20402012209)) (lf 680011) (lf 141304358904001)) (node (node (lf 13892837519) (lf 102266125402142) (lf 13892837519) (lf 13892837519)) (node (lf 46734412161093) (lf 1153035866970128452) (lf 46734412161093) (lf 46734412161093)) (lf 1990819) (lf 3162419)) (node (node (lf 12282159239) (lf 139650191573046) (lf 12282159239) (lf 12282159239)) (lf 12249124497688531386380) (lf 7315742797) (lf 3342691)) (node (node (lf 1368227) (lf 954873085050912840) (lf 1368227) (lf 1368227)) (lf 132506252353681) (lf 7986896947) (lf 10603749406)))) (node (node (node (node (lf 1138823) (lf 13422362659) (lf 1138823) (lf 1138823)) (node (lf 12282290311) (lf 127554087092307) (lf 12282290311) (lf 12282290311)) (lf 134704470204565) (lf 8121147495)) (node (node (lf 2885804043) (lf 927836090902626320) (lf 2885804043) (lf 2885804043)) (node (lf 34638441930791) (lf 1044925284241702948) (lf 34638441930791) (lf 34638441930791)) (lf 15101305037) (lf 3383707)) (node (node (lf 720655664502898824) (lf 12215222326) (lf 720655664502898824) (lf 720655664502898824)) (lf 13490512007) (lf 9003074085041038983332) (lf 3293509)) (node (node (lf 253979) (lf 116561655005256) (lf 253979) (lf 253979)) (lf 8191291231262545068174) (lf 69826438324303) (lf 3408249))) (node (node (node (lf 4630814725) (lf 983075) (lf 4630814725) (lf 4630814725)) (node (lf 163834346430498) (lf 140748226887688) (lf 163834346430498) (lf 163834346430498)) (lf 1777863) (lf 13872496543862660726840)) (node (node (lf 112711552835723) (lf 774706007527112728) (lf 112711552835723) (lf 112711552835723)) (node (lf 171531867463734) (lf 140749837697080) (lf 171531867463734) (lf 171531867463734)) (lf 141302345474209) (lf 3522841)) (node (node (lf 1677893637) (lf 1144014372453990454) (lf 1677893637) (lf 1677893637)) (lf 128107132035269) (lf 66527500755017) (lf 3457359)) (node (node (lf 86441664369572064459407374) (lf 123159530176596) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 62127843418185) (lf 16040911055) (lf 3441023))) (node (node (node (lf 2617434119) (lf 116561320296532) (lf 2617434119) (lf 2617434119)) (node (lf 1062944631225090188) (lf 1152999579327774732) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 8120967257) (lf 2089087)) (node (node (lf 9731956875) (lf 113259898847256) (lf 9731956875) (lf 9731956875)) (node (lf 12953518240) (lf 140753461575790) (lf 12953518240) (lf 12953518240)) (lf 1892581) (lf 3211559)) (node (node (lf 3691192343) (lf 131952939040880) (lf 3691192343) (lf 3691192343)) (lf 15772278987) (lf 7449960491) (lf 3375457)) (node (node (lf 123708011454617) (lf 1144019870683217974) (lf 123708011454617) (lf 123708011454617)) (lf 132506252353743) (lf 141303419363561) (lf 10939990040))) (node (node (node (lf 84122371432583) (lf 1144024269602144328) (lf 84122371432583) (lf 84122371432583)) (node (lf 1466419) (lf 1153055654421626892) (lf 1466419) (lf 1466419)) (lf 614427) (lf 141304291786944)) (node (node (lf 26939175854093) (lf 94568604172318) (lf 26939175854093) (lf 26939175854093)) (node (lf 117111747322053) (lf 1153055658179723332) (lf 117111747322053) (lf 117111747322053)) (lf 7852597349) (lf 3359031)) (node (node (lf 10330428896601853558792) (lf 13825949774) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 130306155323533) (lf 132507057873101) (lf 3342697)) (node (node (lf 160535408844834) (lf 1080977173152399438) (lf 160535408844834) (lf 160535408844834)) (lf 8855446076609906966672) (lf 16846315699) (lf 1409091)))) (node (node (node (node (lf 1335435) (lf 13691805772) (lf 1335435) (lf 1335435)) (node (lf 11208532105) (lf 17180549168) (lf 11208532105) (lf 11208532105)) (lf 9002984002601856041108) (lf 8523800631)) (node (node (lf 11476770955) (lf 100065222246416) (lf 11476770955) (lf 11476770955)) (node (lf 93696104703966975552176150) (lf 101165807632432) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 778319) (lf 3195149)) (node (node (lf 936836693155217544) (lf 13691617356) (lf 936836693155217544) (lf 936836693155217544)) (lf 1646665) (lf 7047274567) (lf 3408201)) (node (node (lf 12550660251) (lf 139651399532616) (lf 12550660251) (lf 12550660251)) (lf 1712209) (lf 140203907735787) (lf 3506553))) (node (node (node (lf 10000375941) (lf 17046683683) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431499) (lf 936823494652854280) (lf 102815948431499) (lf 102815948431499)) (lf 1728663) (lf 1007723)) (node (node (lf 774698310208405636) (lf 102266125352984) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953526425) (lf 1062957274937262148) (lf 12953526425) (lf 12953526425)) (lf 9445746397716005191888) (lf 3522845)) (node (node (lf 10182981044251920580612) (lf 12483657848) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 8560262138234951729288) (lf 13282160193960349040712) (lf 3391829)) (node (node (lf 999887088878043286) (lf 131956428636256) (lf 999887088878043286) (lf 999887088878043286)) (lf 62127843418129) (lf 62129856946281) (lf 878285499884830736))) (node (node (node (lf 11208351879) (lf 139651064479870) (lf 11208351879) (lf 11208351879)) (node (lf 16040419471) (lf 1062937482385784844) (lf 16040419471) (lf 16040419471)) (lf 8120901657) (lf 141304358985975)) (node (node (lf 113810124972175) (lf 10201530392) (lf 113810124972175) (lf 113810124972175)) (node (lf 140750441873568) (lf 828755793683021866) (lf 140750441873568) (lf 140750441873568)) (lf 1876131) (lf 3195179)) (node (node (lf 10268893331) (lf 12886392886) (lf 10268893331) (lf 10268893331)) (lf 59928551710789) (lf 15906726059) (lf 3490145)) (node (node (lf 1008911880453079192) (lf 109964049203272) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 132505178579145) (lf 141303419314385) (lf 107215269855256))) (node (node (node (lf 13490004103) (lf 1080980471888609364) (lf 13490004103) (lf 13490004103)) (node (lf 1378164161560985618) (lf 9002947934765865107470) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 1810635) (lf 3187075)) (node (node (lf 26939175837705) (lf 12886196254) (lf 26939175837705) (lf 26939175837705)) (node (lf 125908377247941) (lf 1153055658985029712) (lf 125908377247941) (lf 125908377247941)) (lf 7852564517) (lf 3211577)) (node (node (lf 10330573028832560988168) (lf 1523832) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 8707800064226900869260) (lf 132507057823917) (lf 3162479)) (node (node (lf 15369347237) (lf 1080980466855444564) (lf 15369347237) (lf 15369347237)) (lf 679955) (lf 7852679253) (lf 12214255651))))) (node (node (node (node (node (lf 155655) (lf 1523875) (lf 155655) (lf 155655)) (node (lf 1324114369164140578) (lf 87970326142988) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 1744981) (lf 16443654372)) (node (node (lf 13490069641) (lf 774706006990241808) (lf 13490069641) (lf 13490069641)) (node (lf 837769598262853778) (lf 765693304674533396) (lf 837769598262853778) (lf 837769598262853778)) (lf 1728715) (lf 3285391)) (node (node (lf 10035389090457605750792) (lf 123155906297886) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 8412670170696942895236) (lf 15638241445) (lf 3277119)) (node (node (lf 6789122479188201341064) (lf 14228652116) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 100949364644900102929465414) (lf 1080994218401956012) (lf 3457393))) (node (node (node (lf 872488965) (lf 14227767363) (lf 872488965) (lf 872488965)) (node (lf 15637717129) (lf 7674476113383164837896) (lf 15637717129) (lf 15637717129)) (lf 729111) (lf 16577781943)) (node (node (lf 13624500363) (lf 113259361976336) (lf 13624500363) (lf 13624500363)) (node (lf 1107986675685277862) (lf 17181179952) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 2089183) (lf 3391763)) (node (node (lf 12013707411) (lf 1409144) (lf 12013707411) (lf 12013707411)) (lf 57729796874309) (lf 16040927463) (lf 3391821)) (node (node (lf 172045) (lf 13691191372) (lf 172045) (lf 172045)) (lf 53331750412361) (lf 16175194343) (lf 3391869))) (node (node (node (lf 13221798021) (lf 107215270101046) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 7674728314962298044424) (lf 95119232770189) (lf 95119232770189)) (lf 2023575) (lf 17114816699)) (node (node (lf 918828891648401540) (lf 94568201519128) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 137451504287898) (lf 140751448309840) (lf 137451504287898) (lf 137451504287898)) (lf 843877) (lf 3490079)) (node (node (lf 116558434312338) (lf 109962706485320) (lf 116558434312338) (lf 116558434312338)) (lf 7181279307) (lf 16175145161) (lf 3359063)) (node (node (lf 106113677910169) (lf 17046683768) (lf 106113677910169) (lf 106113677910169)) (lf 114912858317001) (lf 62129454063665) (lf 107214867136528))) (node (node (node (lf 40133852209159) (lf 131954483134576) (lf 40133852209159) (lf 40133852209159)) (node (lf 15973302414) (lf 7674674273965792755724) (lf 15973302414) (lf 15973302414)) (lf 15101272217) (lf 1153061708850118878)) (node (node (lf 10671480967) (lf 8265096191712208519192) (lf 10671480967) (lf 10671480967)) (node (lf 1630403) (lf 140751447654462) (lf 1630403) (lf 1630403)) (lf 1925315) (lf 3244337)) (node (node (lf 12282159251) (lf 123157516910646) (lf 12282159251) (lf 12282159251)) (lf 59928551661581) (lf 9224444023324234301610) (lf 3228003)) (node (node (lf 352291) (lf 139650863153278) (lf 352291) (lf 352291)) (lf 132506252353737) (lf 1153054011731804368) (lf 1144021517937393688)))) (node (node (node (node (lf 1204357) (lf 1573027) (lf 1204357) (lf 1204357)) (node (lf 1892519) (lf 97867272970290) (lf 1892519) (lf 1892519)) (lf 12544308436063486623764) (lf 2023543)) (node (node (lf 1006739467) (lf 102266125287440) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 9003056024455457079316) (lf 1499191) (lf 1499191)) (lf 2056347) (lf 3482023)) (node (node (lf 88520417992841) (lf 819742001653530654) (lf 88520417992841) (lf 88520417992841)) (lf 98531217785703672605851654) (lf 16443547845) (lf 3178821)) (node (node (lf 7969822190145161576584) (lf 17047224446) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 131405532717199) (lf 69826572574827) (lf 3424627))) (node (node (node (lf 4630618117) (lf 15033983072) (lf 4630618117) (lf 4630618117)) (node (lf 127555698213000) (lf 7674512142180183867400) (lf 127555698213000) (lf 127555698213000)) (lf 581655) (lf 13872496543863466164312)) (node (node (lf 5167521805) (lf 9664659472) (lf 5167521805) (lf 5167521805)) (node (lf 1515577) (lf 1044936279357980728) (lf 1515577) (lf 1515577)) (lf 1585320401457315920) (lf 3424537)) (node (node (lf 1220629) (lf 918834391085056054) (lf 1220629) (lf 1220629)) (lf 99135164195684672269221896) (lf 16040911047) (lf 3359055)) (node (node (lf 10551960982613777399830) (lf 131955220676686) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 53331750412305) (lf 17114718443) (lf 3359103))) (node (node (node (lf 2617319431) (lf 12886425667) (lf 2617319431) (lf 2617319431)) (node (lf 95119165653132) (lf 9002947931467330224136) (lf 95119165653132) (lf 95119165653132)) (lf 8120901717) (lf 1007725)) (node (node (lf 43432789794827) (lf 12886147096) (lf 43432789794827) (lf 43432789794827)) (node (lf 174830805049398) (lf 1099008062188847212) (lf 174830805049398) (lf 174830805049398)) (lf 843843) (lf 3227941)) (node (node (lf 1677910035) (lf 113261241368654) (lf 1677910035) (lf 1677910035)) (lf 13893214411) (lf 7315742795) (lf 3359067)) (node (node (lf 123708011454623) (lf 918839889314283574) (lf 123708011454623) (lf 123708011454623)) (lf 123709085573321) (lf 13577312604388730732592) (lf 1080971122617221136))) (node (node (node (lf 9740205138888510980100) (lf 918844288233209928) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 167133284016144) (lf 1153035863212032012) (lf 167133284016144) (lf 167133284016144)) (lf 1007699) (lf 141304358772929)) (node (node (lf 7600770206283894702214) (lf 900814494077878302) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97926681079912863791333380) (lf 1153049061109858372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1597603) (lf 3195187)) (node (node (lf 6715326495144419672198) (lf 1573050) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12249124497688531337228) (lf 7584194661) (lf 3178857)) (node (node (lf 1400995) (lf 1144024269400817736) (lf 1400995) (lf 1400995)) (lf 8855446076609906966728) (lf 111830139851395719213236274) (lf 13087522846)))) (node (node (node (node (lf 1204359) (lf 13422362691) (lf 1204359) (lf 1204359)) (node (lf 15503646887) (lf 129753110380627) (lf 15503646887) (lf 15503646887)) (lf 9003002018649834406084) (lf 8121147447)) (node (node (lf 5033287691) (lf 1080958478233501712) (lf 5033287691) (lf 5033287691)) (node (lf 65425170178103) (lf 1062939682751217700) (lf 65425170178103) (lf 65425170178103)) (lf 14832804045) (lf 3178761)) (node (node (lf 936828446616682632) (lf 1523884) (lf 936828446616682632) (lf 936828446616682632)) (lf 15503843527) (lf 1892455) (lf 3342661)) (node (node (lf 221195) (lf 123158724870216) (lf 221195) (lf 221195)) (lf 8781650092566125297806) (lf 69826438291535) (lf 3424633))) (node (node (node (lf 9463472261) (lf 1335416) (lf 9463472261) (lf 9463472261)) (node (lf 1342130965958639626) (lf 7674584199774221926408) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 2023641) (lf 13872496542763149099064)) (node (node (lf 95117487743109) (lf 86871619387416) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953526455) (lf 114359947362366) (lf 12953526455) (lf 12953526455)) (lf 123709622460577) (lf 3375389)) (node (node (lf 5704458261) (lf 109963646435400) (lf 5704458261) (lf 5704458261)) (lf 8560262142083443769540) (lf 66528037642341) (lf 3490127)) (node (node (lf 88521357615247) (lf 131955623329876) (lf 88521357615247) (lf 88521357615247)) (lf 44535388905489) (lf 17114718415) (lf 3473791))) (node (node (node (lf 9597689991) (lf 123158390063200) (lf 9597689991) (lf 9597689991)) (node (lf 129753983254668) (lf 1153002877862707212) (lf 129753983254668) (lf 129753983254668)) (lf 6510288921) (lf 14093884496544902529118)) (node (node (lf 87420906365063) (lf 116558433779736) (lf 87420906365063) (lf 87420906365063)) (node (lf 17181450424) (lf 140753864228980) (lf 17181450424) (lf 17181450424)) (lf 1925349) (lf 3227943)) (node (node (lf 2080563219) (lf 1144046258291196016) (lf 2080563219) (lf 2080563219)) (lf 13893197963) (lf 16040960235) (lf 3408225)) (node (node (lf 123708011454609) (lf 8265096208204882935862) (lf 123708011454609) (lf 123708011454609)) (lf 123709085573265) (lf 141303419363537) (lf 10201096216))) (node (node (node (lf 9731907719) (lf 954875284275494988) (lf 9731907719) (lf 9731907719)) (node (lf 1378131176212152338) (lf 1098966279539032078) (lf 1378131176212152338) (lf 1378131176212152338)) (lf 1007643) (lf 141304291655872)) (node (node (lf 44531361898509) (lf 1144008873956327454) (lf 44531361898509) (lf 44531361898509)) (node (lf 125907840344261) (lf 8707908152260916215888) (lf 125907840344261) (lf 125907840344261)) (lf 7047258181) (lf 3424567)) (node (node (lf 10330573011789929414664) (lf 14228602964) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 130305886822541) (lf 132507057873069) (lf 3178861)) (node (node (lf 1315106069256880132) (lf 1144030866470584404) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 8855446076609906933904) (lf 9224480056519836713138) (lf 1597612)))) (node (node (node (node (lf 1597579) (lf 13825761358) (lf 1597579) (lf 1597579)) (node (lf 15637733541) (lf 140749837066296) (lf 15637733541) (lf 15637733541)) (lf 9003002017000365523092) (lf 17114783987)) (node (node (lf 13624254603) (lf 12483428368) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407757334) (lf 114359947362352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1040479) (lf 3244301)) (node (node (lf 3422724115) (lf 13825835086) (lf 3422724115) (lf 3422724115)) (lf 57729259987013) (lf 7047274535) (lf 3424585)) (node (node (lf 12550627475) (lf 113263388508236) (lf 12550627475) (lf 12550627475)) (lf 44535523156041) (lf 132507192090831) (lf 3539321))) (node (node (node (lf 11074117765) (lf 17046986878) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 140746615554056) (lf 129205167038635) (lf 129205167038635)) (lf 1827015) (lf 8523833459)) (node (node (lf 918813498284261508) (lf 900814493675225112) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105565532897432) (lf 1098986071956291652) (lf 105565532897432) (lf 105565532897432)) (lf 8302034753247350751392) (lf 3359007)) (node (node (lf 117108257235091) (lf 918844286689706056) (lf 117108257235091) (lf 117108257235091)) (lf 8560262142083443769480) (lf 16175145191) (lf 3424597)) (node (node (lf 999887088878043278) (lf 15033368672) (lf 999887088878043278) (lf 999887088878043278)) (lf 62128917192777) (lf 62129856946225) (lf 9663963152))) (node (node (node (lf 13355835527) (lf 109964250579016) (lf 13355835527) (lf 13355835527)) (node (lf 16040386703) (lf 140748226920460) (lf 16040386703) (lf 16040386703)) (lf 15101272277) (lf 141304358985967)) (node (node (lf 13892722831) (lf 139648178307096) (lf 13892722831) (lf 13892722831)) (node (lf 565315) (lf 936849882931986480) (lf 565315) (lf 565315)) (lf 1925351) (lf 3244331)) (node (node (lf 10671562903) (lf 109963377180726) (lf 10671562903) (lf 10671562903)) (lf 42336231399437) (lf 16846282987) (lf 3514795)) (node (node (lf 1008911880453079184) (lf 112163072458828) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 114912724066449) (lf 9445818464107210014928) (lf 900827138058944536))) (node (node (node (lf 9731907717) (lf 1144030866671910996) (lf 9731907717) (lf 9731907717)) (node (lf 102816619585683) (lf 9003083042754686468110) (lf 102816619585683) (lf 102816619585683)) (lf 2056413) (lf 3219847)) (node (node (lf 44533509398541) (lf 109961766567966) (lf 44533509398541) (lf 44533509398541)) (node (lf 117111747289221) (lf 1153051262549065832) (lf 117111747289221) (lf 117111747289221)) (lf 6778560549) (lf 3227961)) (node (node (lf 10330573028832560971784) (lf 17047175294) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 8707854109071898132620) (lf 132507057627309) (lf 3285391)) (node (node (lf 125905692565637) (lf 1144030862041350228) (lf 125905692565637) (lf 125905692565637)) (lf 1745107) (lf 8121131109) (lf 12215148598))))) (node (node (node (node (node (lf 155659) (lf 1523779) (lf 155659) (lf 155659)) (node (lf 1324114368157466630) (lf 140746884276236) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 64327135043605) (lf 16443654356)) (node (node (lf 13490135177) (lf 86871082516496) (lf 13490135177) (lf 13490135177)) (node (lf 1089973376620322978) (lf 936830091722620948) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1728667) (lf 3293443)) (node (node (lf 10035389090457605734408) (lf 131951999451166) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 8412670172895966150788) (lf 16443613413) (lf 3326271)) (node (node (lf 7969714099905612644488) (lf 15033958496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 100948774286038799349235726) (lf 1067481769849749676) (lf 3482023))) (node (node (node (lf 1409359877) (lf 14228676692) (lf 1409359877) (lf 1409359877)) (node (lf 101166211170440) (lf 1152998479547695112) (lf 101166211170440) (lf 101166211170440)) (lf 680007) (lf 1144050111280365750)) (node (node (lf 1155085) (lf 116557896908816) (lf 1155085) (lf 1155085)) (node (lf 1107986675685277846) (lf 936846589766008882) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1826975) (lf 3277077)) (node (node (lf 12013723795) (lf 17047060606) (lf 12013723795) (lf 12013723795)) (lf 57729259970569) (lf 16577798375) (lf 3440973)) (node (node (lf 156132396138508) (lf 139651667968076) (lf 156132396138508) (lf 156132396138508)) (lf 62127843434569) (lf 140203907735759) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 954870335600754742) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 8560226073697495678984) (lf 130303739125925) (lf 130303739125925)) (lf 9076798002143725928598) (lf 16846315707)) (node (node (lf 1171471) (lf 1144008873553674264) (lf 1171471) (lf 1171471)) (node (lf 137451504222362) (lf 1062977066146562152) (lf 137451504222362) (lf 137451504222362)) (lf 876645) (lf 3522847)) (node (node (lf 116558232961156) (lf 1144024268058640456) (lf 116558232961156) (lf 116558232961156)) (lf 5167996939) (lf 1080992019110461640) (lf 3408215)) (node (node (lf 123705863954585) (lf 105565600006198) (lf 123705863954585) (lf 123705863954585)) (lf 123709085573325) (lf 13577312605488510992464) (lf 107215269789712))) (node (node (node (lf 13745036271621) (lf 13087801464) (lf 13745036271621) (lf 13745036271621)) (node (lf 15973269646) (lf 140746884104204) (lf 15973269646) (lf 15973269646)) (lf 14564270233) (lf 1148555360443678942)) (node (node (lf 113810124955783) (lf 11544018974) (lf 113810124955783) (lf 113810124955783)) (node (lf 1663171) (lf 140753461166142) (lf 1663171) (lf 1663171)) (lf 1925283) (lf 3260721)) (node (node (lf 10671546503) (lf 131953610063926) (lf 10671546503) (lf 10671546503)) (lf 12249124497688531386436) (lf 1941613) (lf 3260771)) (node (node (lf 417827) (lf 139650460008568) (lf 417827) (lf 417827)) (lf 123709085524113) (lf 1153054011597586640) (lf 10603487262)))) (node (node (node (node (lf 1335429) (lf 1572931) (lf 1335429) (lf 1335429)) (node (lf 12282290311) (lf 10738098238) (lf 12282290311) (lf 12282290311)) (lf 102762974708232082422267924) (lf 8121147507)) (node (node (lf 2885787659) (lf 900814493138354192) (lf 2885787659) (lf 2885787659)) (node (lf 34638441930803) (lf 1153052356423565332) (lf 34638441930803) (lf 34638441930803)) (lf 9224371956932425629850) (lf 3514795)) (node (node (lf 88520417976457) (lf 102265185566750) (lf 88520417976457) (lf 88520417976457)) (lf 13893181639) (lf 16443547813) (lf 3195205)) (node (node (lf 7969822190145161560200) (lf 112163608428616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 131405532684431) (lf 69826572574823) (lf 3252619))) (node (node (node (lf 2483200005) (lf 16107462768) (lf 2483200005) (lf 2483200005)) (node (lf 127555698196616) (lf 1044923083607834632) (lf 127555698196616) (lf 127555698196616)) (lf 974871) (lf 13872496543863466033208)) (node (node (lf 9887797105876965343236) (lf 139647641436176) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 66524279136281) (lf 1062950677867495480) (lf 66524279136281) (lf 66524279136281)) (lf 193520556818520) (lf 3473689)) (node (node (lf 1677893651) (lf 1080963977670688822) (lf 1677893651) (lf 1677893651)) (lf 99135754527527676485877768) (lf 1908841) (lf 3408207)) (node (node (lf 10551960982613777399822) (lf 13825409102) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 62127843434513) (lf 16040943823) (lf 3383707))) (node (node (node (lf 4764803079) (lf 13087801530) (lf 4764803079) (lf 4764803079)) (node (lf 129753983303844) (lf 1153035862943596552) (lf 129753983303844) (lf 129753983303844)) (lf 5973385241) (lf 958573)) (node (node (lf 43432789794823) (lf 109961363914776) (lf 43432789794823) (lf 43432789794823)) (node (lf 174830805049374) (lf 140753327358060) (lf 174830805049374) (lf 174830805049374)) (lf 942187) (lf 3309861)) (node (node (lf 2080579607) (lf 1144027566593523790) (lf 2080579607) (lf 2080579607)) (lf 15772262603) (lf 7315742763) (lf 3391835)) (node (node (lf 106113677861009) (lf 927847088569040950) (lf 106113677861009) (lf 106113677861009)) (lf 132505178595529) (lf 132507192107241) (lf 1144021517400522768))) (node (node (node (lf 9740205143287027277830) (lf 954873085252239432) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 167133284016144) (lf 8707908114877520871436) (lf 167133284016144) (lf 167133284016144)) (lf 679963) (lf 141303419248833)) (node (node (lf 1187857) (lf 918828892587393054) (lf 1187857) (lf 1187857)) (node (lf 97926681115941660810297348) (lf 1153051260133146692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8929278100447367282850) (lf 3227955)) (node (node (lf 1253401) (lf 13423296584) (lf 1253401) (lf 1253401)) (lf 130306155323589) (lf 7584194637) (lf 3211625)) (node (node (lf 1466531) (lf 954875284074168396) (lf 1466531) (lf 1466531)) (lf 8265082710607389065360) (lf 16846332147) (lf 107215269904414)))) (node (node (node (node (lf 1597575) (lf 13423370312) (lf 1597575) (lf 1597575)) (node (lf 127005875298439) (lf 134154579869812) (lf 127005875298439) (lf 127005875298439)) (lf 8117540287063797563540) (lf 8523800691)) (node (node (lf 9597722763) (lf 94567664648208) (lf 9597722763) (lf 9597722763)) (node (lf 34638307680295) (lf 1062940782262845478) (lf 34638307680295) (lf 34638307680295)) (lf 123160135106764) (lf 3227913)) (node (node (lf 936836693155233932) (lf 1573036) (lf 936836693155233932) (lf 936836693155233932)) (lf 13893165191) (lf 7449944167) (lf 3162439)) (node (node (lf 10671579283) (lf 131954818023496) (lf 10671579283) (lf 10671579283)) (lf 8781650092566125265038) (lf 13503584177088541573222) (lf 3449251))) (node (node (node (lf 10000343173) (lf 983107) (lf 10000343173) (lf 10000343173)) (node (lf 12550774955) (lf 7674593206973476683784) (lf 12550774955) (lf 12550774955)) (lf 1777815) (lf 2056315)) (node (node (lf 112711552868493) (lf 11543969816) (lf 112711552868493) (lf 112711552868493)) (node (lf 106115288719513) (lf 17181179966) (lf 106115288719513) (lf 106115288719513)) (lf 141302345441441) (lf 3391773)) (node (node (lf 46730922074117) (lf 112162669690956) (lf 46730922074117) (lf 46730922074117)) (lf 7969930299079227113608) (lf 66528037642313) (lf 3539279)) (node (node (lf 88521357582479) (lf 14228062292) (lf 88521357582479) (lf 88521357582479)) (lf 62128917192781) (lf 9372026984762366017742) (lf 3506559))) (node (node (node (lf 11208302727) (lf 131954483085424) (lf 11208302727) (lf 11208302727)) (node (lf 11476983951) (lf 765699906978791436) (lf 11476983951) (lf 11476983951)) (lf 8120901705) (lf 14093884496544902398014)) (node (node (lf 9731956871) (lf 123155503644696) (lf 9731956871) (lf 9731956871)) (node (lf 140750441873568) (lf 140748494602276) (lf 140750441873568) (lf 140750441873568)) (lf 1990885) (lf 3309863)) (node (node (lf 2080563207) (lf 139649520484472) (lf 2080563207) (lf 2080563207)) (lf 8634004080183119200394) (lf 16846266603) (lf 3440993)) (node (node (lf 864779649745617040) (lf 9371900852629469298742) (lf 864779649745617040) (lf 864779649745617040)) (lf 132505178595473) (lf 141303419347177) (lf 13087473688))) (node (node (node (lf 10268778631) (lf 1080976073842098252) (lf 10268778631) (lf 10268778631)) (node (lf 1378164161762451490) (lf 140747018207246) (lf 1378164161762451490) (lf 1378164161762451490)) (lf 12765696389844098957338) (lf 141303352131776)) (node (node (lf 26939175854089) (lf 100066161770526) (lf 26939175854089) (lf 26939175854089)) (node (lf 125908377215173) (lf 9003056057440805912656) (lf 125908377215173) (lf 125908377215173)) (lf 7315693637) (lf 3506487)) (node (node (lf 10330573028832560988180) (lf 15033909344) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 8707854109071898132676) (lf 130307900154029) (lf 3195245)) (node (node (lf 1315106069256880132) (lf 954876378753957966) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 696403) (lf 2007157) (lf 112163273670732)))) (node (node (node (node (lf 1597587) (lf 13826023502) (lf 1597587) (lf 1597587)) (node (lf 15637880999) (lf 140751447679056) (lf 15637880999) (lf 15637880999)) (lf 778329) (lf 16577880247)) (node (node (lf 10403045515) (lf 12886081552) (lf 10403045515) (lf 10403045515)) (node (lf 101717107957927) (lf 127554087092272) (lf 101717107957927) (lf 101717107957927)) (lf 778271) (lf 3375377)) (node (node (lf 3422740499) (lf 14228488276) (lf 3422740499) (lf 3422740499)) (lf 40136939708425) (lf 7449927719) (lf 3457353)) (node (node (lf 12550627467) (lf 116561923440716) (lf 12550627467) (lf 12550627467)) (lf 53331750412365) (lf 16175194347) (lf 3187075))) (node (node (node (lf 13221601413) (lf 17046683715) (lf 13221601413) (lf 13221601413)) (node (lf 12550758539) (lf 7674647250169005228040) (lf 12550758539) (lf 12550758539)) (lf 2023647) (lf 8523833451)) (node (node (lf 7527046280383705464964) (lf 918828892184739864) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 138001260109995) (lf 1044949473497514064) (lf 138001260109995) (lf 138001260109995)) (lf 9445746397716005191840) (lf 3408159)) (node (node (lf 117108257235077) (lf 927851485944463432) (lf 117108257235077) (lf 117108257235077)) (lf 8560262142083443753096) (lf 15638257865) (lf 3473749)) (node (node (lf 999887088878010510) (lf 139653010145376) (lf 999887088878010510) (lf 999887088878010510)) (lf 53331750363153) (lf 62129856913489) (lf 10939924496))) (node (node (node (lf 7305658333200028598407) (lf 112163273834572) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11409866894) (lf 9002776796880513089548) (lf 11409866894) (lf 11409866894)) (lf 14564368585) (lf 9445881521099734106334)) (node (node (lf 10671480971) (lf 105565599760408) (lf 10671480971) (lf 10671480971)) (node (lf 581699) (lf 17180377136) (lf 581699) (lf 581699)) (lf 1990887) (lf 3326251)) (node (node (lf 10268893319) (lf 112162400469046) (lf 10268893319) (lf 10268893319)) (lf 59928820162629) (lf 16040943819) (lf 3539297)) (node (node (lf 1008911880453030032) (lf 113262584086606) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 132506252353741) (lf 1153054011731837160) (lf 918841536568459288))) (node (node (node (lf 10268778629) (lf 774702708455309328) (lf 10268778629) (lf 10268778629)) (node (lf 133603213631667) (lf 1153055654555844622) (lf 133603213631667) (lf 133603213631667)) (lf 1810587) (lf 3227907)) (node (node (lf 44533509398537) (lf 112160789856286) (lf 44533509398537) (lf 44533509398537)) (node (lf 125908377182341) (lf 1153055660595642472) (lf 125908377182341) (lf 125908377182341)) (lf 15906709733) (lf 3162431)) (node (node (lf 88520954929301) (lf 13423345736) (lf 88520954929301) (lf 88520954929301)) (lf 8707854107422429315212) (lf 130307497500845) (lf 3342703)) (node (node (lf 1026915284114751620) (lf 936823494854443016) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1728707) (lf 8121131093) (lf 12214362166))))))
set_option maxRecDepth 524288 in
private def p23488 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb0448a40539476012410c8a41043a291c1228a3903ca08cc10486d916ce19ec52686e10eda13cc13585c10b86292c524850b0a7101261228a39146e014c1118a470a3a0a44266867b0dc228ec13585c3149201240298223148e28ec1228a39146e147414884cd0cf61b8413585c11496170c52485550a16293a148c245147207a42a78a490a162df41228a390a9e2924024c24b144a07e40298515146e088c523851d0522091451c81e503d22d845b281a50db60a34516867d024a2c1c36984e9040e01240104515946e014c1118a470a3a091451c81e5147e145436d867d0da62dea28aca3700a6088c523851d048a28e40f282330462133c0018007040e1bb413d405380a629041228a37147207945218293040a1b4c33e86db16c2290451b8a430526091451c81e500a60814369867d0db608b428281e903fe00f45af8a24899b079436886d9040e13160018234811f1e8434d4053948228dc340808f146e091451c81e500a6000c5b1820280a728dc1228a3903ca132411a86db0cfa1b4c101805300a21b6433d86f90dc2023c28f85210a4608b42978a41147628044ff826b04d20acc158845b08621d14349869f0f02040405385c70ace094213cc5af09dd023e28a84cd099213141168505048a28e40f28a3b1702008c01e8045008228945228a2d011e09e411a8a3f0db219ec370870d04d616e4347831b05de1014203860914991a061498a4285232e2c3b58681147e0a4400c800b048a28dc51c81e503d2088c52381ff0a3a135c102828d05112e2e148800b170307a4116850503fd14e62aa853896af0794118476b8522022c0058245147207940f486d30cfa1b6c11a854f1492142c0ff46818116091451c81e50d021b4c33e86db04611a060458279048a2e2a265c6d90cf61daa13cc245146e28e40f284c90996147411a8a470db61b74111867d0d02290436986ef04f10a461228a37147207945ab8a3f17021b6c36e867d0d021b4c3778b8d099614745238223148209e6148827904052e361228b57147e2e0436d867d0da62e2e51b8a3903ca2dea5c4ca4b170f17041354b81848a28e40f28b6096af2e0400c8245146e28e40f281e9170e08145ab828d14520a14144809f0c8e0b1a5c3c245147207945b14b818116091451b8a3903ca28ec26485150a3e147411a8a4b148e1b6436d82230cf619f452086e10e0209ac13485b9170229241258555144a03cc51480e30b6e290c329829305992e06122856704a2025c12f46798cf200225b5cb79146d091612281e9170e14140ff803d1702096c5218b6b0b722c3c2ad85829703289451d8a29022a03cc4444b6b970e087451b8b8114822dac51d4b87848a2e045208a47045a08245218913051e28fc5b38a4d0c562492123c19d0589091651d8b811482091c122825b04ae2c3c51b8a4316d709ac5b58b78970b1b443cf86e104d12e0e3278a4897032e041118a471476292c2e08b83048e08dc2f089789707088c5238a3b1702292c2e081e9124617842858b7d83fe00f40208b7d14492e061118a47043228dc28e81e31476158412d8a2900a2081c368867b0dc2091413585b90b8629242858582848b28a451d8245046e289408a8b7f81e622725bec1a514592dee102829714852de60f18293040a080c28f80511496096c5144a4f8b72160a29cc583149e16e42e885d71496291c315853896ef0b8c183c375060d1ace3cf86ea8d231a443594b75834a289202ec05d088d2dce171830696e31a6c5b7c7a10dc52db63cf86d08ed71b8413546d58ba2293a345c6810da91566268868b0ed50c66172805d071e14b418c45578b02155c2ac848e96cb2d9451c4b6b8da21e7c370421789de008410b84ef004218945b4c16b05512d9e0f4850f0be207fc006828896cb08641118a37148e14741028b638da619f436d8b6196be08cc512854f049629225afc08f04611bc608e82748d0b1a143784b5d85c60114288830296b70b8c022851106091bb636987a10dd909e60028278870310dc154437b870211ec1bd4b598be20a2a3b2c6810eca134229cc5170a711626248845d097916162c284d50b112d5e0f28051040d2d563d786bc8c1317c43044b53876614dc57a4b51915a236c03589988e3f013428e82068d1f08b411385050a8d0296052848e896b128425b84b50cbe12241c8468d8f321e6c346868f0e3e1ac4197842d02f12d3e3cc8b4d8f0e1c7a5a5c4a108c60f9c25e4b4991fa242429b8906968f12841e3834d07252d16324864709dd157e58f81c1067f06640104339867e10cc19c455d8abe15742474b4388ce062a5a0c46703192cfe3aa8b3d8f4e1cea59dc1a70e7a1e5c35c4b39834e12b459bc6b70f4e1d5259ac34306d11cd634787349667128c187834d078a0e4a598c23704c92cbe11b82c6965b12841e68b2b861e0e5a594c30f09420f341c94b278c8a198a592c4a107b2124c25d4b23869a0dda590c6bd0f5e1aa2161c657031f1b143ae87b6830b063c21b818485830b0c24682c0963f058c0cb81c0963b07ec2a18228963714042a34b19833606ea58bc45b055e18ba20fc3f7083e103258ac499089212ba589c15903592c461dc8368961f292c52485bd14752c3624c83c316171154255409d8132027424744e789ce135402081fe961307941194b07824a0a22582c1e103e9) (ReplayFast.packedGroup 6 0x46404b80c3007e00ec19b8443030d1d065a686ae8e5b1d743a046a38e161a8a0bec7af0e5905ce0be842502e5080e25081c704052e4e2a78780882b0ff420a4b19815a0e8c081411f87fa047a3c2c7870f0928ee0cd84a716321be40e047a5889e28ea152c2a50f490b0e24e82c296f7116c5bd4b9188b60fdc09a85ff081a2e3e5ac862e96cf0fdc09a8b66971b129c0b4819b03812e2e29b832e971302b40d34b818c4612945c04b83869a123a5c0c0230c8a199c5bec5a90ced28a624c863914512dee0bb80930c5d2de6250866d00450a963d3879285470a8c22282a48e7718e430883f7089a17fc39d42c3858606b25bac2b705ad2dbe23e847f05892dae1fb8b678bfe103228ec4a70a392d9629b856f158d2d8e063869a96c3020c5a04a25894219bc512473b881a1cec3a087a70eba1e4c3d887ab0c5a19545afc5bb0ca12d6659e87928de71ebc3794b218f2618ba587c5ad1499293e18587458f5e1d142184a4d8c3a1884277453988ea14e2525c5f70c5d292625083e508c612ea523c7b50e671e1c3994a45826a290e2ff829e9483193c1b64a3f80d605ea51dc13502ed28e606080ad14b9063e24f82c9031d28de0568a5a946b0ab41694a2d88a612ba514c6570aa612ba512c3eb0981288e22b8a018a6e18ca255c451077a12aa4ffc0db16651eb6200848e8ed701ac002475b87ae0e5a39ec42b065d1c6e31c85388e27124c1ef84ba831f18e40c78b128df711441df84ac887f10fc2228b188df303640ef430787fa0c1a37ac515029e1d7c0d686c78e161b1a376c49307c212f2375c7970de91b8e22a851502ee1b6e3ab86ad8f2e1ab236cc56f1601063e0c785388dab10c435487af0e891b462538b188d9b129c10146bd894a06ec24686608b13162435e46cb8c86190427746c5894a191433346b781b60e4a20cc3fd092a1062358c3fd0831105617984148d37029c089469387fa1052340c75d0eb519f659081768cf712942d486648c1316b427745eb8b5a16c427745af8b36168427745898f5e1d4a2adc4a702d206ea14fc44f07ee0a7a159c2b30e75154e3a9854f8f5e1eb22a4c0f1034d14e624e861b0592195a290c24109dd14760b48b188a2b115425744f9861e0cf2267c7a70f491326056806b1445131e3d3871a898b1e5c39e435587ee11242068b3f16290ace3d387b0853f10340bb82938e761e9c35542498eba1b12121c7a70d6d08ce3ad875d0f3508c60b08623054d081635e87af0d69080e0ae8b1883eb12842c441f3806607d208fc49505e6105a062c35516510126026871f01ee01b4368879f0d29008e32280078c461982002ca3b000628fc0248a3503c2001451b80c5148e008c36486cb0f3e1e8436c86eb0dc607cc13d80070a3a047a0f9ca3b009228d40628a4700461b2c3d086e30d921e7c36c8005146e07842678233023f28e412c8b88818b001451b80c5043e2902062ca430a5e000c51f8049146a078414780230d921b2c3cf87a10dd61bec13b86f104ea0ac415985eb0bd2047c22d862d02ea024e3cd802b8eba1ac2002c049146a000c51f8a43052e078401186c90f3e1b443758203000a09d2001ca43005628dc01186c90f3e1b6436880031482012451a81e105262de4102820314721324262402b9476024c0248a3503de07840158a3904ae09645148231144a090c5248b0f09f209ac06281f2846308c451d42438ab6026c1248242846303cc0118269018b2dbc3654093812628e401186c90f3e1b440018a4114862dac0498a3904b228ec0498a3900461b2c3d086e304d616e45258b0f0b82156c52384ff098d024e0248a3503c2031401186c90f3e1b6414f8231146e024c28a40c5809228d40f08a4b0aa608cc36e878f0d9a008a060c0c100160312209c1ef082513ee2868604846b154c11a44b5886610d425a4413824a2d6211ac09304690c1e2488418848b07bc2f8828883ef1d4438941f18a0e1812017c3130041000e00181f11476000c12c8a4b005e170410f8a4683e328e4015c0230d921e7c36c802b012628a412e8a4b00a3154c584402f80461b2c5b7826a8057012428e8a348007000c3cf86c90047012451a81e100a229340118a4909f207ca011c049146a07840f88507009228d40118033005e00ac5228a2d144a0b8c209830680a3078427d81f2800728dc0fb86d90da2012451a81e1051a091410184c90a3e000c0288a4b145208d412d8a3883ef28dc51d81ef03ee0a1414484d709c617c45268049146a13ec0f0829f147207cc36587a10dc609ac32785b91492131e11b8582853f1b64368823304621324001820683ef1b6451d81ef003200340928a2d03ee131c14384e30be229342908243053e2e0a290c049146a078436c82331471131e0248a35145a00bc0f08233147207c436587a10dc609a407781a5144a08dc05d41f7809228d40928a2d005e003400c86d90da228dc51d81e1098e132410380030a3a28e40fb86cb0f421b8c135826901de0694512856901760924524451d83c208c214fc24916e909160248a3503c20a3414f8205146d014e22f8446809328ec1228a3903ca012410e8a4700a62d8436c867b0dc209ac13485c10b86292c524824b144a03cc28ac25d1451014e1228a3900a6153c524850b0aa6292c2a486d50b0513360cf8291833a0082029c24500a6)) (q (ReplayFast.packedGroup 6 0x1c5c3db8654989f16ac1c84c4d870a291c32a4c4b829e032c0ba86ad182d31262178b0a988f11140dd429385261032315c4710ca10cb622c85f7083a0ba4198862b0659292e0a7845b0686032c0d586c10d861d84356873302ee0e1c096842b14961ac202ac0550111311631c8c358c2230d2621c0cb0ed131060608c3d8ade30f261fc089002a050261ec0ad14e130ee39986c2987318e432a4c37885e18ba61ac5910ca930ce01c803506f530be1218725185d30c622d8153055e2dec0bb85f70d561a4c121872505d230be0d3847306d130b62a18b72985711c432a4c29847e0b1a613c6a9184b2d542a785398a722c4a3bdc45d0ef51316308863908b617fc2628b669847152c278853b0ae21d8c3b74c218c72307e3088654983b0c7431646a587ee0cf419c830905d21a9459e84088127303c0498ba49837066c0e04c198032050260bc6c10e621da260acc0f01262c5a2b6c56d0ca118ae216862b02f52e9e29b8ba697a310b41964ba786620cbc174842d085605d4316812d17a115762fb8ba6871b15741c68356974b0abc5d24c13861e0e4a608c2eb17f5303e0a982af02f530363088a288f530c2c1c347738e8e1dba0b5c16b0ee5131639c8b3d098a153c3c987a90caa18b4328858b0a5e159c2f04c0b97ea1ce2604c0dd0729301e09a8b3b16cd30160a78c03832606aa600cb550ea612ba5ffc5ab07292ff609a840a97f717fc58a8b3f967e10225fcc4af03262fde3a98bf596aa06aa102c20503552fce59e8755095d2fc6394873e97df08041154735870a171c39a8788898f0cac263836697170c2c5c54bed82c6008232bc6110c72195a2e4c56f0b912fae28683028c170d341c846078c16135c3034b21889e17fc206829f167a10bc5904be986860e1a5f3c473070d2f96343874897c71634344874897c3188c3304bdf86461d125eec50306052f6e22d813516ce0a4e149817497b3162c5ebc20904cd2da610482a8841f083c5b44b39967218b25eac56f0b8d2f4e3b087af145a0ba45e8c5f708392f3e104822c979b17fc58b4bcb808a14440ff4bc5846612b259cc42b065528b629b86348f5f1c2c3b08537065610ac31947a786860e123d0c04306051e2e3c580ae8f3f03645c6479783fe08ba3cac34d07251e3e10482a28f1b16441c2478b8cfe1a723c3c30f06691dfe2fb86508efb00dc01c84168ef7124425d47778082106a3b9c16500411da624d8bc48dc71264371468d88b21a322afc4a70abd1d9e24c8b388eb7128c3ad46fb89321bea0f9c4fd03e51d7624c8a2c8de3079c37841af893e06ba13bc1e704ed09ee0f3827a84eb079c13a420783c6081a176c2dd05d90bbe16e82ee85e30b74178440f87ee103a1c3c49b070d10361fb840c88130fdc20444b1893212c232bc49d0cad06ce24f81b28357127c0d541b1893e06c232ac49d0ca90e2e24d838a870b126c1c2438989360e2238bc75d0e2d1c863ae87208cff1e3c33f46978f1e1a5a37ec78f0df91d1e3d087468e1f1e8438747638f421dda394c7870e511a863c386a08bdb1e5c2f644318f2e10c23b0c7970f291d363d3874c8e331e9c38c41218f4e0482392c7a70e4911de3d784768e131c243bf47518e121dca38ac7090e291a263a886888e0b1df438246a78efa1a9a3a5c79f0e950c363cf830c8cf31e7c33c474f8f3e1dea37fc79f0dfd17b63c685ec8e9b1e2c2f644d18ece13423a5c76109a11d263b484d08e8f1d8c26844778e9a11da38cc74f08ed10c63a484308e2f1d2c21846a58e8e10c2186c71706191a2638c830c82431a9409040098d120022341c683001119fe33f80088957126425541ad82b2127c0d64bc988aa12b624c84ac882b117c24a84148cb3127432c4b178c2a2c5a376c4a10dd92cae1e78b2a944b0754512423583ca08d2593c4a5164d07fe0f481fe860b0b8c18245f5880217d2095c4030255130625084c0897f128425f44bd894212f225dc4a1097510761fe841c882f0ff420b441b87fa106a1abc2e706ad0c06171830086070b8c181439389460e4a261c4a109850e5625183948723128c1c8439789460e5a1ccc4a30731199e25286668cbf129432f4663894a198a145c1ef05150a260f78288850b07bc142428783de0a1a583c1ef160d06fe25381be8373129c0dc41bb894e06ea0dec4a7037919962528664976f118c5db4b2588c62c9258fc4a7163d2f1e07180208383129c0e04bc5835611cc1c34bc3861e0f4419e4bc18ade2b3a585c455093205ec36d8b0a977f0d341be4bbd82a60a725ddc4a3061e111a330c4a50cc12ee60b482a6976f128424983d909792ec62b78bb0976b064c0c7472b8eba1caa396c72d0f551c4e250871297670c2c59a832d098f131c3924bb18b16171a28ac4a50c8a198206ac4990a29034606880d500412d9e22d8b66895f12642574baf89260f1c1bb4bad893e053c0d64bab874a2e7a5d4c3bd0b952e9e09686b08e3b0f2c1bb470b8f2e1c7235dc70b0d752cae2d58b2a8ddf1e3c37746b7894e0c3c1e886b6974b18543194007894e001a5d1c4a708fe06ea595c4a701d62caa205c3f708152e8609a829e973f0c2c1974b9d83a22d2a343c0090ea21a1a37ac193093e1bd25cdc14f02ed2e660418b9787d204625cac88b015a24b2589c49f05922c4a011c4a50045030e23380830236) (q (ReplayFast.packedGroup 6 0x53c47b47a5826a0ab415a82bb19c616f452180f583aa073446d89b70f4a2424456890d026a1aa4355819316aa090c0d581a7019603d405680f3135e26941e38a86921b054c48645bd85760ad415685bd11b62a0c336866f136e309c4b44cfd8be60a22613c135138a270430d8639184e1e94354897b0a9e066c32a81bd0b2203ac4d74bed82ce2fb23c6c3b306860c2c3c64a838b7a2a0c4db4cfb81b206f2541c2bb19c616f454188da99cb124c6724cf9944a0f544e08591135d238e226845711c533de33782d899e719b46794cf581b206fa679cc47097e10d435ec4370d791c5e38b863299e3118c1f3833c988f11fc23e8c470cc1293e24d8a4e971f17fc5c74cef8b52177a676c0f715492c862498b2099d7270c29b899a950704d45414ce982a62e822dec5bd05b1339e3b0863299cb0f842604bd988c60f9426149d788b601ac60745bd8c0e16f44ba866d0c0e16f44dc82b512c60aec46a815308b6275c33789b5055a2f643d887b30f6e1c943b086ad049218cc297853713262edc231899f0ade33940bb8c99034a240c368844306760cf4174839b06d9339622d8061181d2f6638d8c45120626a40cd80eb037916f633682bb056a0ab42de88c912d62a8e3088b908b7b1134337866d05760ab430a8ce50bfe2f6431c862f0f221e4c2a784cf0caa194409a88d90b7a2a8a672cb9111b92e3e5c7840899c70aec0a2467d82b219f40d64c4b8616312a662c54507d20ce2472c5ff13651d0e28781fe881f114c472417987ee103c39c8743167a1d14348879302f20c8c318441f829e19f45d6440f87ee107c2078ce302f21aa434887450f3a3312671c31f064e1d143c88630989701ac62548e5889a116c47245298a52149c2234ce18e4a0daa66fc50b049607fa613c8db12d227144db890902b2113c613817693af184430a89d699ab2f143174cd388b61d843568633085e05da486c14f121933461758bf099530f4c2604c55846e0932620c23d09dd2f662ff8c549683054c5bd4b2187be13024a9c437037525362ff89688f4b236c4b481530f4924c6054868691eb0c3c1e7833c91170f0c2584549810e0ae40b08b40853f32a425741498292247a01cc039066905262a4891719a607340a488c3116619bc14f8cc711710a7e0c9866f053e063c463487f88c60f942a28334853f330445d4149922e334c0e681d50a92052448b866f11ea331c09a887f026a053c498829311160a7a498c5ff126123d647a89498cde331a47ac66f11ea04d466848f592ae330449d4149839a075444a88f11816254a0a2c149001a05123b3c3b9015a1d9a479c1350dc523ae2ff862e91d30ab416a48bd818e2f6243fc8e911e51aee09a8b208a93247c45b891719aa21fc0e681d5117a127409a873b12490a4e0a78193089e04d4149840d0e721d0c5aa86bb0a9206aa45ec917117a23d45bc88ea917b245c45e8c0b11322de444648bd889e04d44a4891690ff07340ea894d117222cc0c9887f031e231c3368c41164a22f446283c1093e05641fb844d0bfe185429b862d0f222d540be87450356310c18480c7168e2302620c87f0b72161462088be929b04d40e681d5129a334666f8c0b11d333444744c0b829e064c6038b6717b603c46054cdf91162c824a6c1cd129a23cc498cbb5126125362278135039a07544a4c93b0b72225c47989570cda19143308435129a16140608c3d129125362498b25097625141cd83c700d625341858c4a97c712742a787450caa16442c78be28e2b1c54004488b91160abc44b4cdd81d60e6266dc17b0ab2018c0044cd9826a334266bc56f06d51c363a5870c99ab247c669c8b7124203543aa8b3d16ce2492668c2af1641333e2d48662999b11ec25d403980722dca665c2e7091d33263358cc7856a0b52662c31d0c61330e3358cc18b522c9a65fcbcd197b08cc58a4cbb8c3628a61648a288b13162458a4cb98bfe305265bc4450381024e03585370125083e104820f054609f40104cb584260082659c6cb0cbd1bde37b86eb049232c63d98538995f08241144cad8a7e150c2774cab8416089a654c233162d329e2da8266994b18e430886510c5a16ec32a4473819611cc1c44ca384820b1a650c1a903b1327e0658100993b032c0d54c9b8d96198264cc19316252d3e1958b4f0c5930b619b8c2d06792fc659a8bf10811325e1b58c958e561eda649c40916b32d6431647178e2e1e6a635cc6b0355324618b80e9168d2c6658c85bd06d5323e0d5842f0ca92c6e2808b1b191b137c3024c8b8d8e1e7259bcb37095d17be2f78604991305840c64c87861e0e42642c47106d518ae1db84ad0eaa1c94267856f0c560d9a641c34308ed0c0601f830099030c2c3d34bf397e6103263fc3050a120df263ec0df01ca00825ffc3c9069a2ffa621c30b18852c8e1e48b2298f716242564c798102061263bc081031931d61c580f70b9517d613f85f498e710cc221818a98e316d41cc4c6f829606aa636c7330eb131ae216838698d30e7c3d34c678b6a0e42632c59107160e24216847388e606aa631c30f07e5318631c85910caa10ac1c5405780ae08a262fc2e90bee1a4a62ec243034d316e2208398985f02b46174c5982a60abc3d2478785e61e1a62bc2e906d131565c7840c974f01ac5d34c538be62c1a396c72d0ca1314624e81530c36) (ReplayFast.packedGroup 6 0x16d421a8a4d10461434280850f082e08ac23f8259058d208e4dd84190836268417b85030a1215bc4ca83ed16a5147e15a8965105a20ac004851f03922ed4482404d8576235c15682b512ca054c4de845b02f601840bb812d115220b441580090b72013437589bf142a16ac4d5882306120c2c4ca845f07d2151419e482388b618e4628846f1432063c4114a15801220ac41682bb11ae0ad44b28153055a26f422d8177025a1bac4df8ae715a60b24411c1c912091bae2d486ea809b0aec46b82b512ca054c15689bd08b605dc096882d105600242c5804d137e1bae3328663086a188423e84170d621434365451f956e0b24482820783320342026c2bb11ae0ab415a896502a626f422d817b02ee22a430a82d903922414164858b11520ab40e4890519321b04375829d0402013428f8267040e042c5b688230dc209ba508c0ad076a0402503c3f507e623ce22f811e90470694530419981b233d40de8199086e11fc01dc03b007e105a068c19701a11d261638c5305811d1e105825e81a3034419f42ff988e198420b86b10c820bfc302433f832e06fc0de8167067d06660cb8cf501b2059c0de8113033201f4010470d949a1992369c0d301ae008203ac07d00ea008207ac03d19bd002607a8009055a32f44de89b3056a259430a8b908013002465e82b511e515a62d3834d0bca0e4429e8541088232ca09bc661161e198a004c009197a0ab435d4009997a11542578cbd056a258c0a98615104a208409b845509320ab43a987550eae1bcc3b086ad14022c5c5d289930bf217f4298817b02ee184c4cf856908e20d0423587450612013c5f189b9001226a41e28c668013013c0138153104a20841a4834b0e8e156400486d30e9115a665e8455026e208441282b512c618540a987530eaa0ab43ab876114022c5c2fc85fd174a14c4356817b02ee184c37984990ad21d1c26886d30d0a208c325870c8e9304743a44823997a0ad44b1815310420ab41fd876f84f61d2638f829a8ad3267c24c863b0ad21c340d2874905a2286c5108a070b8a0dcc50f47499416285450285c506e62842386c1a10e31184e01387250ade0edc0d282ec868b11ac1a183450e8a1d24027868885db0dac1b683450e1a0bba09bccbd08aa0ad409b89630c261d5c3b08b1705da2e92309c0d519790bb62978137136a32f415a89630c2a208c41384550bf217f417689930c26267c1ed876f137219ac2f385e50aaa15e4498c5a1149a326a309c993136a32f415a896302a6115415684af0ea61d543ab8b550e4a1ab40bd80610c261dbc4dc866b12622f3445383b918060f3c4d48343015a2dca601cae101f629b25e6c3e90392045448180c7180524c60308aa514ba03ec68488a68edf12bc3a9854f132626d441288210e3618e432a89030a2e14ec595876d13521c3e2c9874a8c2732f415a896302a60ab422a89b513260d6425787570d5a05dc0bd802700c21d5439287530a9e14bc5e686130cd626e438d89751206066c36881bd1a2e03644984613814e12bc3aa87250ea60d644c9852f136a209424c8a190c261d14453851b009e0ee429d876d0ede0c3438782ef16692f36053806106b2264c1688613114e0ee44988339079e26a41a18b738c9e0daa498c0c1007e2dcc05e85090a22026c1274613998a0fa401f8b730a12179a176c1370bfa17e44da8cbd056a258c0a98615104a208422a82ad0a660bb44cf83b1095a1d4c3aa87570e4a1ab4192c3b108aa12645858177004e0c8c03283270e8a11ac1fd836906ce15ac498874885db115424c82ad095e1d4c3ab86ad02f601ac1918329114e1d141f18a1f05a2284209bccbd08aa0ad41568b150eaa1d5c59e84cf0ec217fc5e6862f0812103431a87fb0ffe10bc3078613026e0bb4192832716150bb627a853b0eda1dbc3a5870f0c760bb42b586509a3f021408c4cbd81ea0aec15a82ad11b6235c46a88c9081e18542ff8cbd0c5d27fe25583b707860eac46788d113fe220268ec1c919e927fe4ff88d29a370e6c1cf83b111a6233c2d385450bc934660cd81bc9a2f10dc221833a9a2b0f7419c48f392d2054c4db82ad11e516262c481ac9a272c5c11980d49a23053c4794d0f810a0cda686c8ff073e2402685c00d051133160428cc4832f065c0b181ba9a130fa408d4d0782c61b42682c23704a1340e0e482d8887f191421f86609a03054c3714ce3806a02f25bdc39f0f4b0d0c1c445bd8bee2dea190c237058103d615682b50576338c2de82d101ea07540e687a511aa232445a888107ee113430a849f032605641908a8311b22b9436086c308621ccc6808b27119534062c58adf01960ebc1858389119e0d0c59288d095cb05640d588cb01962c9c56fc5b511a52a0e66088ca8cb31224331432182b2127c30a844d07ee23741648c990d821b1c3b086eb08621ee414c82730cb2232c2268b6f1492233c18588d307a618cc1908ae48cb3237446c86330cb2170456f47a5855a0ad415d8ce30b7a0b4407a81d5039a290c3d289631206229c30a8a830d821b1c35686eb0f72275c4c984631a0226e4164829904e625d45b78a49097626d41e689a90b221962680c5bd056a073452187a512ea16f416882bb056a1914330861d029233fe11b8b2f184f0b04543c19d05112a0e0c98c99035626e44ba80cb164e16d44d44a4382a6)))) (q (q (ReplayFast.packedGroup 6 0x2584348c06b015a2eca2aec77b07361174248833112ba2c941e6895f14962582198c45b0a6e01ac0bd8741066111d6004821f05a21dec0ea81cd05760ad4156855d08ea232447b889b148611c40c986a90d562d5412181ab1712032c4af83c712c111d62dc82d10ef60e6c0ea81cd055a18543cc8887116a054c22d84710d521aac35786910a9e090c5a6879d08ea2e2447f8b25078e23f45a4890100d62e7a23ac8b508b616e43bd819108ea23e4415890b0c6619545a48591079a24023ccc1930f3120ae32284e705891e66168877b03aa0ab43cc889d09ce0b0411b88888f33056430a87991626056430a87990356032c4ce84710d561a44121879d171220ac454499d95ca2372454c9a712e220a44ce482b964a0f1c51189908f331b0435684710d861ccc35f82430d82127c1cd8b8911a22c941e388cf11a6115c346c0cb061610c423583868abb1dec22e84910d1a15743cc882b11ba23644408713032623443c68ae49057056422d81770d522d540c9881d82b206ac40e80cb115622bc660889c903b20744bc89c3135a20a62da8b26903b0f4c4d88cc112e51e6630a8907110e22d4524871307a6054c22d88fd11fe24040bb80ad09360c2c35486ab0e8a090c23781a68f1b1afc0568c5c8d1b0e6c464896711ee226c22d8a4314920f4c0bb895d12c21ab418580cb182d15763088bb50ef60e6c22e8491120e221c45a871311fe02b4618447188b605da049c45b01250a5e22d855d162d08862388384843f002422e8491097e19bc33681f507360aec15a82ad043e23244b4896712d6184431c8221052e25841e383cd12be25742b7806b0a6e288c34687930f321e6c09684cf169a00ac1968650852f184462288230f66257c3b08bb714462572110c61103ea124444d8b4b07aa258422e8c4510461ecc14b87611445087e11082b50576002422e84e7092212fc337866d03ea1e3410f881d106220bc4558207176a241a40ec2bb001212440fa845d097e19b433782b509ce08843c6821f0c2a0ab440e8829052e288c3c8854f188a20ac37683d5133920ae45183c7114920a65db83e711450a5e45086ed131d087e30a82ad11ba22bc0a9845b16960f544cd8ceb13620c2c24d8717141e28345098297043e282240ec56f0012124422e81f504421e3430a82bb055a18e4411881d07aa0f3444088a102a6116c29b86330f261e6c267802b0ca215762ae8176903b0024248845d03ea08843c6861505760ab446988a5103a207c22d8b4b132214dc319879116aa32641038900904718e42b7845d092207d41cd8343188a1ec439284cf10520d9a3c6c4bf0cde19b44e289c1115a186c31c8cf916961bb41ea8655133226944d787b50e661e32110c00908ba124425f866f0cda07d41cd82bb055a088446d89c51382054c30d8639105611644cc8bb7079a26944d780ad0ade208a415c63901de07d445489a5015a20aa454c8db176e0f1c5a889af02f61644354854f0ca920ae31c88db08ba12440fa839b0ade208c4d783cd16a205ec3558725099e0db4414cc5f0ca1208e1a1859106d6325432a472786d22c5c3b0872684430aec004845d092212fc337866d03ea08841cd88cb12f225f422d809312de2edc1e6897112e602b42b78343192e3112110c00908ba124425f866d1052088441144e788ba1244273482391ce064c0c789268dab18545a042218012117424882bb056a065c368819b04421b540b381bd05820b1406f81ed04ae17bc26c850d0a1e140441148298012117424882bb056a20a40ce8237165e0b043a4864706de0a42414c2210641208e0108417006e08aa36ac45d0922010e34980430d61088622e84911051013611b8b2f0582191c144401592ee088402682bb056a005407781d903361b54323828910451b5659789208a3f1914330861d05120b140cd81d8802b0884168804d00120aec15a8015001a20ac4828b1f01d626ac4de89650daa117c28f46d5893603bc46b81530c2a116c4ca808900d6275c1858a030da920ae110804d01de0aec6504829848a0a42110c04d056a002415d897711ae25944de82ad0442147e49082370582034c273c291048a17c4092836f8c0a143420b42918d621a4c092804380860502110c2d902a6185422d843708be1b444ca8905012628544dd866b137d034e23e847f058d01364bb804d055a0ad44b289bd0c2a0aec46b8153001220ac41688a9040e241450a89bf0cd626ec06985670ade24844d08219846e02dc12840d3855a0ad44b289bd0c2a0aec46b8153001220ac41688a9040e241402682d1142a26fc322866b0a3e088c10c8221105203d408d811301ae034c1b78b2f03f20a421b7c50b0b06161427184e7092a0dbc302841c905320a45508ac7152e28c45c2871e8a3f147c4908a21846e093a28fc51f05820b1c094828909ae138c2c08583016e093250ac2c90dee0a644bb827310470b0428fc23712410136454804d0d561a44392879d0a3d081e0e482068a3f208c4dd8a150a3e26fa50ac5a9164e25da411c9bd056a259430a82bb11ae116c00482ad0a3e18bc5d289bf0bee14bc29b899508be021420a8bc3134226ac2b7834307420d9c1748693067611f42208660809b22a415d88d7056a25940a989bd08b60024156817702f604b4030804d0a3e26fc4bb882d10562c9c32286610b5a) (q (ReplayFast.packedGroup 6 0x87c229800905760ad41568369009223241ba895d077a14dc35784ad0c1a18443ab875912d61d843d78cd30f0a28b4174812d0bee107423e84950cce2ec44af4375856a06a415d80491192290c1b482d10056005410f845300120ab429a895f18020dd229ac45f023e04b4371437588be06a452185b908a60edc2578b0b0eae1ab4238812d06ea1ac420b85f705d218aa1bac0270352290c23d8671032604bc0d580c706ea032c4b0830f18e10dd602580c700c20c6c3ff87fb113601b408c83d10d2a25841b8c0cd0cf101261b482d10056005410f84530932002415d82ad0c2a056433e86af06ea18c41b8845f0d5612bc3a987550eae1bcc39287610d5a0a5c0f38b17174a11c40bd85f70a6a14c42e285c3025a009c20d82e900920d9c17085f9068901260ac81e712e22dbc0c982730356012414d43718c2a18c4357815908a6101440a8813095e1d543ab87610d5a2c5c5d2847102f617dc2fe85f90a6204b40308613131e12540c9841d0356031c07b88a102320dc4089437582b20dd214bc7610d5a0a5a1baca0b0c2a1abc2298499080a12bc3a987550eae1bcc3a287610d5a079c16f8b17174a11c40bd85fd0bf214c4309869106ea263a348c6ab0d2225c2357c453077a2f1450046ab88be105408f85f7025a1b521bac49508a60a7c2578aa10eae1d843568b1708e217dc096841d06ea069452c4691941618542298499080a1aac25787530eaa1d5c37987450ec21ab416f8b17174a288c238817b0bee17f42fc853103ce184c4c7845f0d21079e0f181e705350a7e229864f053d1aae2dc858515421aa62b7891a8cfb087c30a836900560054229800905760ab446584af0eae1d843178a230bee233c22f867d0d2308dc16080d3052119f615d88b68c63114c3608b550ec21d4c31985c509591576670875486d300ac00a821f08a606a400482bb056a0da44648967148619ac4b586110c7212bc4ac875316aa153c32a858b032606ac0638b3112250da6229861506d223643358a2911b90da60ac861508a60ab41b484af0ea62d543798979032606ac0638631053608042ae825e8c6325e413982c10abb08dc491436985a20ab433581590c2a114c25787530eaa1d5c5aa854f0e4a1d84356871b162e2e940bd883f107617f42fc852f00c2064c0d580c706d222bc08c83e307d2269c4cd85398a660c921b4c06100d6032c4cd89b108be23d210fc02b002a0aec15a88db12d2115410f8369138219ac65d89c486d300ac00a82bb11b60ad40d4890d12d20da44568b0d0ea62d542a7853912f627140c981ab018e032c49289af08eb16d45984369843e0b4401580150576236c22a82b50352243441a883912d200241568369095a1d4c3ab8b550a9e1ab429c817b12f627140308645032606ac0638113124a08dc59780b50162097c0ce820b00410da61cd83ab077a0edc4d78999134a0c3c22f808505e60cda10fc2bb11b6064c10f8bad16aa1d4c15d88db0056035400a421f855a002401580150576236c15a8969035224340c98369025a087c0778455106a20e4419883709320b244e2897b0c8a2c9c37586610b1616d44e0860d135e0eac2578b0b0ea61d5c0138b5502fa06ac06680cf025e19e434a806d061610c4235c46b07090da622a81770cfa25ec35682c90eae271459385a90b6a27044d783ab09590cc61cd83b907860efc1d689a5138226644d783038a8a117c3c3421f835200ac15d81d905b100ae00482bb056a0ab4248845d043e0b440e681d50ef60e6c01588db12d2242448688ad03260cc459283cd060626944d782e90196105c0d5812d0f190cc6456890911b626645a8845902f61aa44bd8b5502fa2c4c62189c5105226ba181c19307362c941e689a5135e02b41a1836901962fd4391402b8012087c168877b073607540e6849108ba0aec15a82ad08ea04b420b86b105d217dc01588f7110e22d40a9845b0606241c19888fd164a0f3447f8901015a0d0c39343038736292438983d311fa23fc34889008057064c004849108ba11d409686b10bee105c28682e9043e0b443bd81d5039a12841fe82bb056a0ab42ae86150d561d040158303133a1afc36087250ec21abc46784570a6e18c2357c39b164a0f3446886af11a50c0e0ac861505920b0c0d2863714ce00fc1b8809d017900ae15682d1039a0754248845d025a105c174855d0d6217dc0158b1319162c5a015c2ad05a2124422e812d082e0ba40ea86b1039a15742fb8b17055a0b443bd839b0922117420b82e903aa1ac428681cd0aba1d040ac833108b61e443cd8b55005606ac0bd80c7019603dc078830313620f344cd479983de07b41608804860707541688a630922117435884170a1a1dec01f8371017a0c0c0628099105625ca3a0c5f705a2220458b879116aa2c4c44e88af0c8a198430e86048d570ab415a82bb0012087c16881cd03aa124422e8475025a105c174855d0d6214343bd839b0d561afc39287411156292438983d311462d7418188a506860d9c01f856704aa22223a0c6c10d5a1afc39281590c2a0e6c3cc874108ae1a3451f88d907a6234a346c6c30e661b0424f868c8f330e6c5928a49079a268c35789ac8e830e6c4cb871307a6263c4c886af815a2cd2355cb13103915763bd839b08ba1244464889b08b6290c2ae896714921c4c1e9895d12be) (ReplayFast.packedGroup 6 0x115406a87570ec22e9427982ad02a61ab40bd87530c2a0b4424c89d700c60a7c1e183ad01fe286c3a2830d85be146c34487710a750a7e015801508aa0ab40a980d50eae1ab40bd89d71a261d845d286150ea61bcc0f3875f0d46153c0be82bb009e0764371812d040e0b44004829f061a263c056832286531c541774323931e00ac15d81d905a20ad41918329018e03ac3d289908653066c58f804d0182298c07b8a528647162c1918b3112310c8e2c5852f018e03ac08183ef0b8217944cb430d902a13cc0cd85f70c2a106421a8437038217e428a899b0c72195428b80eb132231142c987730a750bfe597823704c208345a2429f8eae1d8422a8ba50a5e2c5c2fb861502a61ab40bd806102ee04b43a986f308be0a5c20d8b6f01a60be417b827305360804115823703fd081e0a9804f0056005400482ad12f6227406a8d130dc61d543ab85f7025a1c9435689d712de117c08f841b12e20ba41dc80ad053e0db2032c1eb03d208aa027c02b002a11540248009056a0ab4027806505a2072448488f71486066468980d50dc617dc3a98757025a1bcc3b086ad0c66303c030820711f214bc15a804903321fa43f688f700120ab432282c5164e0b1c186866104e6158420d8a4d053614445f74207921211fc246830d052d019615a8065029633d452140658092002415a806503320bfc41c8835040d0bfe032860d009e0ad402481990056005422a8009055a185440087fd01a203543718757025a1d84191895d065218d42fb82ff0cd6259c1de87af17a60ba423f895308350bfe35e82fe8653185429b896712b219ac21f432380fa117c17c8417083611fc2fb81bb0c6a14bc68b41999212185447b4065809e00ac00a84550092126400482ad00ca06644848d1301aa1b8c2fb87550eae04b439287610d5a18cc607852f00c20c8c22f8bc3082a106c4808d0d11fe0ba40d28b34864723f45a483230cd62864218430d886a117c330866b16910666032802b002a002415d819719ea10dc1b4832903320c32022c041008a105a1b4c47f19f5066600881988653136c00784eb02821814358430d832e03440a082e3107210742fb8d1280cb012400482b510021ff410388f6809f00ac00a84550092002415a82ad009e25a43fd87ff10021ff447b896b0392035430887530eaa1d5c2a787250ec21ab431786330bee13cc68e843702961b8c09684190836257c31c85f90caa145c068832505f22572027c0490012013c41c8835040e2422027c02b002a115415680651a02013c607821f8d5a1d5c06a404f81de009e013861502a6115424c82ad1a26035409787530eae1bcc2a787610c6613cc10f843105be146c027832300da1a5434c830d0ea2311429d421f855a079c23683f90caa0ca410f86e50dde1a2c3b7432994160b4450d421f8b8209ba032c0490012242c420883d040d012601580150932002415d82ad0352087c229804900ca18540ac836906ea01a4257883f10761d4c3aa875716aa1c943b086ad0c5e18cc238817b0bfa17e42978027032604bc0d585af06e2266c675853306520c8c1928431134e0f8c50f437181de012c030883b107e0c6c22f8bc300da26c41b886948b5f22bc0ec8cec86eb0da40158015043e019415d806911b90da61b482bb06ea23640158015043e019430a804908a6002415684af0d5e1d4c3ab88cf16aa1d84319852f0326232c322866108822c9c22f87d70fa6194c4ce88810b5a021452682f706750dd61b4802b002a087c03281590c2a01242298009055a12bc3ab85af052e11f43318049001200ac00a821f08a6019430a8159055a12bc3ab83690b5e0dd414b45af886a117c33086450ad325e4357896e86eb0194004802b002a087c229861502b20ab425787570d5a05ec3a98b550de611c409687610c6614bc31785f90bfa17dc024847d0cc210d430e862108360b8c1ba81e90a2218221bac061004e056411582010536047413d86b30d921b84582819315ae06ac07b826886d300ac00a821f00ca01242298009055a0dd4256856906d211f466745698576012454145359a3623421bac39b0c2a114c25787570ec218cc29785a90bc902563e987d7012a234c1d283ad119e22041798cc486d305643ab829704e310d433d4095879215a2034c45319750196024821f035200ac00a800905760ad415688c9148601944ae80690a6a257a034c95d08be06a452187ff0ff6114c20282ad095e1d4c3aa87570a9e1d84356847102f60184034896b0c2218e431786330caa17f42fc852f0a2e184c4b3853b11ea1db4387896080d304b422984af0eae1d843aa895d08be1ff440087ff0ff610144ac8645164e1984306861d0c5e18cc2fb85fd0bf2106c17b85af12ce14c4309406580120ad4032895f0056005415d88c90352290c10f8453055a064c37180d5025a1d4c3ab8b550d5a06ac0bd80c700c201ac44d8069022a02dc4894069892a114c1cd83e317a6259a032c02b002a0aec15a88c90352290c024821f08a6002415683b1095e2c2c3a987550eae01ac034806516aa1c943b086ad113611c40968369032604bc0d582d9034a0254570811114c502564b387fd10021ffc3fd82710dca1bac33f896b012a18441b5864f0c5d0da60d48a4308a612bc3ab86ad08e204b41d886af17a61834308847d0cc225aa024c02b002a))) (q (ReplayFast.packedGroup 6 0x167c277436983c61c7a198c6b304f50ca62f4827a864b120c2408b2e812b0d0c31c8094847308e465a43038a9615c217fc57709dd0a7e28b859684e3064c0d34207889212b20cac465097d062623281d10dd9059e18583a5070d058e23281d3031105360e48cfa823f03ac5c64109839e0b4a083c4450cc1025e01a8109012d03fe2aa858081cf168c18a839081c312541a683c90af20bec1bb40a18746327a04fc123013e008204ac3ab0b22025432a8423085612b46368384812b1ed43db87330d020e1421084ac81171a8c3af407d838a06ea033c0ad020d018e1e384ba809f002416a404d813a00ec05d40498922117425f40278a4e189a00ac0270576005402488b505a2065c15a88cb0336013445b402b80fa046200ac02b002a0aec01388db08a6012445a800901162374027847d08fe125462386610cc623440e484450b1612bc44081c10ea60ee4063817d0f4a2b7a027c0490576009c45a808b11ba00ac00a88db056a232430a84530fae1f4c00482ad00ce23640278541012a12b43ab87610c5e17dc677850900c5025604a853480cf114c03387550eae1c943b0862f144617dc467845f082a1a4c46882e9076e15bc1b3836d06820d0c46986b7015a2202045c2bb004e236c0158015056a232430a8453009222d4156863901161d4c3ab854f0ec2195431988cb0b16028446c8c45144616fc2e085bb11a6233c5708ae3078a03ac59885848143009c15d82b51192236c30a802b002a18e404587530a9e012445a88cb03360ab422987570ec218cc29786550b161f5c3e985df116e15ec17f408b804e0aec01580150eba236a033c9ff0959018e1388692809f013c33186650c421b2a027c59b1261009e015801508aa002415a82ad01aa013c3a987550eae1c943b086ad00c6226c45687bd0f82054c30a8d13174a1b8c2fb84f3025a009c20d841d08be125445088a30a6617e41924027809e018c0248887029a009c21b86d11139009e0158015055a013c15a80631136054c371812d115a344c06a87570ec211545d284f30bee1ab460786150f821ef402488870eaa1c943a9814d0012106414b88a308fe17e429c88a105f2019c6238027115d019e06a87570d5a115460780610ec22e9429782ad02a61b8c3e187bf032e0cfc0dd80270886059c457833d004219ac07083f280c700ac00a80d50eae1ab43aa8725009e053422a804900120aec15a82ad00ce054c371817b025a018c41c883512120cc45a8845f023e2694056808b05d20be459a89af032e0cfc07380e10041022e20d841708fa11fc4bd8d07048a0b12032c0c114b9018e015801508aa0ab406a87570d5a019c0a9817b00d61b8c096814d0092002468985f700ca018c20d843703290196689845501aa1d5c356815302f601ac371812d0eaa1c9447e845f0d5623fc1dc836880c700ac00a8067055a054c37181a5005600540338d130bee002415681530dc604b410384370d6211fc20c816302ce053422a80d50eae1ab40bd806b05c61d845d2852f0ea61bcc30a81e700c60184099812f0eaa1c940278499037a01941158a59140a03fc3a282df01420be40458020814317dc20c8369131d022e04580a10cfe295c36e8b56845700fc04b4207855a00240158015029a019c22a80d50eae1ab40a9817b00d6344c2fb86e3025a06545d186b0812f025c05e41958da205ce22f896e80cf00ac00a814d0092002415a82ad12d223dc103817312be019c174822a80cf101406a87550eae1fec3ff817312be019c096875f0d461d840ca847f053e25740358a111616031c0a581b8853f03543ab86ad0ec2115422f841b0bee18d4317852f085e25640bd86d100c2345a033c0ad0486019c617417381aa1d5c356870b0ec211540b9420787360f0c1dc83bf075a259c4af895d060625820a6c0490056005400482b5055a0b44103896911ee072444d814d07360f0c1dc83bf075a259c4af895d12c215142f2845f05e60cd41c78b32829b03543ab86ad0e161d8422a814d12be05ce24a829f032a04b42388173085e01ac317895d0bee105214fc45505d20bcc4ae806b17a22c2a0cac455082e107422f85f712ba18bc0358c48829b03543af86a30eae1d843aa82430ffe1fec22a8405015a08ac1748067025a0a7c2fb862f0c1a18444b5851512b1019e3568471034e334c0b9814d02a2065427a806700d60ca214fc41d083611fc21b845f03822574063806b142108ae05680d50eae1ab43b087550e4a1ffc3fd8455185e2c441b6812f026615341a3864f0c6a18bc278842f0a32183c66d4207809200ac00a800907fa0aec1568153053e242425381c9115a081c198819b01aa1b8c5858755025a2d44392845f023e2694056822b0d62105c174850d16220d042f7848e84570a7c0248909039222b4015801502a60ab4371812d00120aec1988b0b16a2117c08f89a5015a03543aa872500c2081c16882b516de034c1b48371083609142f88b1f0c0a150c287825704550dc620882f914e6026e04d80bc86d302b42fb841b05d22902191c455077e01ac25686db181d0a7e0a982d10056005422a800905760ad41568d1301aa1b8c02782070bee1d5c09681d903361d843568799174a05ec2978061053e1f0c01388af0c8a2c9c28f8515058e158458f8435149a097420d851104550a7e01580151a26) (q (ReplayFast.packedGroup 6 0x19544c1838308611a4606386910ce9287e0c98453095e1d4c5aa814f0356031c2f444dd8ade14dc56784dd1595280e466896d143e260422982ad095e1d5c356875316aa153c59f8677057a262401183b7131a2b141e88a02967f064c0a781ab018e05ec0308b9696170d0c62b4a1f855a127c4668981057a25fc0c9814f01aa0ec43a98b0b16aa01840d580c712da287c33b898900461abc308898c943f046450f83d714ee28644c1898d068618e423b4b39876227aa59ac58b18412c4e1ee82f306f123ae22688ea962317fc1ab4b0f98fe0de2586c3e103e92c166148020822f0f8c08b4ae78c8a299a572c12d19a526762b78954925f124c1ef84bc8cbf15bc49744b5807602f21b3c367133a1942023c2f90efa00ec022804688f712d42d383d308f611f41c884410cbd2b8e1ce8c8095c317ac4ec4ad784122b0631182a8957f0bcc0418d148867124c1e384330c152ade1e384bc95430f9c0fa457388ca12f21a7c2fb0a6509062778573069e09042b24a97891211f420a82f30bde141c1bb4a8388a6335253bc023143e19da533c5a913b1298e11b878c94c3109461b44fb882e13ec358412985820b1c30e8129051118d629b84570ec218d42158a2294b311142684a5787d619a4261435787660d5a525c23701a528f625485ff15aa19dc50f8a3c947f0e7c5f44a3d895217fc2e28ac315aa0d7c33a8acd0c4617443624a318b4e286a516c2eb14590d5e175853706ad28b6226840880a7057c0294a2994c628f40788a76943f19d42ea8a1b8c461b121abc45706ad28560b082b903151eae1e9877a8e7f113464940a5814a123a2b1c463079a12ea1abc4090e7e2cf45a687931671029632280a5058e158c1ab472b87462cd2390cb45091d144618584c6870f0c2c1a183b30f461eac0be872b0e420e1c1b58b9f018e029c2884a138a6e1702507c6691981283622e83069413118c18783cd066d00be172802e940b0abc4ad4a03988a260a500c45d00761ff201cc3cd061e118c01c84f893ff14dc4bf48ff93d627c429b834311fd18d63b0870b0c6a317c19549d98c46199a4ebcac109ba2afa4e1c6690cf512d633485a707a632a425a84ba8d23082434849a1884e1c624cec2e90bee14ca4c7c2e906cd0f961f2895f8a8a17824a9c3d503e924c602481f507d619ca486c63913c923fe2e387350f0610ac67344eb89d6181247ac4d31919238e26c84e90c0922a627084e90c4e02d241fc4d909c2151a415c5290a8d20761cc85d507250a2e15482a30c3e0a2a40ac0850459204e092828a86670ccc58d85328ffb11741838beb0821014e1898052897f07a40f6824c86b719b41ad84be85af19b416b433386662f723fcc12505891fde2268b6a8d9f002416941f78a6e07da177c5b50d8907de01984fd05de07860fb86cf03c1137627f854709ba16023f4c66f05b5135626a84e30c091efe3b981f08a7318e429c470f8c2a1c3a3d7c20905460aa40b2828a8f3b053c64e46578c46199229cc5390cad1e6e063878d8412097a3c3c5f10a1d1dce26b84e30b01148e291871a8ee30c4c19e46db873e12b2238c15901aa0abc36d84708edf08ec163452380e21ec214cc0c7022501be14c829d04f6148c03747518d8232c218bc31707311d361eb85ab18111d06251830f00a51cee104872d846e0982394c0e9004102fe12780be80af015c11747278cd62b5238fc66b00451c562ba84ee870310d41c0405780ae022211cc26704720992344c3cf0d111c3e30889d886770cec63183388dd706ac063839886b710d428a4071899e2cf422685ff08120d6c03846e387620bac59f84ac8a1f143c30240a5894a191405282c686b70d6c32846d58bde181413f82c48d97082465346c9856a2f3a11fc45b02f618cc030852f0459085e120823f042d1af646c82af12cd087e10f8b9a8d6f10d421b8b6889f3118c1e684f88d330d0c06581ab18760e1a152c62d054a1942348c5a904cd175e30a861113a5056e2ff8984816b0b941ff8446816302c405a80208257056c095405f82be017a07ac5d701ea08ba268c51516fa1b12038c3f70e3101be34284d0800301bc00080708d1316ac643467d948e1e9233cc16101020ae40c6443f889a10fa331c6230cc3058415c8b688c6303741e88c128c57188c30e82888c27118c1e684bc8c1f15bc478460985d62e3a2f6c169037d10ce21984bc872f03742da83968bd30fa468f45e588b630522e6c451182117262288a2c8b8b11245fd45c188b62e922dfc45b181d04861fd812087f30fe42f645af87f21d32031c49300c501f60ae807c83e7116c47141e183c207ca2d1c49d0e750e360ae838c88231174208459f839a33ca0b1c2b702c2058a2cbc4ab077a1d643c285cc8af319ac16a438d838a1b42029c3fd00a5028e24780a30719136e1dc836d09b6081a2b0c5ff104d15363fb856f0ff114e63d884cf0ca114d617182e7175d14ce22e84910d25149e17382e507aa03741c9451f85c60b9c24983e106ed146e17182e508c60f9c687451985c613a426c84610c0a1a4a21fc5ff087d144603081128907188c241450d873e0d0c2ae820689b71ca43ac448382c2111a240c85f05d6218221fc72d0819108e1dd85c88823124420b43ef815a23ba1c7c45b0c2a054c5d282af0f221bcc14d4375807e14245bb43718b4a) (ReplayFast.packedGroup 6 0x60411646a78a6e171a352c27d02551a6e06e83cb069a0e5234acb171199039e353871081c30ff4251834d0792039c070469189462e0a17ec2fd082d18ee1a686888af300542bc451385ea144a314c0cb18c9182647984150b7b04b42de429988a614dc14c83bd0eae2b945e945e98082089a2ecc0e30e5111ce2ec83ad08e5176e06584730bb310b41c545cd96be18b2291c5ff0c5914462da84eb869a0f14643410580d60412256c3ad095a1d4c5aa817d08790386070872089bb13bc5a287ac887b0d0c1f1c0cb18d50cf61ed833c876314dc2cb4397966e09c21c7cb5908190dee2668b0486db06941b643338d62107422f8b5c860f0bf420e42fb8412089a14fc0b102250a661de84ac84df14dc5d441b383f213320c3c23704bd011e233813f008d046e09c8be4822f0c3c1cb410783de07b416040018002041c0c489870002041c0c481170cee046c2268186822f000408d8117020e06244c3411787c6045a0c3c4af0eaa2cf41378b6b034a297208bc5c505d209bc08b411b820e26140008189092a118428c811b0cee04642ec897f130e115c4b6818715aa2c6c56585371311061e24a85f70d2620344ad82fb19762634322813682330f7408c411b80020f8c040826f02350466479813f082a2afc08c850109d50466230849507fa23cc1798083152e04f419b843d005e02741a88b12822f0dec2be891680032604000810702320a7c08b85ff030e25fc1ab8988830f17fc4ad808307ce11341fb8465093e056430a86a5060e14bc0c34117822e261208cc001020e119408b83eb14ae130c14f85d7036617fc226833305320bac304873f055a14bc040822d0232046c12e80f50bc10cce22685ff0bae127c0c983070f2601c431c898c860f020c317862d055a14bc5b0844319e10a664f689cb03260a620d9c9f513a2064c38d82c902b21edc12481b3018e020408c429f8002041c23286788533127c31c8522822f260408b8001119a07d41cd83e707d60f5414c897f131215bc29b8307027e0ccc14f430788ba0c1c58d829f95921efc56342998bee14cc174897f1312260c2b784570a6e0d0c28840018002261a0c3c73f0f220ba43a28309066d000600081870cee056c3038ad4830f114c000849f020e061c14c89cd13de056430a83f70bfe171425787530eae0a7c3a28761183a27a214cc453095e0a7c14c85ff0dc625fa14fc755167a1d4c5aa819308a6020c2338b97053e031c09681ab16d605644e8429988a612bc3a98b550326274426e815903560e3c14c4187820e00044c0816108a6181c0ad84af15aa285c3aa8675167a188c1d883e90106119c561818717760e7c0968b6b13e10ec656a8675053229dc51e8b3915850a664f085cd13b5041e08b88cc80030a6433b83b112da261c0c98117093e114c46684610cf2256c65d815900020ab44c68645020e31da000ca1908a612bc3ab861508620b7c3b087530de603bc0408a3303ce1abc3178633000217f42fc85310d2a26041a2874b0c7611da284c5090a0e1a4a1d8c98905330a6415689870326045c22984af0ea61d545aa8243119a11840408c79031a04b40a5827116c606aa14cc299130e114c257875316aa25b44ad8cbb131a064c1d8895a8533261c14c85d988c219e214cc29914062e0433a8ab2876305640d5838f818e16a41c3cb31122d0a7e3a98b550326020c5cb8187018e31ba14cc11711bd09ce39b86c70355045e1d8811704e633943398299055a0abc1f08193029e0a7c376845d086e176214cc14f022e09cc376845d148a2612139c193029e0a6413989850bb6045c0fa893107360f9c1ea8387071e25fc4c08537140a260c311834306161b142c58734871f15bc4c04387822e07d41ea8931055e176c22d89dd071e14dc4ef856f03ea0e6c1a1830b070e1cd4263858b05d214cc2fb8651138e18dc4ec438f83ea0f9c4ed42738bb6045c1d8896d0bd227bc2b7891704e6292c5a5427393de116c4f585370766275c1ea89f111fe162c2c889f50c8a0c8411b89d904e609844e88201071d17a62ed8117029e07d422e849107360f9c1ea8917130225fc4c1856f0a6e18d41a1830b0e6a305c2c580c716610a666038bdb16ce029c030873916aa0a640d545db87622622152c6390c220a922eccad713a1175622d82af0c2a1c5a26ec9f5031e27421d8c193029e045c1f581f5130a0a7e6038bdb014e018408d4117822e261a0bdc3cb0f29045e254817b022e19dc0c980d504de053c3a98b5503561d5c356845b14ba031c0898061034a05d208bc19301aa09bc0a7875316aa06ac063811684df02dc48b417b895205bc4c08a0309ba05ec33b8a05156505ee0c98453095e1d4c5aa814f0356031c37a87570d5a127c0bd82af04de17a44e5426f8b72114c257875301de0ec414f8a19154a2b1413783d70c72320c4e7429f8b7203bc33a865304de282c54e83d70bb6273c54f830b0c521d12137c26f059a1c14373417b8b72064c0a781ab018e03bc559817b0cea01843298a9b023209b42ec85db0baa1b845578aad15621d3c2b5829e89bb064c22984af0ea62d540a781ab018e1d541218a0309ba287c33b8ab3010a28cc0b8869b04e113764b686910cee25fc26e89888d23064c22984af0ea62d540a781ab0eae153c24f897f07621a4450c8023158a26341eb86110c72))))) (q (q (q (ReplayFast.packedGroup 6 0x15f405d41c184ba0702371c4490dc52256420818f0fd9224e42f81d50f95224630888ea8ddb129c0cd86ec911f114c559488d8022007c0a38162910b124428c45ed839217b2411c45117551e960568a6e8f2b19fc38147158af61c52291c44b0a6e148a37cc795173d1aee0f681eb01b2097a33cc5910f4d12161d585910909183e30d861512ad088618583a70b22088460f4297852e1d5a2a4c19b14b21be229cc1530c2a17045ef85be814b0ff435580a488f719a423d443f8c3e09fc153442788c219e21f7c2b7021106f615b8c88818706f42138917176e030c06089eb0b0a0fbc21f853912960b6633682d88a7302b452e8a5b0cda267221fc5851122226444a866d17810fbe5db80c3018227ac2c2849d07de224444a85390ade0e3452d88850326225c0c7843f172a224c0b183cd025a07d42d188a687df2edc06180c10a922edc1f7838d13d6161430780ad14b615bc49c460f976e24da2a4c5490c1d02861d180a08c1f2edc307443f8c7218441d08343188a164421f8c4c86d71c8c1b54539911a030e5db83e7018510fe4d087b0884f245c0de8465084e250c33780e707d628e2213c1bd084e23b41c68934884f16e40de8945084e251c33689cb032a250424985ff127a16142b786071601109e0de8465087e24fc213839b074212f4249893c887f064c2dc81bd128a10fc447818f1256058c09685a3128207d41e388ef127910fe0de8639128a06241ea893d03ea15bc4a0843f0bfe04b429c8163059224aa213c6390326127c4a281bd188a16443d887b50f6e1ccc12485db111e062449e8071104625020dec9170d7624620c8c3430c2218e424e8c21189a1ec43da84270e321ccc0c881bd0f491aee35d88b691df161459046bb966e22245508925123e28d435d465f826a168a307c19301de03040c7892d172a297433785850cbe2c4a1f7c0ef01820fbc4778a5d0cde16143078a5a966f2edc59b80ad12352cde07780c114ba19bc2c2892312362c863548b129473223c497866f147224f258cc47f029911be346843108de327251bc193146e2e2253bc0ad14ed1d0e0228742962703bc37545218a420992583c037187d05b600b801f02da02d23a7c2eb0e9d038624a80e0883f073428e43298326107a08ec11d06511ee60a982968d8f1b1c3dc86c30e66032c6304b0588c60f346668c868bdb03642f64ac1856e2b02572c30b07520e2a242c485040d2b0e38888a0957f08dc682810b04c92ade0e48a1e82a3012c0a88174956717fc5f9411381b2034401d877d02251a7e0ea8665802a0b4a0dec0c70379196632c8664814302b409d869f01412ac6248845d079a184c16884ba955f19145974aad806a022400980bc953f04d40d34a9d8e060b2a395c0ad0e552a6e0ae8c1a952f074c1694a7788ae17fc6684a4b8ce20b52122c2c1058e06741224a3d846e286251bc13b0d69287e06c8d18854723a45cd41ef83de07ac1514a19833619141634a1789fe1602505c49505e60dda502c0eb0cce12242468399088607022f9c401160e17cc24743f581e205d21f9c3f3082a0fd204cc0990179280e2b088388903120442e49f58bfe240a241c4a5090527c645685ff114d056e0ad898a84c707ac0f6826293df0084266876e8d9b0ebc49841c383861b324e6c1cd037925462c889cd18891e9e0be854f0f4e14b6215865484cf15bc4a8405f80ee082c02f82670a5a1a3a4f6c493156d27ae3378bd893d30abc51149df8cde2c824eec453181912161c4875282ef054c1578176887732dc33344038876100c24281c106ee0df401f8c7c8ffb12443be87fc93af02cc05c80208df306ec37c81c0860b140c18240e788ca130a018c03101cd08ae1158097066d01e60e88194805f119c017802100f20cda21ec1d3032904ee0be8b55032610f2073c13b01ce0bc24e7c1cf0d9d12c60c98bf7096108161cb84250409157615d8108840b064c1028270873f114c5fc410386860e7c2b7855d0961022e340808b020512ae308861512d508ce2298537095608cc31649cd948e0e2a052c19b0c8a129405240a3814632da20cc1d302910e260be854f07110dbe230849506de10624e5c66d0091271e04680ae8f1305f45aa83e28d030ee425844f98f121a04258412382460502043c08709f104161df81048e7f005415e438987160e242158c2a8373110c0dc46a1875a24c439f427386860e8c06580ad032606ac13986bf0d861c943508b188cf3073c33c432d825a05c419646eb818228da18bc14b08861baa074c0e9062d24c60be8b550bb523fe00482bc8f5b112420646a5833a1a922fac449081111a630f85f4868b11a41a24297855e0a5a0bcc45902f11e561d78c74809b0ff402646ab855e1aaa346c3a90d191da62268cb88e9f0e745d9466598b6199210fc159043d09ce0658273071111ce06583ad09621d4c3338b5502fa162c23941af875a06ba37dc3ad0196114437d830b0ea631ec0be87688e7f1d4c25841ff808207fa39bc2e705c60dfa200c40308020a2239ac5b50d350c5e1a683168e5319ac667472188aa32ea10fc61b058506c622a821e835f05f45aa80cb036206bc2168be68e23021c3884717940a233208bc3d1022d1c462338d170315085e10486d3044e0a8c116825f04fe141410b4705842603b2376c3ff19951b9e2be837c8d5f) (ReplayFast.packedGroup 6 0xbf610a82a8852f04d446e41f38c8e11a20d6c49505f9069e0b4828a828716d450241398b6a03ac32c8a050cb610ea046c08d019e1e2a055c0ab0272069a003c811000e07cc0d68143032606a444a83ef1001050e0a18809000e06a440f801d002e03b441687c30d42162c13282370fe906b60f9840f039e20e414b875d0eae1d843a98b5508a62024003819309d2007c4718663051220040d6841d0ac22dbc28c441d8c2a2aa4147862e881f20e414b875d0ea62d544048645000e064c40f87c308e63274311815910010a5e0a1882c83e720e4404814303e60b8c008801f11c6050420e847d08fe2c4a0f9c40f0ac21f5c4138ac9105905b6097867e828713a426c86050285057606589510d8e10b464e4143903e20e400388090286057400b81a9003a21fc28d80ed09b217fc0b6866d12862c9407f892d0f9a1b643e5416d83e620e440f80071012050c0ae85ff002e06a400e887f0a3603b423184a109ca13a427084d90c4e16dc0b681d3176e29d456882970b02032c566856f0f9907ce41c881f000e20240a1815d0bfe005c0d4801d10fe146c07682e30a6613942708b79111a16dc0f987cf05261f920f9c5ff03e61eec32f87cc83e7032c1498a7d0b221f8a0aec87f0a360b8c299819310f6229c1d7815d108e2de4446887d0fc21b1c3ce415d90fe146c453887b032605640c7827310fa21d43368b2482870b8c29980070326202441c881f09d2007c0a181d3111a0574423818f10fa28e41ad415d9072001c40f814305c6205c0e985ff157a0bac40d89a11061050e17185330022007c0a1815d0fba29fc437813505262a040ea87c882bb0b8c29981f30ac205721c5c4e509b2147a0aec2e305ce139426c815d0986124c4d0838b0736251439844c380220b8c299801f02861f7c09a829311262a021c5c01105c614cc00f8143107e0e2c3f1814f026a2f6c544832715190e2e29b893482bb0b8c2998875134221ec41f853702b907ce171853303e60e2c413839d00220b8c299801f02860bac5f88abd151202b40ea81350f750e2e2ff839d06b2139426c87e1127e07541c58581127220fc5b2438b83aa19bc1f58ac4852f21dc2c8887882f30ea4625415d874e24d205dc46503ad029615a82d2800f202400382971059001e3f6815d014a107c28e81cb000e02ec05ac45d15ed001e0b4851d094e19143118007096e02d205dc839103e05e405d887f0022005c044801f028613a426c8603071612e44a084c3114e21d443783a30ed5130e2ff813510da2a2a1c5c011003e050c27484d90c060e2c3dd87e112821f7c3ee839b14ed0e2e43081918bfe04d4548417989d21364301881f09ca13842db867310d62194008801f02860b8c2c887c510c10296261881f10721fb40ae86ed0b7a052c21b819b0936175c052859f139a031c57b8191176e0e2c3878967127221ec3f18871055e04d40bc438b8fb21f943ee859107151f663ec88490f9e024c43947d98b220e2c32f886e832306444b3893910f61f8c1578ba083231f643f287bb03221f7a3ecc7d91092197c42347d9855e18545c8887d10ea229c0c8c59107460642052c5d7098620e43f6815d0dda16f43ed88450f8e219430a82af1722024c430885d0922012405286728baf20e43f6815d0dda16f450f44c390721fb40ae86ed0b7a10dc3ec8a5707d6130c33787db108a175c15788988fb320e43f6815d0dda10dc2de892f10fe33dc264c011002e022400e80bd0fb6217c3e384c910b91f165818a8f15e116f60a581cd05c61f6c4228615055e291443084110b7a14ca376c7ed0f8a19143688c1b0dda12cc5378b268f8b1fb40ae84a7107222a4231845d0da2072c0e687c70fb62114430885d00d61da2398c3a7146a0ea4398438b861630843da873307162b8c57283a70e631f2c05d87cc82bb1fb40ae838d052e080c431415d8fda0a5c42a883902ba213a1d2c7310f6608820aec15d094e119405a84e909c2167c03e885b0c4e221423f816310a610f409685a30cde215a14bc7ed10220a5c0e2c1c514b50a5e41c881f15fe2ba43ec8851074a2acc590884302a60c8c3e2814d1a3a11fc21b829717912c8640f8aff15d20ad43ec8851074a2f243ab870b0022005c2f682090f8a0224116806b0a5e208a559cae90fb220e4229885315662b22574cb21107215845744b2183360b8c008801f11c6050420e847d16272cbc3fa4aff962620e457f856096272ba457fc45f15ef0b8c008801f0282238c20d4ae98fae209c41c8453159304d45f94ab390a617fc41c4aa1834a29ca547c407151d29fe2ff886e94df096c50c4a5b85760b4a52cc66d05a926862498a250175250e3368b268a3f147c4a189a094730a245b7486d946a224c1d4886c946b0e8c1ce87c893d70ebc36349cb8ebe1a8c08049c38b22186c32a49a185c60b9c1f0849306f126760cd89cc92af0754024494586ee0de44a1c0b70b05250617187df0fba1f841ce85ff05d62ba249fc8a710de01ac050493d886a270a49cc5ff10f520c640f84e509c22b5433685b715a220c42c88840926f19bc0ca493595fe2bdc25c8ac88bab054c2ea492d819629fa05dc2e300220b9c00e80ba91db125428c489983960fac0fa8b9110c1225e2ff88608df30ebc22b853706161be205dc49307be0ddc05d837890ff0b8c172887e8177)) (q (ReplayFast.packedGroup 6 0x19b4592864111a9000e1be8975039a240c4da81d316f226e40ea8149046e0b0446a88a7032605744d483c70006264c59984eb018e162c1a74003846e1844453831b0a6e01ac1e0800304121cb412f858b00aa0dfc2b38c3282bb0ebc0ae464393aa2ed44fc437d86b2023c4d9403f8bce0ddc01f837c8c83258c04989928c4f164420e45e982d21a62047c08f12e9085e10486b70f1e020413e82170bd2285223aca3d122d01fe03f8226811f2614047899f08ea189c31bc2b702c212a434c8a4a8c4f0adc38f81ef136e26e448f875d0ea6153c11b857d0582094413e80b90166209c0108c210426162c396448d8732001a23ac38d091a240c4b181590c4e273c4538637073e031c06589b9135211d448f463793f627f41e184b1018e032c4fb8635869a16d462d86c48c4f330c4dc448d871a1234481453b87b6257a246c193067b063c4b140e981d22f1c132408f930a023c4ba42598ea6053c22a825917f109ee0ec82d284b3153c057c8bd1841023e46a827b011e008e28e8169015e26e43118a1b00460b4450c8259055102be28e80d50ea6153c4db8c210b1608243968148811f235413d80d50eae1ab43a98b5508aa0a3441288211206053c37a8c05053a26e416686450c46286c38187010b6a023c4d48473019e03340b6839702ea0094057416d826605b214ec0d50ea62d544818c05136e153c610858b018e2cc448f429b895219c211fc615055e08fa13dc8d5133e258c4c280d50eae1ab44ba81530ec21d4c379833d136a0f5c47f89b70c2a344c15789e90b8216fc0bb85f9132614bc030812f091a08b4100829d05360b3c13d86ef0e05123606a87570d5a05dc0998821104a054c3b087530de611545fc80c700962ccc06689a887af03543a9854f0c361c8431c89c31872240c4d4858b123e03ac598433d81aa1d5c35689750ec21d4c22a8499066226e433588ff136e145424685c10b7e10d422089930a5e018419e43318b7203544ba87530a9e186c3908639120619540cd814d114e00244db80d50eae1ab40a987610ea61bcc68982af0b8205dc19185f90bfa08fc28b853b025e08043b683310535028e322819b094e14540518b26865b124422e8b1b0c520cb21b3c5910c7215bc1a187a70e461e8c1b3439588ba1efc284832c83c3124c348403383c200ca0dcc5ab01b60f5c1ca875b091606e2310c1cf057631e22fac5c904c10e4617282e70722001a2f1c2e505ce001c1eb8c4e8a4b178c29285e68b9316ac0038370867f31f419f41a78412069a2e3c7430d2516ee06a875d11c100fe01f83048b63005411745978b6218843624539892615ca283c2c119fa0b1a1b4c6730981012e30a8d13055e170409785bf00961a0c34386850dae047608e8369053512361578a1d0a7111461a6871c88770edc5ea43278eae1d843aa8b3d08a217d4193862c840f272c1034439880e19421bfcc391726171a1a7cc21029e064c3db82490355028e21c80a2865b14cc3d08a0c860716ec18143178b76308a143c555142d08c6299834f05ee0fc20e0c57f0cad06ee32086430bd61c320c8c3bd065a0a620bcc1eb03da09820b9c68d193904ae0058c1880fb19144b6807d0c8a15e44bc407d8c8a25b43208645091a122431b847d12f62014404817912ee1264229817300fa23e40c984af0ea61d543ab8b55167a133c3b08915032225d42ff87ad081201c4328812d05d225c42b3837706fe0e6c05b80b9016622740dd89730b6a0f1418b80e912de00842e4812b055a2b5c14341bb96aa24c464e842f0b990646322848d00fa23e40c9897b08a612bc3aa82430c82122423e85bd025a204c1cb80a7032225bc2de812d0aba22745c48971082a0bcc302850706fd06462298645091a01f447c84af08c21d5c23e8537077a18d4156823112b218540ac8233073e193c0848b7f0b2d05ce322897b02f225dc229848d08fa232c06a87550eae2cf43b0870b0d5a2d9c4ba817311f2064421b845f037625bc0e483bd174e22720c8c64512f61904246847d09f61ee440981c112b105ce322897b02f225dc46580d50eaa2cf45b389750eae1ab4320847d02e6196c0c884fb0f7204b44ac862708750646322847d086e117c4b78299055a0abc56b895882e725dc465897b08a60a8c16a812d055a13ec14c817282f319144bd864108fa19b42cf843d11f2232c0c9814f032211744ab8179113a1ad435c8b550f7206ac64e8959018e1b2c4b94191919625ec0a28607032225d20bcc19308ba175c4ab877b025a22745c4897107b2018c4b7817912e5195e05b837e8ab70ad465741c182d2156c31181c1054e0b4432b4699856a2b5a32cc5090c52177a21ec66d087918a628185010d2507060b481c10555189e15687ae832b071c0ca45d788ba13ea2dec46109f515c60fd824d049e15fc05e456189e215c21b2c28f12b10d8e49285ff123d0d861b08a6915d60d8c577436186ca2be41b08a7086cb0d7c1b28a6c8aa7154c61045358bfe28b2293c1c901a111662248ac882ef116c0bb417988b205e228fc1611581113e2278bfc89fb11743fe403389fa00ca216c527000d0d1629a800680df10b4037426385c20d1211cc2630471130e1d78628871f11341c7446987461a6221dc45517350bc62488a00806700cc178441d8caa291c572408b8772022a207c2130161) (q (ReplayFast.packedGroup 6 0x236065808c81d305e40744403803613721cac49107290fce1ff8402847306ec11c431f8922175a118c23107e50c1e075800718f903463248ca280570e4c01580d085f30fdc09a844f0e8a0c7c0ba42f793922ed4487411388fe10dc08941bf88be0be20bdc12d0bee0c1c00140db81b605ec22181be826f16a40bc866b0b521ca433d813708fa17aa0c8c45f05ed05c60c881710e7a08ca342c98913fe262a341c95b131605dc466467d933e17fc4d2465b8ef6000a225c44b0e9d16762ce8a268cb304d4466446f8616115c24f81590c2a11bc60b4657928e2ed4495464382b23272320c6390441189e38b898a867f065c19f46258c2a2ef230fc3510166099a305c14f08aa2fe22f5c4350cb10e4e17282e70725179e01689c68a5726f415788d6891b13a4173827909190aae155861f0b9101762958446806b00d4117405981da016402e406d804a01b202cc05901d9177e38486e8891b0b9424645a18e2a07ec127457b86860f8a1c2c3430b220e841c2452d93c217fc4f14385893a1c6439787b10a5a0e121f1c49f0e321afc39783e280af050409187f8806b00d402b42eb93020bac4bf44c388f215ea1b8c46106e110be2668021168a1dba1b8c3710d61087e164821e813b0ff404e43c193d6164464e84c3085e1ccc3da8c38874b2d142d042f189fa0bc4513436787420d9a197c61f04fe2ee2110c53708ae0f043088627074a0c2c110870b01ee0cba2eac46102c216f4358861f0be20a9a0d3c2b5034d0bf631282fc842f0ae410b404d81821254026418383061aba183c495060d088629b822086032bac1808a6c8437086c49745cb838e1194249892f0ce60652110c5910b961e040be854f0441122e2458c868b4f2c2c20845a198820b1a27ecb0709f90bc622e8491007602f409582f08b370e8c51b4469832611a2278c9f512110c0e278830282770e8c09d43d785ca0f5a2acc1d3126d11e62308558885716842cd85a7000e13ba037c42b00dd100e23c840286f7041c1bd43178a2e0c5a16cc79905b1086e2be821a896b16ac4d843718be216f204ec09d096909065a28371048113760cf835109b916760798a2a8b2b01f45334227813a0de2107c2d90ce5044e06c81eb02250116104820f0efa01141134585827a1a922bdc3db0af6282a002c59d047a00122bdc35111e60bcc1ed813d005d0e761a1839c87af136427483d683770b94173848c826f06ec09b41e1992213340f0456583a2254a290c5c90a41158e10a8714873b0e743d44559827e06b2275c2c1150e0b1a24dc965176a26fa24bc9d903de09e2244c13d027e31f217cc2f908350e4e1c9800688d72f2c3bb42f785ee106a0f5c1eb03da097a133c49304cd11162d5837c87d708f412742198afa08621ebc5c905ce337400343878b2616542ac418d826a2362039c15f00e606321bfc13511010df61e3860a86a7066c597434f81d62a6a1a3c0dd0f190cf6334871285ff15fc17f433189260f1c5df42d98286065c003833e8287050c0758445037d0a7636284451835028e1d180a284f316d400385ea82f7036c0bd42738af615042f3426787be1b9a10dc5e10972177a073c67d1841026e10685f48133162c1c34065836a123a01fc49b0c2a0abc29b83a714460c2c3c885d502fa11aa004c3c1074a1c2c004402380062612004c45b00d62e2a002c3530ac9000e001800512ea0e3448140038006267c00289750012008c01f8cc3067900fe1f788a70d020ee43a9813b1352247c2d5873a804700240028975071a000c4cf803f114e1a043a98903004601944b18c251371019600282b7001212a4525802392ea000c01f8023123e19145978237033a0b041448773049e094401e80988047008c0024009801200144d981d30cde24dc073847d08fe0fac4538003133e02b44ba8b2f00c900fe4e780048013002401f404f8136093a01fc03f009e00144ba838d05a6074c3218910809f001402782d91365013e0e989b2807f086c02782670ce2001401f897484cf2dd4002404f8436001415b804e843725d45bc89b2837b04b4310404f85aa074c3384023856e058456b4005800a008c337804e800b001401181cd0d9d028e056834302760daa002c8d50d9e26d405180051206000c0118975133e229c0a4823701a6041c0a7827304360b444c981bd176a209c4d4860712c607cc104872d163a16cc13c41bd804606f44dc421b9326158c4d441bd8cda2de4054c73f05a9001636789b512ea028c453806b0006267c1da831b015a008c2b78149000a12e40274005846e00145568a6b049a07ec10d80ff0e59028e01181d50d9d022e056808a804723540018975092e02a40de80a3004626cc4dc833112c506f601189750152066c0a689b312c626d41eb81bd155e26e20dec8a70006267c2c2826702921baa051c66b0145008e46a89750152008c4d940a991aa25d405489b3053a26e2054c9b301aa1d5c35687610eaa1c943a986f30006267c4ba81bd136e240c52188251042258c238839f0266330c02589b501520d1c1db8cd6837b1154481814f17f2031c531891e82c701f45f0403f88ca058c15b81bd006e051c13e878e80071b3c4ba837d0926074c00183df0cde2c940a4857d007e0576244848b165d000e4db89b506fa000c0e6890302ba0cf60c9833d137105760ea88a703a6) (ReplayFast.packedGroup 6 0x6843a987550eae11dc2a784cf0ec23084328862d029a154428b80db09ee1dd4359874b0de216ba082c08b005603640e1889e81b3022c4b640a98262046a027c04f04a9022e0e2802b8116233406a87570d5a1d8440688110056227c25481df0152256c4c586830d2a0c8c62c812d0bee25fc4c281bf067d02a6045802b0952077c28e896c8117022c03e8729023e036406a81050eae1ab43b08755167a1c9401584a9024a2d9c001811d12ce1af40a983230b822c5c2df86150152265c29780610c12117c19d89a305d202b4520411d8292036406a8755167a04945b38003023e022c082873f0eae1ab408e807d005612a41e1817902ee16fc157812d02f6022c08e819b027105ee5038add143203dc12d8a7882f3066c59789128293036406a8125011604740828a19053a1d5c356873f0ec208dc12b823f12250496045807d023a066c5978924823f022c06c80d5020a1d5c35687610eaa1c943a9807d0056226c4568b170b7e27c43948061162e17e42e084f30a5e18540a987bd08aa12a44558a130a622284355845f11460cec2b783b704c6263a08ec08b00fa1ca406c802b113a04144bc811d12b2050c0a983c301aa1d5c35687610eaa1c943a986f312f6185419185c1162e05dc15785fd0bf2079c29881330c9e069440382ed12e1047606a87570d5a0474096895902ee25ea08ec143000623cc4ac897b064625ba089c4350c3a13ea082c5e901150386168822e81530f0c1df83b91382265c35589a2811702a409280d901aa1d5c35687610ea61bcc0d480e1023e022c4b58153002a271425582af02ee17042df8b17047e04741008703059e0f5a045c2df0336036406a87570d5a1d843a9854f005618e439f808b020a186c32a858b02f2044c492832302ee17042df8d13123204b429780610bee06440df8796820b16e40cd80d50ebe1a8c3a9854f035225a44ee8c210596162c37f86e112260d4c11b847d0c8e1d2413284fb018e117c4ae826b0209022e31c85b901aa1d5c3568755167a1d4c2a784550932000c1fb813516ce11642278969106620dc30085fb05d2054c30d82f9086205d432a899900c205ec2a28339135e0f6c1c383830cfa1ba4045411f81c216e406c80d50eae1ab43b087530a9e1bcc01588af113618e430d81530caa22b439f82af02ee17042df8d13023a1b74372888900a209b411b8ada81c30b7c06c80d50ea605f45c6811f018e06e4070883d1362249c1a982370e76191c160858b0b4a09f45bd8715060e269c05c8d0481c32e34063811f0a3a0a342dc80d901aa1d7c35187570ec21d5426787530a9e115401581a90c72052407083ad0712162c2c9873b124a1fcc3f8861113ba0b2c38087070dfe1d8c18186e10ca218b4045856081c32e34063811f02d2066c070891d0b161cea0a4c0d50eaa2cf43a98003028a052409a8b6708b208dc4d78833106e18042fd83ad0712164c1c386df0e0e2c241658a848373036406a87530a9e00ac45788ad1842162c39d8888815312a40d386710151069e2548671198d04960e481b901b203543ab86ad12fa050c001812512f612ac0d3817712b1069e4bd80d50eaa1c94096895902a60c8c1578d1312de17dc22f8b2b0c12106c4b9897105d21caa092c0d90286000c2dc81a9051a05a44bd80150412069c4ee878f05522c7c1408125059610d406386ff09f61b8424a808b12e107264be84a90ce202a406c80d50eae1d843aa84cf0ea6153c22a81a9051a25e4403880312f6277426e8a9c837300ac44e41978476141a070c6391842195441c8835135e18340708741134a2d44508899882f701845a88545079e0ce2045c26b0115050e06a8755167a2d9c4bd40d981b201f4465819b165e22da06cc8cb033600ac3e987d711ba236c3ae87530a9e30842c580d9116e044e1a982370e5a191c2838019001a08342b883a481b71d743ab87610eaa133c22985c50bfe23ac3168651029a0a3c28b84f50a961de41fc876481b3236c46e802b0eba1d4c2a78c210c22277444087d50fa2232c0d4828d0596047c381870711a61bf41d6830305622a0a015c0d9005612a42a4896d01b3072450f802b0392050c06c85ed005615e4290873f12f225cc1d581c9032e0a1406a87570d5a1d5459e84a912b2036c1f6897b16ce344c0bb80030bee04b422f8b190d61036e55a8aa7051e2aaa06cc02b0af2148406a87570d5a1d5459e85ed0392036c00380d91382259c4178b671a2605dc0bd852681b314842f6873f0392036c0cb828512e60eac06c83dd156a2a9c1b28aaa81b303543ab876112b225ec04cca1312dd00ae015811312da23344c6895b01aa18e430d875301b2153c04c8654822705a401584a9147625b4015c29b0a4217b406a87570d5a1d5459e875308aa07240dc80070932036435d8d1d143e044c4be802b0296256400183e90c360be44b745218392287c465429b8a420a6c2c6898d01b203543a9854f12b6186c4b680991871163614d879f12d91486466829b8536340a26ecc21194a163c2c685fd0bf21d92181c5fd0bf20e1a08ec6ef0d1604720a6c75d0eae1d843aa84cf08a612642ff888f0ca218b40d080710605044e0e48d1d02260532033c3b900cd08fe0a9823e88870e8433c43d7855e1892002c64900090b7e27683d68097012c0bb406f85be01ba0f5c1eb0a41)))) (q (q (ReplayFast.packedGroup 6 0x2b6452f8b2301661c14598405b846e0b0413e80ef10721c54682824f007a016c2d58b3101d2038e07180bc80b703bc4d783ad0bb612b42c589a51662016c39640db824a0484661800300561fac3f3890b026a23dc06d8908826b04940908cc30056242c3f387eb0006112425787570ec21d543a9828d0269055622484af0eae1d843aa81670ea504e64898cbb124d04d60aa8908824b00b40908085027205dc3228125124608dc59782c1033a18ac36284730b6a26b2092c6450006112401684af03261d5c3b081350cc604942da86c50c1a187467f89251236148c2888918824b112425786630c8a1d5c3b0875316aa05e411b84eb0c3a11cc4d78961111e17fc2e2861502a204b4174862d13220aec09241799226190c48e41778006112425781390eae1d8404284a90ce205dc05484ab11d223aa0bbc2b705a9059e49287f10fe604c449341398242000c224802d095e1d643c287570e161d843a9817d010a00ac48388e7046e0b040b3890b0c8a2cbc48484f1033a223c2e2862b025a0ba4362858b0b6a240437c82bb0cc623f40cc813882cf000c22484af0eae1d843aa84cf0ea6153c015890909e232920abc31d0619055609881a1111d054e03b837a82a3185429141358786112425787550e4a04d20a2cb55035e1e2464e834b059a055c0aa8794826b02b42b78c850269050e27f824e826b11242578755099e02b42b784db08721d9a02dc05b016603b2090c003089212bc3ab87610ea62d5404281490242256464c897d00fa1ca44bd8979111e17fc2e28615025a18b4317823305d214bc156871112dd04860a4802d028601f408dc62313b211cc04ac5b512e5024617b89e6810b12a4015802d01de076404288ff05a502160018449005a054c58a808501221d4c3aa88db0eae1d840c9828d023623743228a1b0c4611cc56f409182a600b40018449162a232c042c7570d5a1d54121875316aa064c09a814f180a0fd454f402d800600b44f88607010a024422483f7093222b42e2875d111e0ba43a98757025a1d8404a889b02b218543a2862d0c5e14bc18e82ad158502560018121005a27c404288ad0eba1d5c3b08755111e04b43a987c30f7a1f04303809103260a3415b81f30d4a04c4457871f0c8a286c28f88ab1112125c11b82130b6a0dec45281a503fa040c12680b91145024601584a9028a07641bf8a80810b00ac443402d810a000c0b38b150eae1d843a9812108920fdc24c802d012a073c0488607023a05440ac861517f21d140638b99198611244cd85ff183a17120a8c96b129a1c9a08ecb150eae1d843aa87530326112465d87fb0ffe04c2048c0911986271204acb150eae1ab404a811d02a2316466188dc82a323244a68458823b112465d811c812b25a446d8135012900b6042800302ce0484146871f005a0fbc08e8297111d047658a87570ec21d5459e875303262d9c08dc7d50fa204c2016c28d0006059c1f78b150eae1ab43aa82430ea62d540c988db026a11640168a9e810b157404240a9938a024665d8968810b02440018167010a0d544a6888f012b11240ac8bf9018e064c2c48397014e2c543aa8b3d08160d543ab86ad0ea60fdc24c88db0c9634440ba8719052a01841ae811d022a26941ee8998810b02440018167162a1d5c3b08121089204d40c688c911b61f4c3eb8cbb02b218542ff88dd17f2148c3168645018e233c04288b70a5e061c59785b1041606ca048c3ef051a000c0b38b150eae1ab43aa875316aa112404a839706aa00b659e8449081600b416e819307ee12642ff85fb0c9620cc46d8719029e30141ae809102a2271c08d869c812b0254090860703e6000c09a8297031a236c2e282e9116e069450d86450fae1f4c57085b5165e0574469847f0206070446840958242000c0b38b150eae1ab43b084490952194c338809505aa0a8c156889111b5025609a818d0fa21f5445b8237012a0d1c4694095812a02a20b3c00302ce15740158909116a32fc47b416787de054e001802b09e2116445a40db93ba18e43088449095e036c2a9414d89b2123206cc2e70c62001a054c193162a1d4c24c83f70c7211dc3aa84cf01b22cf42a784490696164424283491872033c054411b8dde046c33f41438006052458a87570ec21d543a98193089225ec401880712fa32ec098c6110a9e11241fb84990bfe223c61085c50c7218b4098851709ea11dc0a685510eea1acc3a582750b5d04860018143113a04844bd41438286232a0a4c02b11f104e631681258a5e1c42090c1bd111d047e49d8b67117504760a782f8823709dc09041058bb208e2054c6190c2e1d94054869d072e179c20540d98c0215b2015c08b01b211d4082808b10d200aa082c0d90ca6041c015c08b131a041408d80d900562a6c1a780070912031c0cd84610116129c08e875d0ea61d540be87251306047c4bf88f313021cac48b82e9046e034c20b411f87fa0e740b38981068212541b78647091d046e08284a9011619d408d802b069e2a6c063808b023a26143ae87530a9e30842c587570ec21d54267861108a618e42ff811f0ca218b4652839b075a159c29785dd13e5047e25787570ec21d542678499111e17fc0d281a10ca218b41038071064e0c5a08ec08b1315046e0458499109a212c29689e313c224341aa84530c221d744ee83f70b8a) (q (ReplayFast.packedGroup 6 0xb8c19a40598642139c0548237045208bc127824d041a338c2bf8058804f0c8427380a9046e14fc2a18027049e093402c80af017901661ba8577017201646488a0900a601845018839100217943eb4059800e16dc029820b0e59009e29f8321080202a411b8463094207e4112821d00b230b4396825f061e009a02cc5430a7e0c8420080a9046e118c25081f9044a0874396825f004e324450482e300a5009e2db805909c6009a02fc07b0ee1014e054803d968a133401082c505060e9200cc015152e003600d8019001a331c338803d002a003416981ef0032331c33881d902c20bf4029882d046e0c84104827f0b4217d2029c01505a6331c01682370412034c39685d50ba6060a00cc01b001a01f433283530cc60762006c01b00a6017c007806d011a20b40cd8019046e0032036c66500be003c029802d00560764036896912d6200404f406d805601b4015802d00ee24243f6890b013f02542c5872d1662057411b8321064a082c0698371027e027c2f940778326063c0ac89c5073e031c06584b5166101b64578bb5110d017e06b805380fa1ca402f897700fa1994029835303b1004e001801311ca259446b852b19d1014e083807d002a08dc597859709d6067426b84e900da07e406d807702be082c3478053028e2d0a036c4e9049e09343b989d700ee32aa02fc07d094a0054012802d0056199466183fd03b2118411b8321165e034c2758371033a146426b861d027e05fc03686c5088e014c18c805e80a7041c252847f033a146403680530c3a293411e84ea801b0d4c06885070c8e00342b8809b09dd036e08381fb03f210ba06bc671019f005416a40c9802a296201ecb8d01ca037c16f801502d20bf40f7832f064209f411b87150042341401e824e8167064c3088639058502c63378048803700944bb400f8036003c0f481ed097e02f42be824e815f1dcc68540ab819611ba054c19f003300640cb40958aa61d72048c6bf0f62323a046c49b120900de01b8056802700b44de400b803a004c005801900d9021606b86d3010302c40fe8c5480e70a44123804280e308dc10c82c100e61e1c038407398aa288408780f480e3034c0fc833302461d22036c10713dd019e0ac839e8053001c06e814c804b0524016806d004a00a43ae808d0ea50096012806d00e225ec3ae875f0d461d5c3b0875504861d4c2a784531992058415b802d08c216e40c9897112fa184461083ef113a0ee405684ad171200c4096864f0ad6062c31680610a2e019c2cc85df170d01c603680710af20212038c5bb0ea6153c5aa897b00da33244658c05015e25f2036c193004a00b4036846100e225ec3ae8755048625c44bc8073076e15bc44e80ad00622e22039c1cf005a11844028809122a25640ac839f002a188404080c700e604f414f4071805a01b4230802507fa25ec3ae875302fa25c4038807d09062764184858b18d20252038c02500da25ec4b8875d0eae1d843aa84cf04861d4c2a78453005a11840c9807112fa18e43088c2112f222742e683b70ade02445c4406d804a00b44b885bb12f21d541db856f12f6232c03689590c2a0abc6898471015215a2036c02512e225e42dd897b11961bd44038803051a069c329807d0c460b344ec87030dfe16d4370897308e601b2018c4cf0e4a32143bf8030815317dc22f803080db1a5c2b7875316aa30140a784550eae1ab408180cd019e05b41348175076201b204cc3b709f210ea048c5f70061021602d814880631c94096841b05d20db2012c03100fa1ca40188149004a01f40c9897912f6222c3a98b55023625640ac839f193a031c4b9834d0b6a0e64220866680630524016849512fa25ec02d803111960adc0b085d5027a0824145405b92fa2ed44ac4029805a00ac42c8137012100964bd8149005a00944768029113a114c2578753005a01c402d8084805325ec0a48025113a00b40b78405023201c422984af0eae1c2c3aa82430ea60d644bc880300b6201c4ac896f12fa18540ac80290e6a25ca038c427005900964bd875d0ea60094016814900e2023602d8809010b04dc4be407192f600944658149006233244be403184b21d72012c14912f61d743ab876100e200b44658979113a00944ac8031013100964bc807d0eba1d4c5aa8c05029e1d643c287570d5a1c2c3aa824308a612541ac89d90b1602344b7808504de09c40ba8269004a2dc44e3408d91e61054096841303620ab43c740318eba1d4c5aa8c05018e053c3ab86ad0eaa090c229802d11e60f74096827102ea029c030811480530eac1cf84530a6e08cc1858a4f104617f419583fb006200a40468270810b0ef429b829908a605c2038c97b113a1d743a9854f12f225f430886390caa30d42c5869b12e5016e6128958805b04940908cc30006112401684af0eae1d843a98b550b7202141fb849901b6064c303805b015217fc2e2811d095625ac316815909ea2fe464e87450192055a02dc02d0006112425787550486064c0558cc30ea605f45aa80ef00560a3415b816103de07cc0aa82fd046e034c02d85c505d201c416e884110761c54682824f007a02cc4d885ab1646038c59840b3875a0512038c5c505d217fc4478237051a112425787570ec21d5426787530a9e0fdc01584990c7211dc1708131184201c40d2865103c6079440c858b0ace) (ReplayFast.packedGroup 6 0xe00980150032248449289270006101430389210006006c4898405001217fc48b8ad50cde248c32f82d3056e22da00cc0190042101400189248043245c33680090c0e0d8c56a40198026248200ac013122e005449088e7083e245200ac9171242245449288e7071a0062009c02b11ce245c0098913124a05641cf80c70952245c009802b08a612bc3a987570d5a1d84379802d0fe21fcc3fa8139026e248c00a82d3004222dc0ec82af1a02284c099804b1232033408b891c8043245c01687f5027204dc4918025095e1d4c5aa8755032611840848889078605e431a891b0d5202b401887668037056416480b28033245c00c88b91252006c3068611126619b428a401b80062d9c59e8793080a002406189171722148c15687e912cd006600184050012030c2ff844d122e185400c8b1702a218bc46182ad0fd1006600c86150006101400480c3089a0fdc3c887930a9e2cf438d8c210a6a047c5b388b30b1622fc36884330296293c46040198006101400480c3122e00643c98b3d0a6a047c5b388bf118e124c1ad40198c2a000c2ff844d162e18bc46382ad05ad002620c89168007000c48b80090d3e2222004c0090032239a004c009122e0e3448a4009922e002406180190041002600c8009122e167c47340098032002400d88f1004e245a00dc0091246245c0e680b08013006400488b30036245c075899d1175002600c8009122e00860e688e6801316e4004806b0a6e0c6c07784fd065a28ba004c45d13da247400489268037231c32088c08033006448b801b03a60adc169401b922a245c00c845d09220ad4010855b0f1e18a413f86050521006600c801b122e074c06184570922156422e8193122605645da860f12aa05cc4a789ed11de252a00dc9130326006448b845d09222ed446387b90d821e744a7801b12aa19bc1e984ba8037124422e87b90d8230140638019176a064c3ce894f0f060abc48b80ef0126195c5998b2d079a2ac44a580c10b16006c2114019922a124448b866d087a14545938cc3094211740778645009a124425d861d020e1914077882904f208c4122811304b600dc00c40038006245a00dc01b01e603e4532401b94f203f45284013805a009400682b5006a004c2138028802700d400982b5011612a413d800d17960ad40b08461087e0294287841b0302006c3644035856a004c01a82d3084e0ad435b878f0ab60bec57b827f0a8214f408681ea806b004c15a8cc901160034254827b0b0a24943fa8927012a08243c782fb0b1601fc13082bf02a500a635b8021979600a423e803e80372f2c10e8541070207fc20b841b08fe140436a4013802605a434c81a680270ad435b800d0c6e12a401087590f0a004c15a80250036246c16a8925124619c43548a1b0b16026401a82090a5e205448c401b804a0ad4254801b1495008606a875d1189006e57b8623094a07bc24a802111ea135400d84fb035a135c21f840302d5006e24a8af70c46006a01fcb6f0f0e106c235805680532f2c2e3401b82560112009c63709520764052400d801a00fc009802912ed004e01f800d12ee013c021800d007e0232006c025009e0034009801b004a005401680cf00e20b4a027c01503de004c0068cc705a60574190874d04fa09fc003804f0b9217440428d05081e061a027c32104fe1cb42b18abe808715e4009403f8026003400a81d50fd100a655b800c8043010c1488165054d006e2ae800c8027005416a800d002a004c0ea82d28027003400a8671002607bc01486710026006c03e8020806b0ef43534021801600540f7800d165e0c840ce827f092e02140c3821301020082009c6710026003427680288027006c338807d002608dc1224013801a005416981cf0ce201f401a89bd1376235c4b28013165e0c8423f819d0c5601cc333845f0b1616d44ca803f135500d6006801505a6073c338807d0016041c0168b2f046e165c23f819d09d601cc03a84d708be1a3c2a3820b01b6038200cca290b3a03dc07d8a52801b00540068019006a124422e878f05a6074c14887870be232bc3148604806b006400689490032331c01a8003001a19b433281d3039a2274465897d00a625ea01ac019198e003400a82d3096e12e40e981070cde107c5bc8003006a07e411b8321041209f412f805b009e01740298839138224242ec8193078226ba02ec8ad0cbe22aa02dc8dd1102236445a87d7032617641e088d280a717fc32f8293120d013e4e2890b181622ba01ac035009e08dc029824e809f02e462a4035806a013c029c237041232bc1438260806b00d411b820905f6015412f40358c0e07cc01a805314061fb414987c280a707cc083805300be08a4266821105fe144c1d240538a7e32b417f83ea806b041c3eb8237041232bc130824f0aaa32b200cc00d002a014c16d81cd003200d4064800c80a7006400680150cda0b4c0e6803580b623e200cc00d0032009e33780ce8033199400c800d0942005401380cf02ba08dc19080a9096e12cc25c840109ce014c01a81fb03f2016405e82510aae1dcc613405996b60ddc1258b0e806b00d412640538942014c0fd814280a7151c26f84010512049c4154027801a19940e68019002a29642508463020e033c19080a909721004013805f00b207ec0fc806d00a600841068311024e0174396406d85ca))) (q (ReplayFast.packedGroup 6 0x24c44f403d8926289403a896c806f025c013c0351319007e01a800f003e062444f401f801e220c03a88de801f025c01b80450b96003c4978437003e1b4446f401f87be003c0fa8097006e01142e5892f086e008c5db801f00d600f43b4802713a614744f2403d8da2278a013c02300b617fc047401f8da2276a007c00f006e011400d896c801f03bc01b800f00fe015401e80270e8e007a02ac05b00ad00f601b804501de0f7c02d807f001e015c02a84630a8a017c29d85a504b601bc01e4055806e0114077805b00ae003c03f81b5036e0f7c07283f300aa12dc03885250079015604b8037008a172c077805b00ae0154007807f09421c4c032825d0ba60c6412d822d088e01bc15e82a10109019602d806700af019402b4067806e039402d83df0bc2150429e80ef001e01fc022803d807a25b202cc4df09a6026a022c1cd13bd00de01b80ef011a18ec01a805b00ce0054007809109260d34039806507be0164232844517fe16ac022807b027a08941118c7280cf0f7c077849300cd024633785ab03ae10ca01bc037007f00d44c54037806a00dc04b898c806f029404c80cb032603bc24983df094218e43088bb5007e17dc2ff809f08ca024402d800f12fe0ea422b8173083a052c214858b07c617841a0807306ee0194281830507fa14a44b6895b03e600da048c5f7082a056a01fc0a5176a026406586390326127c077849307be016c00780a912fe2edc0eb803f015e162c61080910f661edc59e8761049206ac0a584250852298438c82ad06820ddc17482f5081217244e8843f13c102be02d83e48153184406583a90616115c0b9841d0852162c1f185e1068214bc1bb82e908ae2d3a052c03511f5027e1ef80230126075c0fa4099806a260a04bc93d0679024e337865a811f262c308898b119a19641c78b670a5e1ce42a78b350bc1019e25d80bb0981015e0338056811b006c045c03512d9004e285801281132d543a986c30e661b6c2108a3e810b097415540818b52099201dc22112fd004e28285e0800f0c7c13e8291028207c43c3803b0025000e0038002807b00f4001405980b2000a007c00f0005010e02180028017002c001407f8c3e000a002c005000501ee10d8002805b00b4001407786a6000a03ac219000501ce133800280e309cc001406f8ae2000a014c029000501b6396800280cf07e400140658172000a02ec5750005016e2be800280af0954001405383f6000a027c24d0005013605b80028097064c0a7845b0c22127415782c9043e30943a886f7065211b431f863d0f2204bc218862f0c6613cc0374007800e041201ec0070079011600385d88087001c4eb403f800e130a01cc007042d00de0038240805f001c0f0402d800e0bfa014c0070e29009e0038bec804b001c017401f800e157a00ec00709dd006e11b8002803329cc534840714a9005e1908002802b093c0014011806a2622006c1cf130d001e0038035109d001e01a800d10c6006c00c800709d213b426c8011085628c40dd80c7002a1fbc0338844802300d400680070cea00941a7800d006a007c3e38011003a005c05e81dd14ba02b442f4025801a00d400f801b002e001c17381df0d12132200ac2df0035003600f801b006a003400382e705ca221400a83d303ea207407581d6803f178c00dc017006a006400384e509c213642c0801b01b2151c42e885f10ca0ecc29b856f15ea2bf41ea8676803700d4006801b110a19dc3e38011003a005c05e84d909ca160442f8c3d10c9006e00680b5006a19dc26c801709ca160442f88650ade077c5674017801a12544768035000e128c17383ff05ca005c22e837d168e00b403189ed071619cc0eb865d00c9005e00688ed006a1f6c24a800705c60044173801710c6006c013801f06f215f41e583c50cee1f1c0ef808914ba28cc0788024804f006c01a8863001a23b43ed83730726031c012c02b0c161fba00dc035001a1254476800705c62c8c228867703be006a00fc00d000e0b8c17384e509b212540124019806a219a00ac00d0f56001a006c035001a225c433400d8032001c00a80270052003401a885e801b006421680070022139400f84ed05ca13642498345078e2d1c2c1800d060e19cc1b480bb00c500a600c8029004e006427484d90c06139442f8581001a19b42a68b00804f0d640138039006a00da01cc4d909ca160400c800705c60044173801d0a3628241e68b2900720e4412d8021044a02fa01bc86710c221745888864804f0064003847b07a60e442c58027006e19bc433886110d6217461082b30a6900de013800700320f4c1ac84e909b2180c17184e515e62bec1af8b010b0e00342404027800e00641e9839107260d6417184d9141200e404b85cf0ba60d8200cc00705ce00d401b801910ce218442f85ff0dc62174344803510ce21842ff801910be13a426c860309ca160433b86d910c9006600c8359006e00d427484d90c0619dc4338861005600fc56a888f03ba009c550403f806e00d404785ff10cd00de4318035801a000a018cab909722bb2016c007002b0f4c00a4029800e13a427682e509b209e41be40278222042c1c940258e6e0de41e4858280430944001401b868a001c5528acf0f8e219443183c30b862b1456583c5107d006600383c9002b16ac1c8401384a6000a004c5b306f9) (q (ReplayFast.packedGroup 6 0xebc3c886610062054402d8029009229ea003c001000e01f401f8023009600bc3fb801b00ee336439c80a500622d543cd8c0480130024016800c800f000c002800f00220004011802f004e197c01f40018006022c0008006800b000c0028001000a000c003808a800b0014008802300720fdc2b78013004e017404c8003007e011c22685a3054a013c0254013800a00e4045801b00460fdc008800300fa286401f8047014a005c06982c7089a0d5c0c9819d0c561b1417785ad013200dc01a802100b2029c0258054801b3244021400380061014303803f0bfe00ec0098057000a00cc00a801d111e171456a812d05d2069401e8019004a010400f800c8027000c01f85ff0066022c0228233002501163068611008a009a01dc03b005d00a60af80288007000c019403b806603543aa8b3d007e2d9c001c08b0006008a00fc0510076007a01ac035009900ae02c802b0a7100a60148446809b017c25e404981de03b201ec0ef007900ee01d8052804b00940294041809a014a015c3e100a5000e0158002803f0cdc00f403b87a2007a014c313003d00360118033002600e404c856f0a19000e01f80a508a6000c00680311976009a006c0030c8a12a400680448007005c13f827d0036034c08380a5095200fc02480290eba1d4c2a7803b0b7a04fc0138013012a31142c58003013100ee3ae87570ec21d5426787530a9e114c254803b153207940138041005e004c04a84dd0c161b7411a405f803e0f9c029405d8ade0e841a18639070a110c0d1836a80b70f6400f405983a2014a021c0430661015e233801e80ab2cec2064051861e007a027c52f0a6e021c00f403588c6007a00ac0350029000601a8000809700d432c4049806a2e02023c03502b5011601a84d0808300d4407403d806a077201dc03503b500e601a8980806700d44c34031806a256a017c035119900a601a8674804b020c00f40218042013c2858580803f00d44bf4009862a002200ec0350ced001e22e84910036005c273827f000d004e0028010800312440028011003a260c0008b9d008e227c1d7801f1302004c47d81c706ce0b644c6401f8922011c1fe879909422edc1ec88f305e6105409e81810672009428083510bde089a009c0ad0b3604ec09687230b4d000600f801d130625fc185800500220e9c00981d1161a26041a1856f13161a141968457098e0ba4000401392fe00744c18491113e004c23c802912b600bc47d803d131500be0e380050f32083a009c89f13060014008898107e215bc2b980a3002500a600286630ce5007e4c5897f003a260c22e8491000a065425d807911f6227c1f8803d12b6058c00f401d800a007422e806308f21e641fe867300fa00bc4b6401d8aca227c22e8491000a00442508981077602b42b7801d079a0c3c023802914d602f411580c480530ff4284855701fe122a00ec565113e001400889810ade0eec00e8685072a0cb457a84b915f9007622e84910c2627b40028011130215bc3428395065a2b1a000c359082204b402481f508ba14cc248898b000a004433987bf005215bc0208001003a260a000c2d911f600042cd889e805314cc0148031130100a60fa8405005100c60028405131600441ac856f0f7e00c200ec3d50c26007444f86850f4900c65638a9503ee2aea014c00506b22edc342803100662a4a00fc98d0c720014008867313162c9401d401d894a01f404e40158056261a002c0350009004e0e388fa800b004c0028981001e19d401c401392da01f42d48ae70d8a003630e801b09d500164b680510f32001403b801b0c8e007a002c0510096261c3cc801b002e09fc00683d30b5600140368215003a00a40098014801b00e402589870cd2262c47d8051131a00344c180450746032c2c580e680a300e402589870cd226344ad896d00a22ed447d40518072261c4c58669131a080c46686271546005c27389848097012c01588fa8097012c02880c70b560034340875316aa2f5c4ad8c99131a25b400d808080a306a400686810ebe1a8c1dc84a901de0774056860b0962081408088cd02b204b4030895b05720612025c00d0d021d4c09d89828073003401c8987005623ec0c9804b1306032c0288981095a02242128c9c80a300e44c3802b001a012c4c183ad01de0774028897f07b62b12028c039130e00ac47d800d0096260c350858b0df605644ad804512d9012e01c8987005600342d580ef03ba16e44b6801b15322b4c55284cb00a100e6006800f130202b401c83d30b561dec582898512fe0bac1da83008073260c01c800f13020034524847d092226141fb803711f601dc4b640378326028c32680368073260c007898112fe00e4232804b11f6080c4b6404b86160034050859b08d20184096814b02b2062c15c895a807325fc4c1800d001e260405680ef119a01ac22582f1130900360068053006a262c00088fb143e25b2006c053006a00e44c3800d039623ec466880b0f32262c4b68a0f00362634025895b002e09fc00f4039806a25b42548035003600e44c6807d0b2a04a42684039806a014c4c5802b11f612a40ed879900d200e44ad4053806a227a022c20900d900f61d480aa801b0744006400580ba001201bc3a30af5007e10480590bea00a40298014801f003c01e801f006a22c200fc00f007a0f7c00f8037098a) (ReplayFast.packedGroup 2 0x116005c0018005001e00443cc8007005600041018027014a064c0c783c10062026413f827d00110006003807d00360b1c0ce862b0d8a162c177801b00fa0b1c243800b0006001400780010046181c023803f040600ac23280110942029404c80cb0d9a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23488 : (runProg 6 (evenMask 217) (s23488,get4 s23488 0) p23488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6237 := (m.poolC false [15, 18] [40] 0 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h30 h62 h64 h78 h84 h87 h88 h90 h95 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u62 (R u30 (R u14 Z1529 14) 30) 62)
  have u32 := (R u62 (R u30 (R u14 Z1535 14) 30) 62)
  have u26 := (R u62 (R u30 (R u14 Z1538 14) 30) 62)
  have u22 := (R u62 (R u30 (R u14 Z1539 14) 30) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23488 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4424 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,Z6007,Z936,Z936⟩,(R u109 (R u107 Z2140 107) 109),(R u62 Z2963 62)⟩,⟨⟨(R u84 Z184 84),(R (R Z4738 u26 26) u90 90),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1296,(R Z7186 u16 16),Z1296,Z1296⟩,(R u109 Z2320 109),Z3322⟩,⟨⟨(R Z375 u16 16),(R (R Z5240 u26 26) u90 90),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1779,(R Z7851 u64 64),Z1779,Z1779⟩,(R u113 Z2550 113),Z3608⟩,⟨⟨Z602,(R (R (R Z5609 u26 26) u32 32) u90 90),Z602,Z602⟩,Z1995,(R Z2781 u126 126),Z3826⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4445 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1029 84),(R Z6697 u64 64),(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R u43 Z2212 43),(R u107 Z3042 107)⟩,⟨⟨(R u65 Z232 65),(R (R Z4829 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1390,(R (R Z7339 u16 16) u88 88),Z1390,Z1390⟩,(R u109 (R u107 Z2409 107) 109),Z3395⟩,⟨⟨Z429,(R (R (R Z5438 u22 22) u26 26) u90 90),Z429,Z429⟩,Z1843,(R u49 Z2590 49),Z3658⟩,⟨⟨(R u30 (R u14 Z677 14) 30),(R (R Z5627 u26 26) u90 90),(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,Z2052,Z2818,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4468 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1083 87),Z6842,(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u107 Z2238 107),(R u109 Z3143 109)⟩,⟨⟨(R Z297 u78 78),(R Z4959 u22 22),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z7384 u16 16),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,Z2485,Z3463⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z5475 u22 22),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,Z1890,(R u84 Z2667 84),Z3713⟩,⟨⟨(R Z776 u95 95),(R (R (R Z5647 u26 26) u90 90) u124 124),(R Z776 u95 95),(R Z776 u95 95)⟩,Z2068,Z2847,(R (R Z3999 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4568 u32 32),Z141,Z141⟩,⟨(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R Z6974 u88 88) u95 95),(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R (R u87 Z1196 87) u88 88) u95 95)⟩,(R u107 Z2272 107),(R Z3260 u95 95)⟩,⟨⟨Z341,(R (R Z5009 u29 29) u124 124),Z341,Z341⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z7677 u64 64) u88 88),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2513 113),Z3545⟩,⟨⟨(R u107 Z548 107),(R (R Z5591 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1956,(R u113 Z2720 113),Z3765⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5711 u29 29) u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2090,(R Z2889 u88 88),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4428 u26 26) u29 29) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 (R u84 Z967 84) 87),(R Z6237 u16 16),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,(R Z2176 u46 46),(R (R Z2996 u90 90) u124 124)⟩,⟨⟨Z189,(R (R (R Z4800 u22 22) u26 26) u90 90),Z189,Z189⟩,⟨(R Z1304 u90 90),Z7276,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u109 Z2325 109),Z3327⟩,⟨⟨Z380,(R (R (R Z5244 u26 26) u90 90) u124 124),Z380,Z380⟩,Z1784,(R u113 Z2554 113),Z3613⟩,⟨⟨Z614,(R (R (R Z5613 u26 26) u32 32) u90 90),Z614,Z614⟩,Z2020,(R Z2786 u126 126),Z3831⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4449 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z6742,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,(R u43 Z2218 43),Z3061⟩,⟨⟨(R u14 Z256 14),(R (R Z4833 u26 26) u90 90),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1411 u95 95),(R Z7351 u16 16),(R Z1411 u95 95),(R Z1411 u95 95)⟩,Z2435,Z3432⟩,⟨⟨(R u65 Z449 65),(R (R Z5443 u22 22) u29 29),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1856,(R u113 Z2604 113),Z3675⟩,⟨⟨Z724,(R (R Z5632 u26 26) u90 90),Z724,Z724⟩,Z2056,(R u87 Z2822 87),Z3876⟩⟩,⟨⟨⟨Z88,Z4512,Z88,Z88⟩,⟨Z1131,Z6870,Z1131,Z1131⟩,(R u43 Z2243 43),(R u109 Z3151 109)⟩,⟨⟨Z305,(R (R Z4979 u26 26) u90 90),Z305,Z305⟩,⟨Z1591,(R Z7390 u16 16),Z1591,Z1591⟩,(R u49 Z2495 49),Z3488⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z5485 u22 22) u124 124),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,(R u45 Z1904 45),Z2681,Z3719⟩,⟨⟨Z811,(R (R Z5660 u29 29) u124 124),Z811,Z811⟩,Z2078,(R Z2864 u64 64),Z4016⟩⟩,⟨⟨⟨Z156,(R Z4586 u32 32),Z156,Z156⟩,⟨(R (R (R (R Z1222 u20 20) u22 22) u23 23) u32 32),(R Z7021 u64 64),(R (R (R (R Z1222 u20 20) u22 22) u23 23) u32 32),(R (R (R (R Z1222 u20 20) u22 22) u23 23) u32 32)⟩,(R u45 Z2303 45),Z3298⟩,⟨⟨(R u87 Z345 87),(R Z5210 u22 22),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1731,Z7821,Z1731,Z1731⟩,(R u113 Z2518 113),Z3551⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,(R Z1965 u46 46),(R u62 Z2736 62),Z3773⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5753 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2094,(R u49 Z2902 49),(R (R Z4202 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4432 u26 26) u32 32) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z971 84),(R Z6269 u16 16),(R u84 Z971 84),(R u84 Z971 84)⟩,Z2198,(R u43 Z3005 43)⟩,⟨⟨(R u1 Z201 1),(R Z4805 u22 22),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1362,(R Z7292 u64 64),Z1362,Z1362⟩,(R u109 Z2356 109),Z3339⟩,⟨⟨Z394,Z5298,Z394,Z394⟩,(R u107 Z1818 107),(R u113 Z2558 113),Z3637⟩,⟨⟨Z618,(R (R Z5618 u26 26) u90 90),Z618,Z618⟩,Z2043,Z2795,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4456 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z6775 u16 16),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,(R u43 Z2225 43),Z3076⟩,⟨⟨Z276,(R (R Z4865 u32 32) u124 124),Z276,Z276⟩,⟨(R (R (R Z1434 u20 20) u26 26) u32 32),(R Z7359 u16 16),(R (R (R Z1434 u20 20) u26 26) u32 32),(R (R (R Z1434 u20 20) u26 26) u32 32)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3437⟩,⟨⟨(R u14 Z466 14),(R (R Z5451 u22 22) u124 124),(R u14 Z466 14),(R u14 Z466 14)⟩,Z1863,Z2633,Z3683⟩,⟨⟨(R Z749 u16 16),(R (R Z5637 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2060,(R u87 Z2831 87),Z3882⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4520 u29 29),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1145 u88 88) u94 94),Z6891,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,(R u43 Z2247 43),(R (R u62 (R Z3179 u46 46) 62) u64 64)⟩,⟨⟨Z328,(R (R Z4983 u26 26) u90 90),Z328,Z328⟩,⟨Z1670,(R Z7395 u16 16),Z1670,Z1670⟩,(R u49 Z2505 49),Z3498⟩,⟨⟨(R u43 Z521 43),(R Z5495 u22 22),(R u43 Z521 43),(R u43 Z521 43)⟩,(R u109 Z1925 109),(R u49 Z2693 49),Z3756⟩,⟨⟨Z821,(R Z5666 u32 32),Z821,Z821⟩,Z2082,Z2868,(R (R Z4069 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4608,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R (R Z1227 u20 20) u22 22) u32 32),(R Z7033 u64 64),(R (R (R Z1227 u20 20) u22 22) u32 32),(R (R (R Z1227 u20 20) u22 22) u32 32)⟩,(R u45 Z2309 45),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z354,(R Z5218 u22 22),Z354,Z354⟩,⟨Z1756,(R Z7831 u64 64),Z1756,Z1756⟩,(R u49 Z2523 49),Z3559⟩,⟨⟨Z579,(R (R (R Z5600 u26 26) u29 29) u90 90),Z579,Z579⟩,Z1982,(R Z2757 u22 22),Z3799⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z5768 u32 32),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,Z2098,(R u113 Z2928 113),(R (R (R Z4317 u22 22) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4437 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1017 84),(R (R Z6289 u16 16) u64 64),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2204,(R u43 Z3016 43)⟩,⟨⟨(R u65 Z225 65),(R Z4812 u22 22),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1383,(R (R Z7331 u16 16) u64 64),Z1383,Z1383⟩,(R u45 (R u43 Z2383 43) 45),Z3359⟩,⟨⟨(R Z404 u88 88),(R (R (R Z5434 u22 22) u26 26) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,Z1833,(R u49 Z2577 49),Z3649⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5622 u26 26) u90 90) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,Z2048,(R Z2810 u23 23),Z3862⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4460 u26 26) u90 90) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1071 87),Z6812,(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u107 Z2233 107),(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z292,(R Z4954 u22 22),Z292,Z292⟩,⟨(R u84 Z1447 84),(R Z7378 u16 16),(R u84 Z1447 84),(R u84 Z1447 84)⟩,Z2481,Z3454⟩,⟨⟨(R u14 Z477 14),(R (R Z5460 u22 22) u29 29),(R u14 Z477 14),(R u14 Z477 14)⟩,Z1886,(R Z2650 u20 20),Z3707⟩,⟨⟨Z772,(R (R Z5642 u26 26) u90 90),Z772,Z772⟩,Z2064,Z2840,Z3886⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4544 u29 29) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1187 87),(R (R Z6920 u16 16) u88 88),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u43 Z2251 43),(R Z3236 u64 64)⟩,⟨⟨(R u87 Z334 87),(R (R Z4987 u26 26) u90 90),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R (R Z1675 u88 88) u94 94) u95 95),Z7499,(R (R (R Z1675 u88 88) u94 94) u95 95),(R (R (R Z1675 u88 88) u94 94) u95 95)⟩,(R u113 Z2509 113),Z3517⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5587 u26 26) u29 29) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1943,(R u113 Z2713 113),Z3761⟩,⟨⟨(R Z825 u78 78),Z5704,(R Z825 u78 78),(R Z825 u78 78)⟩,Z2086,Z2880,(R Z4080 u29 29)⟩⟩,⟨⟨⟨Z176,Z4648,Z176,Z176⟩,⟨(R Z1278 u26 26),Z7131,(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u109 Z2314 109),Z3317⟩,⟨⟨Z363,(R (R (R Z5236 u26 26) u29 29) u90 90),Z363,Z363⟩,⟨Z1772,(R Z7839 u64 64),Z1772,Z1772⟩,(R u49 Z2529 49),Z3581⟩,⟨⟨Z589,(R (R (R Z5604 u26 26) u29 29) u90 90),Z589,Z589⟩,Z1991,Z2772,Z3813⟩,⟨⟨(R u84 Z921 84),Z5856,(R u84 Z921 84),(R u84 Z921 84)⟩,(R u45 (R u43 Z2114 43) 45),(R u62 Z2947 62),(R Z4356 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4425 u26 26) u29 29) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z957 u20 20) u23 23),(R Z6025 u64 64),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,(R u109 (R u107 Z2141 107) 109),(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z185,(R Z4741 u32 32),Z185,Z185⟩,⟨Z1299,(R (R Z7187 u16 16) u64 64),Z1299,Z1299⟩,(R u109 Z2321 109),Z3323⟩,⟨⟨(R Z377 u16 16),(R (R Z5241 u26 26) u90 90),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1780,(R Z7852 u64 64),Z1780,Z1780⟩,(R u113 Z2551 113),Z3609⟩,⟨⟨Z603,(R (R (R Z5610 u26 26) u32 32) u90 90),Z603,Z603⟩,Z2015,(R Z2782 u126 126),Z3828⟩⟩,⟨⟨⟨Z35,(R (R Z4446 u26 26) u90 90),Z35,Z35⟩,⟨(R u84 Z1030 84),(R Z6715 u16 16),(R u84 Z1030 84),(R u84 Z1030 84)⟩,(R u43 Z2213 43),(R u107 Z3044 107)⟩,⟨⟨(R u65 Z233 65),(R (R Z4830 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1407 u95 95),(R (R Z7341 u16 16) u88 88),(R Z1407 u95 95),(R Z1407 u95 95)⟩,(R u109 (R u107 Z2419 107) 109),Z3399⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5439 u22 22) u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1847,(R u49 Z2591 49),Z3671⟩,⟨⟨(R u30 (R u14 Z679 14) 30),(R (R Z5628 u26 26) u90 90),(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,Z2053,Z2819,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4472 u29 29),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1093,(R Z6857 u95 95),Z1093,Z1093⟩,(R u107 Z2239 107),(R u109 Z3145 109)⟩,⟨⟨(R Z298 u78 78),(R Z4962 u22 22),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z7386 u16 16),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,Z2486,Z3464⟩,⟨⟨(R Z507 u78 78),(R Z5477 u22 22),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u45 Z1892 45),(R u84 Z2670 84),Z3715⟩,⟨⟨Z808,(R (R Z5649 u26 26) u90 90),Z808,Z808⟩,Z2069,Z2853,(R (R Z4000 u26 26) u90 90)⟩⟩,⟨⟨⟨Z146,(R Z4572 u32 32),Z146,Z146⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z6981 u64 64) u88 88),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R u107 Z2273 107),(R Z3261 u95 95)⟩,⟨⟨(R u87 Z342 87),Z5023,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7684 u64 64) u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2515 113),Z3546⟩,⟨⟨(R u107 Z551 107),(R (R Z5592 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1959,(R u113 Z2726 113),Z3767⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5714 u29 29) u32 32) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2091,(R Z2890 u88 88),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4429 u26 26) u32 32) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 (R u84 Z968 84) 87),(R (R Z6245 u16 16) u88 88),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,(R Z2177 u46 46),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨Z194,(R Z4801 u22 22),Z194,Z194⟩,⟨(R Z1305 u90 90),Z7281,(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u109 Z2326 109),Z3328⟩,⟨⟨Z381,(R (R Z5246 u26 26) u90 90),Z381,Z381⟩,(R u43 Z1789 43),(R u113 Z2555 113),Z3620⟩,⟨⟨Z615,(R (R (R (R Z5614 u26 26) u32 32) u90 90) u124 124),Z615,Z615⟩,Z2021,Z2787,Z3835⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4450 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z6747 u64 64),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,(R u43 Z2222 43),Z3067⟩,⟨⟨(R u14 Z258 14),(R (R Z4834 u26 26) u90 90),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1412 u95 95),(R Z7356 u16 16),(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R (R Z2456 u46 46) u64 64),Z3433⟩,⟨⟨Z455,(R Z5445 u22 22),Z455,Z455⟩,Z1858,(R u113 Z2612 113),Z3677⟩,⟨⟨(R Z746 u16 16),(R (R Z5633 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2057,(R u87 Z2823 87),Z3878⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4513 u29 29) u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,Z6871,Z1140,Z1140⟩,(R u43 Z2244 43),(R u62 (R u30 Z3165 30) 62)⟩,⟨⟨Z309,(R (R (R Z4980 u26 26) u29 29) u90 90),Z309,Z309⟩,⟨(R (R (R Z1593 u23 23) u29 29) u32 32),(R (R Z7391 u16 16) u64 64),(R (R (R Z1593 u23 23) u29 29) u32 32),(R (R (R Z1593 u23 23) u29 29) u32 32)⟩,(R u49 Z2496 49),Z3489⟩,⟨⟨Z512,(R Z5487 u22 22),Z512,Z512⟩,(R u45 Z1905 45),(R u49 Z2682 49),Z3722⟩,⟨⟨Z812,(R Z5663 u32 32),Z812,Z812⟩,Z2079,(R Z2865 u64 64),Z4020⟩⟩,⟨⟨⟨Z159,(R Z4588 u32 32),Z159,Z159⟩,⟨(R (R (R (R Z1223 u20 20) u22 22) u23 23) u32 32),Z7023,(R (R (R (R Z1223 u20 20) u22 22) u23 23) u32 32),(R (R (R (R Z1223 u20 20) u22 22) u23 23) u32 32)⟩,(R u45 Z2306 45),Z3299⟩,⟨⟨(R u87 Z346 87),(R (R Z5211 u22 22) u29 29),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1742,(R Z7822 u64 64),Z1742,Z1742⟩,(R u113 Z2519 113),Z3553⟩,⟨⟨(R u107 Z558 107),(R (R Z5597 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,(R Z1967 u46 46),(R u62 Z2742 62),Z3774⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5755 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2095,(R u49 Z2908 49),(R (R Z4203 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4433 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z979 87),(R Z6273 u16 16),(R u87 Z979 87),(R u87 Z979 87)⟩,Z2201,(R u43 Z3007 43)⟩,⟨⟨(R u1 Z206 1),(R Z4806 u22 22),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1365,(R Z7302 u16 16),Z1365,Z1365⟩,(R u109 Z2357 109),Z3341⟩,⟨⟨(R Z400 u88 88),(R (R (R Z5431 u22 22) u26 26) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,(R u107 Z1819 107),Z2574,Z3639⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z5619 u26 26) u90 90),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,Z2044,Z2801,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4457 u26 26) u90 90) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R Z6778 u16 16) u64 64),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,(R u107 Z2228 107),(R Z3077 u64 64)⟩,⟨⟨Z283,(R Z4922 u22 22),Z283,Z283⟩,⟨(R (R (R Z1435 u20 20) u26 26) u32 32),(R (R Z7361 u16 16) u64 64),(R (R (R Z1435 u20 20) u26 26) u32 32),(R (R (R Z1435 u20 20) u26 26) u32 32)⟩,Z2477,Z3439⟩,⟨⟨(R u14 Z470 14),(R Z5453 u22 22),(R u14 Z470 14),(R u14 Z470 14)⟩,Z1875,Z2636,Z3684⟩,⟨⟨Z750,(R (R Z5638 u26 26) u90 90),Z750,Z750⟩,Z2061,(R u87 Z2832 87),Z3883⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4532 u29 29),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1146 u94 94),(R Z6900 u64 64),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u43 Z2248 43),Z3211⟩,⟨⟨(R u87 Z329 87),(R (R Z4984 u26 26) u90 90),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R (R Z1672 u88 88) u94 94) u95 95),(R (R Z7396 u16 16) u64 64),(R (R (R Z1672 u88 88) u94 94) u95 95),(R (R (R Z1672 u88 88) u94 94) u95 95)⟩,(R u113 Z2506 113),Z3500⟩,⟨⟨(R u43 Z522 43),(R (R Z5503 u22 22) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u109 Z1930 109),(R u49 Z2694 49),Z3758⟩,⟨⟨Z822,(R Z5671 u32 32),Z822,Z822⟩,Z2083,Z2871,(R (R Z4070 u26 26) u90 90)⟩⟩,⟨⟨⟨Z172,Z4620,Z172,Z172⟩,⟨Z1254,(R Z7036 u64 64),Z1254,Z1254⟩,(R u45 Z2310 45),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z356,(R (R Z5219 u22 22) u124 124),Z356,Z356⟩,⟨Z1768,(R Z7832 u64 64),Z1768,Z1768⟩,(R u49 Z2524 49),Z3572⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5601 u26 26) u29 29) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1985,Z2763,Z3800⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z5770 u32 32),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,Z2099,(R u113 Z2937 113),(R (R (R Z4319 u22 22) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4440 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1018 84),(R (R Z6489 u64 64) u88 88),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2205,(R u43 Z3018 43)⟩,⟨⟨(R u65 Z226 65),(R (R Z4826 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1384,(R (R Z7333 u16 16) u88 88),Z1384,Z1384⟩,(R u45 (R u43 Z2393 43) 45),Z3373⟩,⟨⟨(R Z405 u88 88),(R (R (R Z5435 u22 22) u26 26) u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,Z1837,(R u49 Z2578 49),Z3653⟩,⟨⟨(R u109 Z660 109),(R (R Z5624 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,Z2049,Z2815,Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4465 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z6823 u88 88),Z1076,Z1076⟩,(R u107 Z2234 107),(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨(R Z294 u78 78),(R (R Z4955 u22 22) u29 29),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 Z1456 84),(R Z7379 u16 16),(R u84 Z1456 84),(R u84 Z1456 84)⟩,Z2482,Z3458⟩,⟨⟨(R Z483 u26 26),(R (R (R Z5461 u22 22) u29 29) u124 124),(R Z483 u26 26),(R Z483 u26 26)⟩,Z1887,(R Z2651 u20 20),Z3708⟩,⟨⟨(R Z773 u95 95),(R (R Z5643 u26 26) u90 90),(R Z773 u95 95),(R Z773 u95 95)⟩,Z2065,Z2841,Z3976⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4552 u29 29),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1190 87),(R Z6928 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u43 Z2252 43),Z3238⟩,⟨⟨Z335,(R (R (R Z4988 u26 26) u90 90) u124 124),Z335,Z335⟩,⟨(R (R Z1677 u88 88) u94 94),(R Z7568 u88 88),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,(R u113 Z2510 113),Z3519⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5588 u26 26) u32 32) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1949,(R u113 Z2714 113),Z3762⟩,⟨⟨(R Z826 u78 78),(R (R Z5708 u29 29) u32 32),(R Z826 u78 78),(R Z826 u78 78)⟩,Z2087,Z2883,(R Z4084 u32 32)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4680,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1279 u26 26) u29 29),Z7161,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,(R u109 Z2315 109),Z3318⟩,⟨⟨Z365,(R (R (R Z5237 u26 26) u32 32) u90 90),Z365,Z365⟩,⟨Z1774,(R Z7842 u64 64),Z1774,Z1774⟩,(R u49 Z2531 49),Z3582⟩,⟨⟨(R Z590 u16 16),(R (R (R (R Z5605 u26 26) u29 29) u90 90) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1992,Z2773,Z3818⟩,⟨⟨(R u84 Z922 84),(R Z5857 u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,(R u45 (R u43 Z2115 43) 45),(R u62 Z2952 62),(R (R Z4421 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4426 u26 26) u29 29) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z958 u20 20) u23 23),(R Z6037 u16 16),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,Z2155,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R u84 Z186 84),(R Z4769 u22 22),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1301 u90 90),(R Z7219 u95 95),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u109 Z2322 109),Z3324⟩,⟨⟨(R Z378 u16 16),(R (R Z5242 u26 26) u90 90),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1781,(R u113 Z2552 113),Z3610⟩,⟨⟨Z612,(R (R (R Z5611 u26 26) u32 32) u90 90),Z612,Z612⟩,Z2017,(R Z2784 u126 126),Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4447 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1031 84),Z6725,(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u43 Z2214 43),(R u107 Z3045 107)⟩,⟨⟨(R u65 Z239 65),(R (R Z4831 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1408 u95 95),(R (R (R Z7342 u16 16) u64 64) u88 88),(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R u109 (R u107 Z2420 107) 109),Z3403⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5440 u22 22) u26 26) u90 90) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1849,(R u113 Z2602 113),Z3672⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R (R (R Z5629 u26 26) u90 90) u124 124),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,Z2054,(R u87 Z2820 87),Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4476 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,Z6863,Z1127,Z1127⟩,(R u107 Z2240 107),(R u109 Z3147 109)⟩,⟨⟨(R Z299 u78 78),(R (R Z4963 u22 22) u124 124),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R Z7387 u16 16) u64 64),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,(R u49 Z2490 49),Z3465⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z5478 u22 22) u124 124),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,(R u45 Z1898 45),(R u84 Z2673 84),Z3716⟩,⟨⟨Z809,(R (R (R Z5651 u26 26) u90 90) u124 124),Z809,Z809⟩,Z2076,Z2859,(R Z4008 u29 29)⟩⟩,⟨⟨⟨Z150,(R Z4576 u32 32),Z150,Z150⟩,⟨(R (R (R u87 Z1198 87) u88 88) u95 95),Z6995,(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,(R u107 Z2275 107),(R Z3262 u95 95)⟩,⟨⟨(R u87 Z343 87),Z5042,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7807 u64 64) u95 95),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2516 113),Z3547⟩,⟨⟨(R u107 Z554 107),(R (R Z5593 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1962,Z2731,Z3769⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5716 u29 29) u32 32),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2092,(R Z2891 u88 88),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4430 u26 26) u32 32) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 (R u84 Z969 84) 87),(R Z6249 u16 16),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,(R Z2178 u46 46),Z2999⟩,⟨⟨(R u1 Z195 1),(R (R Z4802 u22 22) u29 29),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,Z7285,Z1360,Z1360⟩,(R u109 Z2327 109),Z3335⟩,⟨⟨Z384,(R Z5255 u124 124),Z384,Z384⟩,Z1807,(R u113 Z2556 113),Z3632⟩,⟨⟨Z616,(R (R (R Z5616 u26 26) u32 32) u90 90),Z616,Z616⟩,Z2038,Z2789,Z3837⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4452 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z6758,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,(R u43 Z2223 43),(R Z3073 u64 64)⟩,⟨⟨(R u14 Z262 14),(R (R (R Z4835 u26 26) u90 90) u124 124),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1413,(R Z7357 u16 16),Z1413,Z1413⟩,(R (R Z2457 u16 16) u46 46),Z3434⟩,⟨⟨Z459,(R Z5446 u22 22),Z459,Z459⟩,Z1859,(R u113 Z2613 113),Z3680⟩,⟨⟨(R Z747 u16 16),(R (R Z5634 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2058,(R u87 Z2828 87),Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4515 u29 29) u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1142 u88 88) u94 94),Z6872,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R u43 Z2245 43),(R u62 (R u30 Z3167 30) 62)⟩,⟨⟨Z315,(R (R (R Z4981 u26 26) u32 32) u90 90),Z315,Z315⟩,⟨(R (R (R Z1594 u23 23) u29 29) u32 32),(R Z7393 u16 16),(R (R (R Z1594 u23 23) u29 29) u32 32),(R (R (R Z1594 u23 23) u29 29) u32 32)⟩,(R u49 Z2497 49),Z3491⟩,⟨⟨(R u43 Z516 43),(R (R Z5491 u22 22) u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,(R u109 Z1918 109),(R u49 Z2687 49),Z3733⟩,⟨⟨Z813,(R Z5664 u32 32),Z813,Z813⟩,Z2080,(R Z2866 u64 64),Z4036⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4592,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1225 u22 22) u23 23) u32 32),(R Z7026 u64 64),(R (R (R Z1225 u22 22) u23 23) u32 32),(R (R (R Z1225 u22 22) u23 23) u32 32)⟩,(R u45 Z2307 45),Z3300⟩,⟨⟨Z348,(R Z5213 u22 22),Z348,Z348⟩,⟨Z1754,(R Z7826 u64 64),Z1754,Z1754⟩,(R u113 Z2520 113),Z3555⟩,⟨⟨Z559,(R (R (R (R Z5598 u26 26) u29 29) u32 32) u90 90),Z559,Z559⟩,(R Z1969 u46 46),(R u62 Z2745 62),Z3793⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5760 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2096,Z2916,(R (R Z4204 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4435 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z980 87),(R Z6277 u16 16),(R u87 Z980 87),(R u87 Z980 87)⟩,Z2202,(R u43 Z3009 43)⟩,⟨⟨(R u1 Z207 1),(R Z4809 u22 22),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1367,(R Z7303 u16 16),Z1367,Z1367⟩,(R u109 Z2360 109),Z3351⟩,⟨⟨(R Z402 u88 88),(R (R (R (R Z5432 u22 22) u26 26) u29 29) u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,(R u107 Z1827 107),Z2575,Z3641⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z5620 u26 26) u90 90),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,Z2046,Z2804,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z6787,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u107 Z2229 107),(R Z3078 u64 64)⟩,⟨⟨Z285,(R (R Z4924 u26 26) u90 90),Z285,Z285⟩,⟨(R u84 Z1444 84),(R (R Z7371 u16 16) u95 95),(R u84 Z1444 84),(R u84 Z1444 84)⟩,Z2479,Z3451⟩,⟨⟨(R u14 Z472 14),(R (R Z5455 u22 22) u29 29),(R u14 Z472 14),(R u14 Z472 14)⟩,Z1884,Z2639,Z3686⟩,⟨⟨Z752,(R (R Z5639 u26 26) u90 90),Z752,Z752⟩,Z2062,(R u87 Z2833 87),Z3884⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4536 u29 29),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z6916 u64 64),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,(R u43 Z2249 43),(R Z3232 u64 64)⟩,⟨⟨Z331,(R (R Z4985 u26 26) u90 90),Z331,Z331⟩,⟨(R (R (R Z1673 u88 88) u94 94) u95 95),(R (R Z7397 u16 16) u64 64),(R (R (R Z1673 u88 88) u94 94) u95 95),(R (R (R Z1673 u88 88) u94 94) u95 95)⟩,(R u113 Z2507 113),Z3501⟩,⟨⟨(R u43 Z525 43),(R Z5505 u22 22),(R u43 Z525 43),(R u43 Z525 43)⟩,(R u109 Z1931 109),(R u113 Z2708 113),Z3759⟩,⟨⟨Z823,Z5693,Z823,Z823⟩,Z2084,Z2874,(R (R Z4071 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4628,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z7066 u16 16),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,(R u45 Z2311 45),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z357,(R Z5221 u22 22),Z357,Z357⟩,⟨Z1769,Z7833,Z1769,Z1769⟩,(R u49 Z2525 49),Z3575⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5602 u26 26) u29 29) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1988,Z2764,Z3810⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5778 u32 32),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,Z2100,Z2942,(R (R (R Z4320 u22 22) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4442 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1019 84),(R Z6565 u64 64),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2206,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4827 u26 26) u29 29) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1385,(R (R Z7337 u16 16) u88 88),Z1385,Z1385⟩,(R u45 (R u43 Z2394 43) 45),Z3375⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5436 u22 22) u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1840,(R u49 Z2579 49),Z3654⟩,⟨⟨(R u109 Z663 109),(R (R Z5625 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,Z2050,Z2816,Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4466 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R (R Z6828 u64 64) u88 88),Z1077,Z1077⟩,(R u107 Z2235 107),(R u45 Z3117 45)⟩,⟨⟨(R Z295 u78 78),(R Z4957 u22 22),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z7381 u16 16),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,Z2483,Z3460⟩,⟨⟨Z489,(R Z5473 u22 22),Z489,Z489⟩,Z1888,(R u84 Z2661 84),Z3710⟩,⟨⟨(R Z774 u95 95),(R (R (R Z5644 u26 26) u90 90) u124 124),(R Z774 u95 95),(R Z774 u95 95)⟩,Z2066,Z2844,(R (R Z3997 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4556 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1193 87),(R (R Z6931 u16 16) u64 64),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u107 Z2269 107),Z3239⟩,⟨⟨(R u87 Z336 87),(R (R Z4990 u26 26) u90 90),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7646 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2511 113),Z3521⟩,⟨⟨(R u107 Z545 107),(R (R Z5589 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1950,(R u113 Z2718 113),Z3763⟩,⟨⟨(R Z827 u78 78),(R (R Z5709 u29 29) u32 32),(R Z827 u78 78),(R Z827 u78 78)⟩,Z2088,Z2887,Z4088⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4692,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1292,Z7170,Z1292,Z1292⟩,(R u109 Z2316 109),Z3320⟩,⟨⟨Z369,(R (R Z5238 u26 26) u90 90),Z369,Z369⟩,⟨Z1775,(R Z7845 u64 64),Z1775,Z1775⟩,(R u49 Z2532 49),Z3583⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5607 u26 26) u29 29) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1993,Z2776,Z3823⟩,⟨⟨Z928,(R Z5861 u124 124),Z928,Z928⟩,(R u109 (R u107 Z2129 107) 109),(R u62 Z2957 62),(R (R Z4422 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4427 u26 26) u29 29) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z6097 u64 64),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,Z2175,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R u84 Z187 84),(R (R Z4771 u26 26) u90 90),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1302 u90 90),(R Z7232 u88 88),(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u109 Z2324 109),Z3325⟩,⟨⟨(R Z379 u16 16),(R (R Z5243 u26 26) u90 90),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1782,(R u113 Z2553 113),Z3612⟩,⟨⟨Z613,(R (R (R Z5612 u26 26) u32 32) u90 90),Z613,Z613⟩,Z2018,(R Z2785 u126 126),Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4448 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z6730 u64 64),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,(R u43 Z2216 43),(R Z3047 u124 124)⟩,⟨⟨Z247,(R (R Z4832 u26 26) u90 90),Z247,Z247⟩,⟨(R Z1409 u95 95),(R Z7347 u16 16),(R Z1409 u95 95),(R Z1409 u95 95)⟩,(R u109 (R u107 Z2421 107) 109),Z3417⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5442 u22 22) u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1853,(R u113 Z2603 113),Z3674⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),(R (R Z5631 u26 26) u90 90),(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,Z2055,Z2821,Z3875⟩⟩,⟨⟨⟨Z87,Z4492,Z87,Z87⟩,⟨Z1128,Z6869,Z1128,Z1128⟩,(R u107 Z2241 107),(R u109 Z3150 109)⟩,⟨⟨Z300,(R Z4965 u22 22),Z300,Z300⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z7388 u16 16),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,(R u49 Z2491 49),Z3467⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5480 u22 22),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,(R u45 Z1899 45),(R Z2675 u124 124),Z3718⟩,⟨⟨Z810,(R (R Z5653 u29 29) u32 32),Z810,Z810⟩,Z2077,(R Z2861 u64 64),(R Z4012 u32 32)⟩⟩,⟨⟨⟨Z152,(R (R Z4580 u32 32) u124 124),Z152,Z152⟩,⟨(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R Z7015 u64 64) u95 95),(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R (R u87 Z1199 87) u88 88) u95 95)⟩,(R u107 Z2277 107),(R Z3263 u95 95)⟩,⟨⟨Z344,(R (R (R Z5209 u22 22) u26 26) u90 90),Z344,Z344⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7816 u64 64) u95 95),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2517 113),Z3548⟩,⟨⟨(R u107 Z556 107),(R (R Z5594 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,(R Z1964 u46 46),Z2734,Z3771⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5751 u29 29) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2093,(R Z2892 u88 88),(R (R Z4201 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4431 u26 26) u32 32) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z970 84),(R (R Z6261 u16 16) u95 95),(R u84 Z970 84),(R u84 Z970 84)⟩,Z2179,(R u43 Z3002 43)⟩,⟨⟨(R u1 Z200 1),(R Z4804 u22 22),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1361,(R Z7291 u64 64),Z1361,Z1361⟩,(R u109 Z2328 109),Z3337⟩,⟨⟨Z390,(R (R Z5265 u29 29) u124 124),Z390,Z390⟩,(R u107 Z1815 107),(R u113 Z2557 113),Z3633⟩,⟨⟨Z617,(R (R Z5617 u26 26) u90 90),Z617,Z617⟩,Z2041,Z2792,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4454 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z6774 u16 16),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,(R u43 Z2224 43),(R Z3075 u64 64)⟩,⟨⟨(R Z270 u22 22),(R (R Z4837 u26 26) u90 90),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1423,(R Z7358 u16 16),Z1423,Z1423⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3436⟩,⟨⟨(R u14 Z460 14),(R Z5450 u22 22),(R u14 Z460 14),(R u14 Z460 14)⟩,Z1862,Z2628,Z3682⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5635 u26 26) u90 90) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2059,(R u87 Z2829 87),Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4516 u29 29) u32 32),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z6873 u64 64),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,(R u43 Z2246 43),(R u62 (R u30 Z3176 30) 62)⟩,⟨⟨Z318,(R (R Z4982 u26 26) u90 90),Z318,Z318⟩,⟨(R (R (R Z1596 u23 23) u29 29) u32 32),(R (R Z7394 u16 16) u64 64),(R (R (R Z1596 u23 23) u29 29) u32 32),(R (R (R Z1596 u23 23) u29 29) u32 32)⟩,(R u49 Z2499 49),Z3495⟩,⟨⟨(R u43 Z519 43),(R Z5493 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u109 Z1924 109),(R u49 Z2688 49),Z3735⟩,⟨⟨Z820,(R Z5665 u32 32),Z820,Z820⟩,Z2081,Z2867,Z4048⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4600,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R Z1226 u20 20) u23 23) u32 32),Z7027,(R (R (R Z1226 u20 20) u23 23) u32 32),(R (R (R Z1226 u20 20) u23 23) u32 32)⟩,(R u45 Z2308 45),Z3310⟩,⟨⟨Z353,(R Z5214 u22 22),Z353,Z353⟩,⟨Z1755,(R Z7829 u64 64),Z1755,Z1755⟩,(R u113 Z2521 113),Z3557⟩,⟨⟨Z565,(R (R (R Z5599 u26 26) u29 29) u90 90),Z565,Z565⟩,Z1981,(R u62 Z2748 62),Z3794⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5762 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2097,(R u113 Z2924 113),(R Z4216 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4436 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,(R Z6286 u16 16),Z982,Z982⟩,Z2203,(R u43 Z3011 43)⟩,⟨⟨(R u65 Z221 65),(R (R Z4810 u22 22) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1371,(R Z7316 u16 16),Z1371,Z1371⟩,(R (R Z2381 u78 78) u126 126),Z3353⟩,⟨⟨(R Z403 u88 88),(R (R (R (R Z5433 u22 22) u26 26) u32 32) u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,(R u107 Z1828 107),(R u49 Z2576 49),Z3642⟩,⟨⟨(R u109 Z657 109),(R (R Z5621 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,Z2047,(R Z2809 u23 23),Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4459 u26 26) u90 90) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1070 87),Z6800,(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u107 Z2230 107),Z3105⟩,⟨⟨Z289,(R (R (R Z4953 u22 22) u26 26) u90 90),Z289,Z289⟩,⟨Z1445,(R (R (R Z7376 u16 16) u64 64) u95 95),Z1445,Z1445⟩,Z2480,Z3452⟩,⟨⟨Z474,(R (R Z5456 u22 22) u29 29),Z474,Z474⟩,Z1885,Z2645,Z3688⟩,⟨⟨Z755,(R (R (R Z5640 u26 26) u90 90) u124 124),Z755,Z755⟩,Z2063,Z2834,Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4540 u29 29),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1186 87),(R Z6919 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u43 Z2250 43),(R Z3234 u64 64)⟩,⟨⟨(R u87 Z332 87),(R (R Z4986 u26 26) u90 90),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R Z1674 u94 94) u95 95),(R (R Z7433 u64 64) u88 88),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,(R u113 Z2508 113),Z3505⟩,⟨⟨(R u43 Z530 43),(R (R Z5507 u22 22) u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1939,(R u113 Z2712 113),Z3760⟩,⟨⟨(R Z824 u78 78),Z5697,(R Z824 u78 78),(R Z824 u78 78)⟩,Z2085,Z2877,(R (R Z4072 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4636,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1276 u26 26) u29 29),(R (R Z7117 u64 64) u88 88),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,(R (R u45 Z2312 45) u46 46),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z359,(R (R Z5235 u26 26) u90 90),Z359,Z359⟩,⟨Z1771,Z7835,Z1771,Z1771⟩,(R u49 Z2528 49),Z3578⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5603 u26 26) u29 29) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1990,Z2770,Z3811⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z5840 u124 124),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,(R u45 (R u43 Z2103 43) 45),Z2946,(R Z4340 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4444 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1024 84),(R Z6669 u64 64),(R u84 Z1024 84),(R u84 Z1024 84)⟩,(R u43 Z2211 43),(R u107 Z3041 107)⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4828 u26 26) u32 32) u90 90),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1388,(R (R Z7338 u16 16) u88 88),Z1388,Z1388⟩,(R u45 (R u43 Z2395 43) 45),Z3392⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5437 u22 22) u26 26) u90 90),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1841,(R u49 Z2588 49),Z3656⟩,⟨⟨(R u109 Z664 109),(R (R Z5626 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,Z2051,(R u87 Z2817 87),Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4467 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1082 87),Z6833,(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u107 Z2236 107),(R u45 Z3119 45)⟩,⟨⟨Z296,(R Z4958 u22 22),Z296,Z296⟩,⟨Z1510,(R Z7383 u16 16),Z1510,Z1510⟩,Z2484,Z3462⟩,⟨⟨Z500,(R Z5474 u22 22),Z500,Z500⟩,Z1889,(R u84 Z2664 84),Z3712⟩,⟨⟨(R Z775 u95 95),(R (R Z5646 u26 26) u90 90),(R Z775 u95 95),(R Z775 u95 95)⟩,Z2067,Z2846,(R (R Z3998 u26 26) u90 90)⟩⟩,⟨⟨⟨Z139,(R Z4560 u32 32),Z139,Z139⟩,⟨(R (R (R u87 Z1195 87) u88 88) u95 95),Z6969,(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R (R u87 Z1195 87) u88 88) u95 95)⟩,(R u107 Z2270 107),Z3258⟩,⟨⟨(R u87 Z340 87),(R (R Z5002 u29 29) u32 32),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z7666 u64 64) u88 88) u95 95),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2512 113),Z3525⟩,⟨⟨(R u107 Z547 107),(R (R Z5590 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1955,(R u113 Z2719 113),Z3764⟩,⟨⟨(R Z829 u78 78),(R (R Z5710 u29 29) u32 32),(R Z829 u78 78),(R Z829 u78 78)⟩,Z2089,(R Z2888 u88 88),Z4092⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4736 u22 22),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1293,(R Z7172 u64 64),Z1293,Z1293⟩,(R u109 Z2317 109),Z3321⟩,⟨⟨Z372,(R (R Z5239 u26 26) u90 90),Z372,Z372⟩,⟨Z1777,(R Z7848 u64 64),Z1777,Z1777⟩,(R u113 Z2549 113),Z3606⟩,⟨⟨Z592,(R (R (R Z5608 u26 26) u32 32) u90 90),Z592,Z592⟩,Z1994,Z2779,Z3825⟩,⟨⟨(R Z934 u90 90),Z6005,(R Z934 u90 90),(R Z934 u90 90)⟩,(R u109 (R u107 Z2139 107) 109),(R u62 Z2958 62),(R (R Z4423 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23488 ok23488)
