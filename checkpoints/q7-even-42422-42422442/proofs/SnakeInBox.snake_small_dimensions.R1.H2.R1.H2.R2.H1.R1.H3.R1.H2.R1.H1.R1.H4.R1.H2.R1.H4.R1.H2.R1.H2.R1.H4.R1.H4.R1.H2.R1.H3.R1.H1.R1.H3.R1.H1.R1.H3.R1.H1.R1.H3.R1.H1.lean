import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s38644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358985967) (lf 8707664933691781955620) (lf 57349)) (node (lf 106113677910169) (lf 131954482479180) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691389105) (lf 1134993975838081054) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345441489) (lf 6789032397843495747592) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 40134926082057) (lf 3440925) (lf 1153029268558086192) (lf 40134926082057)) (node (lf 128104447402121) (lf 1144013269854748688) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906181) (lf 9371873829932193398836) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 81373255860236) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854093) (lf 3539277) (lf 1153051260938453072) (lf 26939175854093)) (node (lf 7583703081) (lf 7822176175558769311768) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192781) (lf 8855365006862502707272) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143666995278) (lf 8707745985290935238668) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 31337759285257) (lf 3539325) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639465) (lf 1080966172666970140) (lf 3825639465) (lf 3825639465)) (node (lf 5973385241) (lf 950367282910494732) (lf 5973385241) (lf 5973385241)) (node (lf 64328208916533) (lf 1153035863748902932) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 1597587) (lf 141304224686305) (lf 96768163708966) (lf 1597587)) (node (lf 1400995) (lf 16912769148) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 6862999535715749363752) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 882793497022201864) (lf 1925349) (lf 1925349))) (node (node (lf 900812293645844612) (lf 3227943) (lf 17181327410) (lf 900812293645844612)) (node (lf 8560118009301034107016) (lf 109956263641104) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15772278987) (lf 1080966172667117626) (lf 15772278987) (lf 15772278987)) (node (lf 132506789388457) (lf 6567779557548658819084) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1812127763) (lf 3359063) (lf 1812127763) (lf 1812127763)) (node (lf 3557187603) (lf 10201169944) (lf 3557187603) (lf 3557187603)) (node (lf 131956429430990) (lf 16107044940) (lf 131956429430990) (lf 131956429430990)) (node (lf 1974385) (lf 91268994875406) (lf 1974385) (lf 1974385))) (node (node (lf 119307280490633) (lf 1335312) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565532782744) (lf 1144024264971190300) (lf 105565532782744) (lf 105565532782744)) (node (lf 1007691) (lf 1728672) (lf 1007691) (lf 1007691)) (node (lf 2023543) (lf 140748629737510) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 8560226090190170095654) (lf 13221568645)) (node (lf 15503532199) (lf 109955994845200) (lf 15503532199) (lf 15503532199)) (node (lf 117111478853765) (lf 8265006128515753967656) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 6789194527430081380360) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476885643) (lf 3408183) (lf 129755123646526) (lf 11476885643)) (node (lf 7315169293) (lf 14227767312) (lf 7315169293) (lf 7315169293)) (node (lf 1695823) (lf 139650460008506) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 6789167508031340363788) (lf 16846266603) (lf 16846266603))) (node (node (lf 46731190542357) (lf 3162467) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638464533) (lf 837756396002066460) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 8855446078252865290324) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107185) (lf 8707745986390446866446) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3959660571) (lf 1335324) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 1144037459110920220) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956932425629850) (lf 1098994319367241776) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980598971) (lf 12751994942) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10134560903) (lf 3326223) (lf 8781451916583824146480) (lf 10134560903)) (node (lf 31338833158153) (lf 837761893560287248) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 9298167911833444024360) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 7674701293364533772296) (lf 15906676901) (lf 15906676901))) (node (node (lf 43431850270731) (lf 3547567) (lf 130857722298476) (lf 43431850270731)) (node (lf 16040419495) (lf 954846689523630104) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125265038) (lf 9298086860234290741312) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824881924623630630988) (lf 101164465455116) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 954862087250813074) (lf 3408241) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1098979476296319124) (lf 954855485616750620) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038938879508502) (lf 139654083887216) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445818464107210014928) (lf 9002803822876323872788) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1302559) (lf 1144013272338382900) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 8855247890182446678046) (lf 12953575583) (lf 12953575583)) (node (lf 794719) (lf 2097235) (lf 794719) (lf 794719)) (node (lf 141304224719085) (lf 140753327358060) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1138821) (lf 140204310388927) (lf 9002839860469435924516) (lf 1138821)) (node (lf 105563922088088) (lf 13826023502) (lf 105563922088088) (lf 105563922088088)) (node (lf 141300197744817) (lf 8265096195010743402526) (lf 141300197744817) (lf 141300197744817)) (node (lf 9445746397716005191888) (lf 1152998479547695112) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 79791760605869319544422404) (lf 3359007) (lf 1153035865627951152) (lf 79791760605869319544422404)) (node (lf 101716168319113) (lf 1080966172666970128) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311039013001) (lf 9371900851529957670964) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 738678309214519308) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398543) (lf 3457359) (lf 1153052362060709992) (lf 44533509398543)) (node (lf 35737416572945) (lf 98966247473176) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750363153) (lf 8855446071655795523656) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192090831) (lf 1153035863212032012) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84628054252196339615170568) (lf 3441023) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825541145) (lf 900825483422728220) (lf 3825541145) (lf 3825541145)) (node (lf 15101272277) (lf 1062965519932293132) (lf 15101272277) (lf 15101272277)) (node (lf 139104664576181) (lf 765702107344224292) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1409359877) (lf 1157564759124345056) (lf 1153018272770555942) (lf 1409359877)) (node (lf 88255274414891845003001860) (lf 83564762955792) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 98967321215016) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 140748226887688) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 3326251) (lf 114361557975096) (lf 2885787659)) (node (lf 15772115115) (lf 1080973869248479248) (lf 15772115115) (lf 15772115115)) (node (lf 44535388921869) (lf 113262180548666) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080992019110461608) (lf 1153011673955860492) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 12013707411) (lf 3359067) (lf 12013707411) (lf 12013707411)) (node (lf 837768498751226002) (lf 8265096191712208519192) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 942163) (lf 1144052852273938508) (lf 942163) (lf 942163)) (node (lf 62129856913489) (lf 7674638246268285353998) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119309428072601) (lf 139648916504592) (lf 119309428072601) (lf 119309428072601)) (node (lf 11585104751532957843482) (lf 622620) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810643) (lf 14161313828) (lf 1810643) (lf 1810643)) (node (lf 17114783987) (lf 855780696961564720) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11074183301) (lf 3178761) (lf 8707664936990316838954) (lf 11074183301)) (node (lf 31338833174565) (lf 131948911755280) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026930679425286276) (lf 9371810772940340330536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852630117) (lf 1153018270757289992) (lf 7852630117) (lf 7852630117))) (node (node (lf 1946296333) (lf 3391803) (lf 114362363281476) (lf 1946296333)) (node (lf 11879669927) (lf 16107044880) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644900102929465414) (lf 8265042170506912530496) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 6789194529629104635916) (lf 16040943819) (lf 16040943819))) (node (node (lf 83418980732527781374738436) (lf 3178857) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363716797751741530148) (lf 954849988058529820) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9002984002601856041108) (lf 131955623329876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363505) (lf 882793497827508244) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671579283) (lf 10603749406) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956091) (lf 16912449564) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389402717) (lf 140752455139384) (lf 8389402717) (lf 8389402717)) (node (lf 16846315707) (lf 15839002732) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11208351879) (lf 3522833) (lf 104465416306736) (lf 11208351879)) (node (lf 57728186064937) (lf 927833887449874448) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259970569) (lf 139649252048936) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 8560226073697495678984) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961593089371192508422) (lf 3260741) (lf 17181868148) (lf 9961593089371192508422)) (node (lf 12819161231) (lf 1143997876691763224) (lf 12819161231) (lf 12819161231)) (node (lf 53331750412365) (lf 9298113881832055013440) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135039063399416036) (lf 1153022669072302092) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2080579607) (lf 3178869) (lf 2080579607) (lf 2080579607)) (node (lf 3825623079) (lf 1144006672784883740) (lf 3825623079) (lf 3825623079)) (node (lf 2023641) (lf 792708306778325000) (lf 2023641) (lf 2023641)) (node (lf 9445818464106941382832) (lf 9002812830075578630164) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10551960982613777367054) (lf 1008908582051905594) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325179) (lf 8264979101420431556638) (lf 17114325179) (lf 17114325179)) (node (lf 1843423) (lf 936853181668393022) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975724) (lf 8560036937906308562980) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 1138823) (lf 9445881518900173848766) (lf 129753378816036) (lf 1138823)) (node (lf 1008911880453079192) (lf 1135023665269669972) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197695649) (lf 9371900839435329765406) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746397715736690848) (lf 8707502788712033533960) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 110511187370119) (lf 3490079) (lf 8781713125362212110384) (lf 110511187370119)) (node (lf 128105521225897) (lf 900825483422728208) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560226109437932765320) (lf 138550545711156) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807456308923179341512744) (lf 10738565132) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 44533509398537) (lf 3244369) (lf 44533509398537) (lf 44533509398537)) (node (lf 11216124835161333628944) (lf 102264782405656) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 101553901350691461298487312) (lf 1008919572671742028) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175194343) (lf 1153051256375050252) (lf 16175194343) (lf 16175194343))) (node (node (lf 101715094462613) (lf 1597475) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288703145) (lf 1080969471201902620) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101272217) (lf 122606285078542) (lf 15101272217) (lf 15101272217)) (node (lf 139104664330421) (lf 1044925284241702948) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2483134469) (lf 1157564758318907584) (lf 104464745218086) (lf 2483134469)) (node (lf 810740302977712260) (lf 954846689523597328) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 46734412161093) (lf 8264979106917989695528) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 7010501413119470108680) (lf 1990891) (lf 1990891))) (node (node (lf 80396297311661228071944203) (lf 3244337) (lf 134152767569976) (lf 80396297311661228071944203)) (node (lf 3288686605) (lf 123151745384464) (lf 3288686605) (lf 3288686605)) (node (lf 59928820162573) (lf 9298113878533520130106) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992018976014504) (lf 91268860657676) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089973376418857106) (lf 9371900836136794882072) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1990867) (lf 9298113889528636407886) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 8707691943194918322190) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7969822190145161576596) (lf 10939990040) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138001528610987) (lf 13825064988) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056415) (lf 140752454991910) (lf 2056415) (lf 2056415)) (node (lf 8523849851) (lf 140749300826160) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1006706695) (lf 3326217) (lf 107763548586026) (lf 1006706695)) (node (lf 26940786663433) (lf 756691601501437968) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302198343) (lf 109962437656616) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 8560117987306438590472) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000833945388945089052676) (lf 3244351) (lf 127557308317776) (lf 81000833945388945089052676)) (node (lf 12819243175) (lf 17046683664) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644899552838074382) (lf 927847081589702720) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023324234301610) (lf 7674638245168773726220) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108257235091) (lf 3342697) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 1134993975837704220) (lf 99517816152213) (lf 99517816152213)) (node (lf 974937) (lf 139652204838996) (lf 974937) (lf 974937)) (node (lf 132507057856689) (lf 6567779561946705330196) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12550627467) (lf 864783498371137576) (lf 12550627467) (lf 12550627467)) (node (lf 4228341791) (lf 7084306415907579953182) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 14161576004) (lf 6241820701) (lf 6241820701)) (node (lf 14020088513050675347548) (lf 936853186835775550) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7305658333200028598407) (lf 3293461) (lf 129754184122416) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 11274616848) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527523827993837576) (lf 864790089602433076) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927751) (lf 720654015100207116) (lf 7449927751) (lf 7449927751))) (node (node (lf 113810124955787) (lf 3408201) (lf 8781695118660283990078) (lf 113810124955787)) (node (lf 1071961176731369638) (lf 8855148807692109463576) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62127843434569) (lf 9298239982621621616704) (lf 62127843434569) (lf 62127843434569)) (node (lf 138554573168868) (lf 127552744914956) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 11437260579666500304918) (lf 98961147199516) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 1728663) (lf 950350790235832332) (lf 1728663) (lf 1728663)) (node (lf 16577880243) (lf 104463537258516) (lf 16577880243) (lf 16577880243))) (node (node (lf 88521357582479) (lf 12482797626) (lf 88521357582479) (lf 88521357582479)) (node (lf 1581121) (lf 7379562407478526738462) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1062965524495695952) (lf 1843297) (lf 1843297)) (node (lf 1153060609204256988) (lf 8707628904894762926116) (lf 1153060609204256988) (lf 1153060609204256988))))) (node (node (node (node (lf 1204363) (lf 141304359002305) (lf 8560145024297365651492) (lf 1204363)) (node (lf 352291) (lf 16107462768) (lf 352291) (lf 352291)) (node (lf 1153027620231119008) (lf 131951999451166) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 843843) (lf 738678308946083848) (lf 843843) (lf 843843))) (node (node (lf 110512261111941) (lf 3309861) (lf 104465550524466) (lf 110512261111941)) (node (lf 8560118009301034123428) (lf 1080969471201902608) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 9371810782835944980538) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 1098966279404814348) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10035389090457605750792) (lf 3391829) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 132504104607913) (lf 7822320290746845429784) (lf 132504104607913) (lf 132504104607913)) (node (lf 132506252353737) (lf 1080987063388209228) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718443) (lf 792721504877281294) (lf 17114718443) (lf 17114718443))) (node (node (lf 88520954912905) (lf 109964249595920) (lf 88520954912905) (lf 88520954912905)) (node (lf 864792845361676440) (lf 109956263641116) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1007709) (lf 1062965520469164052) (lf 1007709) (lf 1007709)) (node (lf 1135041812513849524) (lf 828753601639153702) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4630814725) (lf 3227907) (lf 130853024677926) (lf 4630814725)) (node (lf 1026919682161262724) (lf 86863432089616) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681079912863791333380) (lf 7379562412976084877352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 91268592222216) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3424565) (lf 8707800052675719594040) (lf 13624254603)) (node (lf 7315218445) (lf 1008919572671741968) (lf 7315218445) (lf 7315218445)) (node (lf 100344827885064449117683724) (lf 9371954898024021098554) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315742763) (lf 8707610877302113878028) (lf 7315742763) (lf 7315742763))) (node (node (lf 46731190509587) (lf 3473761) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864371) (lf 9298239960631389061144) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632900) (lf 9371954909019137376334) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312604388730732592) (lf 127552879132686) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1269787) (lf 102265520603164) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 14227767324) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1728667) (lf 140752455024682) (lf 1728667) (lf 1728667)) (node (lf 8523833403) (lf 12349341752) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4764852231) (lf 3162383) (lf 134151828045866) (lf 4764852231)) (node (lf 57727112241161) (lf 1080950779503951888) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512007) (lf 9371873823335123632168) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 127552476479496) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155210) (lf 3440961) (lf 17181573200) (lf 1155210)) (node (lf 16040583345) (lf 837753097467166744) (lf 16040583345) (lf 16040583345)) (node (lf 131405532717199) (lf 1135012667535753280) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389533805) (lf 9002803818478277361676) (lf 8389533805) (lf 8389533805))) (node (node (lf 117110136316053) (lf 3285391) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025317) (lf 864783491727163420) (lf 134702591025317) (lf 134702591025317)) (node (lf 778263) (lf 138553498501216) (lf 778263) (lf 778263)) (node (lf 141303419314385) (lf 9002749779680795328532) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1279072873654468628) (lf 12080021539) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 11732696719620923932702) (lf 8264898036627138740254) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 15101305045) (lf 15839420524) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675347548) (lf 1044949473497514064) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13745036271621) (lf 3490073) (lf 8560145030894435418160) (lf 13745036271621)) (node (lf 97318121824393) (lf 927840484519739408) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614601) (lf 1080962874132234292) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 1152999579327774732) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892706439) (lf 3375437) (lf 1153051260133146692) (lf 13892706439)) (node (lf 1071961176328683662) (lf 6862945483724127797272) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843434513) (lf 1008916274136842312) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826572574799) (lf 17181016076) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671546515) (lf 3416479) (lf 10671546515) (lf 10671546515)) (node (lf 11437512784544570589206) (lf 1144013269854748700) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 9076798002143725928598) (lf 9395920908) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727329415253) (lf 17181081620) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8191210140627843104918) (lf 1135014321366990912) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926223028280) (lf 9371810767442782191646) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348688) (lf 5239505895649074839560) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544365527102) (lf 1153018272636338212) (lf 14093884496544365527102) (lf 14093884496544365527102)))))) (node (node (node (node (node (lf 90117) (lf 141304358985919) (lf 9002812838871671652388) (lf 90117)) (node (lf 123705863954585) (lf 1335372) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691389089) (lf 7822347315643144585246) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709622460577) (lf 76974940848136) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 79790579942186610048679940) (lf 3473693) (lf 8560226095687728234544) (lf 79790579942186610048679940)) (node (lf 101716705222821) (lf 864793387331960848) (lf 101716705222821) (lf 101716705222821)) (node (lf 119310502109321) (lf 8265096207105371308084) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 7231790286609372577804) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898509) (lf 3359055) (lf 1153052360450097232) (lf 44531361898509)) (node (lf 4362477585) (lf 92369177608216) (lf 4362477585) (lf 4362477585)) (node (lf 53331750395921) (lf 116561655005256) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503584177088541573198) (lf 1153029266142167052) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10330428896601853558792) (lf 3359103) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825639449) (lf 12482723868) (lf 3825639449) (lf 3825639449)) (node (lf 6510288969) (lf 936825693877698572) (lf 6510288969) (lf 6510288969)) (node (lf 13724936101522781798452) (lf 9003074038853966594068) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 7158066364012550996100) (lf 141304224686273) (lf 7674638259462424887334) (lf 7158066364012550996100)) (node (lf 1466531) (lf 16913031292) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 7084360464600666636328) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 936836692550746120) (lf 1990885) (lf 1990885))) (node (node (lf 900812294652502150) (lf 3309863) (lf 7674701316454277955634) (lf 900812294652502150)) (node (lf 1400875) (lf 927851479636181008) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 12482871354) (lf 13893197963) (lf 13893197963)) (node (lf 128108474212521) (lf 90169349013516) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 82814444134824463330082835) (lf 3424599) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 92487031319405306755432466) (lf 1134990677303197720) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1080987069898670280) (lf 1144046255204073548) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946281) (lf 8707610878401625505806) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119309428007061) (lf 548880) (lf 119309428007061) (lf 119309428007061)) (node (lf 1531963) (lf 113254932774940) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 1826976) (lf 614427) (lf 614427)) (node (lf 974963) (lf 792727003643379754) (lf 974963) (lf 974963)))) (node (node (node (lf 10000375941) (lf 3326211) (lf 8707800042780114944038) (lf 10000375941)) (node (lf 1035920284480454790) (lf 5100503056) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125908377182341) (lf 8855301938875533361192) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852597349) (lf 96766150443016) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3424567) (lf 130854635290686) (lf 13624500363)) (node (lf 1351106279309082636) (lf 1080987063388209168) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 61028331806735) (lf 900825483691229248) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726091) (lf 93467883945996) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801155093) (lf 3195235) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864357) (lf 864777994168942620) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406084) (lf 123159530176596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363561) (lf 8707800029585975410702) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2080595987) (lf 1597468) (lf 2080595987) (lf 2080595987)) (node (lf 1564735) (lf 16107044892) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 14161428530) (lf 1810525) (lf 1810525)) (node (lf 17114816755) (lf 13154648132) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11208302727) (lf 3375377) (lf 101166881374256) (lf 11208302727)) (node (lf 57728185999397) (lf 864783491727163408) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 9371954888128416448552) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 8560145008904202862600) (lf 16443547845) (lf 16443547845))) (node (node (lf 43431850270727) (lf 3178821) (lf 134156257230956) (lf 43431850270727)) (node (lf 12819193999) (lf 1080947480969052184) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092016033906830) (lf 9371873836529263165504) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091627) (lf 7010591487311040937996) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 954862087049461892) (lf 3457393) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098977826827436180) (lf 1008898681950502940) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777875) (lf 9372081028500401651824) (lf 1777875) (lf 1777875)) (node (lf 9445818464107210014896) (lf 1153018271562596372) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10551960965571011592206) (lf 864793393975787578) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114341567) (lf 98966650126366) (lf 17114341567) (lf 17114341567)) (node (lf 778319) (lf 2097363) (lf 778319) (lf 778319)) (node (lf 141304224719069) (lf 6494001601647080685604) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1204357) (lf 9445881521099734106334) (lf 104464611000356) (lf 1204357)) (node (lf 123156108132504) (lf 1008922875703066708) (lf 123156108132504) (lf 123156108132504)) (node (lf 141300197744801) (lf 8855392005370522796062) (lf 141300197744801) (lf 141300197744801)) (node (lf 8302034753247350751392) (lf 720654014831771656) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 79791760605869320014209030) (lf 3408159) (lf 8707908134668730171440) (lf 79791760605869320014209030)) (node (lf 128105521160357) (lf 12482723856) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035209) (lf 123157382692916) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129453998121) (lf 765699906978791436) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 26939175837705) (lf 3539279) (lf 1153052362329145452) (lf 26939175837705)) (node (lf 62126769446953) (lf 9297969744653746339864) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843385361) (lf 131954818023496) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194347) (lf 8707908114877520871436) (lf 16175194347) (lf 16175194347))) (node (node (lf 10330573028832560988168) (lf 3473791) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953542185) (lf 105558217064476) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564368585) (lf 1098994316951322636) (lf 14564368585) (lf 14564368585)) (node (lf 134706483601589) (lf 792723705108496420) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2483101701) (lf 1157564759124345024) (lf 101166210285606) (lf 2483101701)) (node (lf 99517145063557) (lf 711652306021711888) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 9371756729744811786280) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 6125057697579801018376) (lf 1990887) (lf 1990887))) (node (node (lf 5033271307) (lf 3391789) (lf 127555697705016) (lf 5033271307)) (node (lf 15771984011) (lf 13422362640) (lf 15771984011) (lf 15771984011)) (node (lf 59928551710733) (lf 8265096210403906191418) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855486620552901755048) (lf 6494001588452941152268) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403111059) (lf 3391835) (lf 10403111059) (lf 10403111059)) (node (lf 1089973376486105250) (lf 8855392002071987912728) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 679955) (lf 8265096221399022469198) (lf 679955) (lf 679955)) (node (lf 62129856913457) (lf 8707655914397899292686) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119309428007049) (lf 139651063988240) (lf 119309428007049) (lf 119309428007049)) (node (lf 11585104749883086422042) (lf 138546787221532) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810635) (lf 14966620196) (lf 1810635) (lf 1810635)) (node (lf 17114783975) (lf 936845490254381104) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13221666949) (lf 3211529) (lf 101166478721066) (lf 13221666949)) (node (lf 22542605918217) (lf 229392) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 900812289551695912) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 97865662087176) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143965709) (lf 3440955) (lf 127556503011396) (lf 42333143965709)) (node (lf 12819243179) (lf 1135039055815114768) (lf 12819243179) (lf 12819243179)) (node (lf 100948774286038799349235726) (lf 109964048269376) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 96766418878476) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840614172431630340) (lf 3211625) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11363716797751741530132) (lf 1008893184392282140) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9003002017000365523092) (lf 9298239993616737894484) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507191877809) (lf 936836693356052500) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671579275) (lf 13087522846) (lf 10671579275) (lf 10671579275)) (node (lf 4362592287) (lf 17046683676) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 14161526846) (lf 6510321693) (lf 6510321693)) (node (lf 16846250171) (lf 15973220462) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13355835527) (lf 3358995) (lf 107763951239216) (lf 13355835527)) (node (lf 57727649128457) (lf 954855485616750608) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874249) (lf 837768491838160948) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 1153035862943596552) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961593097067841052682) (lf 3293509) (lf 7674728344649111994430) (lf 9961593097067841052682)) (node (lf 16040583335) (lf 6641539518842936737816) (lf 16040583335) (lf 16040583335)) (node (lf 62127843434573) (lf 123158187999296) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957302051044) (lf 104463000387596) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 204823) (lf 3309941) (lf 204823) (lf 204823)) (node (lf 4228325415) (lf 837768490630152220) (lf 4228325415) (lf 4228325415)) (node (lf 1777815) (lf 14161084424) (lf 1777815) (lf 1777815)) (node (lf 7852679219) (lf 101165002326036) (lf 7852679219) (lf 7852679219))) (node (node (lf 86441664369572064459407374) (lf 1080966176089964602) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551866527) (lf 102265185058846) (lf 140200551866527) (lf 140200551866527)) (node (lf 1827023) (lf 950373883738456132) (lf 1827023) (lf 1827023)) (node (lf 1153060609606975708) (lf 6567806592340562624548) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 1204359) (lf 9408965512754617893054) (lf 130852890460196) (lf 1204359)) (node (lf 123158188531864) (lf 1135023667417153620) (lf 123158188531864) (lf 123158188531864)) (node (lf 141300197630113) (lf 8855446048566051340318) (lf 141300197630113) (lf 141300197630113)) (node (lf 843877) (lf 1152999579059339272) (lf 843877) (lf 843877))) (node (node (lf 110512261111943) (lf 3522847) (lf 1153055656837546032) (lf 110512261111943)) (node (lf 128104984289417) (lf 105558217064464) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262138234951729288) (lf 139650057355316) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282128667113555558440) (lf 855771899526365196) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10035244958226898321416) (lf 3293521) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12953460905) (lf 7379562404179991855128) (lf 12953460905) (lf 12953460905)) (node (lf 123709085573321) (lf 1080977167783411788) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735759) (lf 1153052355886694412) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520954929289) (lf 13086457872) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115288703129) (lf 12885426204) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564270233) (lf 14161133582) (lf 14564270233) (lf 14564270233)) (node (lf 134705544077493) (lf 1062939682751217700) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630618117) (lf 1157563658807279808) (lf 114360350015526) (lf 4630618117)) (node (lf 1026919682362613922) (lf 1008889885857349648) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 55530505183301) (lf 8855274917277769089064) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925315) (lf 8560027915313891016712) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 3309873) (lf 17181376568) (lf 9597722763)) (node (lf 7315267627) (lf 131948912148496) (lf 7315267627) (lf 7315267627)) (node (lf 59928551661581) (lf 9371900854828492554298) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 7231871351402665394188) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3375457) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 123155503644696) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 9371900865823608832078) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 104463134605326) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7969822186296669536392) (lf 10201096216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 102816351084699) (lf 1135020364117164060) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826971) (lf 792726998475997226) (lf 1826971) (lf 1826971)) (node (lf 8389615675) (lf 11946688562) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2617319431) (lf 3358987) (lf 114360618450986) (lf 2617319431)) (node (lf 57727649128487) (lf 810734797835190288) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302181895) (lf 1080956277062467624) (lf 5302181895) (lf 5302181895)) (node (lf 6778560549) (lf 104462731952136) (lf 6778560549) (lf 6778560549))) (node (node (lf 9463480452) (lf 3350935) (lf 129756331606096) (lf 9463480452)) (node (lf 11879637135) (lf 1144052852273938448) (lf 11879637135) (lf 11879637135)) (node (lf 131405666967751) (lf 1008911876090331200) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 8560081960708442816524) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283283) (lf 3195245) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573477) (lf 1144001175226662940) (lf 134702322573477) (lf 134702322573477)) (node (lf 729111) (lf 9372081013107238862932) (lf 729111) (lf 729111)) (node (lf 141303419347153) (lf 6789140490831622602772) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 837756402512576650) (lf 11274616867) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341883) (lf 7379454321087469649950) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 13959323728) (lf 8389369933) (lf 8389369933)) (node (lf 1711436586065756268) (lf 140750240350270) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1122313) (lf 3375385) (lf 130853695766576) (lf 1122313)) (node (lf 92919941079177) (lf 1144006672784883728) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 7600923348458071916596) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 6493893502061884063756) (lf 7449927719) (lf 7449927719))) (node (node (lf 13892706443) (lf 3424585) (lf 8781713133058793504830) (lf 13892706443)) (node (lf 1071953479747289230) (lf 86871619387416) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 44535523123217) (lf 138551351017536) (lf 44535523123217) (lf 44535523123217)) (node (lf 1957999) (lf 129751768203276) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 3219847) (lf 10268893331) (lf 10268893331)) (node (lf 11437512784544570687526) (lf 1008905279020367900) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 2023623) (lf 950356287794053132) (lf 2023623) (lf 2023623)) (node (lf 16846315699) (lf 114359142055956) (lf 16846315699) (lf 16846315699))) (node (node (lf 105014166282391) (lf 13087752250) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356228145) (lf 864777994974527518) (lf 35738356228145) (lf 35738356228145)) (node (lf 12986944728738600517712) (lf 140751650029648) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089087) (lf 96768029491236) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335435) (lf 141304358904033) (lf 8560226089090658467876) (lf 1335435)) (node (lf 417827) (lf 16107724912) (lf 417827) (lf 417827)) (node (lf 1153027620231053472) (lf 9298239963929923944478) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 843811) (lf 792721504474628104) (lf 843811) (lf 843811))) (node (node (lf 110512261243017) (lf 3326245) (lf 114361155321906) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 12885426192) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302231115) (lf 7822320309438543102010) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404841) (lf 140748226920460) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10035389090457605734408) (lf 3424597) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 131954281685160) (lf 8265042148516679974936) (lf 131954281685160) (lf 131954281685160)) (node (lf 1080987069898670280) (lf 15033172044) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114718439) (lf 10738581518) (lf 17114718439) (lf 17114718439))) (node (node (lf 101715631349909) (lf 113260637044752) (lf 101715631349909) (lf 101715631349909)) (node (lf 105565532881064) (lf 954873077803057180) (lf 105565532881064) (lf 105565532881064)) (node (lf 761883) (lf 122606687879206) (lf 761883) (lf 761883)) (node (lf 1103514964915290292) (lf 11141382182) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 134151559610406) (lf 9463472261)) (node (lf 1368103) (lf 92361661317136) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 864783492532666408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 8560036922513145774088) (lf 1597603) (lf 1597603))) (node (node (lf 10403045515) (lf 3506485) (lf 107764890763326) (lf 10403045515)) (node (lf 3288637453) (lf 1080977167783411728) (lf 3288637453) (lf 3288637453)) (node (lf 100344827939109294114947084) (lf 131953878499386) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960523) (lf 1153012773467504652) (lf 7449960523) (lf 7449960523))) (node (node (lf 46732801122323) (lf 3490145) (lf 46732801122323) (lf 46732801122323)) (node (lf 29140480991253) (lf 138548666662936) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 131955220676686) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 129751902421006) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080612379) (lf 109964249595932) (lf 2080612379) (lf 2080612379)) (node (lf 1126004372998078618) (lf 1135023662652096540) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056395) (lf 950360688256548912) (lf 2056395) (lf 2056395)) (node (lf 17114833147) (lf 855785095008075832) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2617434119) (lf 3211535) (lf 17181261866) (lf 2617434119)) (node (lf 31339370061861) (lf 10603446288) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503843527) (lf 8855392010868080934952) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 129751499767816) (lf 15638241445) (lf 15638241445))) (node (node (lf 9463480452) (lf 3473729) (lf 129757942218856) (lf 9463480452)) (node (lf 16040468623) (lf 864774695634042904) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125297862) (lf 7822347334334842257472) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194637) (lf 1153018271025725452) (lf 7584194637) (lf 7584194637))) (node (node (lf 117110136283269) (lf 3309935) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322458773) (lf 900812289282998300) (lf 134702322458773) (lf 134702322458773)) (node (lf 974919) (lf 139653010145376) (lf 974919) (lf 974919)) (node (lf 141303419314353) (lf 8707610881700160389140) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1279072873654468620) (lf 12080930868) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953575611) (lf 92369580261406) (lf 12953575611) (lf 12953575611)) (node (lf 16980386013) (lf 15839518828) (lf 16980386013) (lf 16980386013)) (node (lf 1711436585663037532) (lf 1071971071261786192) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 22541666230281) (lf 3522841) (lf 8707718983484380266544) (lf 22541666230281)) (node (lf 128104984289447) (lf 1080962874132037648) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147913) (lf 12080218164) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 720657313635139596) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892837519) (lf 3391821) (lf 8707908152260916215888) (lf 13892837519)) (node (lf 1450033) (lf 7084306412609045069848) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 1080973869248512072) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324303) (lf 7231979437793722482700) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671546503) (lf 3441021) (lf 10671546503) (lf 10671546503)) (node (lf 11437512784544167936022) (lf 864793387331960860) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1777753) (lf 14161117196) (lf 1777753) (lf 1777753)) (node (lf 64329148440629) (lf 1153025968144105492) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 8191210140627843104910) (lf 954873085252239432) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 175926223028272) (lf 109961766567966) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315920) (lf 720652915320127496) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884494345342271550) (lf 6789203550022498926628) (lf 14093884494345342271550) (lf 14093884494345342271550)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 141304358953199) (lf 101166076067876) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 1597516) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744825) (lf 8265069173412979130398) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345441441) (lf 7674476113383164837896) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 79791760533807327459983364) (lf 3490077) (lf 8707800048277673082928) (lf 79791760533807327459983364)) (node (lf 97318121808009) (lf 927843783054671888) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 116560312827956) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 7674512144379207122956) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854089) (lf 3408207) (lf 8781713156148537688168) (lf 26939175854089)) (node (lf 7583834161) (lf 7822230218754297856024) (lf 7583834161) (lf 7583834161)) (node (lf 62127843418129) (lf 9298113886230101524552) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503584177088541540430) (lf 8560226075896518934540) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10330573011789929414664) (lf 3383707) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362543145) (lf 1135009369000722460) (lf 4362543145) (lf 4362543145)) (node (lf 6510288921) (lf 950373879980359692) (lf 6510288921) (lf 6510288921)) (node (lf 112434676543674628493180980) (lf 1153055654958497812) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1089541) (lf 141304224555201) (lf 8560081975002093977638) (lf 1089541)) (node (lf 1351717) (lf 17046986878) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 8264952085320225423400) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 1044923083607834632) (lf 1876163) (lf 1876163))) (node (node (lf 900812294652502148) (lf 3326247) (lf 104465953177656) (lf 900812294652502148)) (node (lf 10994736881380117200906) (lf 954873077803057168) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1053955576127045770) (lf 1135009369000869946) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789159081) (lf 7231862344203410636812) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10134659219) (lf 3490135) (lf 10134659219) (lf 10134659219)) (node (lf 102816485367955) (lf 7822347312344609701912) (lf 102816485367955) (lf 102816485367955)) (node (lf 131956429430984) (lf 16912449612) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856946257) (lf 93468018163726) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715631349897) (lf 1597456) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638576115755) (lf 123151745384476) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007643) (lf 17181696160) (lf 1007643) (lf 1007643)) (node (lf 1040503) (lf 11409817642) (lf 1040503) (lf 1040503)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 96768432144426) (lf 11074117765)) (node (lf 1384489) (lf 113254932381712) (lf 1384489) (lf 1384489)) (node (lf 1026937276696404162) (lf 105564391079976) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047258181) (lf 8560081958509419560968) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3506487) (lf 134153170223166) (lf 7453250302387237781643)) (node (lf 1351139265060618252) (lf 15033171984) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 61028197556295) (lf 7600959383852160712768) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726059) (lf 8707628891700623392780) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801187861) (lf 3309923) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864341) (lf 900806791724777500) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 9298167936022699835476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074449) (lf 8781713106670514438158) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080595979) (lf 10603487262) (lf 2080595979) (lf 2080595979)) (node (lf 4362592315) (lf 1135039055815114780) (lf 4362592315) (lf 4362592315)) (node (lf 6510321749) (lf 14161477688) (lf 6510321749) (lf 6510321749)) (node (lf 17114816747) (lf 13959954512) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13355786375) (lf 3408145) (lf 8560118009296671146032) (lf 13355786375)) (node (lf 57727112224777) (lf 900812289282998288) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 131952670539816) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 7674728314962298044424) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789811215) (lf 3195205) (lf 17181802604) (lf 43432789811215)) (node (lf 16040583339) (lf 10200776728) (lf 16040583339) (lf 16040583339)) (node (lf 1712209) (lf 8855392024062220468288) (lf 1712209) (lf 1712209)) (node (lf 139104396091621) (lf 8560117989505461846028) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954862087250813060) (lf 3482023) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1098979476296204436) (lf 11274616860) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827033) (lf 139654889193596) (lf 1827033) (lf 1827033)) (node (lf 8892402629997261095088) (lf 6789203541226405904404) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10551960982613777399830) (lf 900822190994817082) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200686117023) (lf 7084387480700872769566) (lf 140200686117023) (lf 140200686117023)) (node (lf 1040479) (lf 2097247) (lf 1040479) (lf 1040479)) (node (lf 141304224653533) (lf 91270471270436) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1335429) (lf 9445881521099733975230) (lf 114360215797796) (lf 1335429)) (node (lf 1008911880453079192) (lf 1008922877850550356) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115288670369) (lf 116558836432926) (lf 106115288670369) (lf 106115288670369)) (node (lf 9445746397716005191840) (lf 6493893499862860808200) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 79791760605869320014209028) (lf 3440927) (lf 8781695110963702595632) (lf 79791760605869320014209028)) (node (lf 128104447385737) (lf 1135009369000722448) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 131953475846196) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282160193960349040712) (lf 792721504743063564) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 44531361882121) (lf 3178833) (lf 44531361882121) (lf 44531361882121)) (node (lf 62125695639569) (lf 9371756720948718764056) (lf 62125695639569) (lf 62125695639569)) (node (lf 62128917192721) (lf 138551887888456) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735783) (lf 1153049057351761932) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10330573028832560971784) (lf 3506559) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953542169) (lf 927847081589604380) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564368537) (lf 140746884276236) (lf 14564368537) (lf 14564368537)) (node (lf 139104664461525) (lf 828752502127525924) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630585349) (lf 1157564759124213952) (lf 8560118003799113007142) (lf 4630585349)) (node (lf 125906229469349) (lf 864774695634010128) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 837761894768394280) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 6493992579054663139336) (lf 1892547) (lf 1892547))) (node (node (lf 2885804043) (lf 3457325) (lf 129754720993336) (lf 2885804043)) (node (lf 1053944578863022218) (lf 1135017065582231568) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928820162629) (lf 8855392020763685584954) (lf 59928820162629) (lf 59928820162629)) (node (lf 1049465172316979368) (lf 6567788564747913576460) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013723795) (lf 3490139) (lf 12013723795) (lf 12013723795)) (node (lf 1089970077883973778) (lf 116558433779736) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1745107) (lf 8855392031758801862734) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 1153018271159943182) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6789122479188201341064) (lf 837759151089598488) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911276715) (lf 139646433067036) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056413) (lf 792724799452741670) (lf 2056413) (lf 2056413)) (node (lf 139654554599654) (lf 1044931881311469616) (lf 139654554599654) (lf 139654554599654)))) (node (node (node (lf 13221798021) (lf 3227913) (lf 8560118005998136262698) (lf 13221798021)) (node (lf 57727112241189) (lf 138546786828304) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026937276495052932) (lf 7600959370658021179432) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693605) (lf 101164197019656) (lf 7315693605) (lf 7315693605))) (node (node (lf 5167521805) (lf 3506491) (lf 129755526299716) (lf 5167521805)) (node (lf 11879669903) (lf 1144046255204073488) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929465358) (lf 9298059838636526469184) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 7010555458514021908492) (lf 16846250155) (lf 16846250155))) (node (node (lf 83418980840616371454885892) (lf 3228009) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973740197) (lf 1080950779503951900) (lf 101716973740197) (lf 101716973740197)) (node (lf 729171) (lf 9372026969911710318676) (lf 729171) (lf 729171)) (node (lf 141303419347177) (lf 1098966279941685268) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12550660251) (lf 837761900606865448) (lf 12550660251) (lf 12550660251)) (node (lf 8523358271) (lf 1144052852273938460) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 14966833214) (lf 6241820749) (lf 6241820749)) (node (lf 9372081034555501134010) (lf 16375873652) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 11208417415) (lf 3178773) (lf 114361021104176) (lf 11208417415)) (node (lf 57728185999369) (lf 1008898681950502928) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877828) (lf 102266661453876) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 8781713103371979554824) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961593097067773902854) (lf 3342661) (lf 1153035866567475262) (lf 9961593097067773902854)) (node (lf 16040386703) (lf 711652309108768792) (lf 16040386703) (lf 16040386703)) (node (lf 44535523155985) (lf 9371954901322555981888) (lf 44535523155985) (lf 44535523155985)) (node (lf 138554573168874) (lf 107761535320076) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 188435) (lf 3252619) (lf 188435) (lf 188435)) (node (lf 7986421799) (lf 864790088797028380) (lf 7986421799) (lf 7986421799)) (node (lf 1728711) (lf 950340894631034892) (lf 1728711) (lf 1728711)) (node (lf 16846332147) (lf 9002839851673342902292) (lf 16846332147) (lf 16846332147))) (node (node (lf 88521357615247) (lf 12482723875) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325151) (lf 9297996769550045495326) (lf 17114325151) (lf 17114325151)) (node (lf 2089183) (lf 1062965523690389572) (lf 2089183) (lf 2089183)) (node (lf 1153060609606910172) (lf 93469494558756) (lf 1153060609606910172) (lf 1153060609606910172))))) (node (node (node (node (lf 1335431) (lf 141304359002353) (lf 134151425392676) (lf 1335431)) (node (lf 303139) (lf 15033720928) (lf 303139) (lf 303139)) (node (lf 869299194036617376) (lf 123155906297886) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 876645) (lf 81372987424776) (lf 876645) (lf 876645))) (node (node (lf 92919001325701) (lf 3178789) (lf 101167015591986) (lf 92919001325701)) (node (lf 128105521160329) (lf 927847081589604368) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769480) (lf 105565599039546) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282160193960348811304) (lf 936836692819181580) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10035389073414974177288) (lf 3342673) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16174686377) (lf 7822284261949826400280) (lf 16174686377) (lf 16174686377)) (node (lf 132505178595529) (lf 13825065036) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114734831) (lf 1153055654421626892) (lf 17114734831) (lf 17114734831))) (node (node (lf 101715631349911) (lf 98966985670672) (lf 101715631349911) (lf 101715631349911)) (node (lf 101716973658265) (lf 1135012667535654940) (lf 101716973658265) (lf 101716973658265)) (node (lf 1008925627771322520) (lf 950356288330924052) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1135041812513980628) (lf 140748495519780) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2483200005) (lf 3162371) (lf 127554489745446) (lf 2483200005)) (node (lf 1026913085091496068) (lf 1080947480969019408) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 42336097181701) (lf 102265856147496) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925283) (lf 6494001586253917896712) (lf 1925283) (lf 1925283))) (node (node (lf 10403029131) (lf 3195187) (lf 7231979461982978293816) (lf 10403029131)) (node (lf 2885984269) (lf 622608) (lf 2885984269) (lf 2885984269)) (node (lf 100344827939109294114947140) (lf 123157785346106) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 7674593209172499939340) (lf 7449976939) (lf 7449976939))) (node (node (lf 15944596496403) (lf 3408225) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339638579237) (lf 9371954879332323426328) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 8855446074954330406990) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 107761669537806) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7969822190145161576584) (lf 13087473688) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001260109995) (lf 1144027563506122780) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728715) (lf 14161362986) (lf 1728715) (lf 1728715)) (node (lf 8523833459) (lf 855781796473192498) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1543626759) (lf 3195149) (lf 127554758180906) (lf 1543626759)) (node (lf 31338833174537) (lf 864777994168942608) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893181639) (lf 11274911784) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 107761266884616) (lf 15906709733) (lf 15906709733))) (node (node (lf 9463480452) (lf 3375425) (lf 130855843250256) (lf 9463480452)) (node (lf 16040468647) (lf 756688302966538264) (lf 16040468647) (lf 16040468647)) (node (lf 131405666967695) (lf 1080969471202000960) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389501035) (lf 8707655913298387664908) (lf 8389501035) (lf 8389501035))) (node (node (lf 99516071190661) (lf 3211631) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573461) (lf 810740295393411100) (lf 134702322573461) (lf 134702322573461)) (node (lf 680007) (lf 131956428636256) (lf 680007) (lf 680007)) (node (lf 141303419347121) (lf 90169885884436) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1279038238836817932) (lf 11274838056) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823216705567) (lf 7600815249972386922526) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241755165) (lf 14161674320) (lf 6241755165) (lf 6241755165)) (node (lf 1711436586065756252) (lf 936856485370658884) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 13745036271623) (lf 3408153) (lf 134152230699056) (lf 13745036271623)) (node (lf 128104447402149) (lf 837768490630152208) (lf 128104447402149) (lf 128104447402149)) (node (lf 110514274869385) (lf 105565196386356) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 78074720927756) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671480967) (lf 3162443) (lf 1153035866970128452) (lf 10671480967)) (node (lf 1071961176731369614) (lf 9297870665461944008728) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62128917192783) (lf 139650862661696) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574827) (lf 130851279847436) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671562903) (lf 3375485) (lf 10671562903) (lf 10671562903)) (node (lf 11437512784544570687510) (lf 12080021532) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1630359) (lf 950357387305697292) (lf 1630359) (lf 1630359)) (node (lf 9224480056519836713138) (lf 129752305074196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 105014166282383) (lf 12886237248) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441187619047669808) (lf 105563719991326) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 1099008065611399276) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902529118) (lf 7674638258362913259556) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1597579) (lf 141304358904001) (lf 93469628776486) (lf 1597579)) (node (lf 1351843) (lf 1135039058432458864) (lf 1351843) (lf 1351843)) (node (lf 9445602264933327044768) (lf 138549069316126) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 106994141370981130044981282) (lf 10738532360) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 756688309476966532) (lf 3162407) (lf 129754318340146) (lf 756688309476966532)) (node (lf 8560118005452542083208) (lf 1135012667535654928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302214667) (lf 109963645616186) (lf 5302214667) (lf 5302214667)) (node (lf 128108608430249) (lf 6272631652368769122316) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1204243) (lf 3490133) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 109961363914776) (lf 1466419) (lf 1466419)) (node (lf 123159329751240) (lf 1135030259721961548) (lf 123159329751240) (lf 123159329751240)) (node (lf 17114718415) (lf 140748226936846) (lf 17114718415) (lf 17114718415))) (node (node (lf 119307817394325) (lf 131952334995472) (lf 119307817394325) (lf 119307817394325)) (node (lf 105565532881048) (lf 13422362652) (lf 105565532881048) (lf 105565532881048)) (node (lf 680011) (lf 122606956314666) (lf 680011) (lf 680011)) (node (lf 9298262528114529304756) (lf 936839992696242214) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 10000343173) (lf 3260675) (lf 17181229094) (lf 10000343173)) (node (lf 10847144904496058220550) (lf 102258473926672) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681115943859833552900) (lf 7600923341861002149928) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 8707610875103090622472) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3522869) (lf 114361960628286) (lf 11476787339)) (node (lf 7315267621) (lf 13825064976) (lf 7315267621) (lf 7315267621)) (node (lf 100344827939107644646129676) (lf 9298239979323086733370) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960491) (lf 6494019602851450667020) (lf 7449960491) (lf 7449960491))) (node (node (lf 15944596496389) (lf 3514795) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987412517) (lf 139648178307096) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 138552290541646) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363565) (lf 130851414065166) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1946378259) (lf 116559171977244) (lf 1946378259) (lf 1946378259)) (node (lf 1126004372998013082) (lf 1144030862041055260) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1663131) (lf 14161412144) (lf 1663131) (lf 1663131)) (node (lf 16980599027) (lf 1044936279357980728) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4765048839) (lf 3244303) (lf 97868346441776) (lf 4765048839)) (node (lf 26940786647049) (lf 1134993975837704208) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893165191) (lf 116559507521576) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 134149546344456) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155204) (lf 3506497) (lf 130857453863016) (lf 1155204)) (node (lf 12819194023) (lf 900803493189877784) (lf 12819194023) (lf 12819194023)) (node (lf 8191291231262545068174) (lf 8265069192104676802624) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389501029) (lf 97865930522636) (lf 8389501029) (lf 8389501029))) (node (node (lf 810731505810817156) (lf 3342703) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 828761849185206420) (lf 92364077334556) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 581655) (lf 9372081019704308629600) (lf 581655) (lf 581655)) (node (lf 132506789224625) (lf 93468420816916) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10478164980977407000588) (lf 12080144436) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691405471) (lf 7600869293167915466782) (lf 106115691405471) (lf 106115691405471)) (node (lf 16980353237) (lf 15973638254) (lf 16980353237) (lf 16980353237)) (node (lf 141304224768245) (lf 1071984265401319528) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 40133852274697) (lf 3375389) (lf 8781505959779352690736) (lf 40133852274697)) (node (lf 101716168335497) (lf 12080021520) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035269) (lf 1135006070465986612) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 6051198665889813790732) (lf 15638257831) (lf 15638257831))) (node (node (lf 927828394254614662) (lf 3457357) (lf 8781695128555888640080) (lf 927828394254614662)) (node (lf 4362477609) (lf 7379454317788934766616) (lf 4362477609) (lf 4362477609)) (node (lf 62127843418185) (lf 13422395464) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438291535) (lf 8707718963693170966540) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 711652314142883974) (lf 3473789) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1515577) (lf 954865381221548060) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 14966423564) (lf 6510288981) (lf 6510288981)) (node (lf 68727329300565) (lf 1153029266679037972) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 8191210140627843072142) (lf 13423370312) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1441187619047669808) (lf 1080950779504328734) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709890896033) (lf 6124949611188743929864) (lf 123709890896033) (lf 123709890896033)) (node (lf 115457101795695841518534718) (lf 97867541135396) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 1106053) (lf 141304358953151) (lf 8560118002699601379364) (lf 1106053)) (node (lf 123708011454617) (lf 138551552344140) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691323553) (lf 113260301500446) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345375905) (lf 8559919828922833928200) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 79791760605864921497911300) (lf 3522845) (lf 8781587024572645507120) (lf 79791760605864921497911300)) (node (lf 128104984289445) (lf 1008908577555300368) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668971721) (lf 9298113875234985246772) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 8707529812508821061644) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361898505) (lf 3440975) (lf 1153051262549065832) (lf 44531361898505)) (node (lf 7583703057) (lf 8264952076524132401176) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192777) (lf 9371900862525073948744) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735787) (lf 8707800028486463782924) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10330573028832560988180) (lf 3408255) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543129) (lf 1144016568389681180) (lf 4362543129) (lf 4362543129)) (node (lf 5973286937) (lf 1062926485121818636) (lf 5973286937) (lf 5973286937)) (node (lf 139104664576213) (lf 747687708834709540) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 872488965) (lf 141303419248833) (lf 8707655927592038826022) (lf 872488965)) (node (lf 3557105701) (lf 17047249022) (lf 3557105701) (lf 3557105701)) (node (lf 614467) (lf 8855247895680004816936) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 1071944681372106760) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 3195179) (lf 107764488110136) (lf 1006739467)) (node (lf 12550758539) (lf 1008916274136809488) (lf 12550758539) (lf 12550758539)) (node (lf 59928820162635) (lf 7822347331036307374138) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080992019110461640) (lf 8707601870102859120652) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403094675) (lf 3539287) (lf 10403094675) (lf 10403094675)) (node (lf 133603213615283) (lf 113259898847256) (lf 133603213615283) (lf 133603213615283)) (node (lf 696403) (lf 17046683724) (lf 696403) (lf 696403)) (node (lf 62129856946225) (lf 96766553096206) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 119307817394313) (lf 138551552344080) (lf 119307817394313) (lf 119307817394313)) (node (lf 11585104751532957909018) (lf 131948912148508) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608356753915930) (lf 792723699941113892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 974951) (lf 11812470832) (lf 974951) (lf 974951)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 97867943788586) (lf 13221601413)) (node (lf 26940786663461) (lf 123151744991248) (lf 26940786663461) (lf 26940786663461)) (node (lf 954873085387358340) (lf 9298023796645367906344) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047258149) (lf 8707655911099364409352) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3359035) (lf 17181425726) (lf 1155085)) (node (lf 1351139265060569100) (lf 1144037459110920208) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 61028197523471) (lf 7822320312737077985344) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846282987) (lf 1153014972490792972) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801122309) (lf 3342691) (lf 46732801122309) (lf 46732801122309)) (node (lf 64324987297813) (lf 86866519113756) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 9371954912317672259668) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363537) (lf 10738630676) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3959676955) (lf 10940039198) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244511) (lf 1144046255204073500) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 1062965522885083192) (lf 6510321741) (lf 6510321741)) (node (lf 17114816699) (lf 15570567272) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 10134610055) (lf 3457297) (lf 8781478938181588418608) (lf 10134610055)) (node (lf 31339370061833) (lf 92364077334544) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120437257) (lf 138549740404776) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 1153029265873731592) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961376916589078724614) (lf 3227973) (lf 17181818990) (lf 9961376916589078724614)) (node (lf 16040419471) (lf 1134990677302804504) (lf 16040419471) (lf 16040419471)) (node (lf 44535523156041) (lf 116561118134336) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135039063399416036) (lf 8707691942095406694412) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1237015) (lf 3506545) (lf 1237015) (lf 1237015)) (node (lf 4228325427) (lf 1134999473395925020) (lf 4228325427) (lf 4228325427)) (node (lf 1777863) (lf 630578720192692232) (lf 1777863) (lf 1777863)) (node (lf 9445818464107209818288) (lf 97866467393556) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10551960982613777399822) (lf 102265520750650) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819325087) (lf 7822257243650597011486) (lf 12819325087) (lf 12819325087)) (node (lf 778271) (lf 2097375) (lf 778271) (lf 778271)) (node (lf 9445872513900345131228) (lf 7674593222366639472676) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1597573) (lf 9445881521099197104318) (lf 127554355527716) (lf 1597573)) (node (lf 123158188531870) (lf 14228676692) (lf 123158188531870) (lf 123158188531870)) (node (lf 141300197695665) (lf 9298113863140357341214) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005126304) (lf 78074452492296) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 92919001325703) (lf 3473695) (lf 1153049059767681072) (lf 92919001325703)) (node (lf 101716705222793) (lf 1144016568389681168) (lf 101716705222793) (lf 101716705222793)) (node (lf 7969930299079227113608) (lf 9298239976024551850036) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282160193960349040680) (lf 828750301762093068) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 44533509398541) (lf 3211601) (lf 44533509398541) (lf 44533509398541)) (node (lf 62126769446929) (lf 7822257240352062128152) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901283135817486237712) (lf 139651399532616) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192058063) (lf 9003074034455920082956) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 88520954929301) (lf 3539327) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737953443865) (lf 954868679756480540) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272265) (lf 140751649472524) (lf 15101272265) (lf 15101272265)) (node (lf 139104664461493) (lf 11007164452) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1409392645) (lf 9482770506746634698944) (lf 8707691956389057855526) (lf 1409392645)) (node (lf 125906229436549) (lf 83567984181264) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 7822257249148155150376) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 90169080578056) (lf 1892515) (lf 1892515))) (node (node (lf 5033287691) (lf 3178801) (lf 130854232637496) (lf 5033287691)) (node (lf 3288686629) (lf 113254932774928) (lf 3288686629) (lf 3288686629)) (node (lf 44535388872717) (lf 116560715481146) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110232232) (lf 6789149493632830849036) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12013756563) (lf 3539291) (lf 12013756563) (lf 12013756563)) (node (lf 8929061900174174208146) (lf 9298113859841822457880) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728707) (lf 116562057658446) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 101164599672846) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7969714099905612644488) (lf 10200834072) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911211163) (lf 1008919572671741980) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810587) (lf 14161330214) (lf 1810587) (lf 1810587)) (node (lf 2056315) (lf 1062946279820984368) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7231862348606289805445) (lf 3293449) (lf 104465013653546) (lf 7231862348606289805445)) (node (lf 31339370061863) (lf 139646432673808) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630279) (lf 7822320299542938452008) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 7010591485112017682440) (lf 7852564549) (lf 7852564549))) (node (node (lf 5167620109) (lf 3522875) (lf 17181474884) (lf 5167620109)) (node (lf 16040468651) (lf 16912449552) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644900102929432590) (lf 9371846814931498893376) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 7231916387398939181068) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516071190675) (lf 3309929) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025331) (lf 10603446300) (lf 134702591025331) (lf 134702591025331)) (node (lf 729159) (lf 138552693194836) (lf 729159) (lf 729159)) (node (lf 132507057856721) (lf 140748226986004) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12550627475) (lf 878304193193394216) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956063) (lf 6641584558137745408030) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369941) (lf 13154017348) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 2097312) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13356032135) (lf 3277077) (lf 127555160834096) (lf 13356032135)) (node (lf 97318121824421) (lf 1080956277062172688) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135164195684672269221896) (lf 9297996781644673400884) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986864231) (lf 1153051256106614792) (lf 7986864231) (lf 7986864231))) (node (node (lf 10671480971) (lf 3375433) (lf 8707908142365311565886) (lf 10671480971)) (node (lf 855780697633505422) (lf 7822131139562495524888) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53331750412361) (lf 131954281152576) (lf 53331750412361) (lf 53331750412361)) (node (lf 138554371817700) (lf 114358605185036) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 253975) (lf 3449251) (lf 253975) (lf 253975)) (node (lf 4228276263) (lf 900818886352863260) (lf 4228276263) (lf 4228276263)) (node (lf 2023635) (lf 87970326142988) (lf 2023635) (lf 2023635)) (node (lf 16443662515) (lf 1153022669609173012) (lf 16443662515) (lf 16443662515))) (node (node (lf 105014166282395) (lf 12483584058) (lf 105014166282395) (lf 105014166282395)) (node (lf 1144019871287689374) (lf 9371783745845017919518) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1826975) (lf 140751649931332) (lf 1826975) (lf 1826975)) (node (lf 1139548161054703836) (lf 8560054952304818077732) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1597575) (lf 141304359002337) (lf 17181212708) (lf 1597575)) (node (lf 319523) (lf 15033983072) (lf 319523) (lf 319523)) (node (lf 1153027620231119024) (lf 9371954882630858309662) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 876647) (lf 1153002877594271752) (lf 876647) (lf 876647))) (node (node (lf 110511187370117) (lf 3195173) (lf 9002839868166017318962) (lf 110511187370117)) (node (lf 6789194545579406164104) (lf 1008911876090232848) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443753096) (lf 9298023806540972556346) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282160193960214593576) (lf 1062937482385784844) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10035389090457605750796) (lf 3375445) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16174817457) (lf 105563317338136) (lf 16174817457) (lf 16174817457)) (node (lf 132506252353743) (lf 14227767372) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194319) (lf 8707529813608332689422) (lf 16175194319) (lf 16175194319))) (node (node (lf 101715094462601) (lf 102265520603152) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288604825) (lf 1144019866924613660) (lf 106115288604825) (lf 106115288604825)) (node (lf 761931) (lf 14161182740) (lf 761931) (lf 761931)) (node (lf 1135041812513980596) (lf 792724804620124198) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4630683653) (lf 3195139) (lf 129753513033766) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 10200743952) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734143692805) (lf 9297996775047603634216) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990851) (lf 6789149491433807593480) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3375413) (lf 7674701319752812838968) (lf 11476770955)) (node (lf 7315218469) (lf 138546787221520) (lf 7315218469) (lf 7315218469)) (node (lf 100344237589254090412032012) (lf 9298167921729048674362) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742795) (lf 8560036924712169029644) (lf 7315742795) (lf 7315742795))) (node (node (lf 29138736029715) (lf 3440993) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339638579221) (lf 131951596797976) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 123159127523406) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510795824) (lf 114358739402766) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7969822190145161560200) (lf 92369915805724) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 855786745484361882) (lf 1080980466318344220) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056403) (lf 14966669354) (lf 2056403) (lf 2056403)) (node (lf 8523833451) (lf 936846589766008882) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 2617368583) (lf 3244301) (lf 129753781469226) (lf 2617368583)) (node (lf 57728185999399) (lf 1008893184392282128) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503794375) (lf 8855364989270316662824) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 114358336749576) (lf 16443580645) (lf 16443580645))) (node (node (lf 9463480452) (lf 3408193) (lf 134154378182736) (lf 9463480452)) (node (lf 12819243151) (lf 810731499300290584) (lf 12819243151) (lf 12819243151)) (node (lf 113813078204559) (lf 12885524544) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930637) (lf 8781442889593360089100) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108257235077) (lf 3244399) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973625493) (lf 837761893560287260) (lf 101716973625493) (lf 101716973625493)) (node (lf 679959) (lf 9298240000213807661152) (lf 679959) (lf 679959)) (node (lf 132507057660081) (lf 7231862348601457147924) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10478164980977407000588) (lf 13087604776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523341855) (lf 7822176178857304195102) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 15570985064) (lf 8389369885) (lf 8389369885)) (node (lf 1711436586065690716) (lf 1071964474192019524) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 40134925950983) (lf 3424537) (lf 17181311024) (lf 40134925950983)) (node (lf 101716705222823) (lf 98961147199504) (lf 101716705222823) (lf 101716705222823)) (node (lf 128107132035271) (lf 109963242962996) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 7674485122781442850828) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124955783) (lf 3195211) (lf 8781713136357328388164) (lf 113810124955783)) (node (lf 1071961176731336846) (lf 6641584554839210524696) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750412305) (lf 927851479636213832) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826572574823) (lf 134149814779916) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10268893319) (lf 3391869) (lf 10268893319) (lf 10268893319)) (node (lf 11437512781245633052694) (lf 1135006070465789980) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 2023575) (lf 950360685840629772) (lf 2023575) (lf 2023575)) (node (lf 2007157) (lf 134150351650836) (lf 2007157) (lf 2007157))) (node (node (lf 8191075032088930599054) (lf 13087801408) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1441187619047669808) (lf 9298023791147809767454) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348696) (lf 140753327775852) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544902398014) (lf 8560081973902582349860) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1335443) (lf 141304358772929) (lf 6789194543922755797030) (lf 1335443)) (node (lf 1368227) (lf 1135039060579942512) (lf 1368227) (lf 1368227)) (node (lf 1153027619828400288) (lf 139648580960286) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1892581) (lf 855771899257929736) (lf 1892581) (lf 1892581))) (node (node (lf 900803497552822404) (lf 3211559) (lf 134152364916786) (lf 900803497552822404)) (node (lf 8560118009301034123400) (lf 1144019866924613648) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99740291179273090748661770) (lf 1008908577555447866) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789388489) (lf 6493992581253686394892) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3422724115) (lf 3539285) (lf 3422724115) (lf 3422724115)) (node (lf 3959857203) (lf 1080947480969445400) (lf 3959857203) (lf 3959857203)) (node (lf 131955422773448) (lf 1144037459110920268) (lf 131955422773448) (lf 131955422773448)) (node (lf 9372026984762366017742) (lf 90169483231246) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 101715094446217) (lf 286736) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716906541208) (lf 1135017065582231580) (lf 101716906541208) (lf 101716906541208)) (node (lf 679963) (lf 122607895838776) (lf 679963) (lf 679963)) (node (lf 1135041811574325428) (lf 1044926383753330726) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 11074084997) (lf 3293443) (lf 8707745999584586399782) (lf 11074084997)) (node (lf 11342766215) (lf 105557411463184) (lf 11342766215) (lf 11342766215)) (node (lf 125908377215173) (lf 7822284270745919422504) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 93467615510536) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3359031) (lf 127556100358206) (lf 13624270987)) (node (lf 7315267597) (lf 1135020364117164048) (lf 7315267597) (lf 7315267597)) (node (lf 100344827939109294114897932) (lf 138550948364346) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 6567806579146423091212) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004497941) (lf 3539297) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987412501) (lf 810734797835190300) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206597) (lf 139651802185806) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107217) (lf 17181032462) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1946378251) (lf 116561319460892) (lf 1946378251) (lf 1946378251)) (node (lf 1126002723126591642) (lf 15033171996) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056347) (lf 14966718512) (lf 2056347) (lf 2056347)) (node (lf 16980599019) (lf 140749837697080) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 9597689991) (lf 3293455) (lf 7010564485504485965872) (lf 9597689991)) (node (lf 57727649128485) (lf 810740295393411088) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486430125394151096454) (lf 123156577386536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 17180983304) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3522881) (lf 17181769832) (lf 1171471)) (node (lf 11476983951) (lf 83567984214040) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125297806) (lf 113262583201856) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389501005) (lf 8707664920497642422284) (lf 8389501005) (lf 8389501005))) (node (node (lf 954846693886673028) (lf 3375473) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1098979476296319140) (lf 927833887449874460) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 974871) (lf 138554572243056) (lf 974871) (lf 974871)) (node (lf 141303419117745) (lf 96766955749396) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1279072873654419468) (lf 13087703092) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 140200686117051) (lf 7822230222052832739358) (lf 140200686117051) (lf 140200686117051)) (node (lf 138553499295956) (lf 16376291444) (lf 138553499295956) (lf 138553499295956)) (node (lf 141304224768237) (lf 140753058922600) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 40134926016521) (lf 3391773) (lf 8707746005082144538672) (lf 40134926016521)) (node (lf 128105521160359) (lf 1135006070465789968) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455598217) (lf 113261777895476) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 6493920523659648335884) (lf 16577847527) (lf 16577847527))) (node (node (lf 9346855575561) (lf 3490125) (lf 8781713142954398154832) (lf 9346855575561)) (node (lf 3288670225) (lf 756688305382555672) (lf 3288670225) (lf 3288670225)) (node (lf 44535388905489) (lf 8265069196502723313736) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503584177088541573222) (lf 1153025967607234572) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1253401) (lf 3506557) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 1008908577555300380) (lf 4362543157) (lf 4362543157)) (node (lf 5973385289) (lf 882782498349154316) (lf 5973385289) (lf 5973385289)) (node (lf 68727329169461) (lf 8707800032884510294036) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8191210140077751713934) (lf 1135017070347386952) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926222979120) (lf 10603823134) (lf 175926222979120) (lf 175926222979120)) (node (lf 141302345474209) (lf 6493884492663606050824) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358985975) (lf 8560090981101837107236) (lf 141304358985975) (lf 141304358985975)))))))
set_option maxRecDepth 524288 in
private def p38644 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49fe2f7927ea4db1ec49369116a4ff0f74895527d930a260c90552058b964812918c8d511ba261449e8889127648c40f251af8a5a46ba93dd20502d224fc0f2889391c2224a93cc5bf0fd549de1ba88c392de230a93ac5cb0b0a4814939c18724e324dc937c96f10ed49b6899920692ef25e44bb87d6a4d7176c934c7c10fd5499e2b08873130a2482932c8d511ba261449e8889127607942cd85f6a4030f34900920aa39f473c4c1526391aa0fda930c5ef07ce44aa92fc5ef24bb0f9c8e1525b8bda0f940fc85bf1019487e90f8888a4b31f143e1863ca4af006406d52558a621f0c3ba5253930a222489652518bda1f1c1f58812a49f14b42a3524d8b92178446a893312ea0fec2fc87330fad492e2968542a49324f449d524782520ca2922c16b030d490e0e081d8a483076491fd1d710e948f60dd81692392079289bd137030d48ee0b491f8814b17b41f687151021028e0518007014948e62f683ed101948de2ed87eaa46b22244c2923391aa0fea918c5530bed48be0cd90b2a45b0c7c850522b8e321c6c31e52298e2a202a8efc52723bd224618f8891036e24f446652278f661f52912c31f2131488e18f8fb28e1b1c1c386863ca443178488e8933130a222488b521d8bca487290fc9851265478e2f291e2a43b17dc499898523c722244c191e2a437175c8f551e58bae479290cc31f036d479e2c0852723cd485e88e921587f224ec49e88dca42724cc908c9851305483e07f81d6a41b1ec4905c5e50f4a0f343fb5209839a17bc89583bb02f20cb2903c5e50f4a0f5c3fb51e5879e4792902c5850bed480e3fb92019306261446a83f8a3ff071c3d985e702de0c7c1e883a7119225e444581e4a3d71e941e691eaa3fb115424a51fb92f225da8fcc5e7078e071c0f251f792f6246c29e51f5926a44728f9c0cb00fa37ea478c97911e147c63ea91efa29e447248dc96f123547b6293857d0a7a456488e51eb8bca1ec48e687f723d325dc4bc8986a3cf14f40c38919923225e443a51e58bca1ec48e6897712f2222c4c391e383ca157c3fb51e187d220328efc53d123625bc44081d8a3bb1f542fb914fa29e25da8edc7770fa9476649e8890a3af25e443f51d580e604628e9c3cb225a0fe48e8c889239f261446a51cd8f621f528e5c1bb225a47260ec91c7911247164c2887ca38705d489546f18bd21bc28e0c1cb03f146fe043889d913a25c442446858d0a1a0c2bc406f843e1a1403751bd8086036a43cc93d10f146ee2ba848ea373195437551b78d8a02dc15651b58182170206ec65d0fd5036606c800901b946ce3a886550cfa09ec3545185844646128d8c6630f2d1ac62b385690d6146160948355230946be2ec8546a35b108c259843ca357088c1a7876f065923ae49888ea912b251c44a51a988b2008a8d3c4230a6e10ea886c2232219469632a86a880df01bc121494d916225b44a651a38d7e1ba28d0c1d1039e008a8cfc3db076d467626080fc90ab25cc42a4835906a00128cdc1cf077520de41b8004a333198437451978e561a3a8c9d193062125ae211864f0a6e10f243dc58b0a8d211e0c5884710f52106420896a8fd31fa42d687f080d701ac2bc444d885211328bfc21d22fd45f610e917c928f25c444e48a18cee1aa241dc83b1141211630e8845128d465636086c30b81464e44e8971115d46463b78796a31f08743b786650472002c196518d913e229e4b988a6a3171d54374518988520134333844890e310a40268667089521064208870a30f1b1437548b592e622d242bc85711cf25b447351858ede0cba8c1c21d009a199c11a51818d9e030c156517f8cca1dbc197800b047145f6194832b0016188c11c46f18bb2162430546ed8dda1884378517b930a22228bcc6770d4d45de32f87e6a2e7306456480e51a7545be3b783530f352a8e551917322de13f42738aba954745dc8b78aa909d62a8a8bbd17719f613b468051778a0a13e467b517594fa2b043bf8acea2e7142c27f84f31a2545c653e8b0900fa31da8b7caaf156613c4550516d80a619b411e516b853e0a5c32d86a6a2d3030c2e051678ede195c3ca46b18bd21814301880b0b76136a357c6b10c3e1aba719c253048e38ca8b2c5eb2289120605b80d288e712042398578a2c71b2438f51618f961f2431e515fa25e07fc24bc1cb0045124624b85670921201e40388308d931b2436385c0a2bb164c0d9515b8b2606d28acc9350d2f25e448c46958d2e184c34a51578ba214ec0eb9155923625bc44051538b96075c2fa915190fe453e4bc8934a29b126c25b514b8946138a8a4c39502b206ca2acc55f0ab21fda8a3c5e90a26451622a84e0a28711542f4851309b945063e3880ea27f1f043f7513d85ce0ef289dce351c82095c7225139831644de444898510e544d63fb9133912224f44c641b783820e9a0d6c1b70ad606b21dcc8e512e6243a1dbc3b90b7e0eda898c66b0d7a1c02897c179039207fa896c5e703764482895c1cd03f144a61bf83c5063e0dd2893c16b02860622892c31f0695448e4ef89db0c7944861e59116a23f1ca439290daa23b17842be85c50bed428e1e2831f2145446688c911b870e0e0c63a5119962e0dfc584511782de079288ac5c70a0612da889c5e10a1a16142fd51118b8e178428185f38b0a17ca887c0b501721702886c1290659) (ReplayFast.packedGroup 6 0x24964b98924908725cc421483792e620da472c97311c9225e4b98896925725cc4a948fd92ca23f2456c9651159219e4b2886690d725bc43548b992de22e247ac97911e923ee4bc88fa915725e445548f7930a23da091c985024502c64c280b0918f261446348d391a62572494c8d312a12456469891491db234c47649139262244a42fc93110bd213e498884e90df2564437461d92e2187224fc971093d20d64b8883490b325c442c461d92821872493c9450c3924964a1861c8b4f24bc2d34923925a169a47bc9290b4d23d649585a68ac3249c2b0486b92461582429c9250ac1127e47a849e908723dc24f412390d6048a058c853016100164218004907b20f400248399072001296fc7b9038e4b7a9b8c16f03cb179c0f2536f8b0a17d62f085f4a6db0064197536b82ea07e23fdc5e50ff544862f39120a5d7177497553338a2a4cca978c7bb25e147062f791c0a48f088c92352938bda4a4a94ac5e9252925ae01b896aa2df19948b7517f86a645fa8c7c353231d45062f69140a29717ac8a54239843a08e211bc21d046d11162148444889710a422547758a621dd2098c533026108ce10e8232846b087411a4231843a08c2121c21f0485183e2f4860e8c1b17a4306460b8bd2182a304c5e90c11152e296854a8a8b14b42a245498a5a1522252c42d0949111e2148446889310a422444dd8bd61372308c5e90c21117e215845e855b088415644df8bd6137a26dc5eb09b513862f584e089c717ac27148138bda204a405c5ed1015203e2f6880e865f088c197433184460cc2196c22306590ca611183288657088c19541fd8bde07f20fbc5ef03ed07e62f781f883f717bc0fd480d8bda2032408c5ed102149563d49254a36f08848db518184424602897c5ef225d07fe2f781fea6d3078c2d184caa6cf05ac2f9c5850bc2062c93885f2908f211c49f5365807602729b1c62b0d514bae296878d25d54d863c687870e194d7e37192ba8fe31b943c787f0a6bb0d141a39004a5a3232444551f78efe47da444c889130a4b42976c5e107124bb29adc5d724854d2e3bf934aa6b306ec936535792fe23fe49e88fea3ef149c2eb91f6a6ab240c4bf48f188a2453423788f111f54d4e0dd81d8a6a3196c355534f8f62175c3ea51dd8bc247728fbc7d5028a47da8f0c5ed0f8e4782902c5e124094d36248848f0cae19ec354534b8bae477a9a4c175225517de2f085f6a68f49040c151c38bd2080c8e153458bce05a40f253438ba2050492151e3843a478a9a0c133249d0fde8e783f6a67f1efc3de863ca67b16bc2df87ee91e725bc479533ba4e2060a99bc6e5266d4ce649f9243110f238444353038bb64c0a99bc6e30c794cd60dd9116a6671c5c8a253098f764c22914c8150f7648a2998c7bb07da4bc2997c5e90bb6208430652918bd24a42992c5ed0e2a4c92914c5ed2451260e2f09205126626144c193298f7217941e99328a65b172c3dc932b83820f5490ed21d0aa6154489a53298f4a1fda993c7b907a648622a3c58d0a8d4c961f6880ea64717bc2d783ed03f123be0c688eea28b17bc07d91448a77149c29d53218bde176c2c882030c194ba62818f088a87150c21f86ea90ef4ba443b531f8bd20824306531d8ba24c6e0a091e6a633475c46b53178d7e4aea96bc5d525ad4c561e5930ca62708741af5311828a0762983c35f260e0d828efc14523bd20fe0028931107d4c3e1c283fca6171f04985530d8b9606ec93dc5e724f5151e3c88546a4a7494c499530b87d24bc288bc5e707ae445a43fc93512f221fc0ed530987864bc2983c04904694c168eb8864a5d325bc974491d8baa4bba481c93d123921a64708868831b26144814183831a154c0c1530390424ac292ec5e904064972978c5ed25e14c062d2859903b14bfe1ba92fd867e076297dc18725f349bc46c52f789ee172c2f0849b25ea218c433898512ca240c49c84cb0a9e17d297ac0cb09da045a979c04701a54bc640a8715101d258e4b28962a5df032c0ef52ed82d649d2975c43f0a854ba646c83fe90f714b42ee879110f522fe45f898524c54a862c092a08a8f14b42ee8546a2774094136913a927724ec49e88dd07fd4b9e0a081d8a5cb14b42a351d1878e05a41fc91d123f14b8e8fd88d6a5c348fc0c352df87aa44d62f29134a407179490152dd82b6054c01152db83824a1a96cc5dd0fdd4b5e06581d6a5ab208c18b8416a5a71c54419529b8bc217243d8929aa5a321f40ed52cf910a24f44bf5135a26a0792966c58d03614aa62f6881925514b2e2d685af07754b268e783faa58f032c0ed52c586ea0e9c460c8c1119325e446452c38076035a960c985117d4afe38c92baa57b1144490c9851242158295dc7a90f5618f295cc7eb0fda1afc95bc65d0dd54ad62d2920aa567169490352b18bd214642c7860891bf238446f52af931624264b28908a55b4454955c5a303b54aa63dd880ca54f01f40c552a58f2217743f552a3861e0ffa950c141030d49b62f383d724d94a7e1c9841ea53b0f7c20d529b8fee484c2fb5299878a0fb47e05297878a0fe294ac825252144ae2f783eb22554a4e40b92918bb618322a3c1590a8d4a3e29885c0a51b19f4355528b80fa395a944c7b1240d4a1e09f81d8a50b01f40c2528387c21062940c6e30f7e1f9a8f1c65b046547160ec91c523c5)) (q (ReplayFast.packedGroup 6 0x3072a62c18724e217daa61c4051f9d5306218853aa6ab4d548e654bda97a324aa5fc6df21c552f66a88b3d2917173ca4554bb8a2e183aa5acc91296a2ceaa5cd1252652484445b54b78b1e1832a5acd65197e4ca41e9816b063e49de3d29277131152ce0b5831f07a61e94460d32711820dd29b3d36716113c660e085d703b5382e7388e0b02163c62a58c4550a2a1252a57c50d0bf14d4e2e59352a95b04fc4b854ab901a203c3d4935f0e1a52a63c787e8a94f07040ed5485827e5212a51d4a3122d47d690f946e82cb475c8fa416182ca002c0b048bd8a7a247c45e834aa94b05044b854a3a2f64cd2a45c16b0efe522aa49c37d02d625c2a33c5d129264472a29c7bb07be514c934520f8012027a48cc169037616040a085d1123214f448b891f22f6221c90781e2a6e71ddc9b946f7a8ce21f237ac5a5037a1bd437b87f48deb16940df87f5107e1bd2a50c04501a5527e12080fb05ed527605e8022a93719543f4484581f6138a002c84500ea0012a4cc7b123ed1bd637a8926a3331b148cc5497a6b652568a89204a92724d48eb9352a9231d5c304548f8a2e1c5c3b4548d8e2a203aa45c38323cd52262d58608a90f140c8ab54858706061aa41d3af1265520621685c0a8ff19943ca547d87220a7aa3dc715102151e640e83df28ef1c548a054758f4a0f5c94d5473862e51c61ed8416a8df17142fa546da43e4472899d1330ff54ae63dd84032572203aa35c2d5082d51a61f1871d1021519e8bd93eea8cb15dc0ff5463a23a51861e881c7126645ec9b8545f918a230c8ec8989256551760e383d50f724872a2dc66128b3011411c54578132008aa2ac69d0d4618f2a29c7ed0cba4aa498b880ea8a319743cd544f8d7e18f2a26c92711d610e2a25c7c70775512615483bca88f039408a544581ca078aa21c313082d4f6e0e393daa883001c121515780f6455aa1fc8ed1135420684085371ec550f632f8448a87706ec0f25439828a3de296fc16f25bd50de07293a2a86b23fc4c654338efe05147bb543190fa45ec0c693f7a7ee078aa17d2f50e4e12eaa16c519092950ae36b8f10a85345442fb5427a49217daa12c76d0f2d508e3728448a8431f1c409541f88aa136a9c0d1d723f64e02a0ec5a10975506e4bf9419a49217e29afc6e526bd505e24d88f6a82b011c22354138aee06c2a08c0e503cd503e2289230a71b17142be84fb08624e329c7d38f0a7950360ff940b81de03d4011498588a22612a04c23f00e1501e90f85f4a80b17bc2b9856d102607bc2e054038ace15d40d954018f4a4e129ffc6670899459e1ae916706c94ff62bb81b4a7f7242449c53f982ea06d29fbc55d09954fd62749230a7e710bc24953f185c20a9c14b822b00454fbe1e881c726e14fb622a8520a7d748440c687b10df21fd42ad84cea7d31afc37553e780c60a629f2c42f0eee492a9f1d1d703ad4f8693891eca7bf15cc27153dd8de61fd29edc3d526894f660238448a7af1c5c26d4907a4de241a9eac57703f1246648c853c8d6f1adc9b453d38b9e050c3bf853ca7a310bc0998544a79f12ec9e6c8fd110548e63dd9238a797017c04f498581ca26129e4c09f002605729e3c3ed278b1f1c40653c3931205ac43553c19212223a9dfc0b325e54ef62ea91d711f6075c9ddc5a3096d4ee62d087f4a76f07949dac5a50fed4ece15383bca7630264220848ea75f45ec90892b3a566445a719c5891c654eb6250870909b54eae9d090f4a75307340ff53a7803205729d2c62b0f29241e446890713094e6e47d89610e6d4d061eb939b240d1b263bb934089b31b2426c84a4a747114426549258d1e24944a553a18082111a9cfc65d0dd14e7605980daa73726348ec81e8a73305a40dd81e2a72f1c5c26f53958b9617dc0dd939392664e468bd81e2a427484c2fb538f8d2e24d42fb538d8a761a5c9c5c9350be94e26491898ca70f05e401153858f621fda9c1c5bd09c54e0698087d4a6ff1e442a5479f8cc611223ccc79f0c461e629bec49b09954dee2d184caa2b317d48ac853ca6f305e40985377878607fa9bac54b23120d929b9c6d30fd145b62ea8141254210c48b65369907e249a9b3c16b25414d862eb9226923324640c2486d906a21b294ec6cb055949d693a818aa50f01343338238a4eb49bc49b85faa4cb1eec405523da6c2202a918c49b099147c68eb8944a3db172c9b751df896a16843eb51ad809611228b6c9190a75457e22a848ca2af0e249b35153807a01042a2514980ca15e2893c1330a9138ce2ec8608930b178c9b445438a5a150a4bcc5d123bd25ce2e491f092e3178493a496f8bc249924b6c5e7247925962f0923092bb17bc8af49598a4e455a4a9c5e122a525462e291ec928b175c943494386fe44924a0c581224d24f640c929c9263192c8d6492f84a238ca496c25922d923862c6914883cf179c0f345fb8bc217ea191c21b064508f610b823c854b08641524439884610e221dc423087510f6211843c8997178c265453d8a4e14f229cc5270a7117e62f085f88fef17943fb41eb8bce07aa0f1c5e703c507a62f381e88ff317943fc47f58bca1fd23fec5e50ff913462f184d0899f178c26744c98bc61322266c5e3099908a610a8228919f238446748bd91c222f2491c93d1245214e49e8852910b24f4442483992da20e2426c96d1099) (q (ReplayFast.packedGroup 6 0x4d9e31486a6a68f010c0238544a47b1eec9af923ca637195414d44979e9e07f40fd817b092d4bfe95d8810a5df4f8495052e1a4b24afe406929ba57e203a92dc50929ad02c62c285f6815702c41cb839101562c22920c16f03760f5ca3681e4a26f0f740e683ba815702ac0588391226e322a8f3c1cd03f547262b58575092544de058839102d632141be94a516e93dee318879a9ec3100ca61491785ce07fa0a1d329182102c605881431771232e3d2929a8287232c05883970286245a7a7c1c902f207e248bc39715ca17142be837d122d25063bf8950924717149c7491782d65312481c7a506e9233e18f8bea919702c40558bbe918750fc21c478183924de23bdc2af20b91bd61ee81fa82db05e493f40b181621dec1cb814303c253bc1c8837d29a61bd44b8816c8deb0e5c3bd814329261bd41cb80b103c2534c3bd85cb028606ec1be8b2d0afa1e0459e91c9072e4fbc588831312791bd61cb80b103c2534c3bd85cb028606ec1be84030dea2cb42be8781167a2c849788b370a02033c4a9478183761e941eb9335111622348eb869711864bfc29e477b872e050c05881bb03c202ac5998d4329a617442c09241290902c605886f5872e050c055837d02d625c40b58d43158a1744950887523ae4bbc68d40b1872e2bcc1f080b0893b0f4c59e40b1848a0e441cb94ef01562ccc05881431ef1048e2be85d10a06032c2fa8953126a168c47d869709764dcc29e40b1965a15f42f085d10a4e26c44da89af1366050c1be841102da20644118b3d166e1e942fb8933126a4b0446392110d2e4c9c29e8b110ef61e0493f81cd0f82059c0bd817903f60eec1de892101be0c7415180bd06ee008c33a805d004a08f437a80fb113e048c51b8b27106e032424e80b082db2cb40a1816c918b1a4404388c1909e253a45dc16b295922de09f85cb25c24b6a43cc4d50a4102be274849b099902aea77839707220df4055840d0806104405744378f820eea1b9c5bb101d0d2e37c87fa8313073c19640af840a02bc5848c8516ea4d9c5f18a7d0ba2050443a81bb23ae075c0658c7a815f08140a180af0bb6060c1a58bcb03122d3a1a5c43702d621e43e0834b0ba24a8443a91d725b60dcc660434b9aa2303465783d7069521e60b587eb0eee21e46a88189181921e62e891e6886f2bcc59e818987ae3dc20c1d2a90f761ea43f594510fd902be0a18799031210dc0c180af1659060ea6988791a9e303456085d703763d7c9a3810b030521e6a6992a1291621cc60e8acf22f606ec9f781e3197e03948a086bb8e3a34f221bc14317722b94a458bc8828710dc5dc814315c910de09f814516590626a5e8f7a815753bc1cb839101560624207881f104a209c21b86bb190a04fc7a346bb82823d1a2e7c17b270d10de3cc8bb916ea2f2c5e48bc30b02050c3d2877f27a61ec42e78f61122e246c908897b0fea1c9c3e8418987220e5ca7780ab06fa10dc5dc8b7502d606243bb877f1792176c93494b717062e74a7c831f17961e941e98375118a21e44a0807d14950626525816b17722dd40a185810d762e7403e818910ea1a5ca688ba88d772ee45ba814329ed10de1c8839729de02ac21b8f4f1909060e0dd81d710fa22048bd926f03c604140c1443787220e5ca77931b01550d2e3d2834a86e71e940b594e503ba2fac1a5c31f118107760a0858102e306ec89b40ab965a2c2457280ab02e207743bb877f24d62cea0eecae502e22c2459681450ba226c44da81dd0bb64a54a29856b0af62cf493f853d29462bca0eecae516122cb40a294f282e32c245968145104a05b63cc80af96761dfc7bb40ab961205141be8b110156207c41294b5167a1dfca5c40ab96220c7c0e081450ba2149c4d789b306fa02bc3bb877f0ef61e0459d85db252a52dc2bd8b1d29f22cf42f287a5264e1ee41e988cf11962334491898f123e230c44287fd0a760dcc1ba81dd0ce61aec21b816d02e202ac9b440af96220c7c0a285d1069622dc45d88c712064c9c29e8b3d0af6496c94a80aeaa034c9c4648987265153fe9948b30a9fb0f6c20d54fb903e496aa7cc7bb0fd553dea5b85c323cd496ea7b860d0ad215ac92d54f78b5e16b41f293d507ca20327a7c13f1e9d53d61f081fca9e71e647a652bd8bc64af2a78c7150ec54c6e0a08f4ea27317440b5931a8f4f1b5c3d35125819617540ed47a78f661f5a3d1c58f0a32184235bc0fb03f50dc60a1948a869318c4375414797c62c24a69917122724fba09dc3e3102102be29394d3136626bc5888af316760c7c0e383d10bce173c3bf87b3074e232c46688c71172230c8ec892312ea44941a4837106ea07ac3ec814702761e8c3d380af00ae193435b54ef872e0e440b054ed924625faa75c2ad05ce1f1440954e985ce537aa73c6df0fad53961e983d717d5537ea6f94e729ca4112a73c2af05763b0aa72c2b51d95537e7f994df1fd9538e15782bd20ad538615b9070a9bf0ac475154dd80924d163328238a26f05a489b9344a9b71ef43f654d980961132a6bc07d0be553562cc85f6a9a705bc0b58af2a9a3173429e4477890e11dc2bc54cf8cf619e42bc54cda9962c6e2be85810afe2c6aa65cb2d0b0a350aa64c6650f35526e32b949aa98f43a4850833d202d49ce3308238a22349cc88854bda98e52f41eb8af329163032a63cd6507ae) (ReplayFast.packedGroup 6 0x20643dd880f2a521afca87893d25521eac1d1952f2a3a5454a8b946b048554be1d188190f76203ca9486bf2a1e24f49528333063a4aa43d5878f0cc20d8c1af80f7072654ac1219517055a54b6004801902bd54ae003801302bd54a640c87bb0fda4aa4407893d2a1e1fa418e92cb0f1e0364a8a95212a5652d4a8b83a52a52415c1c882c1082e09bc7f6552b90321eec954880f127a543c3f4878f01b23ac4a94946b872251aaa8bd517203954a63d582430e325472a93c3912885543e1b7950eaa4b1cec8d25523803a003c06d551584421b2ca8a82acaa43430482782b91dd5547e0cc809caa3b005400b92baa47b198491e8234aa3700fca8cc66104693a0e01a803900623a0aa8bc3a52061545600e92baa2b315f48ac5513863202ac20b55118156510aa87c819218d54361d2905aaa1721a449f5509840207e28fac57d23e9541e40c87bb059e203aa82c0cb0235540e77c94f9856a416aa7bc36f1fc953ce1039294a9df199411954e5828a048aa68d49b0d513afe1608fec927b0c7449e881929a20c7c4f789f31706060c2ee85db195e3afc651814502462a2a98bc045046131de055839e83074aa42b488190f76203c0c187ed22ee4c5a49ed2a90ad220643dd880f076e4b2c11086cb0306514c63b8429059e151449e819b082d534618e881913be276ca6892cb28a553465ba88190f76203c63694d1059e29f406480d91d860e9477554d18836105ca6894d781ee0e7aa68cc6d0382080410388cf14fa3afc9f780c90b962222a62c0c914b552d65c180c9151552c663683d117c551d60a08c8498ef15a43dd85dd22ee31daa12d10f237945de2ee878d22ee492a824d1d703a931de824801d18ed25e60e08978a717475c9c553e390321eeca465391811e008a824c5dd0f764aec3c693e30fcd3f8e12c8fe2a0032dd418f8b829fd70a1411848cf919e2f8a75fcc8b063e32d2750cebf1d420adc15a8ede9d43400415c8ea09d7f41247f582c11d7d22de0b58585116d400e00c816298ef15a491e93912576005c63b4ffba21e3d969a380d29ea33d947fd9003068a3d427fdc34306823da27b2d0971eca0d1c7fd53e38ad25144925865f2723007c01092baa58f198411952ad8086058a91ec00d001e4aea8d5c5d90b1218320efc0c9150d07560ea859b03bd45c633c87aca22b07341db82cd03f531de0ae80230852151207bc397072203dc58449718bba1b943c687e68a7f1a94a5840f781ee0e445ba414d8b8e17d20a3c5c70a0217d207bc39114fa051ca5a9205126e49bc49a91fb11f6172c29f8585029a02ac1cb839106fa05ac4b8818b0266277c4ed8be318ee45c42c58c7b0196445421784410fa245342028c7f1e9e125c07b80f1004544562a485450eee16b42d785dd19224d8463683dd02da46ac1dd47d181b23a6a351c93511f6475c2e592ac8a7f05340a394b5015614b41cb839106fa05ac5f185ef14fa1f445ba8c77039a172c90289710be624d4099917111f6162c63d80cb0a7e493c2a2842f0cc6445424c85c10f82509229fc391029a2f8c53e8b75028e52d40b5837d12e204cc055839718ee172c2f991710b1631ec0659205126a23ec8eb80730fa21044201840d0bba4b2ca1f923d0a7e15248d5876f225e1e5c351866505be0a6a29fc53f0882120478a523d8196172c3bb8549085e4ab288bc0d91df11f461c88c6d028e52d41c88b7514fa172c90281c10fa1444e024854a98fb0124026854493bb189c006863902ba1e5c9274985a90617da41ec7ed247a1faa0e2c21704360dda0e1c6d90db631f20a6c147296a0e5c1c88b090b0a05340e18c8d1046207464894751925070e0a68147296a0e441cb8b0914fa444c499893522f648448eb92b3192620646488b7518f617240dd92c6830f17242fa414d828e52d41c88397161216140b589d913ba02ac29a837d14fa31dc4c29391222e166c0e281c30bea17cc49b807900ea49bc41e818710de05329c8d17b12664dbc2e38c7aa22f4fbc88b937103c631b464983c301ca531263bc50318f526160a38397037652d42e5839114fa2c242c285f50fa324d48eb92c718f5051e055839707220df42ec85890fa2100c20882051c6613945848b7517c605ac53e81bb028e144c9c88c7b18fe10bc072854503c604cc9f1414794fa2f8c5848c7722e2161c0c5814710e631b48bd818d222e261464994c5a98631fa9c8c1bb09ca144c63d8c7f0196175424d84b701ca4e4447c54c38e3a45029f1c88b019617549f1548b88a221aa3e8c3910fa22dd2a1ac5a109914f960fe85bd0aea138a3e8c7d1072229f23e8c0ab0b1217643068827103e1bc42729295072e0e441be8b091922324c646816b0bae1e943d887d10b0e31dc2898c7b18fe032c36b94348fa3175c63d80cb0f622c242c485d90de2139436b943518fe144c8b8818b10ea23ec8fd84bf27ca1f42a1ac49b0df212eca1a87f4a8db16242ec946d0ede4434a4554bda6b22baaa5cc65d0f2d51469259451249d52d61c88c8aa573104497892b8a9470cac3b987711019524e0e6820aa9171e5c3318544a8db493c925812928a3012c0ae543f8b5a16bc1de513387ae44cc99a53e184821a1a9e9c7151022203c2b487ab0b5a1514927866324b14e3e00380d4a70f128c011537989c2137c2ba85bd03fd4dce28280cb1da1)))) (q (q (ReplayFast.packedGroup 6 0x1052abdc5890bb2492aabcc4310dbe3c0287ec4290c6e18942c68545249605643cb4ff7a1f6420c39390fc9eb33d447b683351eb13fa614282349c5716fc3f6492f9c563fdc4978fe904ba38eaabbcebf20a555d61ea87f70abe0792ab9c3af0b8155c63e087ec8ef71dec7fe556f8f821702a08c3d5282140962c9848e9fef38ac7228ff704964092aa3c5c510fe51baaa2c287260d54fe1439564a5b747b48a892daa3eb47d40f25517828a17448e55515856e0b048258ee1290702dc156515f8a2a457a3edc5d90a89112e2a0844a8d8f19dc363863c8fa71f4c2cc87daa36f1b6439b4dc98b224a4a6dcc5f9243e079a6d8d4830bf136ae2cc85a524f536961b2865d1b3f0d743b787949b3b36fc6d58db69b370f6c8db4d91800e338e00880d68e23197c226470b84820a5a2d9c7110e1618f22d8c5b12a8a545a2d8cdcd1b4617b42d985eb1b36338c2f78bf90b622a7ca8a8d909b3716cc1eb85ef1b462fd22d9c5b10b660b246ce84131b7136466c882cd1b3916ce2d98da50826367c1b58d9a9b4b37241b58db08b67103c2068da48b63551c2d985b107860a8c1de953eaadb0d441dd4da39b460fc4a8a42eb85d60a7a1bdc7a506f524b610b892caad755641dd556980c60272ab3c221055a18cc0114dab855e36aaa8cc0452a31559632d9563808a08d2ab0c2e3077d556e32d955aaabf35f4aaecdab057636faaadc28d2a9700fc11a42818502552aaacc2cb077d226644c884f0105555e31486eaaaab0a4c3ae831aaaa719f43a691a4aaa3122c050554f8cfa090a6c8c0e51b2154fe2f685ef2a7e5536a9e8c9917f1552e33e954980c6090aaa3cde70826368aaa2c40708123692898c4c32261550e01e80a0aa8303fc0288082a5bf1e9496f4895912a54d2a9fc3cd0bda17bc1e283cb17dd54f61eb83d317c94cae2eb87b3265554ee029953299330f4464c55398e5654de3358690aa6b015ca99c673047954c605980fcaa5f015c336823caa5306ec2e581d698af13dc2868c56a8df15f4a37551d90fe17e2a8bcda32a2b17a42f7820eaa1f1a44a83c9291149517e2c8860c86f705bc1eb945f06f54066897840b03ed398e1a090149c6338c413182611cc538c680c826d1c61215e019843910ae0342a81c66115f2208c37754e988fe4622a59c3832965539622884ef0995534e2c88207036153363b7832ca93700ec9ce5447a88e33ec2778d1299ef140467b44f189d613c467c4cf789ea141c67b544789d213ec68053e38a4a136a387c70f08b6136a977c4ed288d4ae609380bb0045061e2c18186a553160c2fd45f589ea1be495487f50aa2156c2fa93fb09914aa64c5898d12124924264854f0be93fe62e592150bed3a867658ff3058241c257cc6c50cc21baa49ec93d07020e0c581493d96120e24614418390321eec407871525521ea440c8ff90fd22be40c186250f761fb42ee879b0bb624f440792ef1d420df41c992b89d43105c0078021003a189406d8235059e50fc1988ea0a5df20647fc87bb0fda1774a8852b9936a283c5028a1b13864bbc50b516d8e821baa7fcd3e315f2060c50d8af9030618cc31287210dd53f8e7f1824904c238ea7f1ce51049640b2618c5dd089930be006801b01a52be6110821d001a006c111893d01a6514a0c1c8190f7630bc4078c31082e4aa43d487ab030602aca4d8e3515f2540c06c946a9c6b197c33187e895f32064618841708364ae42ed87bb101e1c7438a92a90f521eac0c180ab293615cc2b48af90a42123257cc8191862105c20d92b90bb61eec954880f030602aca818af91c6a0e7c0d28e2b185229c45b28c5518be539462e4e3590321eec4078c31082e106c95c85db0b5e4aa40c180ab2a060df457c8577072638d40ff80d929d138d6a66916d1c6a3fe412690209c6b097c1298fe49c5738d412f825304d638aa71acfe304ca093471a54d1a9a241da7f1cfe31c5945b65b28c5518ba314458194d322d9534680b82bb1df1526ea4d870d29a1540e3d495030fd21afc91e55038cca0d643cd546ba01e3bc415d906e83071eec40c85dd254a060a77fcebb06d63bfa618cc2f01b230c2a29cffd208e0ad476e4c31903230c433095072537540c80b4ebfa01a0ad47774c3386ca04a41984c31927a20643dd880f0fda1fa43c7866501b20b3ca1f94a31d4130be95488190f764a6a616cc2d185e3b0c15b8ea2985f0ae475f4c2d9de6404415a905696af0ae48694af990321eec407871925524aec40c87bb101e0b5440c87bb255215a48bb87ab101e105c05582e10486001c00880db29be08c41ac89cf8cc21fa249ed2a90f5620643dd880f2a521afca8b923d127a0b84121800700220b5406d94de927b273c49e88190f76203c18e82cf082e0e4c1be8221254a2be41dd92cb039a514c3f594d3136a283c4e1877726392be649e88190f76203c18e95290d7e0b3c20b83932552545c91e92a5055a545400480190f1e057c1b149cf90321eec40792a90f5654a4a8b95250d7e51aca87893d063a15cc2b483b70e2a1c7481a89cf13de32ec4f992bb0d161e3c32f8b571939273e95488190f76203ca9486bf2a2e48f4a35893d254a0c744e789cd25761e3c3f5835f0bb60df41c98af896af1fac24685db0a412be66168c33185e2d5c6188af925df14040b592eeaa2f2064a93893ca8d7) (q (ReplayFast.packedGroup 6 0x33c0ed56ab863a0e9ab54c62500455a9e46f83faad4b0bf4181830514dd50460e39410ad470c0c1fd56a18192076aae3c30f01ca571ab4fc30507fd11062209153268e31f40275235a46a0792b4ec6b10e26145c2d585ad09b615cc405569b8dae175c065850503b65756441888711fa2604aea540f89ce503ab4cc49b279a12daacac30f01ca5652b4bc5910c15277600f89dcad2b17242fb569385221aba269c4d30af112ae25587d6a36315148d8924ea3bf174c8ef5691a59e076a7d8cfb11c5209747ca543181ca126ca1881daa7e7113c9f9568f8baa032c18781db26320ffab46c5772b555a2e18583fead13032c9e79124acc7126cb3153f18f8e0fa4a1083bd059e4fc2796d67f0b81392676d8e4901fe3cb229fc09b0a7d111632f8444a9cf174ca7356878f1e1e2431e56859042145c71956838db63a5ab40c58f0a261822b3fc7c722d259f61de967b8d9e12928fec4ed2299155e072849b0ba6179c0e383c70f66079cb34888b0aae23d28ead14723fa037c8ea566389da132a25ed663097950de27f849b286d59e640d947787d251da8d7c589235d46a621591a8acef13fc08d56758f820ef415486eaace716249a3879eace3197c32a848cacdf23641fe566d90ce0462b35c81b28f552ee28280cd0db612ea358c81b0e26145ca5d86b10c1159a62f396688e1b1c3440d880aacd3126c07284ed2bb6078c2aa88f51115599e7028e090c0e37eab32c81b2561598e21787772af559861579016acbf1ddc1be8360acbb126c4de55ff8ba657fa4bbc92d00a646fa45ac8d70b4a25da191c89f116a0c8aafbc7bb102a57dc914565b8f1e1e2491556598f1a493a41fc83f1145595e3c686e50fdd595624d818d11ee155491856538c4e18e43cb5651a00a425419d8f6aac9f1a14121564d8c4a18b4354564b8c5a18dc3d695bcac93189431686a694632c0403f8a30ac8f48443fd564588fe11f415093ff809a4ffa223c447088a462402086590541590e71a8444ac83188431486a8ac7f012411b563d8db61ce2b1dc04924e530ce619835eac7304a419756378c4e18d437553e7a7ce024c1505635a31255ea3cfc589235e1e7c3ed56338db60c1c0668ed48693188c1a444bf8d8a0ab225cc4b90b2e12fa65cc3d107ae32e2b18c8192c1958be3c89374abdb207c1ef95ed0c19564eac9897cac5b0c4c20f562b86261052b14c661046d589e3b687ccac4b18843188796ac470394265562180be0272b0fc6210c621e52b0ec6652ac5586e0b494448acb15942e056198ede579ab0bc65d0cbe152ab0ac317083d116622c8494ac2713a40a65611a9ae51cab07c3e3218d58363dd87ecac1702f417b560981f2008ab03c3df22814f9e9f382a0ac0b453c91356038f323db2ad1c5152b455806ac4947aabff1ecca7353e7a7ce027aafec3e328f557ee18b8414abf30c5c20d55f7a6be1fb2afac6df019a12eaad4c5152b5157ce1f18416abe320741ef8416a7db124c9f68490abdf078c06f84e2abdb15a49e254d98cbe5362af5c2792bd3018c05055e78cca1e5a22ac4df09c6115429255e5a8aa0a7a8b4c5ed0f8e45a41de5375a49e162c9ba4f7b8c423deaaf1c21d06b92aa627d8aa88a871fbc2c58542abc308b41b255dfa2a606ba5f7c3cd078a2fba8fec58f0a2647f2aeecfc10c0e42f2aedc49b01ca078c9e084caab9357247dc55d986060ffaaebcfaf0c0e4212aead41d0fad5736ae68fc8a83b1664a0e55d38dae1f4aae8cfa72b9f41dc303906cab9b439430390d2ab971b6c36f8cbcab9342a430390b2ab8f0f1caca55c591fe259a350c69b0d424962ae1d0c120ae0e9484e55c1855a56fe3108238ab7b10ac29785788e6f1b6c39b55bba34a1954aab55b985aa0b4440955b7851611f40274ed9864a04c20b9ced90a6e39fa098c1730261504e2b49412ab6b05dc038540988b25022ad9c74d28b60a82ad8d2c7046619943f355af8e8e0bd2835d06b20ea14dc7af55ad88b201c2ad5c3e923c24b4ca1049bf8b2606bc0d8809b073513ae282850109d62ae24dec5270b9a23d2046c9bd137e008a045c08b00020232ad4c717283d569e1b2835d0ede0cc2ad2c3e723cd48e694885692471568e38b9164ab431eec40692bf0ad245daacfc58f0a26182aacec6f909d61cdaa60c5cd298154f6317821f044218d438f82f0aa3f172c4c247a78ba61e9aa75c0bd29d552160b59484a68305bc9a049738efe25caa81c3cd2a79511e67b944689e313d427854e1807a547a8acc5c522b14ec63629502a03305e480c4e63868a398a8f2c2af29c1127e2c593b0884f109c24f4843884e210a331c1bb23c9112e331844aaa4b19dca92550982ea5422acdc0b729413fae01f8fea926300cc498558b82ea562a3edc5890fb553ce2c894f2a9f70814a7d54dd86b65372975c58b25d556663e092a4a4ab0c9c92a54358df250d43fc5467828a519aacbc7b1079e4872acad23503cd4e1e27084df08ba4e1aac9c9630e71564618c958f903a105aac6c2072355562e100927eab131eac3d492590e1a203a264c4ef08a2132226cd17b0bce1ecc8fc81c70aae23da05fc5c1017e13626cfcd9f06c9561e9a585a523ed56168568ee10966429aac1c3e30305560685690e306864042abfd0ad0672438a500ca01140e1b6c50f4a018dbe1b64500557d8726) (ReplayFast.packedGroup 6 0xf940c15699840e517a420c18d22f606ecb8347858baa46bcabd8133085e5a640ea414b823e14dc3b5814b10821e12437c14b10de10f2bcfce5f08d2433a1aac35522195e76395873122155e6e37c96d8af3306ec9c985f8af2f01bc121867d09255e560dd9220af27475c49a85f89b7306ec6dc57918a060334bc7d42f2a17542c08b51dba3b646ba48bc3eb039a4f148a08577122d5e368a8935aaf1305d45ba820107ca07e42d7978929f6322c2df81b9226a323453e8c850a1a551e0649546af1706d40d8805f007a4ae2b54c21d2d5208da20ec3e108395e264ed89df02ea0804aef94f507c24704bc59788a9eb05d410094f4af17004ca0555df8b1a055caef57898b1a562c01181c902a204c492797878ede0caa0f5c1c702de0f440f5538b8ba6032c9c58f18ac7f0d6cb1f578580a2009c07f8086af071914496843911ca227abc0c28f034a027290fc4f72ead3a86750921eaeff0fac0e687c70bda3cb205fc0bf28c95df603f84ff1cad582eb0582aca27b07343e3913d24a14b962c692e48883162c220577b8d9a0ab2bbcd09f202a0cd48584d0189ee3402bbbc36921395b660c6921109993a962eb91d723f64d6c75292269eaf21f44ba935b26c23a9609996d89d071b1436083bc9cfb3a0c7ab8e7d006e3a927abc02f00663d5a7a9cf53067e4022750d7771d420aec779577785820af4765521fa022487c75057758f76176c40b87eaaee70fc488c43798f4a0de2436c13f12d905264368148a7ef06348bd93f6a85f171c28185f8a55f178c2e394168fcf17743dd87e68ab7535c1ce44cd899e13342ad93b88ffb481449f88df126a475c49988c70b961ee41e481c107520fec268c2b103b507a632a86ac83cf07a40f3855d0abe168c2d284d1255e1ff2485c49b09da03942ea80cb0376078c485888b111e23ec433942eaee305d410181fcaedf1f1c405576d8016001c196862b04855dae0138641096611a421c5769828a3a02bb3c3cd25924832bb2c3cb02de06ec91a5763861e24eca57547fa8fe0d82bb0c3c324415d7e2e585f6aebb207c20c575b828225b2af7c1670aea57babacc37f07e9153e484854f099d5d5e2e485f8ac4713dc9bd89332c455d5649a91fb0b925c7263bcc77073950260499408a473205c91c4bef87962fba89ac3e3226914e62be8538a98315fca605019839240627fdc52d1ff5565e2e4959691e3139c4785209ada24822680c50d0a1234029efd3df10215d4e2ad87fcaea30d4c3b7879ca7bb113c2ad93dd09c555d60e3921122f61ee4aba574b8efe32bab99c16f2e65588e07284f72e9617ec2cd85970a9e079c9e09622aac355841dd490b81ca242c266574f8e3a4932ba6c37f07f15a9eb53893ea5531424954574b89ee17e49bd8932a49b0fa4a10496fa42249322acc3cf11aa23744b79211249253542ac57498f625d1e1bf9200a43f0afc7514c4fa43e17e2535ca6b00fa313aba2c65b2e87012411c574184820a7ab9fc6c50dd15cf6a6e963b0fdd5ceeb9a9076ae7310448724f298f621f5a73bce7702163ca2b9bcdab1ac95cd615e9016a86b29c403e8c508f0714cc298832c8c3b18743c147fb8ff6156ca1a55e187225782b98c07b2e6152362869156a26b2074a464dab8b0a05a41eb87a5130a36ac2cd9134ae671e9489a5419a8322632b98c38903154dee0c6917b01ca07a40f3855d26f55c5e1ca9716ae5f15cc27046998d3e1a62b96c593239206cab95d16705411a6634c863ca90314bca4057298606045aa3fd47f06b95c9e28685faac8f591c4995725952213dc6625723a1c641641599074952b14242778a94abc7088caf1572181224572474c5c92d2a453c3eb486f90de23a229cc5c50a715c7e299853106615c763d9971b8db21f5ab8cc23f2b695c5e04d915cae2b01cc0d957138d4a1232b04c0f72b2149d6284807d24e903ce0799608ae231a4421c970f91ca252ab1ec3072c795c361838736ae171b641838738ae130fa495f528f8bd61c3c31e9161251d5c1e24d93f781ca4fdaa94c7ed0fd61b943cd4e699cd2406c1259040a853172ca14952892d30e544b4570584761bcc1795703a99e1aa29fec56927f94ece8d093b300455c0637c8b8cadff050429e56fd82824d4ab7dc00d003e0572ac4c7bb102a25c4ac456f990d624daac4d589101932661eb8c98adef0adc7d256f5a4065bceb6f83f8ade304a4b77c04902c55bb6039829e8897012c22556eb860a0fea7d7c2c11f5d5ba628385faadcf234c45253f588a24aa4499818d27e95b96a1388dcadc70f1c1e78b86adc301241184f959c523e541258fa09db3053c76c56df91ae475c98056dd92ca0fe2b6dc791235d5b663bb91aeadaf0944a9d56d5873a3ee2b69c3f31f4d5b461118221076d4b663c892d8ac5f1774b1756cf8b5a2032237c45109ce11bab66c3e922815b2e0348242ad930a9c17c56c78cbe1974925541d8086057a485c90b1126078a21ac43526d14f36b6296ad279a5072b62c5d70dbe5ab4967d2cf0fad5b0e0c09352ad831ddc2a456bf87a249eaa4ad4951e315af631486e8ad770a9c17a56b98c6a1ba293dc5c924f54b4696883a8ad6f017c01156b587f65ace98c81daa31b463415256b197762e7c2188baa9db3073c76c4969812a05540d6461d8c3a25a2b56c5d52d595abe2d59142ad5b))) (q (ReplayFast.packedGroup 6 0x47668ec93eeb14716342f7817529ea577cb25940aa9fb0c5ca7e58a1803a00840e99480b13f18ac356589da58e53bc3f4575b8ba25d6ac4dc5d5286148961e29224b13308248d5483d8bba1eec41e52c58aa24b12c4bd271248962560288469010e230434a58938c8a119439484392e1f5c3c346516d8d7e45b28b1c5c10f76458a946c66d04ae4a32c48c6d3311f0364c35588d830200a4044588b8356593ac36c66b0d2261b44a458898e4a19cc26180e90e02234c430408580a200b432584672f82041c042486f843202b40288834829714dc325811f02961b7c43758878b1a492a57ec18104da2bf2a87c2592a1d6216311910caa1f19b4234802d0c965e0c49686db2a1d620e3af831aa34f00dc8d3588180c2065c04e55078cda4a3602b950684f709ec946586bb0d63a42b7bd6f71f9146e63a891b8b0ff19b4a834fe9807e3fa2c3ec041287961ee55980cf149161e6257810d154161de7d282b51f1d61d61ac8283258d61ce3a89871850e56eac37c84930db251c4964a2f945e03340678a28945f28bc0648ade9f133e2406480cd175161ae7e482b91f4961a606c9867b0ce3e9a7c4cab5019e292a745cf891d160abc7444f8985760ac47c458679d220ac47d258658c621bba987c309261d618e1fc88d930c349bc922585fabba431ac2ed40b12b9616e4b48022a95b0e34a565859a3061522c2bc159235d54762e581c101925472266c893131e223c48480e50df21332c2ac58f0a265224a0f58538b16028a002c0790009444e0269112b0a3084c1078175275107761e5838703b948ce1e795752465613e0e39234b09b126cafa57c9af9251ba9dcc5c50b92321a264d3b90991612e2e580c90606542a29dc1410a7561261e7930cac8f591c9025847907221740735357a6ae1f5a25ec883110e23f44c087d70fa6168425e5845ad5a1694a7356ff839a17029efc5d12dfd0dce1b993dea5df032c420886325dd58ae1c8962ab08706ec8924ce38076338c04f584182660752c1fc5d10282075ac1ec8250c1d4c1698281d4a52b081494a583b89e64e8a8fec5d5019647f2c1cc5dd0b81565e0dd9596b06f45eca1d583590fa475c908893530671fdc2a885f6b06305d41f393a89fab118421884ff1d2a50547ea570789da5c1ac17c3e12f9560b604a81b2b05700fc0d6550baa1617e2b8ac3ff02320df4b8a532382ea080c99154318376032c2769430b0531c74407582784ea0bcab37d26f2cdd60960e3927aa32319941db835323215f2e0ba97caae07196cb81563f8cca58fac11c351248d11ee2bc847b036960860e687c707d60ef2734d8211fce09647345821844a09947345507847a541c347581f87da03ec40985bb0b7e138c2ba81feb03b026c8ad533ba67617dac0dd1810d8a46d415647bf8f22177441296db2af61fa43f5815b0cbe1efc22492b10dd56066150829f045608fc9d95817a42a4812c0ac585240a24dc9379484b02703fc0c2581198da5d2eba58cbeb01f088c11083c0ad4b06bc14781b088db12d4391846c98875a94c078c43060e298ac07c2ff06022a62c06c77f1a2d41ee5f19079983a1dfc60648ed9d1a03fc70d4851a0f241f4391907a810b23b44288084b0171a2c555580982ee4522c03c24d11293e8e7d18f8aad7b187cb5e4fa39f460ad47465805ac3e4e7ac01ccf319ce1dfc63a58019abe32343bf8d48afff418c83681a5021a390aa71d4e3223e434439190d2a9c7435486e872f21c14796bff94e323ca4112bffcff320220acc7f657fda166405c124903caff7072c0fb57f980160cc2bfbc0c91ddd5fd613082551fc94d769ae8f6aa16342c419f8f6aafe75fcc19c83431ff95fce802833d21294d769ae90b0afe30a1c8f157ef87be060aa54c6e529511c26384941eafdb0dfc8e953118ba24c42bf5c2032f7d5fa62e591caa6bf09fcaa747f1835206542bc46f5840a1bd2386c7bb0bb65dd43f687f10f124d7c38657e7862e41dab95c3db2a4d45ae04a972a8d03023c11f95b505ee1a048b5572b82aa08acb95571b8bae5c6abf2c4111f4d5f8e55283beafc31b7c77957df904e1e8abeed1e90f4d57e61f095f8a29f47ecb8e414da29e0532bedc13f292d5f663d981b6afaf5b941fd54278aa2509abeac777269d5f4e101817510364c8e991945eafa31ec4be357cb84061644be59770af9f0e3409f96f58f4a0f34b7a57cd8f725f1abe5d78b03f14a9e2e485852dca4a9abe4d6d912654ed64b794008ab323542ac8965242215449da57c7870e4802be2d0e5202e0adc82d5465a8ca204a8a9c58529091e7e2ec91530f3d5f0e274814d255e24cab69c21303f15136211944c96333f04b698fb8954b0f6c1564a6bac2e152c927858b27b128c65188a6b010201ec5524a3194622c62be0c4ad08ce10e2bdfc5910c215ef639284c30a1d5eee7e083a51f4901b6037824300da15e244ac89504515ee606980b5816a07dabdbc01100120282bdacf8f1f4e091c7cd57b3af663d5480a833f1ff95ecebd98f67067a3ddabd9c3470676427abd8c4c3155d5ebe008800901395eb601b886e8ca300ec24040358ca20d1c01a8228af57191c11457a9849208a2bd3d3bf2936123abd2c5bf03fd5e8e1f6871d01f64de2953c387252d49161c39244a353161c95340918b2646a40118091091d1ade1f086b6af43) (q (ReplayFast.packedGroup 6 0x1774214800f00424b6c2a249fb903a4f524ddcd7f13330f94a84408d801e005c04f8429004200748d5815f133226ec0468993086201f4710499993322b048f989fa933310a40a08f491cf610c40658998935726ac560943713f54d0e1f1966a9adf209ca2f44338852003c21580170b1e5c4c28c98ee830f0f14b5a4005800a27dc5048433142e270c0e08187141e269427b95469acf0f14c754433941227dc0028187141e10cc4da8527138617446b393431435359e4e181c1001e007498189a5144628146b387b3040635ba9a1c9c3038226949a182032b8e272a9a1c9a513860704007801d140a035406593cf1ade3a6c51187b9102e289a219c005141227dc0c38a0f0b024d0c4e141878852061c50b87db2af604cc3bb84331446270c9bfc5d726b6361e4438981244d10cec7c83a3318610cc98189a5144e286c18787b907921be4c5c41878b16061c4e181c11b0e288c3d98a05255e13a42a6938b1349361e21489c30b9618cc31b862d0c4a17742a385452496448c09987772486220445c8942830f26d42c58429001e00840c381331b0e177496dd8ed2495361e2c28a230b925a5499c89c2830f162c21485450a92270c2e185dd0eee4814b028a22800b282421480051b0e061c9fa85dd1436285c4fe84f50b0653b44da96e9126a475c4e185cb25b6490c9bf89dea9db160c214858d138615142e5813326725ba29bfc13326fd4fd60028d871412285c50d89fd141e2814236c4f528de24dc479893511f617142c18451093610c423693f4830f361c0028a1b1412285c4fe8a2309ea5d540c34d87800a27dc5048d87143653b4b0d58f98852003c01098f8ac3710a40078021138626d4b0d838702d662c450798f98fb655ecc76c79102b9586e4e189b514460e1c0b592973162235c7528a0ea9db0e8c21998c32863270c5118a0f038217442938a05279f1ecc2f1849b29d9361e0028a1b13ee28244e18a2703821ee46c389cb279e5f1c4da53cf8bd263b26c3c3c92b2a26926bfc1752c9513be1c391a8800b282427789fd000a270a6b3ca05134a288c2ab89ca81c31eecc5040058382178c007801d002e03540028a05134a126c2ea80e101964494511943110fa1ecc4e58d6f11ee080c04f89b500fa359a210c43123f903862f483a32c3500169e7800f003a03540e084510bc610a42108017132228144d28a270936139c2ea80cb224a50c43dc887d139635bc0c688f72caa080c26585290a56361c6bf86fd0df6027c4da80e10c9600146b358f78baa5a229e7c6d30382281424d84e70baa5ab406793ce89df27f45048a1709de160c4e181c10b9617ec49a91d703b603244d258f5a0b641dc15990e4b1e70fb485e58f18f224a02c77c09d091d63b60ba85912c9510d63ed94dd2af510ce2f685db0f76205c99098a081c70384071843308695c4e214842b0b1e1464b8955db838e05a4aed561b8f76176c99898a09eb307042e591ed019221fa267c0e50f7213e42674f53838e586a7a8cf591ea20ce419e8f52b0c324ccb0957f384860bbabbcd7f32ef10be612182f8a83350649945407a80e50eab34d4612c2539c60728e70937b0f84a8449ab8936071c2f185cd137a59a444593db13555d4e3bb9226acd305a4b3444cf9126263c44789090df20f54ba984ce9adf178c24d85d5224a032c06a887d1ade23da957c4e9255e24ccbab523fa24a48fc8d451d1870e47429a1d3430282618444058eb838e4882c74c3873161639e15c87d6b1cb1f04a4058e382824912c70c58d0a8952062f781cd2901630e2ec90fcb087032474850098b1a630a7accf511eb20cdc19d9008adef5bdc7c74e2ba3ae610a382c5af1c551c0e8928d268c2f1c0c30b8704b1bf307c693989b1a7d6376072886325e9636e9a3939ca5031774940924b085218f2c6cc5dd2495635e2ed86089153234c45458898d6a6222ba8c6652ea163561718416b1a71434a8e4dfb893623dc43e912491df04046fd446f88a210c424d846f11de132ac68c8fd096d25660e085870862032c0a08958b19f0e4c966c159259963368eb8f18b1975a542a89384b1933aac76482491d3d273e1ac89cf04694c1e9899306af9313d437c97c8b18f4a542b5927ea5934b24994531f8bb6208498f52f9a5f246a298fd31f0ad248a29d5c4ff08624eac72b461da7be14ec327861cad1b0fac0e6968d2da5605e1c39816ad3b206cb4e58c5b16e50ba8a8c0cb285e45440ea58c382b21522c60c6071da162fe89e93a8a3f317dc2a991f8a4c70f349d7838724c51fee908818d0df213e43fd52ef89da4bbac5ec77725c953b6a7687a6899b0c3c95183fb06fa0f0cbe541e78df2133407281e6b17703ecad258b9a5921fe2942c3c907f5495e021925702bd471e2c39284920f0394279845102d2241c8d44e71819639c263ecc7d268922262ea80cb037622248905139870e44e277dc4311df507960dd9353238e0792c5bd1512249629e0dd9809a66a629c4454f9fb01202821aac76f06a93e1e7cf82631f0d107618b841ca2534b0489448b7870622daaa2d54506bd4f2601e93c8b16b0e1cc59c16b31634d0c91f92a0b15f1ea419547078e0e1b423f3c7910fcd62b60b583872cdf59bc8d458abafea38e2c54c3c520d1629e8eb9124b14b10c447857318b0a05acb9853d587ca44d405285bf27a9) (ReplayFast.packedGroup 6 0x5a82728c04906ae08c2722c2bd057e3a22720d081212538ee71d8e411fea094c80d4e41849a091c8414e3ba082408c12f8fe69c6f390471b913b04d2099c71d4e379c8238dc80f826b205939067228e4104a2094c7284e419c8a390412c90649c8b093c12b82551c89005e1108f4f2092559c00b80f5092d44ae2748abaa0930884004801d017a125a7eec2330462188400482ac9faf13dca8e4f818b26025c0d74f7d8c464d8a6dcc5cb1b713d66895857724a13d4e40a94aa9e931c74c0f4f1387da1c7407d8373303e1ffca324efb8e3a05d41f680fb303e07fc76bc57327053a3e3dd8815101d3a1618f83d1038e05bc1c1886d02e216649624e718f625b12716c5db0c1e635c713c5910411381606481169b9f08044fd4a09a4960d6c2a249238282248a4ebc5dd31c926ee27b984a93230cb496549598bd210b429785db2add079e27c81e690ef0334783477d870e21dc92247799e26104c76b46f592be5672373c26904c638b2316c583281e0634c30459d927e21a408a4595b0a25692264c7a50df21322267c6e91d4110ce0a08f8088430e1ca5241238b0a625a046d1f1126900165048429001e10ac00e89a5084226d409189c3011a27dc2198a1b061e001450280d5099e032c2c78e8d070e3a3c1d0828f0522124a002c421011a08244d289f7141200144f981230866286c18784f91386003c319801d0c4a281406a80cb099e163c2ca85fd0c0e639451186e728551656214800f0856005c768848f091a0a4c04e44cf9386269450280cb001e007406a8a090842048c2198a1b09f226d400b89fd013e147c7024433934a26d44e1800f003a005c2198a0501aa27f404f80cb09da01f4b33408d884226d4091800f003a005c2ca80fd040a133c4138433140a035404644cf8246005c00e859501fa53ec513800513e60814c638a230f6228244d284cf1386286c27c93eb12ea5c6a2caca09000a27cc4d28123099e10844da89c3098a272c0b481bb03c6223c4848595134a10cc502943713f9165650d890b1409133e06f80e5139613160e686f48247108450489a5136a285c27b8123144617249b7893511f62814c2689a4824700144f984cf1396073426280df141226941f381ff0ad6569450b84f7084226d40078021003a35fc4e18213140a0354507815f019605040918e8510461482262c4cf1396269421089b5142e282427b800513e618b42628a2331ca270c50285dd23da032c507893502824122262c9b5142e269427b85c926de24fc43489c3098a275c03d80c9022913164d289b5142e13dc2e483e712b24dbc49992111376289c9f58a1b241a27dc18b89c3144e285c27b89b50b924dbc49996d90dfa1bec49b926f031a17bc2c285e302d61e948a980f7082a07c4b2584c50b1627f422894e50b3a2482262c9c3136a285c27b85c926de24dc93789350d2e23ec49985851322178c50785950a4e050429d93df08c224840c2877d0ef2131403c95f5289926ee4d289b5142e1724928857722ae275c3e383e7039a2694007801d13865b4c189913501a6286c06489ab860e3b2a4acc6f305ce270c8f689332db26084513462d934a003c00e89c301a6032473a44cf934a10844da8a17141213dc0728169138606ec9c991ec8843269421089cb1412270cc4d8a04884300144f9842124ba285a210c00513e6562c4fb8175039a269450484f70842289c1f581ff1386037cc2544219412269427b81750bde1fccb25857b0b2616342fd89fd141e24d447d89c308422812070c13322a10016504800512b226ac50d80e113965e8451384cf142e13d44e185cb2831133e50489ab143600144ac80e113965e8451386f90c6618b438f94f3252a08142c7964913fa10a400780171fae3f74234809f1c4d03864e189ab143628240708a170b9613d4a3085f881c30e8c4ac80051356286c50494f301c226d451393db099e26924d5c959000a28244dd8dcf136a39c451387b927b6223c8bd890912663bec50b98f9260626ac5024efb8b0a584c5024e719b9e26d41d180e1140a4b9c50b4dcfa9e6285c96d94f3142e071c1d186330c6e18b431283d102de4fbc8fa888b141e23242ee8547138638848919327144d26ee0028959139617bcbd08a27137605d4b2583d30b2616344fe8a0f07c2270c2149523140a033c77d49bb936a282400289591386208cafc8205142e3d644d249599446001450489c31b9e286c9ea8a17104e26ec4da8e71256226944fe8f53140a25645074e71936a209c4e18429001e00842ec8a0f02be28140a08f491efa272c21882052fbe27f24ddc005104e17a44e18a09001e007400b9699040e16442d789bb140a272c07e89a501aa39c29ead2db2a3a2692973c5852cd13d4e7ac8a1723563d4c10289ca9eb313dc7ac52db89ee26927a4c1411e913d4e511842931861f6c4da81331e9326947a9935a9b9f288c4e185d70382282496d8dcf3186285c50287a7279e25fc2a69249028d373e96d89c3144628244da8dcf1e92285a6e7c4290b0a481449a8dcf14093d262148f48a5b750c450451f38b964b9a8f4c593085210ac246848f01365932710c5ed1c413d4e43e917b1ea53d263ed957b02661ddc9bf40e18bb617a4a7d80e09cf747a43eb4e0580fa38126e7d1fb23ae172c0e087b31e325f0c3eb84b31b9d3886bd080e09aff))))) (q (q (q (ReplayFast.packedGroup 6 0x249e8ec88cc922709947f249118dae564c3d3490f863e4252486c3e7281923ce3dc83c907f2480ca1388dc91270584a1c47438e8637ac6f8485386ca1f846d248438966374241fc1a5014500be01788428a5f31641eb8bd4842f015c41f402f90a60ac46da856d0ade14bc0178893106900be297821710a60ac46da856d0ade20d48c18d971bba375c33088d31ba200bc39582350d0e00fc16f8d6b1b26042cc4a4893a7c2234a297c52f106b0afc6ec452f842e0ac46da82210a6214bc36288d32ab620d434d86990e9e460c6b58dd11baa119c2578c4a906b0ac457c8db4842f091441a8251042e22744498834842f20d41238da9106a093c10b88531b2e37146ec8ddd069a0d6435a867311e6370c6ef8dd10ed6192429b8423124e23ac498489daa3635aa41acdaf106a227433e8da904be375a44ec835048a090c0318da904ba35aa41ac245113a55246b5890d056236d444e88d31b2e099c0178dd91bbe37141a682df11e6370c6c98dd10436047c0538051084614dc41a88e3126124361ac8d6b04ce3712479c52d27fd234e11085310a5e1b14330863c913b19f444e826b1bad22766b5861f048a552a44cc2532a5d214e42988429127091c6d44853856236d41728853069a0ac46da82e11b86372c1b78dae90a737141588db505c20ac46da82e51b5e0dac6e54843857636a23a1c4af1bd91c46335864304d2465a370c66b0c862492337c3691b5d186e29685332ddd18660208710868f0d1c44a45618cee158230bc24b1129184e23493928acb16a42b1875529211586298852f0caa513a288c051020a021a213c52d0a6600f42134471807614bc29980b32d6d109e0cc815e8773365c0c08d6a8243158c2b240eb849600ac1a0818111325ea202cc4390772143a02ac7590e9a1d0c3ad8ec5113a015476a9091210a3cac05381030986016483f8ea12ab6460c723824504ea014481f902680b31d6c3a1874d0eb23b1444e805500b2556c75040599daa42142578f2b2122130c0818e47155e119c8b28aa080ab22743ad875920da22743ad874d1d8a3c9c44e875b0e861d3439090731cda015475582dd1d7a0adc74f865b2ab609d48c182351bfe3b3c01281071221015626186b50d120f0c15c82c10962029c081805910ba216c4308eb31256210c48a88d3130e2624288850f10a61c0430b88f30bc2184c30c861b0ce219bc37085c90f6203ac43588f500aa048441c8033004e11c2075cdad05ba36ca02cc103014e12c426180e901d60004028805900aa35a4213895512b6215448980d10a22214cbaf98371265109e2f384b10d6a1c0430b86130cde1584429890d121e109c42a892b01a21b842eb81bb270a1ec49c448538a22160c28745618bce15844298893131a4eda6b4cda72ab635a2759c6b510b6218449588d30e02185c309866f270a1b82736c4c30d6a19cc71e870112ae239c7368e9d82064fd2736c2451d42196caad9183046a37fc767802525b522763ad874d1d8a3a7416e889d1de63a843ac8eef1cea1d0c77a81092ab6196c35a8e6d048a460c11a80251d6609447014eb39bfa3acc488c4ad122139b626187211d6238f633995351c235b9c380489d9d3a1d6c3a68ec5057e3a8416e87590e9a1d0c32d955b113a012411a90d3206e396c8708f3b048a0424029942b2a692276aad865b05ba1d643a687431e8208d4122828b1c22009c0858e6d00a238f47bf90ff208642e4a9a8181113939b67988f231e2e3d140c080532dae227644e80829c7b438402880a70216130c074885d10762134b6b936f1eb606048174e119cae39b471e8e110212029c87bc057098640fe8e795349e831d64aad82dd0e9a1d0c72d8f4104a240da7a0c04d21a6042c82290f7207e3d04b6b80532857029c26191cf9146217c074504588ce12bc53386a515413a763ad87430e9a3b141798e9d0cfa196c13a8ff1a88208d2762c2e31d4f3a9c7628ef305663b0a762cea7057e0ac482b4ea7a0e23b2c15c90449d3b3a7415d82bf05623fc274ece9d1d4e0abc7624e9d85660af474e4deb896637aa6f6c4b11bd933ee284850d19f533e667c85050a022a9a67ccaa10a1a33e287cd1cf1e0643d425890f8a6bb119cc3c44d78bd615b426b85c0a39f473c88084af1e21473e25684b31e11399627f8e648ff30ff48e787f89cc74d747318f5506863dda674cccd086233a2a07cbc90efe2ee21d8c3b12ae5501e013810d010d4fd602b93f492234b6c23388e712225ef29fac0a731114fae094815e9f4705cc7674e8b9d163e8a9f3c1cd289538161838e04a7bf11a421d53db8e9621e22acc3cf0ab14f563e39708a27b0fac89e5393805a5e0a9c5c5cb2f314e0e281938aa4eb161c93a536f804e5502491c57d12453886bf78e208e0f1f1438353638b8e521a993c82329f94b9e04797188a77160429d479f8b121e7a96dc64b2f8110f6329843ca59f0814c63470989421c228d3c64f234d4b16061967a8a8717742a151f18b5659fa8f6c5e32ca945a600393e6a2a71d54ad9513b852a56da849c5052e194206282963c888f5914223506583a245a2824c5832dd141062ec9672a05b1774b2b443d807210f2811c299034a0a6a80fc5cb280d406e281978e9feb17547fa85a30b424b3c8924ff58baa032c25d968911fa16944be87d69fcf0f1cc274e898376) (ReplayFast.packedGroup 6 0x200e00493a68d93579cb1a44a7992e196448d895517da37b463a88030f861eec2df84a70a8225ea253c1c10bae1ebc2d689790436163409986c903b224d443e888713021f5c67585e12d2a5d5c2a688f7094e335a6f6cc970cb2246c4aa8e471bda391c5f68c970cb2246c0e0895510362c5c6778945110e26043d38cd69c8f255463a4ded99d65f6c58b4979b00631d467389790afa33aa6f5cded2ef12fb63e387c312aa2fb448d4d879b0e07625f6c32b245a31d24bdd1ff17e9247e2eb91250dae032caea491b92aa1f1c64a8deb0f8e32ec48d8659192e2fb448f817f1c8d256e40e87c50b5a0f8c4bd491f8f8e16b475e8b109237325c48d895b062e20743e187c50f761f1c2d6891f13de27cc58881bb0b1a086c099935310fa45ec9b883c312f71c5448792fe92b72fb4c0a8c96923f1f1c2df8b1113322faa48dcbed192e19643d785d70f8e256c3bf81450afa14f48ac891f1236221c4bd81d50fb212c46514deb92aa1f1c64a87c718da196464b87c70b5a37ac7598ebd970a32d2759cdeb1c8f1f1c2dd8b11196a04fca7d8beb037605a44a2887d110245ec93781e301be2a2c07291c71952450c64e4deb8f8e37acc0a8b109bd71f0c3dd87c70b7e16b44cc8deb1c8d39b65f59467195d391e2eb87af0fae1b5c6514deb92fe22145f5946726a632bc099821a992f325c3e38b82992f2dd464b91ff0cb1325e2df8deb192e26645a74c97992e2b926f6c19b2f65325e5ba8c971bd637b4a7d8bbe9be32074a784ded8cb21f1c5c191ff169d37ae4aa8b92992f325c5ba4ddd838e5afa64bc3830cb2325c2e487c30f7605ac2c285ad1496496c5ce858b23622ea409991109bab16fc2d681f91e9e36b62b59450992f05fc3e187bb0f8e1e641958c7716ea4004a078383212d243eb6386570ec519663dd8bc90b7e243c32c89991b5919663dd865912aa243c67987bb192e207c6ac4c978f7616b4b4c8d58970b207cb4c46598f762e1460e46578cb2195c9254b85921e2e143dd87c7192e21f48eb917b126a5d7c2a9943b07a232fa64bc7c30f7616b40dd9353262204cc10d8d4e921f243c5c28dd50f761f1c09f8cbf1d0a3072487cdd5170a25546ee87bb0f8e325c3e1832b0706243a6eecdd529f61eec5c298151ab137563dd8b3a924f1ebc1e88927243136ce2be8d4e9b5b25543dd8cf29b4f002c0504d698b0a0e1c62cc3c51ff12e163dd8c9092ab1eec0928955192125ce0e085c923ae5a824aacc590b7e25cc789812512aa35a453e495592e625542df8b8510064dac1018125191535a65ba8fd718fd31660928bed8f8e31b25eac3672ec52e163e3812512e60fb486383c518d92b66101945e92e704944b98be30f5e06ec2eb9765225a222c8eb91fb03b60afc3eb4973824a2dd24aac7c7024a0fc41ce911918da0f145c2492b841a3f3a448cbbf027e2cca342cd4304063032092c12511221eec34285350efe25ca342c12507e21a1449597730d0b1a1409288910f761f1c3e187af0b5a25541bf8b8492e71e64862880321d125561be819b07f2086c46a88d7195e2ee446391d723f607041d385d725fa4d82495c39d1709244e48990348d0b04944aa8fc086e32edc6a08cad2fb62caa190c5892361086e2c691b0824b0f0c3e387c3065648940924191926a487a092c21b06e224ac1bf83cb0f8e1f0c19587bb07e216dc2d685ed23620c849258429032227741ce945117aa5de409286670d0a49620c8c5ad249610a41bf83c30f8e06445ea821f2f962faa0c8c7c70b7e066c0c881f917d50c863dd87c304360f2c3e387c50b7e1e5caf3865d17d60f0c190854182ea080c0fc432186fe0fc41ce90052a2a42b210dc37112560f2c3e387c306560f0c3dd83f10b7e16b44b98ad903fe44bc0ba945123620e741bf9095043604cc2a083210846429a56cc37f12560dc44b98ad90f8e1f0c19583c30f760fc42df85ad03e22fb411d8bd52362066cb694bed86fe24ac1b8897315b207c41e187bb07e21f0c2df85ad0bda2fb43ff95bd03e246c4b69819b02a2055c815821f28152fb60f887bb07e21f0c2df85ad236248bcb694ad9878616fc0fc817515b12f5684a836f20552b661f896d492e70f2c4b9437187960dc44b9c7c717d50dc61bf87c70f860cac1e187bb07e216fc1b881f902ea05841ce8799216242521b8c8910f8e1ebc1b8895b12e632d24adc7c7195d0dc61bf87c707e2080c0b0837116fa2c3c09f839d1ed50dc60b088910f761f1c3bf837115b205143cc8f7692570dfc1e587c70f860cac1e183f10b7e15ac495895b03f22f541b79095035231da5eac56b0b7e0f0c4ad81f903fe1f1c1f88891079624ac2b487af17aa18145f68b7f12e62df25f6c57b2b0e32ba5eac81105da40f24adc5bf0f8e0fc444883cb125615ec3d78b4123ee2f9a495c56b078616342c496d317d51b262eb87af0b5a475c8fd81d90d921f52448c95b0f8e1eec44883cb078a2fb2448c95b12561f1c3dd87af17aa32fc448912c97ab1eec60e490f873a243a5c2d0a5100642ca4c4c6612635256e1f687c70f860cac91287c70f7632fa190c37f1e5e42547b5832102ba0094021803d1dc2393405380ff00a2611a4aac8031f9d24ae3e387bb0f862e1419583c5063e426449583ed16a124c646388d492571eec3e38b85063e0f143d781c7074e)) (q (ReplayFast.packedGroup 6 0x3dc6852900b1efe0d0c1a090c5230a3dc27bfd0a520160cd484c4f69aa1216bc56c4f5b82ee5c827a8c7c127653d16bee93289e8317243d3850128353cc61e2921912625d32795c8c92fb13c8e1e8912d11162324bec831d23f6175c8e5813323a6597c9134f178a0a1b5c10d4ebd81da20dc42d4eb3a6021f5a74ac5cb2d425a8cc2581b901be4dda2cec59d28dd2476281946f028a24d48eb891c9d0b24d4a1748ff8196221447f93bb2249394e1fd88d511ba484492498ca9c8f0c0c17e8a709c7f0e541b04e2387960f145f54df18b964ce488e4ded996a44746574deb878a32ea185c30b06122b226eac16127d60d7a6c3cb7519165fa45f14c97870a1f0a05fc56f017d2c1e2ee965892f30e54c164977906645024a2c1c7078e5b72493c5d72701246eabd91ad235d233e8aa94c091230fac9f3464b8c9600cc21c480186d60da482f47ff9f56388c0858e948f872c0c1c38c448f3b204c3a4880c8d93187caab46ab84b2196601389768c5f176cacf44a98cb60a1c35544a78cb60a1c3544371800a4b8438f43218b965e4c0ea421b8b4616949ab84ba83e3526c72f41e583825a6a0f1c793249d05360f885bf1e2605340f28c970cb2246c0f197db119d078e2df81f11e2607940f1814d192e246c59988911d0a30520f8c1e3029a079448d8c970cb207c449341f9a99615f42c08b3283e3001410d81f10cb21ebc64b891b0bae1b4c3eb897f110a49243dd87c32972078c0a6862f094e0f8c25481e503821f143e385ad065607e41908dd508261044bbc86612332444c31e82f1048258a2190c1612866532c4a29695165107e63e387c306561eeca5c814d0c5e129c1f181e50b5a25b440886610cbe15a4bd9924b02c107c610d84a7000a078c0a6862f07c612a40f28c970cb2246c3e187bb0f8e16b419581f112da20442b481f923621e6463b83211bd507e60e085d70b5a04cc0b081d9110e260491387772496199ca6341f18b7e129c1f181f103f61ffc3e387c30656246ca75895a83e31ffc3e387c30656086c0fc85bf094e078c0a683e30952079464b865912361f143dd85ad082207c40ff94eb2b860dc4af391e486e35de494383210a42492c2c58aa32152435c19c909a8643058419041f18ad607c417a82ad100646c43cc8deb064350cc36c837083f31f1c25385bf07c6246c3e1832b03f215dc408841303f60b344ad41f983f207fc20982cd1179086e253821b10020b9c48d83e30f861f1c19588bc843716fc25383e3225e07fc2b587c70f860cbc3178005245620040f1814d03ca129c64b8659123607042eb87bb0b5a086c8d8945102661ddc6c3421b87c605843cc8c772f66105c333865b059e0c4c7f591c90382028c3648a311ca638fc1d28e4a83c7129ca7d881f029a0f8c0f28c970cb2246c0e085d706421c741b9985501be086c09981d910fa22048bd926f119e05ac0f18a5b238e2fea190c4a7103e18bc1f184a903ca325c32c891b0382175c002896d064204cc0b08e3303b2221c4c097532af610fc28f4321894e53ec0a681e5192e196448d821b8f861eec2d68321043505360f28b090cb2325c48d84a703ca0534a3a879c92db1f0c3e2922b25fd1e76584879d292e322a3cec7c729f632145f194b12eb505362538c970cb205343ce85d70f861eec3e385ad191653ec1908be3026652c44b6479d829a129c0f28c970cb2246c58394fb1eae45ec4bc414d83ca2c2432c891b1bda16140a68c7a8c5f1f0c3e286270c5e448c0f28c970cb2246c3ce97db13611e760f296fb0f3a1f0c3dd85ad064228523cec21d0c4e088c3e187bb0f3a31dc7a84ded895232326f5d57f21392fb60e085d72d224d8258dce632c725de24eec0a31462397a4bdc58928a1256ebdd8fb2917b431ca8690a08953129c25483e5103a079418b88bd18ee105a4aac21f04420bc245ec4a7103a12a405285690b7e3c4c002831703ca1eec45e46c996364d2a254c1e51236325c32c84a90f8e1f0c19581e5192e246c32c87bb0b5a2554b3283210266200c36480d926b65dec43e917b12b64fbc5f14979a7de2baa4adc31f28a5255625381e5192e246c32c892716122f8c40e85d70f861eec2d683d112da04cc8d885692bf9249e467813f1d0a22dc60a48cfa3fe2bca45ec5ad13ba256a254c16104362f8c5848c8507a25d6a10dc7c70f860cac3dd8799043612a409f8e8489532cb418f81450efe3da210dc79920f22bcc09f88cf1ed1079664b86590bae246c25385bf133225544bc81e5124e1f1c3e1832b0436271c4e5881d0f8a0f8c18b87151be24bfc330865d1bd6106a10dc9c713960c7c40e87c30f8a1eec2d686990d422fec5ed858307020f8c18b871528f64bfc2b4890f181a41e40a288bc83cb196464b891b094e16fc4cc897917c617840e085d70f861eec3d785ad07a24fbc0b7888b03ca475c0998f190436321429391f511ea12a463d49798b5a129c5c28c8b094e25e42d68b850b7e266460a49798cb247fc48d49558cb2325c48d8955094d0536280814d0f4d25564bc895512f614042868ab492f725ec2df899923fe30624bdc9790b5a2e146458c8d0a1a29f24bcc97912ab16b45c285bf1332255464549798382175c2fc8933126a45ec8eb91fb03b2489c3dd85ad0f8604cc10d85bf13324fbc83d4955a3fe3052489c9131c71) (q (ReplayFast.packedGroup 6 0x32c78c91f510f9486668b8ac1195e353c06581e52b0e3c6277fc1bb03822f9a698cd53181e5a74c4d8d309653345c56080cb0dda0364bf041439772050ca7f8b2924322cc2594d4ff02860e8c77f94391652345c2ea8b2b0a022b04af38935127e24e447d886912c60c1c36d909329763814ace86f30932037c22a8b24a6e7032c80d4eff828653fca268eff2433208c1ee9655062e036405594d12432627277fcd43028653fca2683dd0f8207341de8d1701b22b040658eff26e6352277fc3dd059a0b248f3840d08263bfc77453739a2e2b0428192051272258c49f8869126a23ec2ea8307212652ec70293730de6126406f957588aa1482a26cd43028653fcbf7944d1aa10c860678320a9ff2cb46a78d431a2e48145a4893496632cc45964c5d8b7616f41dd4b49a3f6475cc224b319a863034902893523ae345c0dd96ac8ff7138c0a3c5ab0b761faa0a1ccaf1a862cc40a18bb90ff6051a45bd8c515811feeac187fa828f2cbc45b8c868287345c6a18b3102862eec5608b49285d050e0a38d171a862cc40fc94ff028655d44118ac1285e2cb449b926f07c2549c62e5575965e260c6a954ff828e2cc440e8d4f2f422ef61058fce828f350c59881f91a2e53fc5dd8bb7028e2d26499917b24222d249948bbc96935e845a454ff9a862cc40fc8d172aea2cac597814712664844ac194feaaeb350c5989575240a24cc8bd8d4f2f4247629c1c1c12d592cc65dc8caf1a86345c0fc9383158127eeaff897524224ca44fd8b30acab0f8496a564d8146397ab24d58b181206ec6a2958b181251e49368d46abf70f84afd5645a5be351aac3c87d22f6561ab1fc3e12ee158d6b1a8fc0ac7b2c1483b8407218d2c162058b0496934fbc5a456359f9e10247d34f7f872605d44de83e12bfa07240aa8f7f2b4d583e1e8960eac530f8420a561ba5be3032b09c3831ed536ce6d9961292635d8c1fc859b0b3224c2b09d4612e4d24c649883a6ac0b043c2fc55fd9e9e502c0fe55f58f7247e2af3c5cb295d509e06483032d6947e60e085cb24165064c1a898f03b6237ca134db98382172c1e3896507f647e40ed810f020236e28fcc87d23ae45ec49a91f8abab053489a55c78b96567c6a455bd8f72172c1e998352afd56de6a895b3a65a3032acfc50d2831564e9f78c0eab0f4fbc605557f83825a82abac9831aa155ceb558360aadf1ee43d98d52991310447e04b05882641a23fdc7fb191222dc59841438b9617dc499917b24224fbc0a147fb93065404582454f89ee1e941e687fb06961be4499898b0a9e5c9aab3c30f2d4e52baaabc1752382616aaa3c3952a5f08aca975541860e542aa97c095052d546e1bf83feaa2b083c7e7550d89c60012a76c4131ebd53ae41694cb84263f3aa58cef929575ebc961549781f6138c2ba93a8a8eb07543bb813328e93176b988c5ca9235a842d2971aa90f082c20a547586c20d94192822b28162434b5d85cea89f5f9483b5431879a0e1c2c29430a8570e1ca1543238f6a0944191953aa8570f342c283f928565f1aa26cdab1819512e48b9820a88303240ea543996625fbc587543187ee0ff4a15c5992dc944a638b9854817f07342f783eb278e02fc8a0455386fe0f147fc92970aa6154489488d4a84f043c1fd541b81360a82a07c3e71f810fde905838707ed4fceb3193f322994fd6560989b137a30429f3c5db30794f8636f86d91a41481e8c48a089cf71ec473d9206a77716441018175035d007e00f800d033605728cfc2210446467a3c1c5ef065a0ca43c187732dfd4ede19697b2a74f0b7492d53a5843a08848f2539384460874bd95389849a40aa9c2ce811eea0ae47ae53819cbe405c13290dea6ef3be487293718572416a9b0c3e726c14db61bf838315f54d8638b9378a55b425c956535b8b5e0efa80ad01520ea0aec77b52dba5b640329abc623313d4d2e93993450fd12316029866d11894c6e8c9952e9d93159c2b486869cff39fc6ff81811d914bfe3e083be929b253418852fda0ee36de6db905aa5c316cc17852dba0a60abc83652d19046496e82d966120ed48be215842d09b60012916d0631dc20afc856519b864a466a65cd77b0fd92fa665c8be907a6305a913d327055948663e08359069a4b2c3f551f7816e2a928fad17b23b34fbc60651ad8bba1ef43c387ea8b671c5c00285b29d6f178cb2e4e07a0ea3bdc15890589bfb37f412982511c0d37f66fe826b1d6d3b4e6ff8eab04b23b4a6dfd0631ebe0cdc82e4db785623be26becdbf1b6e0ac46be51558a5a60e224bd40b092d3dfe10e94f501f600147bf940a9f5f16348aa4f9389fa10c425c4e8d9b5630aa722ce8d1c8a3e4c15d8e969d1b3e2c7d78e8ca2b3456453e51978076526cbdc518581f600128acc4f718fd45562ee928718fa63628a5c5dd0a95444663e924aa173032456850b1a40a2c4284cd4cf0d59425e00c800b01a541feaba887ca00700248014dbb857e36ea83cc6210c46417e9b682aca07f071c96893eea05f00fc11850278a5a170280fc0f705413ef617d8111020a39da7ccc61f27493e361ac94ee8d53196c354471b8e361eac9264f879f1a3e1c7cc4f8d9f1a3ef41248f909f1b093412b8f8c9faf05a42c2901e9f673ee47d9833506720cdc7e68f8f2c7e3d1a7bfc049305503c6078914a846f0124b1c8623046d) (ReplayFast.packedGroup 6 0x47ec75943ab863a0ae41d54b2d87964882580cc13084305ac2104a0d870e618a1fac1e502862c045068bdf2cf22cb46578387078a321c98f8c0d23b2353c445917b0f66475c46a903f1e320ac41fa4c8790360e1c0b59679195e070499285ad2cca340c560923f1a2d2f7e6a88b2d141a2c040f28ac117be4c0c6818c838606313e1e698ac97bf2cb450697d11a9d2cc63b286070ec52c065068b01165a350ca158d5096032cc40f2933102865a345968a0d1a8635a465741e59a922c04627814319ce320c606925d195e07040f28d5107922b0418783fb11ae475c5ef41e582862c046278c83181a497465785f10d0a16449498ac11a9e079468b4c8399ce316e896917b11aa0f2cb754c4f8286339c5808d431a2e172c28085f9126645ec8968c0d02ea172c28085f9127e237c49a91d71d2a2b02608c3e9102e4504b2d926a830f07040c34c0f8f7620ca605c3eb0b292c065808d4898130824a5b4b0196022cb25efd1251a2d2f5e2cc96a096032f5c5068b0118120e1c2ed8bdf195e1f040e683e7060a5a7c56088d70192475c45581d5027e32141dd83bd05460b1436987ed227e205c1a78d51079a42925efc38717bd30265068c0d18070e1c8e94be78f82176c40b80be97bf2b045958d1697af35245968a0d070e350c5c2d205127e237cb4f4b2b83825a3a594d0932b8a52ea04cc09901263d42580ca0d1a9e3524596838715824a8c46b8a11a3ae47ec2eb9490941b050c67348f58bae5c74971969e8da31284368414382862ee237ac2072eb915562ea96a10b4652ea0a1c1430aaa562c60686f51a2e2b04a178e2b12691bd60a185552b16345c37a94f32fde302456098a71a8d1bd637a814311ea081c4138d0491eb1bd40a196490aa91bd637a814329e6350a37ac6f5028615546a78d492b16345c2ea86d71aa239ec606487f82ee06d237ac5550286345c37a8d43103e1554af683df2c0e106c167943e8deb562c1038d41181235146838ac08aab32bc0a186f50aaa21fc41182011f9d15562aa81430dea21fc6e78d171582032ca1795bd126a63346a945559a2e050c2ea86f510fe07046e7956f040253d407d89bd1582037c2d78d6f1a8a351c69585e507a6126ca008987131623d448485552cc5247e795898690ff345c2ea814310fe53cc560891f17ce32ac2819583196653cc6d88caa923f050c43f94f315823bfc68b85d5123e302428198b70bf1247e0a1887f29e62b0468b85d5141a59149968503123d2836ac1887f9dfe1bd40a18d1710fe2f9c45b8cab040e209cbdf85171582329c06580e51d362c9478e48b7916e345a4eed4372782504243fc6f5028621fc4ee8207104e0c5c96f81432a024a7c5ef4a0b90fa3c624eec87f0fe656dc6a1487f8dea050c68b887f0b22081c413860d2f7e16b42d78517226a4fd4699487f9582350c68b80cb285e24cc49a917b23ae3c64ac946f59a9232bc0a186f51a2e2b044ee887f29e6571c5058a0d2a02320c1008f7e90ff5e84a7980cb038217546a3887f2bcd277668b8ac10dea2c0468b814313ba16443f981750bde592c7a28a112a02321c1c9982e93bb345c56095c713b92c06a7f81c11a8662dcaf349fba0fe3c6237ac6f502864864a7989fb195a302c9968d4093f7050c90c94f30dea345c2ea89fb17ce32ac2808db093f7050c90c86f513f653ccad98c0893f74b7c37a49dd9e8a351237ac1430dea560c65994f32b06351c6a68d170a02175448fcc4f23e91bd66a786f5195e050c68b8ac113ba302c6a6989b170a207c69685ad123d277668b81e51581247e1f198288deb2b0437a8d451a96303c6d98cb08deb2b0468b8eff0dea32ac6568501123d1bd60658f1923ae24d40f2942f1a81050e5dc8b2d02861bd41028b008deb050c37a882713f6345c1ed8ac101962774981951301b228c40518e0296031bd44fd8143104e53f24eec1430dea209c4ee871730aa130468b8ac1019627ecb3c8b011935277668b86f5028627ecb3c8ac116022772592c0b3271e03f2580cd17181a353c577c1bb1ce12776608989b1a651bd64fd81431a2e1bd410292cf1582032c4ee8d4b1a2e1bb406c86df1d2d277637a89fb028608149678ac11a2e242e065944c8deb242c5948aef1656345c0a189fb104a176c1d1943915820f6ca888b01061a14143e087ed0da62774b408b2510821bd2485c9fb1652050c41283db2a22176c68b8ac11216302c62d807b25de34b4b40964c921727ec0a1882507b6544468b8ac101961f042ed87ed0da65fbc2ea850513ba5a044858c1118062f5c24d86f9061a4e6c25d49dd828620941ed951113b9242e0b4890b1a5d341e28281bb123d2ca65948d4e965f317426d49fb93f62cbc0a18825040a341668b8ac101961f42597c9fb165e32ba64dcac11a2e34cc683851709fe01f47848ce31cd52cbeb0d95831aa12c3e27691ec93f7050c69882052b0e209cbef89fb165e567468249fb9a62561c0a182052fbe209c4fd8b0f2b3a326a4fdc143040a5f7c4138d1713f6340cacecd171582032c03e8e9b19c638a2ac3c1431a62353ca7f8caf1a2e3d146a454ffa9f63542a26c6ed01b25a0a8fad3ef182134c677f8d311a9e586c9368be69a63345c0a19219158234c468b8ac1019648640a191f52d3a32cc60886f71e3147d668b8ac123ea2f9cc4d8ca6a3eb)))) (q (q (ReplayFast.packedGroup 6 0x475c795cf8903b5329e08982c502e237241018817194e205c935878f1e560c3cbb289cb138e3042795c9a1134a4f526fdc0d91d21329ea3b83e9159230648a0871d1a76626c6904a118ba2149c60e8beb180e2ffc0e087b31303178c6fd41dd84063bec99183ed000a206cbb88f4f14322b2407a89812aae07724c0c2030b220fb42a085af0c161394bb880df1df600147bf97cb02aa0df49dd83ff00e659b446d497d8db61b6469248d99692235a456c20326910b1608982c51036221e06c82c79f123be2162c11302e2174479582c51c460c2c0dd82c719550c2e5f58c1d18320c1465342c7860a509c56442c58bda1f1c1f482c5037644b41e58cab111645ec86395dd23ae23540ed810f11b10b16b688ed91396307460c8a5b0606032450886d91116235c18596a31bda57641b5897d2d42220c44388ad13020b1416387d3054608943bb83bd06ca16e40aa93b3047e50fca128eb092fb06e42d283bd0fae0a8c4be88ad05893cae101925d1df60fb4002977101ea3d3c1f88fc117ce37ac1e2830f13de3e9caab831a9a5b1e2492a4113822605c41f885d1041e304c2be85f7126624d449f917b23ae237c69681331bda504c0d68f2b1c465a8c8968a5a9e570fc476c83e92b565084b688b1925e21c7418d800512d2023c7a84ded86fa0e5472383fe9a5b4d4ca6281d4982730545628b01879606eca13430ba25a304c5ed4117960234b474741138ba205c418581170afa17dc49f88df07da3bec0ba81131bda3cacb514ded959e2f9c97888d9add62b22089c5d102e20c2c08b8efb000a0fb40ba87c71db207349d4980f281a037c0aa913d0ad207e472385690afa17442fb893f10d2237c0b883ff06fa06cc03984d10192044a268c38514e1045e6ac8ac51df634dc1f692f11aaa13e41878a15000a05d40648187196a3b640e693a9121a037c89e81170ad207e2185c1711df60c2c0ba85d10a6a134446c8f2b07f6235c46e91d7249255fc6f64f2b8ba231642be85f7126a24fc8eb88df078a35166548c8789ee3a5262cc3c5196923665628be711b1134618185d1158a2a2c5f3857d0bee07043d98933126a231c8eb84d107512f9e1e28a8a92f3431c1f990b291b315f4beb430b82e21f3c1f885351df656ac2b785df2efd045e06481173096219c62f88db03f70e141ff41f982aa25e20eec30f061631920b8c1dd03f22c240a283f1073a5dcc29a816102e207ec5f38b3a83f714d43e7877f2c0507e60b881f90a6a07740b083f1073a5dcc0a0881b1edd07e60ee97730a6a05841f8839d028205c40fd816b263a23640fc8be7902e3dba46cc1410ba214d43e791cb20f507ee0ee853502c25dcc1f8839d028205c40fd858102d64914c58887524de475c46c8be7296a35125f3cbe71abe4a8c56741fb8282160429a87cf0f323db48ba8c87300107760ee81fb18b205c4579969d164e28dcc4d8b2098b305c4b4e8b270bc6206c2e885272cf24c9458887af038228dc6fd8b2097bf0f14b754961a25a453c44541fb83ba07ec5888a37078a07044acc5d1284d07ee0ee8b3702e207ec62d8af283f72cdc4ac8b3b039a3c4c51b8b27061e13e4508886512c238148db80df0de6352a0eec17117be07ecb3c81dc83f705ac711975b03f507765ef81dd183205042c0924524de23641c3969e97bf05c45ef8c5910364c942d69665028216040b58387248a62c443a8ca3193a1a5ca604c5982e259e45efcbdf028216040b58387141a62c46f58c8715152f7e0b88bdf12b30fac3e381cd301e25646084bdf828216045ef8d5f190e2b3a5efcbdf02821604922887523ae07541c3926f11b20afc1ff41fbb1d22faa0fcc1dd183905c60fc81fb15e60f2c0b841f983f6050429a81f9312e3162580c7c71ea507ee580853503f2174459985f7127e237c49a91fb23ae07ec1f893312d1a2cec5888d450f661f5c1e282bf07f52c060fd83f116024cc4b464b0182d60e1c5804d53982a2f8c2fb838d12752c06a528d5283f707ec62c893f11be2c0417d83ff070e5d945794c59a23a2ccc0ee8c1482e314d40fc8c59028205ac1c38171294a305262ccb332f2a2bca580c1fb07e2083458083051f4d2c065808b3683f70fc41f69219042607ec16682cf23ea07f20fdc3f123da3cac10983ed1e9e07ec60787a90662256a0fdd1ed07e23cac62c8c972432084c88c8f9707da3d3c1be85ed05b607ea90cc3ed23da3cac62c8387166e0c14c544c598a6a07e4c598c59166547d62bb8c0ea3db0fc48ecc1cd07d65b4c2bb913d181542562e8931103b20504584507f8aa62c220fdc1fb0b5e16e42df95a730ee50947484f97843a08ac7bfc3ed1e3a3d3c00284969e572c442108cb49e3b0fb47a480fb0aee07f277fcf471f8614dc7e64d4b9a964942759c3a11865303e4088c0f102539c61f591409cd70fb4715c811101e15dcbd24db387da0bd26a9d8b1196935162e88d449a9b4f1c6a5c3eb0aee4ea26a3c3eb039a0f026a2c1d5294e05045884d419f2e3eb412c8e1a9a6706947e74d318cd6624a696c7130009341e38e80052455341684a902b06de4292681d063196741a41b5902099630fb4afe4cad8b5e07da655c3cb02de48d2653c3fb229e235a4a0c1451281326e98893192eb12c060ee8b00990f0c3c3be4c13870a5a2a5efc1410b021744922887523ae) (q (ReplayFast.packedGroup 6 0x17e2893c5010bf224d48eb88fb23f63caa7eacb4911ae5a7a795d5d30eee1b5c3eb91df260210bc89341fb96920bf446b81fa887f10fc2a44d0f843e088417741238246481247ac38711e9321e8ca86e888df15fc273846e96032f8c1c68af2941b03246fd43c1a8824c64b5141138782044c2e88959860646da1e0c1130782283453e4875a8662cea1e0c3c10ba2044c0dd84cda75e21f479543c1878213342c881130ba2256452d89a1134a2a2c0ba82030f724ca4900898706fa13448eb93f9036225a443a499fad8a2ffa4acc3c1099a497452d477dac8644e230ec3cf03761ec4b9944cd946e268c4cf81132fa21872089c113099a307c56885d1160113361e081130ba214d4293877d198207045688959167a164410184cd1ac24cbc6938d65224a032c3d9887d0bc634fc28b8fd52666343a266c3c10226256459e8ad10efa33040e08a25144e133446b91d70e05178e2f1941692b3044c3be98b519811df60898ad10782497459e858102820c0c3be43c192b228349228959223a24cc908921707824ca4636442186fe29f21e0c421242e0f04643857d141a547c5f1509581922b3a643d09508420f0490b8175223a24fc46f893523ae3db45068a7d190e31fa84ac3c10842447449a91d71266484490b92b5212949f6b258022a4a306ec0e08beaa42f25649229251242e15f42e883cd2a3e5f5c1818a5aa4a349144ac911d126648442be85d1079a4ca4beb83031515485e9228959223a24cc908857d0ba20f3490597d7242e1ebc1be92511db20bec0e683e71eda60c4c07800528160ef472382df2a5d49461f88213281d49165628959079a17441e08cb50382509a1e0cac512b217449228d5918261f041e683c1166607341f39831077a0b341819068a48b25641819766a47f0b8c860453f8b2614fa4acc113084233041e281c112b22b42210c11308422cf45688d5b223a24cc8bd912d183e3db4c188d3f01be26ea210c1130842356a467c0cf0282233a422c5b3085a2114002522b819e2ac290cc2c11d2147d64c3920ca3d74ca48f589870eee232475e487582ea04cc0a7819910e940a61e696b520520fea045c6951182022a899c4ff00fe5412467c8cf03a9326e3d88c9a9d7b07043dc83c923ea490a2fac7a52265168e2d185a5037e06f42fa8ebca3eb04ccab951eda5be294a89cc431219d29e654097c914f1284618492c890eb0764a0581b903ed21ceb5796808c3b1794293816b0b021e94508887312420f341c392c106f219d489c83750ed621d434b92110ba2283430e920aa36f0f341fd9427205323542d2927c9f2f0c3c9424f6f879a559a7b6c0fb30613a56166905a9cdb0f24ab34c9b870a4802596c21f043a0a5a29ed3550a7928360a28a0c94231604c71461d8f6e1872506c37f2de9249e90891d72602482a1e0c1410b0228320b8c1cd07ce5b4a089c92702e20f042c88b2d02261c8440d8a1131ae4c8427295171f2e296a508c3c102265a7459689271cda545c5088a5a82272cb4a8b81710782044c40b93211832296c187892717d607045968e231935044e59681450226249c29a8e951cdb249c5968113078239b40b84e95a0f630749bf8bea9cdb14d43cc820307da3f347e083c52e952cb61e08113124e29f40b88b2d17c6222463d4b2d98da080c94c4927878259e459695170782249c2ed8817165a05140b888ad0ba2306452d8bff01963dbc0ea4927965a545c29a8113165a05140b883c1115a41ec60e8c1914b6249c18788d72a352cb61e09679022629f4646830f02e20f04456976517c50f0674a9029165a0f040a285d10a6a447499c8e6c87830f049858b2d20523a54a33911d183224fc46f8f6c965b3a540898be303762cb4814ce950226322ca8b8c149f0b1144273818d26f93a5674a81451f0a40a488e893523ae5102814cf851d2a05141e081710ba20fc49988efb1aaa34dc18784f9205232d492191d711ae31641fd5029a662355460580df01924c147024f859d2a0f04562911d127e237c9988ac91edb0dfcb4f4e95822617440b883c1194f322c0ba933114fa3234a57850d1b91179e1e295668783329c1e08113029a1c541f688130f523a542f3832b244a32d44a08cbe8bcf3a540b88efb0bce60c406f8f6d128226ec69e4f6d8bce3a541bf81451ab21dfc49388d72bb13a5608981711df6179c0ba8c8b18fe447427b8dc9926a24fc8eb88df1d290f061f88833022614d43cc83ed0782431c87483c530210f061f88833022605341f6880d0f52203c0b885e702ea14d43cc85d12752073417682e705b60f048868dc9028a3d8c7c2830f300137266458c8d2ec60c3cab3836b2051329e0898ca70376545c1e592211915329e5f18c15128230722f3c11314fa2b144a08ace858b32a4c4d8ca28227044c16281711b92080c65387bb0bda176cc5088170b22635c2728f6d0bce3e5c4448a030e1a34827cbc5d118322fac5ff969d260607040659125180e2fec441849b086263422f3c1711b92080c2938a5b1592179c896816f2d3a4c0c914888d157a2aac3d0857f29153db60898171058a37241018ca70ba23db47cb912d1112222c651914fa3ae55fa7cbc5db102e17445f58bff0382032c8928f6f910623f436d94bb1f26126c5fd9681180d3db60898171058a372410185d114b606ec896888b1ea7) (ReplayFast.packedGroup 6 0x35541f8883102460f341858cbb0f7247e4564430b9aaa3db41f3830a92db0c3c919492787de431a1a5c34b015e249c53d85cb12c20f34ab3896594b65fb453e4961983e5fb46494927869602bc091811303ca151c49383052ece5d9460e492798b6307a2a7c42b085a54321a5c0af024625841a589270b96153c6368c932b3e29f2493c123015e0fc44b0834b022607942c681750bde592c41898311eda0f9c06f85210b9616344b28f6f124d25965688abd079a13d4876434b9ab6322c1e687a52a025d3465a88d51eda48441a58d3692c3048c057811303ca151c4b085cb12ca25b41e29567078a2b444b78ace92db330465f83cd0f624ed24b2c123022607942c680af07e2151c4b088311eda0f9c29085cb12ca0f34ab390ed09ea2af24b2cd65224e349a4b0cd5b1ab25d9c1878ac483c70fb4ad040af815e048c0f18cbb1aaa044c0f283f11bd6154c64685471066357c4b08f23183125866aa83ed1df60c2e56485211a7613dc87641e3815e044c0f2812303c6151c1858e2314f6172cab38a7d0c3b5fb42a98bea861702bc08981e50246078c2a385dd07da3bec18585cb194e153e2e5855306fe5d8c545430b82260794091858d196a322c5628d371ff213e40998521249e5e1c85141e3815e044c0f281230b1a0fc441981e30c3a0fb419090c72946172c5f38bd52141078e05781e31c46153c928830b060a32aa185c5cb0615153e65a8c151ab2175c4b041e38246044c0f28159015e0fc4419858d02ea0fb477d8521000a0c840f1844313de288478b89a0888725b495f41e387da078c2d685af12ca203c0ff850d061e153a190ccb51ab23c5c56240af815e110c796811303ca39c40578443024617742c68321160e493c2a284290f0e1c6c1f487c724a6353483f863ca4a71e1c38d83e90f8e448c83fc2a903110c8653d81330b96472c1908bfe9ce302bc2218e711e5b3064bf68c8c9ce3044c0f281230b1a110c057861d94f639c4bf6861c9ce332448938c7a9a9b5fb44e34a7b99165fb460a40af824602bc5648a7b07d605d49d480df1eda26ec69d4965959e449c55a40af87d61f1c0e681230bda044c0f2852d1eda02bc2ee8f2c815f048c08981e51eda0fac0ba93a90a4229ec06f858d07e220cc73886f3015e14341878964815f044c0f280af156929ee6aa8123158a0c3c08981e507e22b146aa83eb0f8e05d49d485ed0b1a3db469b852109f2259441985dd1ff65fda4b2ce710a9f0b6c844444382460fc408981e50a8e20cc2a7844312ca30649228ac892cb044c0f285470b1a316c30ecc1d224e2ffa221c11303ca4f1c7388d4d0f520fac3e381cd301e05d476c8f6d01ea341c002985d0f26110c804454f8226079409185471ab2175c6aa8ac506f2346a091c61d0b96048c2a7925114f62bcc59b8b11078e2594b754a7b8c3a4c5430e854f024635a45f5461d82462ccc2f3cc031829153e1f8854f1062048c53d861d20fe048c2a783f1106229ec2f3861d82260794acc925315e62cf430e8b3aa4a70ccc1d19205126645ec8968135183d29ee2a78a7aa0ff2bcc736d7ed1611179e902893322f605aca56912d17c5153e2a785cb0246179c5798a37166e494ca5745e78a9e0fc4091820d240a24fc46f83e91f820f2c1c3969f1831153e1f88123041a30541f4811303ca179c2a797ed1915179e1f8883307963f4a2a7c7c70bda14b42ee879125b2346c0678e91284a29aa091c5e70a9e41fc736928b024539b62e58b3d146e2cdc7368b10a5170ccc2f3854f20fe35a4942507f96662e1665a97cd1ab5153e1f885e704260e8c0b883e723ce059c06f80fb14f6153ca568b848a9f28dc59e8b370a9e2c9a5c2cb85026a35825c2d205127e237c09a838725462b4253dca7b1665179e1f891d920fe172c5c28a37166e179c5884b8587e241fc8ec8b851ad232ea5c2cb8520ff0fc48ec82131e3a0fb46aa8ac51a6e13e42908c591fa1048e091907f1621048e6b48123027e31b24b7c7b912de4ca2942cb11026a33025c2c387170932f609f8ff894f7044c0f283f11062356cbe897cf1ab25664645486d94f62b34a808a888a9b540465e43218a020c821c6c3cf10da0e3409f85990a9949162e581bb225a222c8eb81db22f624ccb029764a42f139c9d1521587de2fbc86351278b96449a0c4c3b703120ef2255c7b30382172c2f084aaa40749548facd0724990fde1e683f68f0b1ddc3c251df9d4a47d28dbc0c91df144e6285928a98d70f3463595f5079a31bc1bf8abf194931ae1e687b122725d248fc8c6a86470f3419183faa27350bc3519151126a10bc09991fb2faa15224f0c1cd07ce27827fcc3c51e625b7cba64f2ba85e4544c6286a31e3324d409985a5085e47ecb6087d48d47032c351942e9e2f0f140e085d7284d2afe90a942e93c3603ca0640af8baa02bc4f08aba815f13a489c80ae93c3175428085f9126624d40c691d711f647ec0578f2b157d249e0ba81cd061e52bc2869763127e0dfc46f886913c25c540a8815712190de60658f172d350dd61e485cb0f7260d4921432391aa249c46b4135a40a24dc937893324224b042c287a5079a0e1c0b5943102460de4905964706ea062c09a83228b4f04cc2afc3cd070e5bcc2a6d20307f2157c2a892fa89574a5c7fc88d711be15348eb91fb0b4e12ac78c5139a7f6))) (q (ReplayFast.packedGroup 6 0x4d477d81c102ea06445f38acf157a1ecc2a98a7d02b22ad425584e9255e13446f497170a390a560e098c51a4d06be0c881af17d6491454541af832206bc928829514b663145ff4295852a36e47918ace852b172c2d289451b7210820d7c191026a151c2ae81911c4604d42a385dd07e2083c2c680af0c3a17b491488150f7615dc3d498a12bbe0cac18f88090ab204cc0d881af0a8a26fc1cd829528465a943b145598c3a06440579229026a151c3dd87a9102a25c43d592510b1a172c6c3924310fa22048bd88b92242271c2ac9280863f562418f8fb48c3b04d42a38961265a169218fc31f13b516962a98be28abb187463645598eee250a0dbc583193906460db8559032229ec1e689650aba0dfcbf68abf17fd15762e58be31b62140c1d445598ab2172c0db83cd026a0644c188f6d01be1574ba6974711ae16947a9455d94fa26ec63f4559836e0f340c88c8b158a0dfc90085a50b32509a106cbe32e9230720dbc191041a25841f8820d041e04d40db858d032202bc2f687c70ab220542ee8ffb1d3603244b24559832215641068135036e16342ae85cb12ca2224a1798c50d46454478c8c1c8abb1564106819112ca49145ff4559841a064453d420d8ab22b446ad81353062037c10645598ab20fc46058191026a02bc99895ab0aba1ea477d83eb0f8e03640c482cd1f123b2c1818abd159e13a45a489352ead157609a83f118163bec2ac80df156a26ec68a455987d602bc0db81cd0f8e603c50b95891ab20644645837f158a346c46c95d887535fb463d41fb8936485a0dbc113158206446428d431a2e0dfc0db8d51079a2afa0dbc3f10226350c68b8ac1032232144448c0d1816037c1f587c7039a17bc1bf8135015e1c5477d93312b5634bc6a785df0ade1e8490f92f70b8224cc17d92c5258206341788d472cc608ec18e855d06ed064609a83f1032207ec3f981b70a8e0e36416951483f707ec0c8838d183e4914568438d826a07ec0db854703220fc4ad585770b9604d42a383f1041e4b346f688d711ba475c92485f9071a140cb5081bb17fd07ee0db81350322151c6ac85d7182506de0c881131a86303468b912d22f624cca178ac0832304d40db819103f6172c76c98310fe604d42c681751b46592c2a383a920525d9c84a43a982ea391c0fc940b060626820fdc191026a05d40898d171582140c6e4942e836f064409a811307e207ec0db8d510a8e20b41f390c6836f04d41f581b6871b2b3c1bacb49156907ee0c8813502ea0f0c9d480df03f62b44106c3032f22349a0fdc135078606de0ba93a901be06dc05781cd0f8e603c08b8ed9026a163406f81751df603bc07a8005004607e47c48e4703f608341ff41fb91b607ec4338d3d159e4bd4692420d89a20e1480d8c5483f7235c46e8b4924922ad490f8d14836f044c5608d170a06612a0c8c1350226350c2a38d590b1a285450b81cd02ea3b6448681f918be07ec68d4135815e0fc40c881b7041a04d45998af3167a172c0dd95970ab20f3ca2e921d160e2c443db87b51cda044c1fa85dd136626bc39095990f2244fc39e874d07f63f347e58fc705fa1b8209ac135036e0dd449d98490ffa2faa09ac1b706ea04d41c685cb0b0a61249028d5316022f8c49a813f23ae4cec0ea810b14b50e3609a8375036e322c1c68c14826b0e8c1998375026a24ea1bac1b70322307c98a8d5a836f06441d48b33167a172c4b78b1111e60f243dc837512e62c2419b81b7119a23249248987306525ce2e58b1107921ee4c1a8375026623cc1be811307ea25cc2ee8791249e15ec2fb8933118e3af24b9c5cb16220f243dc983511e60df48f58b3a92df0ea40c88b3d136a26c408983f507e205c41f3856b02f605e41e6896f12e644641ce90a492e717745ea496f83222cf41e683f1105a084c7e943a983220ea44b9819117090ea61d4893b02260fd44eb87c1039a17741f8817107ce15ac0b3817b02f2603ca56896f17ab1e447a88b2782b6493a49dc1911ab60f341c38d1b0baa033cbe383f90b4a5aca1d4c191075224ec4b9cd6919825f3c942493b874606441d483f102e2059ca56893b026a3592422c6250c6e211249dc19107520fc40b88167295a24ea4b7c3a3032204d4649493b8746481449a81350bcf47ec8eb98451a4d0ea66ad97d11ab10c2e1c38b3a83230c2c1d4819117aa24ec2f34191815e0fc44b783c503220c541f683a1192e084c7dd496f87520c2c1f8893b23b22c4249dd205070e24ea2f9c9c731e22f8a1d4c2fb061617cc1e28bd5032302bc18583c50e2a4cc44b783a9054636cc07d9817146e2c9c4b9819092df605c59d43a983821ecc1d487b30b9623344639249110a25d490285f9294e1f5c2588b208be70c2c2f9896f17ab605c5799245146d25be18583f123b225ba2f9c5f306060f2c52d45f387e60fc4109830b0b96044c1fa80af23b23c745888be719524814184816b09ee24cc49a8c3524ea17cc0c688fb193a01cc082810b0b161a949f98ca2960f2cec9868c1c92df605c588483da4b2204a2f3c3cb15e50c2e599830b0bcd0d2e40a883c86172ccc05783f126623564b468cb518b2048e3d981c10bae0e1c1fc88d511ae231c8eb91fb0752639ca5340af815e044c0f28123069635546b085cb06163064acb8559079e357c2a3974d19190c2e057834b1ac2) (q (ReplayFast.packedGroup 6 0x10ac422453b840e35ba294c7c71a8d08de1a882368a2b12cc32544d986a65862268c5d10a7512f60a18b8e89571454384447b965a60621e0c20131450ea62e984bc86f3164c23d4371872a45aa191d6d127650c7e12c986c8617205438642c58b6a47c214ac4ed2bb5078e2eb8e8883bb382c476810511dd06de05b8f64835f175c578837915d906461f382c4830f130c71e41138202384a05fd287086902be08980af017e07941fa85910322353c0c3932e832302fc08980af1a2e0fd40f28191195e07045608889224a303443e9211241a5f4c6a84191817e044c0578d1707ea2b04444925d1819061e05f8113015e345c1fa85f10d0a22245604135aa022b42092cb111612048ea808b3c81c70fb422140bf817e048c0c880af0b1206bc0928547030e14ac99793032d0a080c92883a931be04d4c0480e2830f02fc0d784d903220c3c1fd88d511ae48448eb818703824ca43814187817e048c0928547032202bc2ec85891946061c6364125835e02fc0918191015e0fc4092882109b206dcb6d8133078106de88c839d2165049605f8123032202bc26c8529061e06dc3c896db2af604cc2178323024906de05f8191015e17642c483f1223206dc6938ca3164252cc63d41af817e048c0c880af0b121eec40b9177035e151c99192511c460ea489285d5019621f48eb96b522f6235c18783f903ba48a43d587a922420dfc2f941dd911230620d7c0af0b124a4c40b87bb07e235fc104932503c627bc4d88a0314320e1c59541259a4e358459e80cb0a0a0e1c9de88d707f902fe0918191015e0fc405f88212b32036418180c91db60c541cd8ee9070a0dfc61440bf817e048c3e08191015e17642c48125039a49741f3830301b206bc06483f122320e741ff8ee311ae0f348eb88fb1a4e15546b04125817e048c0c881250a8e0ea414a8960835f4b64b63967482b7173c4f040bf82461f0405785d90b12205c8bb9599017e056a0c3c37f036d056e057871b07d259e48f091410f521c7438c83711a9a448a091c191015e056c0d781231a4a32fc2ea80cb078a061ca53830f10fa475c90888d726524a5cba68d6506160774648412382b60644057812304062832091c123035e1342091c1af02b6064405781233186176456c881b040605d4aef8efb19620c7c5014123815e06440d7815b0bb20fb425586b110361c5400293251c56053407780f50aa627bc4d883c50245154e96e93d28957175c2a983790955154e5908d2111ea328a0d7c15b032202bc2a981af1aca349414ac5d512b106be057815b0aa649740c8829516422cf406587b1241a06bc4c34295815e056c1f3855324ba06442ac8295058a5f446938d3f09da157636f8ff48ab3175c18783792ece349a2a9c1cd0bb214b4789977e89a302bc2688b3d23be2c42268c4d92fa2048c66044ab966e32ec6f58122852b2cdcbe88d60841b01f4279811a82b70644057820d02b644b4444888b1a4a3a94651415b82b6064405785d9183a2ffc5f580cb0f662fb4798877725ca2f8a106c191052a056c057820d11123484692967926b2349a106c0af183259e41064295861e5d9414a8c1c841b02bc2ec8c1d183e0834c5e921a82b7064405783f1041213448d5815b103612aa268c30f09a25d9414ac5d706f22ffa0c8c55315a20a540c880af0ab228dc2a38a7d2a02497454545598aa62b4414a80af2f9e29f42d396da8aa726944d08295032202bc40b81e28a57358465d9501191914a659b8d612f9a32ea26cc3c5079a330214ac191015e0a54c618acf1342080c2ec81752bbe49746588a8b15a24ca49088f56852b02bc5678a372fa22b4414a8ac92cf22a2c5f38122852b2b3c51b83871faa2ad20c8c0af07e214a414a855303210a5614a8a5b159e4d6456842958a5202bcb4e9679157a2ad452d8acf1516126c2ea84d91ead056e05784d1052a2bccbe88c1e824b02bc1f881252db6056c099852b1806472c2ea8b208a572bcc2af8c1e824b0fc488c91d3015e16246bf89c715e614ac5f18c1f197a049440b8beb22ee4f5214ac29518062cf21d4c3a917fd154e2a389648a572bccbe78be28a53296c62d8ac889a330746018b3a895730646018b368843195c353432b9cd2395a190c75520d10c7e06585d506f232ec69d8bed09da1e12162c0fb0e2e145c9bc40e397fe27144e48a5b183e2fec60385d5224a17943dc849b10fa220c58788f7031a23f437e86fb0a5214ac0fd80e323f906de06585050baa4a8c46b88dd23ae06da14ac5d703760f3c33187b10eee46bc09991c4836f23fc9e881d4835f175c8eb91fb3082476a0adc7912af65b6c0ad85db102e1f9c604943c83232084c4c4135858a2faa057c113026a06440d78d43196a06dc2a38c8b015e54046ad40af835e044c6a181b7142e28541a580ae836f06bc0c88320835f064408981af195e070445b41af832204d405781af052a2a2c0db854718da0dfc9988cc1079a2afc65141b783220a545458135035e05d42c68cbf063e33041e68c9b18d6232c61a81592e2e06da18fc191052a32fc5458135035e05d477d8ca9243e24d449f91d711be351214ac135063e151c0d780af06564cc41e295f505290cae2a98a7c863f0c7c0c8832b0b962b445f38acf0aa61ee44798a7d306a0df48f5431f863e0cae0e085cb078a509a18fc1af07da) (ReplayFast.packedGroup 6 0x3be416090e50eae1bb229dc0170a7614f464545818db21b7c68c453d8a7a005c09f853b02fe2b140648581100646f4748841107063b822c0cf470822584a29ec0170a7620b2262c0af152e084c0648f47098a3a4229dc6b1104e14f40bf86f102c2050c3cc85810ba205047bb853b0aa26002378c6b1104e05fc2ec8589017e1db440191bd138a104c37884e50b1217647c78e91058261dcae686c52d8e1ba23b6c0bf0b12176441385e902fe46bc8d896250eda1dbc9cf8ffb1d4230b4207840906260b2449e8d048d6302bc29e8c748aa30c1ca768f468a7b04fc0bf853d02c231dcb09453d82fe02fc29e882728da1bb406c8ea1081e104c1898fb28a9b3d547ba82c11d0114f609f817f015e0e7488d8f6b100646f44e38ee08a7745d4540853d14fd14aeb638c86898b200c8de43c18c466192092d0b3200a104c15d9062802f049400b83c114062b120d7c58d0285049600b8125035d0cf611382ff1f15049660a8125002e22da0e1c58d250e31f4c4341af802e2cca0b6c7c107ba05b493f92090ad61e1ca2841258d62005e1e0833d035e005c09281bb038632443d883a9ad8a31ea0e1c2070386050c0a2879901b2131441386ed0a5614ec56783a90db6349229dc0d90db21dfc7c48f0e8a571e64c0089731591131606c87990fa245d47c48f148387081c2ec853b01b21bb4c2181c313922adc06786db1de5070e2ec853b1591049606c8a2f1df2209c376821b075228da00bc017104a53cc09288cb15d504960928016835f2094a798a2f222d049641294f3101253cc2c4929515e5005e0928017035e13145f187210dda070cac588ed18de0f4c1f090c0898b13146478799098a1bb4c0094bf18f11316413896f01b246da0d7c017035e14ac39086ed028605143cc84c520f6300406786db1f064ab4787452b8e421bb40a1877f0db21e6487141af802e06bc3cc84c520f6306c6008827019e036478a41af802e050c3d89499112615442bf897524221fdc1e18207035e3064bef8bfa835f562c7b488270a55005e10385d92b1a02fc29d80d90dda005c0d78be114a6070c1d441af840e1764ac680bf01b214ec3768017035e153452e8c010db60ea22a6c6d914b60ea60648ef2802f05d4ac595df1d4230b42048016835f176429d86ed31860ea406c85d90a7606bc5fe80cf2fc106be10385d90a7605d4aef81ae898b562c46d43a99836562c2a641af840e05d4ac5950113d62332092c125035d086e10d8b390dbe2c7a10dc6d90db62c8a0d7cb0902861e640b08874824b086c41386ed024a036405f82fb1d41049610d8827035e28bc0928af2835f081457a81af1455086e51791ab1c6608142728af515da175c36f83a904350496a3681250b1217641ee9115098a636c765433d8782285419e4a19815e339a50ac0af14062a6a2cbc4f90b2d280e0dd93af12e221f45eb49cfa0220cd484e49c98bae1b6473d49bb93761b6436d8cd8937733c436f8cd4911327ec77c433d815e2fd44408889139e26ec2c8932f03ca176ca2f80af01b227ec63a8cd719de5da436d8ef306921f84b1d925d2c722724751833d1db927ee05789c6939f222405798030f3226ec7e649c9815e036477b89c78192033c54949c59d42537c4dfd6c7230d22264dd89bf015e2fd492e8888937f02fc37891ab10561d4c3af8882937702bc1018bf491734654375488381b23a821e0c3c11ab6220c45c8b3c92171b7c78847d181921f4245ccc9329e6242c3cc8143040e051445c8ad112e703247a692ad1d31242e2ec853b040e53cc85c8ad112e6358c4858d288b2f06ec0728e0510c621949fb91d70b2e5a824b9c1e3075203643768d230db23a5a1d4c6df07510f0664983c112e526c6bc581fc92e702bc6768c17116e2cd21e0c8830782050c59e94f30f323594a7988b921d2209c6b086d90dda438a1e0c97311062cf460f94f30bb2630cac6820702ea577c1f083c11e9e57f42078329043a594cbbc497391062cf4ac58c1e91eb0f447b088f492e30f5cb99496f8f32209c8ba90e892cb397c0858ef892c3032c4fd430d861a44ca4acd89b19bd250e9ac8cd8927702bc63a490d921a298c0408a90921b01f403d8c3891ff08247dc48fd815e325247acc89218d23ce20788ef881a3f3a476cc7b1e8a31b246dd501197d23660578a9a916f562c45b48cd87c257f2444d4f31111232e1028fce916f356c645950119691ac60578cea878316442f48175137a58fc1f085af0b72072407d80f50a760ca4a9e86b107820e5c0a187992c9e324c45b88b98efe359245bd0c5213e0dbc81d46b787c21adc07d93e491271dfc9a74889815e220c63a95011929220e0578cf4910302bc58b48458b1a43f4bc54841880a102483148099126050a10dc21b2d591ff67709063057640123f3c5710ade62fa0bcc17903925b4a3dbc20f1f7d1ed672180ff1e4d1e861668eca8f0b20b4859470d8b5e577a37fc673047a5b9c37f414b806e052a384c2af05623e3ca2d8e908e07032491546fd8f625c6a37dc8210a2e38b2370d0f5282a3c22358d771230a5f2a353ccad15b11a8ea04985c8d0b4f243cf46638b1217649a380d51006410232bc9cf0461192e5828fc08c3b19cc38042c58b7a0b122f9d22f270d169e07d93608b4b0fc464b455f8c8a4f7a2acc7292261155627688408aa7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20240f580d50eba1d5c86f90e5062a028c15c905b059240f47e78199034a1e7c85993a104ae433c2598b5c81ab036477c8e3321b24e8406a90cf14862e6408184651e7e3f3c86f82d30526556c0518b5d034a5ff20f9c0d91df220240f580b91cbe07cc98192b10a3216bc86c8237021a43943a0875121ce61542488a450cbe130c3778f3f05ae3a0a0f9ce5f01b23be440481eb0cea43943ab8e3321b203540f946759cbe036477c81eb062a19d425990cf23061b3616090168d6312c425990d908fe433a0f5c1eb177d1a9e169903c83d702e41d186cd01b2176c3e087eb1df21fb432e918720b60ad480b987529ba3fa48598f791cbe06045179699063609148c781eb076d19fe51d8ad500fa2d6a33aca4316ba01fc5cc45819c66035486c4237896207ce0868a4283d70b5c16c82d105963cfc873903d20b61af4a9a80ad2319017633a805d0479035625884af0b0102e60f580b910123f3c102820303e641dc06a823703ea431c43a8fcf040a080c0f9907701aa08dc07d800503ea03bc4499325029a19fc11680d92ef6537a33fc7870f9a2b6a11bcf3f046e28f451f8a29071e5f34527438f87da1c5471540d583e641dc7e78203040a4ac428c85ad21b24c940f88a4f147a035451f4237820a040435341f39f9e080c10282fb062a036477c94b503e63cfc0fa82cd117a416c1c780a31cbe0ad480b918322fe08dc867843521d23de429b8a30871f07d486380d91df2080c10292b10a3216b486c9325071e397c0868a3f0792293a1c7d621007e0ad480b41f3871e028c72f80ff03e50e3e9588519266616b486c9325020628fc5148a3b149e29141c783c90f72130c3fc41f3945229040408a3a81db1d3c35840b983d6202407690771f9e080c10288db10ea431c0f781f303ea22dc05c830f149e28f406ad7cd145102e679f8de31bce2e2c5bd8a3f172e141408281012652436472f8ef9130e180c2fe8ce3007647ec439847901aa1e9c465857901722e54873867f22c5236e7e7820507da431c46d8b81078a2e4246dc3ed218e03b483b88db061e0f1451e48db9f9e08145c940ed9f9e080c10280ed116f2e045c88ae3078a431c1f697cd178d03b67e7820501da07d416d88b691975c045cb48b7a18e21d440787bb0d9903b67e782051e7e078445b80ed218e21d643a83c5079a2e1a076c2d905960b44873905b207a02b402b88cb01da1be45e548cb90ba20eca998245063522de1f690c7225e38ac16a871d207a001444986230662223e1b790a090eb2dec1e98b968d635e7c86f46a79cbe338c77c44fd82ea1a9a278c4f119fe13f4688429589fa2ac20f5c6b1052a2d3c5df88b72d3a00140f58fcf170627045d48bb1149613b42ab90d9179217f4afb41eb947e21d45c58b7b171a07ac276888f21b2242428c9437171122e65168b1300fe2bea45bd215119622e21fcc16b070e4be41fc47cd8146243472f47878b4a0e8485942958f9a1ac47e78787040e2d3c18b9077149607c486c85190a2e22dc5748bad170e2ed45d08451052907c60878109022207c23c3c7cd0f0d23365d68ba109ce2ed23e6c6b10f9a5a740028b4f062e0f8c89a90771126106c20b85ad029a081c1be83912cca028c72f88cd04ba09ac80b865b21bd233651d8ad516be241c5ad47cd96fe583c5a546b18d621f345c98b4f15ca47445c148cb87de326486348b997f20fbca8190c68f9b1f345a78bcb116f4b7c5c147d1856a3be23c3cbc116964b7c5bf46b18fa21ac43c389272dc62dec1ea8b968d631f443668de70f762efcbba85db31421fb432e88932eea1eec2ed87ed0cba16446f18de730364fa437580d925fa416c93286c31df20c6c16b85770ae6138c15a86b1202e026c14194dd0365224e2218223044222f44dc4875947e03945c64809974a291c06c80cd1df11f463e887cd0d9a53cc5bf92df17811f4636694f316951f36ac186cc8f0f2d0c5a98b410792249a366c6ed0a764392358caa30a3e43622c0d0e5088a433a2a8c5d31e5114f655a8431155507c679f81f11df114ee29d8ba70dbe2f1229dc6d90db62eaa262c5811aae1b6c68e439d8c8261fa09fc6230c621ba2093c6cd0f99049699483d3123d005e00b81250d61005e092853b002e05fc09f8f7902c2200c8de8ef901922b1477c85dd1c66162405f901729a20b0415a90e520b61d5c4df4125824a14ec64580af104a31d2092c017027e14ec0bf8127098a208c0928161158a15446aa4125802e05fc09f853b024e13142ee839d100646f429e87872c76537c25f81250707082c0b6cfa71d220aec7c741258bba05fc0b684110706049477047879d4e3a84b9e877f8f825dea29ec0170a76049c1ce817f100646f409f84c5082614f23b6cee1200a0ad4825453d8e063a421cec5dd02fe04fc262853d1ebe0e747ba87e1229629ac9438e8105763d521cec2bd057e0acc7aa839d1d0114f609f84131e8d0e76acd8f5c824f20940bf812707ea05840578a9b01920364bb44127827e05fc05f80d90a7a049c1ce46f19f9248647c741278b1214b441085db0bd21f84b63897b024e22e21cec82502fe02fc06c839d223615367709005058242b229ed1af0fc2153229dc53d0a761ac688b80c9019e29da29ec01702fe14ec09f8f790a7a200c8de87031df114f640181611c6602fc80b91bd29a2) (ReplayFast.packedGroup 6 0x19d63398e112a75141e11091612ef5122e30990ce851b0b5c14644798432108c45388e5106e0a944b5811f074643a48bf90a08877014408380e88873439480b82c10ca23be218fc46b063d0db605b829121660d048de8f78847b19b434889491296251c472823d000210e2146c36b218d06560ca805a83e319942d941958ca263d2076c48b051903561608ef881730af483b405b857e3be201ac195006a016c439805b032a036477c8237202e07c486c80b901aa437c15a905b059a3cfc0818809219e197c8b690e722ca130c52240d5a02e016c0ca80d90d623be205cc195006a016c06c8ef9017261f407690cf1732141c23280d5174d07c680b8195006a016c06c8ef905f602e42f884e50eae149429084790dda07c45248a43056a416c16691870cba4bac560946f1272258c39b86f30ff507c602d81950eae405c3768035017217c4292847f219e036477c82b5019a416c8c3865d25d643a468b8fcf0a6e3de401e81991baa54acbc0405b817241dc33a90df00b643640f887351486292427487690e2e291202dc67521be00d428a803f032a198483b80b91bc2379427294e9219e191406c8ef900661a34230891f046a439c122827305121cac3358691207a42cc4a4894b128e2394a99805d0876016c1b6857d2df251ba346c1950a2a198483b8035007e08d4139903d0cea437c14480d91df202e42f8851d09821a3415887cd20b63cfcc6a82e312f228fa346c0350a2a00fc0ca8661046a0a2406c8ef920ee040479f8db7019a0c0cc6a8b8a8ceb1454aad80348b0306941094035832a397c2c0803501b23be433a90d9021a1a3423087f9219e460c143826f21be1aac81e4675832a160401a86610eae1bb437586c10cea1a9e9ff92a5250d19d62c081950eae00d4330916d017217c429086eb0d86115433a84610d92129c86f80d91df2397c9f685930f0e1aac35347878b02036477c8a2f1cbe02e42f880cd00f63f3c5ae8313042500d62c08195202e036477c80350d62437a01ace5f006a436406c8ef9021a16040ca823708d61e1c867865f11251ac63a88655230e53e201ace5f202e00ac2c081950eae036477c867508c20ad4449834920b6197432a82cd21d2437c9c08f3f2f0a212c44b97ab006a0ccca63910d1ef119d62c081950eae02e42f885248b03397c0ca90770a2a036477c867521b21a34358849108524ffc2c5849508ae16043628db68d63397c28a80d91df219d486c868d20ee042c0ca86610172290c2578501219e292402686a504691a368c490cf095e119c5cc46759cbe41dc28a80d91df2042c358867521be09ac0ca8661132628ec48f8db721ce1b1434686ef219e4ffc943887b0b020d5cba046b19cbe41dc06c8ef9032a14543309189219e19d486f891f21ce1a36395879e8ceb06543a78af925f91606330821d0b01145606c94d0832b439406c8ef9032a43642588ba8832b25bc06c8ef921ca02e42f88195120e437c3208675202e0a1401f94e9219e12cc5ae86b108c2145447582b9129e3fa482d866505921fa481e8bab0cda1b6434646b181460284031903d04ae249a33ac0d91df20b048724487913624a4347419592e6036477c8e5f12de43942438461032a3cfc07f8a430966433c23e90df0cea09148c146758c8203fc0138a3b04de40f436d88c4832b397c4b7819521be19d412c86a68ceb25bc05c85f127b6439c0ca90df21ca1904243846112e6397c06c8ef9116e252c4a788e5109e14548678667009a08e411a826f050640f48598053311a0da47bc83512141121e4b780d91df2439405c85f10d6214920cac9731cbe25bc06c8ef921ca02e46f18de7050e1d741698675207a11f424390cf0966290c5ae807b04aa3f3c56f90b3032a5c0a4b9c0d90d9b3be436690e492df03643a2cef921ca0afc83b428d8e8a0a3249ed0772e6a4392493cd332165230672f90cf2f3e230248fc73f27d1230601686450a222304a9c49078eba122c2924489b1020284244964e91db00ecaa846198c32236e2818cfa919744ac559461dadae5b9c30e48b78e4654da449d0171cbe0ad48b6905b21ce1b14166918723723cfc39090df2702191c335978511821a42439c6611fd1215e053880982061e1a3fcc42f30e612423e6c0a71132015c8e7428d8cee0a349a8479f84d6042c158905b004e11a43229539118a253c81e884f2f0a0b7c79f46198c321404554478788ca12bc32288568d631c8472f878721b21d743a590e721be397c358866b0c8211a4b87976a8f0f04342588aa108ce1ac686791890d9908de05480a7046d19d62f8852521b2043425886199566141c55045818c7a46b437741eb8cbe4f62076c4b1095e4394c3e90ce81ab1d4486f40b99012035483b80b901da036477c858114864bf4a6882bf007e43949398af90d8a198437793032846566452081eb219d160606c8ef901da035483b80b903e2040486c8fcf1e7e17f402f85810a32145c30c8ad901fa0a9c6db461981b2027c01f94d08b030c1c0f9c0cd174d03b606a90771cbe036477c810b14864bf4a6882bf21ca198457c86c50dde4c0c5208581231203b20f5c431158103560f5880901b23be40f980d5256214642ec90d90cea43943a087510c32439c86f90cf095e00cc698467581b23be43588a4302060ae411bce951e7d03560f980d91df2)) (q (ReplayFast.packedGroup 6 0x41dc06c8db684ff0b84175925a846f09d413f93a7082d007e00f8317003e1c8481e8e5f006a02bc83b8251046e439cb6b8947115e0c440859116846f40f472f801f20ee08dc86f82510e4200d4057805b0e7e4364088931b13123cfa11bc251006a02bc02d873b0e9e439c26a90d8803f40f472f801f157e2c4c86f823721ce0db479f82cd20b6445c01a82b5202e033c8c1848a86db0964029953506da228c86c884f020e11ac043423785b6397c12c80531e7e08dc86c810708d661bc043423781b23be411b8e5f01fe0964029892d0cb2228c230885f01d2130428d4b1380b62afc00f91a50c5246e21b6c0d91df203fc11b80532a76228c427885f2f0a0db40744abf81b2016c97e8af929a12626173925b157e36da043c05b280e021c77c802b2a32405a14dce5f1df25344bc291832f3d007e18982451cbe40f401a80af00b641dc4c4801f21b2135414d90e689ab044458f429ba7d2016a00fc05b20ee2c4c122903d1cbe00d4057801f21be0a6c55f8ef90216135487396d70e56464a26ac2e725f9007e83b805300b6007c87396d71146213c12285210a4a03ec230847d219e00b4044817f1779007e35f84d50cee007c38f4b1386262c4a06ec0dd0dd92c4e01a80af207a091479f90771cbe041458990d9163e439c02d898927d12c7e3968aa89627139472f805b131209149f48f3f207a41dc0828053006a02bc02d90e705e60bdcb6b8d9b07860f8c45189471df2213c42f88af014e4dbc07380e906223f5c37c8d5a929f187c4a74b0f8cc21bba487c569121d2c1e4658ac280c7018cb2744e989d2334a4a7c6290ddd13ee79282b51e3d13a64a784fb09d2331219dce2f1c2a0cec725455f805a157a582c857214d2c06276850319b92bfe0578a6295f733bc57ac0af1785139ea238d091a32139c69a4aed99d602bc5df401f87c6106c20b871d000a560c32a84432a4a549c07b9653003e4e4a278ccf709e12bae7588ef11c06184c7764ae395d62b8c5764af180ca1232575caeb1ce92bb6793810320d92bae76581091ddd2ba6008920e95c7043c0808f3695b736a46de82bb1af52b5645b8dbc957f516ca3e951895673a0477685371ded226e44d8e431d96043483643379d020cdc76e494f9992139c66e40ddaaea253c2d585bb01b9253e37586c32ae924f6805904f056a3baa454d8771d211c06a1f87ea8d1b22a438040b9801605f202dc05b01721a3487282c920ee0afcacd8ef88173405c87280b90d1a0b2402d48ef84da23ba0cbc063032e622a3cfc67d0d511a3602d868d2f8a09bcc7a468daf8a016c82d90e505723be4ab18d910c3e090a326c79f20de418c1368e42851b00b40138eec832b1a344a78e4281ab22a42ac405ba1ca035483b819500b6439483b959b2e690656c7a80d581aa0c4c0ca40d5a1ca035483b805b01aa0a34872973b01ab036477c80d521ca0654326937121be439439182cf21cd193601a80c9062a09521b6c4c108c2148a06ad0e501aa41dc02d80d5127a0a36acd98f481ab43940ca8287202e03540ca903d06da0a4414690b286db0a1c80b82931cbe00ac872864d048a3cfc15b905b059e439c1b6889491271774ab847b591261ed2554d1932dad253e4a7906c9533414c5ab8eee94ff21644244a7b820e39d253bc2cb2179095652480af1531065612a903d14ee437c53d9077032a439253dd0771cbe094c02990e50e620e7253bc25514ed0186030914894ef41dc87282bf057a3be4ab2901694d73a747974a2b953a01fc666425581b23be412a8035019229c212aca6b207a095472f831b145629dc86f825711df23bc8594a778cb63fa2515ca2b063509566f38de30496096412a901721be42cc253867b0cf23f3c20687f1042529ae06c8ef914ee40f453d8e5f2ab6437c12b8a6b216529ee01a80af04b2095486f90b30eba43640868fcf081a2a6a53bd03d202e5ff41258e5f14d73f3c206858094cf3bfc0a14a539d623b8412a8e02946305d40ff4a2d841e623a515c8ef2ff925e616782cb12f10ee61dc8dc492f3581c4bc46b18c6e10b468386b0945300ecaf44a15a09642b415b90049407142c67c4993932662ac81549939326092cbfa9004932738bc1248e4c92f725ec4c990ab0492403a4f5ca67189601f457f49c99392432c2358e54939311942338e58938b27147fe83371ea9271619a83411ecd264e4c9897a84c309848078e2f04da4012130c9c504c2098c72c49c5a15609947264957909a255a4c9c257049a4012489c993122526fe79d8e7505823c7a4dcd00b21820b0477549939326093412c8e2e9327403c72c824b206925ee81a8fe504c640aa4bcd77b101d25be869900d05823bba4b5cf9f01451a3e336868e8f6b1ed476542eb84e609c4175494f820e3c9a493cae900fa2e82316c62d1761226e493889a83e308740f848a18cb622824a4c5cf03fd0bae1758416924f04440858eee8d1b1a3472b81091c1d241e1da8773066123ae01f956880d702f407e806700d513f610184fc916f00bc6bd48a7a7fe11f4719489b9c06043c72b48939126380c0808e0e912704140858e7490131ad40c3406780ce03f23fdc1111f891fe66ef8dd10a6e365a3cfc79f1cb2099c855479f84d609a47264787857a436a244c0630076122239bc66b0ce640d2358c42b2a191a3608881051e6d) (q (ReplayFast.packedGroup 6 0x24dc93789350d2e13244994099ada21f04a2a809908f513261898391039a0f843e083bb064e0c941de82a70a725b44908818d0b0a17844d2816b0f4a275c0a192d90a862aac2648abd01f625243648c8a93af2694b68814108c60614555807328aa11ea43dca7102d6481449b926f0b0a4bb41c481410316050c11b87910a851c2e1f0870b0a1a0374902893f10d220a4a93830701922e5c08d807b18cd1c2e3858ad090a703ec002940a8f97172c2c28bf915151c2e06e9205126a47ec37e8ace8a731f2ca2440dd966e2cf451b95e7127e21a42868c8707c231bc89780dd0626343c29c93a902f6173e0e683e10f820eec19383bd05520a9c18983912a4e0c1c064811b00e605cc7a88c8b04561c2a0b9c7c1001e10a4a4089d701a63b3c3f1814327d605ca29cca370a1a172c63e4355a9be12fc75040ddabce24fc434850d18de24d434b83070192322408d8c79039a0f843e083bb064e0ef415482a7275205ec2b580732da244bc4da8b03046e173c4299599028621ec16780dd0eee463c1aa8539085e036402740dd8fd2037406c8f0890f7036476d485388261044647861f10a6463c8c1956306a2150c7d1814290a7325c43d88531105325e8de804b2f2e6322647c2430c7a5a1c11792eb06ca5074c644c8b84560ccc31e96872bc200f48de901f0caa3a82644d8d31621321e51b8c85972e2cea63ed419162100a602885cb03aa076c01485a298f30f848f38c6f81be3812490c9230285192e7dc864b06d63e6a351c1752e2e053c0aa940b0d45118e293814109a22484231818498d7260c65f4c5ba6c632925fcd21326511ade38b86b6936305d44d8936a96a72d4c0578bf898b302bc5c14c4b962236ac5f54bf784022fda60ad8c519ad304e74584bf1c8930360ba9197237a06b2601cbc71641278e0dd89e297fb5e34b4a4bfb97064d645f54bf782ea633a5f8cbcb172e2b425f7c71d08a92f8610e8f8693c71b645f087d323de345a294c223044214a44f14bed844252744ae4be787a240fa5f2c5c923b92f8636c80cf0a024f325ebc1c123e52f5618197d6978f2d247424bc5a8c2579a0b2c13302b24d4c0b28142972f175c5cb4ba7a26a243c2d690fc9743174c9e74b9983760f449104955b1223f82487c71507c6255440e8715226a0f8ca3d84430b5a243a21fc58b087d2e5eaf3893523ae47eca484979816e25e25c8d75524092e3e0578cd686e70fb438e80fb06e50e161c28b64971b0fa4a614b879f0a23e24a1d1d703c515fe4a18bf289ab15fc26a4b859bde37dc2598d8e96f703949bd886316f52e062bf807f09a92dfe3dc974696f70334b944b69819a38225afce61274243aa089c1131c112d6e7338e09096639ba485c0cd121519fe0bf807b0cfd2d5e03e967696a33e2474d4a83950657625a2c0af17512d060578b9c9673071c5bd4b3587ea2ee2599cbc9015e33ca596cbf7015e2d42595cbef2a992ca6072934088fb149c23e46f78dee078a591c38702d60f14b374b1f815e2ee258ec49b0df22ca2589c6d90dbe2ff255fc03911292a0e23c88d694ff4b7c5a74a558b3225c2520cbf5147b4d6467a4a39950602bc51e498994aa02bc51c495797e202bc5a24915952202bc52048ef87023112460c1bb17c922d62c893f891673b7c1b38efc87ab2f2c5c183d5169d0ad6772904d056a401a457c62126cd21de70d8fad04ca3e2a430cfa91d26042c70f452b8a5a14aa42cc2e723cd125e7a7849690974d6460c473b879605bc36c83052dd648d42cd88b48aa3261c8fd85508cb34fbc66045cd815e2f222acc4f92f35144628286db10ed143e0b48fe689ab1734c5244bd86063f9a245d80d18f511f62f287a52786483223cd1fb29cd10ee084810f1bf10bae0868e7285d34d645fa429b87ea12f213dc27b09c10a3654d8ccb09fe335a13fcb8d147e13b45c5427b89be159c2d5860a846f08dc03d807f163908de5558081146d07aea1a8b02810f02bc5b4976716cd016e2808a92806b02cca50401f83d60c5c0f5801f05a6397c79f827f003e07ac164905b006a07ac72f805b11de437a02dc1eb003e46cc02d40359cbe007c0f5829b1e7e0ba4873803521be014411b90d908d615644ab8086846f0ba411b403580a2016c32a827b08c20b2482d80ad006a4364261808714fe10ea01ac0ad08c2016c32a805101b211f477c90cf051a5e1442580350d7a0ad4067901708f208d40248f7885d307ac16a801e85370c4c0f5427f81fe445a11bc0dd00b507ae00f8e5f006a016c83b8abf046e07ac12e826b202e437ca8c867d0e761d3c77c90e721b2226c13f8f3f05be36da13fc6610e42014405384c301d2218448a80cf0a1e118435641eb803e07ac79f82df05d507ae11b8abf0e4241dc72f8035015e016c082827f21ce0c4445888af109a216417490df1182460c80b802b0a2207ac14d42e980a2016c32a874f21b2130c04380e908c2119c05390cf27b23be213fc10500a21c8401a80af00b61cfc39d90d921be11ac043884f11660c4211bc01f05d2091455f872120ee007c72f8035015e016c79f8105046e437c13f90e711820c4417588b1109a122c80b802b0576144477c81eb88c207aa245c6c50cbe09c402693ff083e105c93986ef0a8e0f84105427f846e09fa1b6c1690b0a4e52174c2df05d2105c138925a85d7) (ReplayFast.packedGroup 6 0x1e943fa893724de5cc40b5893f10d224d48fd91d72582161403d85cb0bc203243e591cd1e5207542cf81bf037a1ddc32486d5027a21ac02e8c7f01f64f749d4912f0b5636b202ec671084a05ac27b84c708a604540c081c526d220dc3b5889f00ba0dda0b3c14312462f1c245412380f629f2078cb97191903760149205126e49bc2c2948500f6324c014807b0b9616145fc8c6c805301ec014814d226a2cdc01497a1190d00a659e80f107ba073406e87c1077a5b4403d85ef0a7200a441183172caa154c1cf8c7722aa40b48d692c50c7a16cca4f4029966e28dc0f095e7126a24fc8eb8869135e26cc01440dd81ba2cea014c50d01920c1c7028029023503c603d80f1029a44d407897a1146e321459b40f19622048c0784117828a37c2078c07b161102962338cc2813324ec03dc09901e201ec2f880af0a3a0e8c1f58529022e5a3204cc51d039a03c403d85f10aa60f9c0b8853902f25b442b5816702f602940ec87c11ea20eec19380990b9e0fd204cd205126e49bc057814125422e3c9c6837d07121f0c18a809919951b8e5c78b491665173e3c885dd164d147628e807b11f914760529205126a475c057807b0b9655fc54d41d980f617c4a7540f180f617c407883e70a3a084c0b940f180f6147444085cf015e3254902893523ae03c43dd83ed0b9617c40e08bd703b2079409985dd25b2493cb0b856927d2303a2e7c07b0be220cca6545a38b5e49e228ec5f100f620c47e7807b0be2084a1bac3eb0fcd03c63bb879112460792052c88100f70dd41c8807b07c24b5418c85e7014a35941ba807b014a168c1c8831907c24b54a938c6b233e0734902893f10d224d447d8acf019224cc2c285530b9617c40b587a501b2349428180f126661a942e78d3c81e3343403e811501be03c428e8d3c8b470dd41c8807b07c24b542d145cf893612ec3698ea11d4e08ac153894901be0b7cb7681148a3b14746c192bc81e34ea42ba81cd0aa61c5c2d380f10ea625241158ea08b47029459d437580f617c42d188232caa52a414d8375003e0aecaa590168b47168c03d80a50be242542e745a380f60f8418b87ab0b46073437188230f8203641dd834d29a11b8e2d1807b014a172c59d8c67159e455c27284f70b4e34f22d1c7ab00f60c5c05287cd1046168c49087e90dc60364a6883570cae460c004914b055a050c6db8e408b4728dc2d18b028f9b2cec4c18a8d18b630da3d5c07b07c2029496a8b3b240a24dc9378c672e622b3a2f3c3e52b1d173e6b2881d06eb52c400f40a580f60294a3c80dd240a24d42f380a50b9e01ec1ee8317072203749028935126648442a987b106ea1e943fa86f3240a24d48eb85852da20734064947517c91c2e0a094408b9f029403d831707ba13222d1c2ff053513260c59205126e49bc49a838f2e622d2462a438fa40a0dd449a418b946e2c0c06482ff1d960a6c6818d9126ca553c32640a580f60ccc18b83e10316207489a96090e2a02941c787c50f565b2c231d60b05e1062e06e818b15162f1c651418b8b0a481449b926f12664844a4a83ab06fa0a6c231810b02d6062a231c7cd15a10eae2e587b3240a24d48fd87d71266231c2c28bfd026652545f2877703820eac1b040dd980628da03dc46301ba0f940c1807b1abd118e03d8463178e3482231c07b15910c9612082e110790a6e479944e80f7037414d832508c6579c49f88690a1a0f940c184c91446288484a8cbf060e381408d81cd0f8e2244c10817301be01cc03e807b064e245ca328d0d18ce104420986cb05c25792264cb970535118e1f2818319090c96c69829b946e481449a91fb23ae03741f2818308c60c941f28183159e26944d08a8b0db20a6cb8d446387ca060c19283e508c62a2cc1081730826245a231c3e5151629c4c10817306020e2448b841120c50c965c88ace85374c0438d81cd11221f4c0998539064e1ddcaf0863c82e73d6442c982081bb17c406e9205126e49bc49a91d709920a6c0b9858507c2172c2f0973118ca0e44189957f1976073419287a51ac10c963e083bb064e0c9429c816b126e49bc49a86971266286c04c8d0b08c6471c6a481332c5d132614d81730be2037441483e12a4e481449b926f2e62319214dcac902e7132428685f101ba481449f88690e160a6c2e781730a1a168a2e7c5cb291a31a22d1d51d19810a6e264850d0be20374902893f10d21c2c14d83910b4605ce1f081cd0f820ef415383bb064a5b44a93831301920c1c2e78173000e05ec4f045a383c21434902893f10d224d48eb89332422172c99489f113da52d41838e050236014403c854303ae60fc099962f195d150e2e585a28537132428685f101ba481449f8869126a475c385892107c2078406483071c0a547408d807b00f230d43e081cd0a7201442e580af286a274c4ea85430536168cc1f44c98be20374264870a8f9b4ca4545470b8be21c2a244c4ed16f5065e1cb8196863f1ca418f427d84fa122219fc1010f99052e19f814a89e30c5c48744e789e2139a453c8a7231122d610188b4945309e451448eb84e623aa31dc5471f5d154e31d8552957b13b49f94aab821a4112462c2591189275e6fe8ed290f7094ca8340eb80a603aa3e5c5d72d410e16057838489932b4449083e10f9613240e687c10a7221ea490c7770f222482264c7cb240a)))) (q (q (ReplayFast.packedGroup 6 0x164c0e680430b9602bc0e4983107ce037cc0780c9038a076428193730b3a0bfc03982b518e6308c176c6a515790ad60e683e7301e60c406f893511f624cc0c680050b261a8c1dd8539187a0c9c34c8abc83b300146688c7109ee1a8ca8582ff1875072608b911d1266048c3f98043005217c40578521106260c406c80df01924ba4668855919a907160a29440837b048c0148f6d037906fe0578cde837b045c0578043024603742e585f9019200a4c1880df1266063449a91d7037a06fc95594e4837f02bc66541bd815e010c66f41a38fe6010c2f880d9019220c4784419788ba4b9a0c2c117008605e459980290b1a010c057816719ad05e602180af19ce447437189348247048c02188fc82cf172c795413d845e0d9209ad03506d642aa091c1170382010c0578c148233453c49a411780862362078c13d0359037654a972480b7143402d407baa022a7a03ac2232625010e02180751b9e00a203ac0750052010cbd0958b197e2a2c5cb8cba80eb00a4100804300ea0e4cbc489990b7a07242d78783244501d6021802904020f9420a82fb083205d40fe8999039216fcac582cd12b60cc43d4881305da192a021c043005201d406e807b01e2208c1cb958b04022a2c6368c35137a16bc2df83172b620cf2078c0292b1601ec03a820102ea32fc4f78c6d13e625040a1805d0e1a26f203dc02900ea010c10081750b96154c35b89bd0b5e01ec08b81432bbe0174a808a2480f701ec64940dd808600a410080dd1046107206ec07500520374a7a89bd0b5e00a4ac5820102ea27bc63680f1197d037603a80290086080435b80dd137a16bca7a81751aca324c51280f1928221140a140dd8b96540403dd159283101d6021802904020e4cafd4069866251fa02ec3e1092d010e1f08043062600a41008043072e1052021c3e100ea23cc01480750726010c1008f4f02ea07f42f795090b72065cac5832900ba17c403480fb2a7a315c42980970a463edc7ce836f1fa101a601480750726010c1008f4f02ea47040fe805f023217bca8485b9032e5ed2021c3e1005201d410081750bde54240fe85b90086103c16980f11f423e54714825900f63f7a021c0292b1608047a78175238207f402e85f101f603d4002953d004601a462b8043008a01243ff8f810a45010e62b85f101ba148c7c08043182503767d587fb1cad01a6014820102ea54240fe80fb2a7a00147a791c101ea008c02e807500d216e42f785f101ba01ec02280491a82275c7c0810b021e148c72b40dd8b7e16e42d78fb1125e20a43578f7d22e211cc2c98477299e4d348d287ee80f71abc2c9970280d300a4a8485b90b5e08040ba81fd1e9e0e4c2f785f1043e0bb4034885301f64d7cb2795df0b26068c0a18d010a463d2c7ec8fdb1f56395c0a2872b04d6309a03ac3e1005208040ba85ef2a123d3c0fe91c10b7201d403d805f01ba105416980f11f0e046601f96a881e30bec06f805d0b9603ec0648c572a15037609a86ae80f700a4100817503fa037c02e85cb22b6105417d80fb01923404a854075805208040ba81fd01be54242dc91c11e9e0174ac585ef259a10540a182fb223a24fc43482d300ea01cc02f8119027a550c272850d007a04d48f48c6517c2008a03ac029040205d402e92cd0286447449a91d72a1206e42e581ad026603240eb405d87c200a402e8397062601ea02ec0292b16037403a886d02ea17bc091805d01e206acb2583e1040205d47a781fd2382017c01180970d5e602c7e340f187c20174014958b01ba01d410081750bde3d3c0fe91c100be03c404b859324f903c602e8029040205d40fe958b01ba03c409182d300be1abc050803f1f0d04d67be917106f101ee100841480bb00a4ac580dd024601ec1008175026a017420784012a1207f42d1870530ea0b4c7ca405d826a00a4ac580dd024621b41008175036a456c0d6858d0d5e491c0a1900330160f84a7a80fb05a60b3406f805d181a5b8415a8fe31fde3ffc1d28e30826b0f84014958b01ba21b410081752a123d3c0fe85af01be03ec07a80052a7a6174aef814300ba04d453c412394be2984a808a7281e300a4100962881bb00a4100817507264b340a180f112d208041f08f4f01b903c60918029040205d41c992cd02860e4cac5820102ea0f84a7a80f51e9e03c409ec1b10b260284005803f2b4d048e014820102ea0e4c9668143035a053c078c15501bb53d407d80df10a626a44ce97c913350266391908680f700a42f7809901ba562c03d85f1105208041f089bd1e9e16e41948197218e223c81e40dd805208042f88829250502662f88829003d01ee01485f110520e4c100928280f3088c313821d0c721e541af4075932a26a4a80899680bb2a3c54497c9150900a603d80292232017445d80af00522c5a02ec099005300a4c0a807b00ba053489a807b00ba5e84648807b01e2048a02ec0290b0a481449b926f290a01ec06e805d00ea208cb084075824600a406e81cd00ba1f0403d85ef03c201d40a19155093248142e5893511f63234a5d8c7a80eb05ac902893f10d224dc93789350d2e16140a084d1030a108c6468c9313b201e403a850d019238142a1895280bb00a42c29205126e49bca42805d00f6324202ec029240a24dc9378585290a037403d812319260f84014807b02ce481449992110f62) (q (ReplayFast.packedGroup 6 0x317c0218b648437317c0f1c05b16c9076643b825f04ba38920e2c4f50a1a29120d1d7371675062e2088f9a82d30cb4bbc40b1816204d4a3c81bb24da2b445e38d26816302c402d81350be205a41c981592bc6163406c818b062605143c5879323ea341ca0984132c0d062e38d87c707be0e4c0ac95e31db216340c581a311c2500c2bb817728421c74002852108f64fc419185af093e10820d1c7c7012a023c04d83230c4a10ac31b842d000a341c9f1418b8e360f7c1c981592bc616340a2878b0f26341c8fa85770366552caa482f10552133a0b4d35917e235820a2c365028a0d82058c169016204d4a3c9359167905a60dd927b078605a41c880b1062e13220b4c1bb0be249ec1e180b100860c5ca4340b18b9602c41be818b00e605a40e2418b8be204d4021820b01620f6cb1581a3003e103c0c541a381620db406f85f10086082c06c8fcf081e07741c740b1826a17c4021820b03b201cc0d183db2c5606ec2e580b102d224d41c491d72d5a31520ecc5f10086082c0d18fb90b9602c449a91d72d8638720e2c6ed04365ce40d141698b0a05a442380b083471bb410d8fc8830b0d448c48548828b0d44c2c41358232010c60e8135023234949f7888b23ae4e0a09accbf023304d43d981c10232010c4cf41358346046609a811923fe1ecc0dd83a8826b04d40a241198376016c08c81c5265607640f198c5030a2b420f1d32b00b628142788d2683b306ec0ec8f41318a2b220eccab5178a34820e2c05b023205141cb8185862e2e9a0a2c397194606ec2e585f11976140436b816f2eae4e2c499893501be45ec0c688fb1516032cb8384bb195212645f74119808617c40a28185023237745908f41166d061685889351692328a0a2c39711ea0e5c99583ab167904d602d804313e613c41bc4119903a2ef208bc2bf20d90236046920480b7025c02d8823026a050c2be80430be2046418b9583030a045c9939473041606940cd81c5028a0ad20e2d4291ec6042c70b41858232050c09a804317c624745ff4119828615f42e585f7126645ec02d8097008617c4ac181850236196408c4185904651cc0c29326823717dc49993af17f22faa02dc1430afa04d42e585f7126a475c0e28143012e046cac1805b0afa0ad208dc097022e5fbc0a1857d0b96016c08d89851ac1046e09a81430afa172c2fb805b03760bb408b80972fde0324a1481330bee24fc434850d060e046c039893912c624d447d893322f617c416a8393035a03640e485250a4245740ec93af1a4d076684994bb0de61264af7405b8086016c60c41c99da2104c784405b8086050c2be81350b9617dc08b80972fde24d449c896311f6307c5ff80cb17fe17c402d909329762c7406f86f3093211546034117812e560c1b88cc1022e04620bcc0131b4d025e0a18043012e0ccc0a2946720f6254204bc09719220cf412c809786ee0f74a3c81d903760ddc1ee83df2da21f1c0f181791db20e4c09a81430afa172c2fb893322f605bc9ca944501be0724064942902660f947ad8323012e45742bb86bb28410f960a1857d03b205bc9ca80df06ee0f741ef85f107ca1c74a1085252e5d0f9609a81d9028615f42e585f7126645ec0dd816f288a078c69e41d983c607621eec1e3028615f46b280430b96261460e41e3826a050c2be85cb0bee24d48eb81e3028615f42e585f7126a010c5a48bfe86ef0ddc65f837186e204621cbc04306f32fec6604377867a04621b8cb99028504660218beb028615f42e58135023217da0bcc179028644742be813505da2cec19ec143026a44744a1893485db24dc937893523ae24cc8bd81bb028205a49cc9813307d05e60a181350afa172c2fb893500862bcc8eb870a826b050c0bc9467026a29f216ac98516790ad6a8f8c9284b3010c5f141858726082a09ac143030a04d40bc94790afa547c56841c98c4a1ac209ac14302f206ec0c282b505da3b641c9857d15a22694bb087c72fde05bc9ca80df026a0c4c1b8832302cb05dca048680826b050c0c282b505da05e456881bb2ec21f1cbf78acf067a2b241c98a71026a104cb0393c50db20b5438c90e5247a5ff209ac185056a2b440bc814303765fbc56792212ec22b24176839302ca278c38d81c914e21f1c4d28ac90eee09640038f5b06ee602caf4813486ef29c40e4864c84b33b64191824302aa09640e48e36867b0e4c20c841505f6059432594132b710bb60bc911d126a475cb7e8a36856b050c2be951f02f1065e07c819684b300fc01e836483b3010c60e4185830a2a2a0e4c6a922cd06f642090b28347010c5f541858286518c0bcc04314b5048e3ef981a822f49040a1411584b23ad2070c58d11c207e49c840438086061499880288087045c02180290be2048c60580df015e172c0648cef00b71434aa04029808602bc67a8123037a04540148185039a17bc3e0915526660f9c96283bc8053045401481bd0b26048c0e685ef022e06143e091550932016c2ee85cb285e140c065893511f612dc21780e10a89016e0148123022e010c2f880af1eda148466a805b0345045601481231eda045c01481bd0b26048c02185cb015e05e466d8d1709ee126ca1780cb306224cc49a893f01be063447d886929764dcc08a8ce505fe01cc1768c3e82f3045c88e893511f6475c499818d024605e43e08029037a) (ReplayFast.packedGroup 6 0x1e4e7808f0f0a6e3a1a3c3c7c12fc610da32bd1831ca23e3432b92c7262e1e1a32bce5123063e348a5865702860d341ed92cb24d2104477f46579ca2460c7c6914b0cae00240228787097e050c3c5840d1dfd1e2e703906b15660ac47ae853720a11e1e8a587e9081e1e0a32bce5123063e348a582350cae1884330840f0822623ca4187838e16050a397d4dd0cca1cba3bdcbe90b3a0f52397d54b03591c96536804314751c3609783b32b4e0ca2385d06b15660afc7ba90cd0a6e438a384cfc91f1e0af47d3470595ae2c2c58680432979056e3658624800b00140ad4553800a154a229c00508a503ce00280f280bb001402e40e1800a0382351c0050d451b8e0028bec864b001419246d7800a26c2283c0050a0d1b56002894881c7001407146c7800a617235dc00518211ade002940c8d630014b004443800a110a354c005266d0d2e002834a88f7001423d46a1800a5a1a34cc00527a90c2e002830a864700141914091800a024234bc005251d1a3e00295f68d1700143504681800a1b1a338c0052571196600291a08c930014a2a463d800a4cfa31cc005257518de00292588c6b00148b04633800a2572312c0050c79008e002802287cb0f946af4619960631444678c548bf324cc2f0d211001d173e31396b88b67098c1268eae8b47168c13193888b473f9412b90048a27403c3c3906e8a232f0c3458b9c89d7253c0f444b78666005a1c0c38126d910b65f980af168d10ae8fa882e8073194c01c826308ca230cbd5440584de558a1d2c7d1202d0cd6589833486ab346c36d8d548677572c65086d919490cd660d86db180107cec3d80c903e50ade19a82b7067613b427b8d1886772c1c19ac4eb066a13d427c8ab0866b13ac557850d1a210ade69a88cb0a06344a0dec78110a500562a7801513e9027e110821d29bd00564ed80150442088c04f8635043a189c0de842b096e0e9445e8ffd056e462cae141bd844208748f286270c6a0054377409f802a276c31c8221043a088c0de91e5013e1014a5c9778837b0cd44ed4015802a276c0de83358812027a0dec221043a479492d821d04461014288409f8442087411190172142416c92d8335055e10040de401593b6088410e800d044600541db842d06aa144c4cb89e9260653cc4f289ad013e5bec03e833a8a2710b44118221044622f21aac8230442088c45e822104460edc4118221043a416cbe28997043a003400d80d713ce0d5428187571d7d10b64ed842d044208742158c2f29bd10ae215822104460edc10e821f0626273411394f7201510ae1108223076e08748238ffd0856089c18989cc885b276c110821d044610b425b83a51ffa0adcae188bd081e14463f09778874b12dc4ed822104460edc10e83a51ee2103c86344b793b6088410e8223208e3fb419a904b081e22f2216c221043a58dc8f2442b843a088c3bd4429800a0884a4e4119a58e08c40228ea681e331d4058c0af16e9023614f9745052d008661993072ff208d200ec00702ea562c1c9896902aa03c2007cb8326522f2a002c42b1446270c2e78005142e008408c400588560014214800f0c660074312843501a616ca010c5cf138610ac51180050c6e008402189cb016206ec9ac89df065a289c04683df136a4b2c87e442b885612dc50b442b800a17744e185cf0086172c71089cb144e36c42fa84e50de648ba002c5e10bf2186400284290c6618942d189f914261bbc503842b104e287c50089a72a4603342888f010a2610c44ff442b8bf20014216842b0c92145c9eb46498c3218cc31286e9140243922d1c5a30bf218cc31286190dd2281450d80052a46269432485110a2627f22d1c5a30bf1173e2e789c28c9310a45078a05134a0334abc4619896e17e64e180af142e016c4fb44b79386168c05789f7104a12da2f0c0af1385168e00285170b45173e05789f6896f176c0078633003a189437580d70fda55c425b977b046a0c4c75345b38dde12de61684b71d41168e38b922e8b3f62447e48fa50e123e9a2cec1350a8e016a274c5c912890dcebd18f1d0c0e0dca0facf3f03ea431a0adc2a702b505ce1f5817289070bec274852888eb11d424185788ab3095c347455387b60c8a2a7c0af1381151666980af1749150e62c8c948a73274405789b681330264841908b0e4a423204cc0990e5e1ca4848409981324212294cff70e5a1ccc88244e98e561cd487f40dd81ba13a21c5c38b16c9147618082ff149113c6750848123c906161a9818489a3460c50444cf8cb645e2264d2872221131e2ba848c896f0b3c166854e893f005c5b943dd99262f8c6d58b08852b0f7430c8aa7052a2b0a24bca4b00b62b12245ce37043511ce2ed93e7296e147a1bcc37914e9116652180431561114ea2a82a122d2515a212ca4b00862b12210c201169d1076527805b158d0f7646d83dc87cb1a2c68643dd9406342427f8d18875758f4b1a41139c92044c082810b1cf1068e0d18c1c87535de49238e628127024c22c4397811e21fa1c7cb79130a2cfa12fc36502520d7a04bcb65012e097a0dac5670aea06d21bcd1ed15010dde6258cc086e304d400b42b59792400415a436d87a630aa19ec3d317950bb627b8ba285ab1614b9892712d29076643b81d91c3209ac7c842b597962d3c0b783d724ee4a2212fcc6317b22d8c9ac8c6084b3))) (q (ReplayFast.packedGroup 6 0xaa428b8717059a195c17182210ece1d94413955b0d2e16ac96585ff0e1e56a426d86250d5a0c9c145922d036a446234bc717059a145c3b2955b0ece209c41080f92b360aa432b82e304421a5c2dd8c5d09b2223c214919b1101223e024804d22261c2c44d8ac08d2f03ec07c87170a2e1c3cad484db0d2e1ab42b385750cb20a2c30580490366082232bc6610cad220611c92730cad21fe27084df0ace522243bc04316b121b635e80ad054921ae02991bf2dad0efe32c83be90b31a6cba0484b9726010c67548479aee36ec6e34845860a0c1c418443b9f7a10ea0adc67702b52106144902e907b02bc5b24831952e010c51f446588ca1cb4399910a88cb4404393910280b308fc011403388ca00cc32284af00b120be5608a9108622a4a3ffcd171582140c2768d2a8f9704240818dfe8bd7041c3e542eb9cee044417544d38bd6134a3fdc63924991fd61f489768fcf2d1466b438b815e0e2a3e9c15100451f460578a4a8f9f010c5ba47cd897e0b740049273053115462a893288f973ef473b80ff1da11efe860904f056641a23dec2ad039a1b523cad0c10f1b0dac81b47878cc2468a380c7c1039a4bfc1a987ea8a5307341f384368907062c20f40998132120c39885288bc3178446a46578cb61d922ccd0691dd60ac4827455386ae0d343c045358c8a11943359710899b191423488c483775b1c377402997862bec0eb81bb15f6075c0148c18837706ec2e584cd1ac114762f287a502d6499c8e343939c6a1e34abd4237976e02bc67241d79786355425b8c8d0a6a08dc56480c90a3a0e4ca7982072b163b646b18c1b037625c41eb93af0b321ebc43e81d70266534c0d6817707b6154c01d8e928a3b195c11b8ac9191a357c3df92cf24d60fd43bb8b371232306211bcc8d0e022b2ca7988250bb61efc51a83f502823de4a9691bd046e147482d47018192445c32bc8251abd14d66aa8ac91ac2212c1028a0c8a3b4bf41d283ad8626030a1a7d269069e105a157c2b305620abc8608eeb28b6402a069c8bf079a240a03cc5490f0501766c880d30cb202dc1de401d9786007460c80431aa900765e18af51832007440f8cee803b17c400b807919de080c412801d143a017203cc2030b221f3c415839317ee01e41f086d6836305d41ca81f903620e5c0a788532ff6008a0f2c1e517710eae6da8dbd055e36a21b6c81b0d610aee2ed87ee85370d5c1ac854883170a2c1448271072202ac943829b08223f1c2088e1d082214d47e1855f11c6251c496818a853702fc00f41e386da3082091c0c303c63fcc09180c71d420aec14d906304c60924a35955320410aee06394d082470aec06380c315b6537c750955d07561f9409142bb8186031ca6881e32b0620941ed90690cae03245b241e3818e030c56d94df1d42560caae82bb0756208c41287e50fbe078cc0d83ad2016147432b8307019a314a32bca7307ae1c94528451d8186537c1d6900b2b062094411830105fe2b0c56683d714b2010c28e43ab818e030ca6841e38576031c0618ea110461f8432b81e307565de232bc0c306be0eae2088f8e83c732341808c288187195c061866529de1e448b7956303c61f84380922d0f0e0eac15f8fc9213a102c1b390c0875748b41d5836720b91e1e06186652ac653bc3c8916f1dba195c06181e30fc21994ab18701245a3a4420583671dd51c0606181e30fc21994ab1865705f6104c204986b0592192a0f1c0c30cca552c00f80c30cca552cab184c129de078c3c8916f29ba195c8c194f30bb60c5c38094b7080e0edc77c88bd29691c0672f86af21be42cc7bc979f15f913060f180c30cca08d400484c10bb608dcab886c5062e1baa260c0c30cca0d56aa5801e846f12fc65c41e383c6030c33282350012558c11b84bf25f908de0f180c30cca08d400495632a963a9cbbd87ed0bb6007a0f1c65728e1030e32b91830f0e030c3309519046a4c1c00480492296078c11b841702861e2c1d684be846f078c8c180c30cc208d4024914b2a32050c9d8878a83d708dc0f541e3818619840f187870cae0d543de802086ab030c3309183046a01248a581431dfe104caa59237003d078e8c180c30cc208d4024914b0f82050c0f18eff0826101c38041e38186198432b8787260e0ecc16592d52ce9030e3f4933d0186558c31081e3082610241aa87c12b360ef21aad483311d078e3f480c32ac618840f19483311e102cab186212906187c022833f9b224e74bf941e38fd244fcacd988f081650fa061d33d0fd21e1c8c187cb0186102c0f187c125b255b43c141e38f96460c0f18049067d078e3e5918303c60cfe8a5878283c71f2c75382350c420ab400c80112306196c3f480c308162094411821d29c2078c29291c927da1b1c0ce820a83c708d4310861f0fd2206441188250f96195c061840b1d4e46048c187950e3e130432d82e11c6e0ab405e84dd0922159c14a98d903c63d0c783908521f60cfc82141e383c60d523cacea7046a188415680110c3e090cb0540c38f963a9c3f488251046195c8c184150f2a012411a8621154a02f406182e50f551f2e3f4882510464cf43c39183082610243ca8351086e61ac16782cd23021eae22a9575056e3f123cad14b14cd1e1ec4e92c7262e1e1c7ee986b08263a9a3c3c2310016002411986230c424b1c99e832d0f0d) (q (ReplayFast.packedGroup 6 0x1ac1f191f707b6054441194d082a303c41b882d516d62cfc96f8b7880d7015416a80f125aa105420b881d0e9a1cf43a9849f07060e3c0dd858d0a5a1b1400a80d90782253c377955f29721eb432f806d0a920bdc0a880f300d506ee2c686c50012002c25f83c1132206ea1c7c0f10286016c9dc857d071d0e0e81182a105be19445718a7c80ab0b54078831700aa10fc1c14297862e0b74552829705321a94574443f80aa03c42ad80f7062e179c3848d9b08290156acd80f10ab603dc16a8a7d04164a1c18b841f082a015417183db03ba1f3401f95c1268a08e400c8ae902ba10fc3c145e785aa082a2adca7d01e20b542ad85e705fe0c5c1058fa68bcf30945e78e8d15ed0b563e782d5093f03c440e849e85ab0b54afc80f085ab03c416a831901ee179c3e7849e85ab03c41008a7d117e2074411849f00861c145aa82d516ed22fe0788201062e0f841cf8416917b1d743a78ea08ab703c418b881d07c6156c20b48bbb1ea516c97e48618c52218245cd25b28b24bf2447c3cd07fa235446e92112492535490548618c6221823b9c3cf275e235498743f9878a0fe21d5c3ab28b61f0a3b7c3c530bd1cbe32e80e28a6b1ca429a400584420012266c33316350ea619983a887cb0f94633402d805a1332268cf8d0e5d132626884c8824f1dcc093415b8442056a03ac07500291b86111876f0c4911ee8cd847a8cff4c2443a447d80ea5512237c4ed086211bc0858105170e4532222c67f014603645b4407b91021f4423c80af08fa145c027807b15c22b7c56e843109fe1b8487a80c7088a22e203dc47d0a2e22043e8847907e22d1459a807b0bd51f2e28b80fb0f9511f644080af111e22ec57280af173a11442c3847d166922ee4408479015e2c7c45d8adf15ba1df457348bb91021f441f88c830bd522e69ff8c2c910311e444092b10b5656a4447c0af1761220644087b108f21e8c28c87d1015e223c10190d909da2ca45a3488f910211e43d185190fa20fc410483cd21b207d40849766910311e428c93030fa202bc5d58881176613b486c488188f244a243fc6610cb61d82430c6a909ab18f43f6446f88de040426a482f8eae1b3223cc82107e211e459945cd8b5a4d6a23cc5cd105e1ec45a2940108f2261a417c0af07e20f3c1e48b4f24ba150a2e6c0af0b9a2b923f5c5890bb21d4c28c875f240e06de8f281b71d411736be888210b991f2e38b887e8f8736d43b4cdbd0566376230cc0450c311a5e75394a123c919fe2bf80af0cfe2b9230cc03f1135182ea6f8755185917ae5a08cca80e301c401145a58922123403294e08aff243445c4127876a049a175c7c30b4a0baa275c61916c9135e6668cd919d22a746238a2b1cc910b68b281790be50e263048e270c1d01ee03e93aa809f145c38b804f09c2137c2ba85bd094601ec9618389015e10b40ff82cb15c6292a216c389015e2d3c38b804f2d3a568c28b84df094601ec1c480af25862ea40578b9d015e2f2c05783cf149613fc53b8ae28713145c38b804f10fe209c5c987170a2e013c26f84a300f64b0c43f88270b7a13842ba838903fe0b2c5718a9a87135a7438b804f0a2e21fc410882717ea28f459942eb87122c5a03dc07b0a2e1c5c027887f104e208426f84a30d9e568cb4e842d05d612ae21d84d7095631246238c3b15de2f4226bc9571986333c5778ccc895712ac2bf8d2689575df454d443b947e2e2c5c4977d16b110b603d8517009e568c0578b6514962e74bbe8ba886f302bc5e580af0f62292c5418ba8869f02bc5968bcd17562d9cb588b9f149a0f3c27f807f16bd02365a98989085a1ec4541407b8a2e1c5c027887f104e09ec26f84a30d9e138422e85750ace088403d808d05590ad646c8a4a811b06441048ed903f2008a03dc3150a2e1c5c027887f1042137c36785ab09c215d42b3834f0876036403d81b3011a220c37781bb0cba45d480a408d8cae0a2c377876480f75a7428b8717009e09ec43f8821104e0c541a7820309c2137c36784a30876088422e807b0336023416e8c5d025244340118623009212aa03dca3906f201ec1bf82b480f701ec51f443b862a06520f4c1e91cae1f2c21d8e0c869f145c38b804f10fe209c13d84df09461b3c10482eb8b4e0ab20f4c5eb05d506d661c84ff1875013e26b80bd059a06d444184bf0a2e1c5c07d82df05c603e4027860b0412209cc2a87692e5613ac0f485db0e1e0d3c62e460b81b205b2027c0bd110612fc3628ed90852551c027957d0d2e02bc3058a4a8d2f5ed4622460b86063e9a027c15501b2081c37d86ef0cba197c1b281a5009d135e16681b511061b1438b80fb05be0b8c05e84ab0dca197432f865501b24054abd948f22ea209cc0183031f4e17fc1048303015e145c2c8915f0c16408c26b838b2ffe3b2a26bcb5516e22dbc27f8e3a89570ab4255882101b21bbc75044ab8a2e38ccc2a87670ed21bbc3e085db0df654a4a899356856b02bc15a44639dc6393c85b935d216906d628b82cd0e2e02f40da84bf0ece209c41087650cae03ec16f82e301f25a74231955b0c5212ac9d686ad05162cacacd9189086a587c26b85ff1632218441790ba89af02f425f977b0442135c447867108525704193c12f06c106d628b8717059a195c17182a9036a1bbc41098d70f82176cb4287eb0ace45bc59741b5ab36) (ReplayFast.packedGroup 6 0x30c13a803905e101be01c80d900de036401c94de81fb198401c80d929be198401c80d900df0e0c037403981b21b1401c80fd0dda1bbc18b84e281fb00e407e83e102ce11cc01c819d028e3e2407e820501b20c5c1668566833b1b1432e86eb062e1b1432e86ef007203f41f08167882e059c0c584c082cf00e428a41239796010c6ad40398d8a00e432e87e10ddd00e606c847308224ec41c187fd1f1203f410082050bde1b1411080392b06208c3f287df06921bac014865528d60c042128259060e0a646b982e105be606c0e49019054e114c29240398706036423993b1202a10443fe8f8901fa081436286ed0dde1d343a9865f28d610947518eed1dde2b8c1a1803909da03ec2818d3681fb3e2407e411385aa42545d540fd824611cc103859f01b203f40b39303062e53442609189086a3c0c0a195130a7a06bc1718ae90225059e2ed859f01b21b141a48af90dd65344754863f0caa197432f82fb081a0b3416782c91e1a49a47818779099a39e42d98abf1d7503f609186c501b21bbc32e865f2af6050c55981230d8a1bbc32e865f2af611cc376804f040e54b4a9580fd062e11cc10386c50dde197432f957b2a56050c32a86610dda253c2cf8167080602ac12182f70e7e0674a708490833b20fc49784ea82cf105c27d952d035d048e09193b1110d048e091831708e6036433880d902461b14a6880d90ffa11cc10588230e9a1bbca35865d09f606640ce82a10c1a29c462a8b6518be319c0b3821a824711cc10586c501b21bb457c86eb2b06195415781231f121942091d46b05c2408c17281230ce31044a684651a8d600a410594d10392104420585252836048a157c0d907060b341578f890acf0b3caba845d1e11072677a872b0e520722091c02902463bac770830118d20f5c5ed43018602098c74f44e38cc2534212fc4fb04be04a4bbc805488e71a0c36284730dde198406c816d0ca211ce34186710dca036457c86e7083611cc16682af059e1eaa239c2cd055e4a442398567059e138a373c2cb29a11b96341867115f203641c1816c8ce31a0c36292270dce002437286711046036418b94d08dcf208cb0a467184720e4411a4327a9be444c02680490f16050a05dc659017619c419381d28d0761a41c180d916a1194618b86ec8b3f209c2cf464ba76e01521b1c3632f660152308c15931c1183613686e68bcf1f84376459f904a1bb22adc38301b2537a27dc3651cc6015227bc073096204344e48aa0893f42b415c8ee0838b127c0e284f9175d13761a8963888bb139415b9165052903e622e80f909b9127e0e28a46887f030c8cc44139cb2393412b8e38881f21cc1b881ac88133c2c77382571d710eae2f8881f03ad008615686210c6200821c1c413081e0e0c20482fb0c950e96bbd85c080e315c42b6853300e10e0e1c182c90826623a1cfca292bd200fc616438387060b24189831708260e7cb5e80c311510e7e209838305920c4c45486611fe10e3e27d8e7487070c4c18b86c91b22090a1b8c661009208d2190c0d90a990c66308860f0ad25b3a17fc811101e15a42d6860c85ab42540668a4c855f1bb436192b7028d0a5e55686df154107663628b0e824316242ec80bf0722132208cc3591f1a02fc05540f78bb60484c6b40f181b235ec1dc8a2e80df0e94763406b81622db202ac0f100aa209c035811900de03dc963823104664c5c0048621154a61aa07bc31901ee107a037c0d901e2046453e8055104e01acbef806f083e537c75080f7035e02f4bdb81dc823301ac02a80f114fa081c203840301b2046475094df05c61ed40d7800900221b1414b809c823329f402a80f101b201ac2038205023249cc0038009007e076407e851711350766078806b14fa015408c9273007e036420387b4835f1b145524119840e02fc0b08143250e03642038827002a3a9c3858665268a0b8c004803f03d22a942fe863110c21e5a035c0f100aa209c037841b082e081ca6b405581e20c5c035805505aa03c40a8881d104606bc943811903b20edca1f918f05fe0abc24f42ff81e203dc2f38414855f621c1c741d981e201540ec41af80aa03c40a881af055e01540a891e50e7a537c03583b705e20bd4bb6939c855f0154078815123ca1cf4a6f806b01ee454c01d83db273a0bd20ecc151035f102c2cf41519176496a037c31701e101ae037815100d60154078831725a101be03783e301e101ae02a80f100d64b1c18c88bb01e220740ec406f80d603c403781af258d0766411815080df01ac02a806f209e431c157832080df0154078831729be36740ec81af00aa03c418b82f505e20eac035806f2d961a0c4a7882325aa106c3f8839e83b303c416a831700d6015453e873f0e2a1c5c96d8be909ee2f741eb8c8080d701ac02a80f1062e479408c81af81ee582496a815080d70154078831723ca01ac205988e80d722ec02ac0f1062e0764078806b01ee015417f92871f1a4c5cb7081ae85ff220c0ecc0f100d603dc61480f100d603dc96382ff0eaa10443a6816d0ca2076217fca7d01e20bfcbf3406b81e20c5c035959b01e201ac943805506e2208c96a863b28e64d2c0048049097e2a947bd81ae86e303c4aea806b250e015416a815107b651cc24f838f0b1a070c96593b1231e01e40ddd8852e8506be38581af00f101ae44180f10d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x176cb1840138026047c3d483e3082e01d4619814d101e0b3cbe24163a21e1a5a009c01300eb0f7c20b960701b25dd4a7d9679171a0b6c7c481c88027047c2b4977500ea1ea42b983e30dea105c22183130cce196cabd81631fd608bc04e80132a5601a20b1c49302cd047e9a1811f0072060ca7d8163102203647c4946905b6072673a917312fa3c420b3c1eb1cbd047e0b184070072047c4aa41638072047c0a4c0d91d4d047e08f95f282770364616411f859e04ea078c9c52ca103960f485fd03b902a636586bf23c902065328bd301ca313203bc41907061052038c05f004500de1e98a86805f036403b80370a5a00bc43880710a5a345c040875f170902063a18d811b1212b46c2407780ee1d542b685b50eae1d0426d8565006e14b41574077806e01c629681e4806f00dc038852d005e21c43fc8de30eaa179a038c0d9006e0dc4137804910e60874040807105b6087401b887300920dc4137808100e20b5c2b7803706e2087402480770b6e204c6e583130b7214cc2b886b7165501c62dc85b500e1020613782870ada15bc46982cf0d0d01deb1d83510b7216dcaac956c806f14b4299803700ee0202038c0c500e1020601b852d005e21c404083530ff102062998531065a00da03bc04906a2058a01bcdd90a5a00bc4388077006e09bc1648d7b1ba20e7c2598d6b005e378c040867d0eb612a2040cdd708d233f201bc03701e101dea9f80370a5a00bc43880771bb237146e88dd70102059c6b584692a1e31441378dae810309b412b8d6b145236ba03bc0370a5a00bc4388dc50ff2370c33284050cdd00de03b8283008a54649ce8dd900ee0a0c02282350c424c5c1a68081290636d4728961d2a7e14b401788710ff2377c6e18d971bae364c08f8dd1029600dc0bf80a31ad500de21180370abe21bc47140818b7216dcab5407780ee14b429980a92dde0202054c5310a5a5322040c28300ee4b1c0e44077850614b4017887106660d5c1a68359039202a46da8077015e377c6e887f91af6370c6cb889d0c9e050c61f80cf023e331c04097ac8153198411a80090b7216dc25f82cb077501de3308235004a14b40178871043237443fc8d7b1b86365c44e842317362d84054811f00ee02040a441c98a5a00bc43882b0833b0b74753402f8a5a4ffc0174167884e3682078cdc50cde370a017c167005e0d441ad83570ada158c07881c9092621cc07885630ada059c017835706b60d440e48493050a06746ec82b91ba237146eb8db509660b2462a82571b5d072632d847c833b03646bd40f181b200bc078837102b7056c6bd40f18ade158c0b3802f06ae03c42b6848d092603640e48db506a208b4139821b02b60d0c469415b906a36f2078c16701b207246da802f06a20d6c1ab8049043a16dc2da85310a5a14cc2b685710b52158caad865b02b6123c11a82d504ea1a9432487ef02be60740ce820701e106760e48db50b6e15bc0ce88b50c0e202c10b82ab00e1085e0e48db50b7216dc1719561053103c629080f32ae900be0b3823706b215c4017915d01e100be01782370cca3fa46de402f82ce08dc1a982fb005e0c046da83490ed2087423882192a32556c1398d971ba2375c6e18d931b5e00dc211811f015a085c44c4349916e059a180c16705f60c021a1c91f0d0d00be0b382fb005e0c06acd8ad485ab1d3c57c402f82ce08dc2b1856d092600bc17d8665043a35ec3e195630ac200d4c13423781b208da157c7ff1be508de0b38ad50ff214b42d481430ac615b4180848f09261d7411b82fb1a2e139432d8689043a16dc298856f05aa61c43f78da11582032c5dd82af122237dc5be860708550b5614395bb05aa3622180c167056221cc56a42d58a5a0abc3fc8d16856314b43fc8d171bb20abe4218d7a82cf14b42b180d9055e186c0b3803f268a08c4939884101360ac4385807907ea01aa158c84705aa0ac46b683451b15059e2b1856d0926196c247861b01b214c429685710472478c89d915d0f3614b43fc83b902cd0b564238d99068a37d2158c6d3057e211c6ca83451b810abe2b685631fd65fc424942999656372a10dcd771aea0da46b841c99af60ac46de419d9066378a0b3c143162a02bc570412f859a60c2096c3451d0103f6280850d148502ee1c1801f10e64a6a01ccf89007101be3818ba5019a291a01cc03901b202ec03787410e7a4bf2037c0d90072059c239806f08164bf2037c1670072036407e806f033a062c77080bb0da6105c2cc95910b3e1d4c411894f07821bbc3d686c30d8204b41b38edc825b105c41181c92b2216646be84dd22fa5c7c198822b025e04b42e085c30bbe0a64224847522ba086c09a8bc917522e0c1ea855102450a6620b882309b245f426e9591043a40242a4857b25c209cc10d81350bf217da10dcee11d02380c44d8181146507261db943f031213641a8937502864ffc3c5419d81b200e40b3806f018603f411a954b129e1bbc3598009000e02ec39082431dea0bc417983e11d623b2c701919d0c39059e18b80bb807211cc06c80bb028f102c20392fc81771bb40c1802901fa01bc06193e901b2051c0b383130175059e778872b1de902ee06c80391afa1bb403780c301fa4fa4375821d08e635cc97e84110fca1f848ca832724e60bc417a823f03da02ea0a3c0fd27d21bb4364806f094e) (q (ReplayFast.packedGroup 6 0x1b3418a8317063203dc06c8223059a0b2c11086b1010a08cc1ac84d1036a42ca042c17f0fd20684aa580848447036407b831902fe0c5461691832a960d6c11182db0109088e07b831501b230b48c1835b04460c5c87c90d906be1514a8a804305da1162111c35b062a03dc06c8c2d0466088c185834d043a0c6418b97eb0b2218242d585ad0b9a0a6438a834285330fbc14c435b863203dc06c8c2d062a08d4024954b06b64eec410881b23061d6c2488223062e2ccc255837990360de21adc31501ee0364616823304460c2c1a68359046a01248c1831902fe0d6c84d93850717434c1b4d0c90296435a1afc31501ee0364616823304460c2c1a68359043a0c5c1a482d701f60edc1b4952086b70c5407b80d9185a552c8c1875b09221d24119822306160d341ac821d06320c5c1ad83b72a420d7c1a480fb06d32cac1b485bb0e1e18da1b4c79d0da218e21afc0f701b20c54616823304460c2c8c1831906b2402411a80492a960d5a1adc315185a552c8c1875b09221d24119830b06b240241a682350092087416b834906af0d1c3ff4349a72e13842dd84a10ae6116c3ba8624868f0b5455940819226272404043438e0e18e44054085a1ca43648678f3f010a397a023c04709010cee87290df219e40f4a878e5e81ef036407b4335886e0b2c97f4115822a3c1207bc317062a0aec1cd83330eae1d043a8875521be43648738ef90656460caa584912f3e03dc72f432b9df24a6c80b82cd059200c43238f3f300e40f215dc01b05750c6618b831505d60e8415d8319062a0c2c16480d90a9a460caa58321a05642acac28e4d0c26429a18cc75b21650c2e50a9563023d0c0618b831516ba111451d42ff8d8a4a6a16ac2d5219e39543aa875b09ee433216ad35d095e397470a85371a2d0b1e1668c2c85771d5485942b18e420b3c16682c9215e3cbc8158057030e61fc35a90ab0ea242b2157ceb11dea2024779422386fa006c1118c2c85332caca904223862a08d4024954b2ac6460c111801b001a0c5c1758385036a500c2c88435014a1d7c16340a5a306123c26b843b13f63bcc7768e031dde1b7c0524237815e27ec2bf8e0284470c5c18a82232a9608d402481ad05d5088e00d821f81b21bc210dcb2b1371086610786f083d7084c37841b5870a07aa0d0c82d0d99006e006801b0d8a1bbc0d08317062a006c11082c9042e015417582cb0eae1d44311865d0cbe198427d825f06be30cc0aa8907054e0e140488323051a01941958c4483430c5c18a801b04420b2410b80550b620bac16682cb0eae1d043aa81b50c3e188c32e865f0cc213ec12f835f1866055448396cd054e0e1406c809106461eb414695b51f1236140d08060836b006c362800d0ddd04be06b89c914a6104c07bc10d1229035e01080af16ce5d9c4664021836a298a00dc0d90eae1d443aa800d062e0c5410b82eb00aa0e1400d8e332f7e164401095771b4a53642d2828c8043253c8c1887306e2198411a972d000e10ec12189fb14a6311200dc315070a0c5c17580d90eaa4a6c0f5840e801b0c5c18a80210446087c00d800d043a088406b8c2f0a72514c61685a306d21d4481a40d781ae1db2010c219004204bc06c87570eaa0c5c18a821b059a0b2c3e08317056207342d38595258a03da10dc76d258e0ac414c8700825f00843ab8751043602bc10c8317062a036433f812f230621cc248846305ae42ac77090a9160a3cba097c76d05964292010c0d904320c840978317062a08dc3f48821023e0b2c7ee80210022002400c82af05fe05d437142378432086c19083150cca552ca778791025e02bc18b823705fe4c0c03d830b149e249c7264237862e02bc33f831505f608dc157933104db17841fe412f862e0c5406c812f231e14a416a8237055d04be3e0831705760abc17f812f023d086e1368219062e0c5418088210bb64c0c051857f01b2380410d89fb08750c0618b82ff84263ee216ac31711fd0ac671687b684db0c5410c8237062e036413687550a9a047c16582cd05920abc0ba81ff267a463c68242af841e3ee214cc3e7287d09b610c90b2846f20842c885db31ae036410dc757023e15343f687e90cca08d43e080092ef5086618a8317042e015410c82eb0a8e339c18b8a9b1726086c41085db15b21bec66b895917e9086e18b8b930ba233ac425857d041e2fd47e78815130a33d210cc3150709085e1c588ee83d7212c10741e5841e072643b8c408307028c2bf8e56824330b401f86b90432190408f8ea71fd60a147f491830cca3bb477b842302423ac412b866d030615649468925129639d43b588e500be3b74050835108c2469c9c241838e423be41c1831a82433a9c7f482850c3e552208fd0ad023e0ae4825411f893e3b0203ac0751c460f445fa41199ee640cc79b90d7201a0d1c86a40759c463252009c013023e048405581830802103417f81c90e96228406c8013023e04840558e510286060c206840105fe07243a593ff023200e403a94fb059e1c74a90851f0b1e52dc2d6943f101a15cc2498feb069a0774ae194b50f25077619d83d1066907260098183081a100418c41838026047c09080ab1ca24ffc08c803901b21e0a08fc039110600e40098401081a0bfc08f8167859e30b208fc013007210344bc96f6802700e400983e312e60874332844280eb) (ReplayFast.packedGroup 6 0xc5418b81270c3e0034023807f230600bc330865b086a023431187ad00021d2406c80a505920b342f48627042e0bac02a8591045e0e1410d82a71db2024401180610876135c4fd814a814b17a408f82eb0b220e140368c45172627ec2048ec31de20484529408d824e19840238001062e029203fc0470002049c18b807f0cc20234052c87f01b20b3c1c4943f05310236093807f0cb6198401780470bd20004311861f062e0c543a4839b07421eb41a680d90b2201b408a92cb05320b3410d407f808e000418b831500fe1d243aa875b07420364305896f13720b34164804f137e0234378407f808e000418b80d9014a01fc3a886cc814b0e24a1f8b2b127901fe0938047062a0c5c06c807f0cbe19743a0800d0c7e0bec16682c9009e0e84bdf819b034a39f4248891301ae046203fc1670ec1011e0068127062e0c543af804701b220bc3af83a101b2164430f86230f5a0e6c28c87570bd200bc117896b00fd011e3af8757024e011c332897281431b7c4f540478a2e14643ae874b0eae000409386230c3e0c5c18a87ad014a17a430f80ad0592011c2a69183005e0c8401f80a1014616440304047808e566c33440ad823e3644a9882f88003049c18b831505960b4416b82d907de037415d80ad0002146428b818f01aa029610b82eb00aa615c1c2814f014a2a6a000c127026200020c7c665027504c632d813a80030e8c093863f062a1c8406a80d9185a460c00040d581b2047a056c317001a0b2c06e82bb026100060c78001203a4154792805704ae0e72000c18f0d7200048688f3921ba1cdc43684c30d19000635c80ad1e423cdc79e8f3504ae12b4c3f80010a6902b694680ad206640e406a82a4831f40dc79d928d21b5037618b831507420364165812701ba1d4432d8c2c81bb0c5c18a80dd0735052e77986df15d5037618b83ef05b20b2c006812701ba19841a685cd022a04c6416820f12a9045618a9183024e19948048e510cc205fc1be800d062e04543af9697034a124414b8b3306f227241a38cc6822b1d8403f81a528bd0376165860b2535003609386270c46187c18b8315001a1aa40a5875b10420e6c1d0878f267a0374334811501b2086208ac61f0c46189c354811514620b3407792f31859045630f86230c4e1aa4165813a81bb049c30f86230c4e1aa418b8315001a052c1cd878f267a0e842d888150f5a20843ad875f0e920df431082fb230600bc1178e51069a0cd4098818f02ea1adc42983c305a217cc0fb85810fe2124422f8d9103fa037441881c90876395c064811483fb02bc136418f805e460c1f78b2b031e0b3415685f3002207f424882ec83fb16047e0418f87de0a646c8939d05f1052ea54839a824f0c5407b80850ebe049c119814b001a0d643f4414b824e0c5411a954b046602143af80d901ee0c6418b807f0092063c8c1817f070a42cc1ac834d21ca428487490cf02963de20c7cb932a2a46dc418407fa30614640a7807f11122e545c5890b147d01fe0578b9d168a292c03f8b5a829f20f46224127810a1d7c0c740a59f12332c66b8cdf1702339a042c0d901ee0c6418b8223059e0b2c1668085024e206c11280a5029e0ab40608a310431053e11182cf024e089405280851036205416482cd0596088406c80f706320c5c18a87c50f3a15dc2b981fd053605540a782190dc63dfc0cc95b485370154b12839b075107f6093822305961f143ce82cd059e08940528085103620543ad82c901b203dc18b83150e420a6cb12857712de26fc10c912f03fa569c2c089130686040c392429b824e088c1658631059a03dc06c82cf044a0294042881b062e0d8c198912f0431089611082a90ff5029618c8223024e0c5411a80490012001caa580850eb6460c24880f701b208cc40a82cd05960a8c18b9181055a5dec9cb86290f3a117c2b4857703660df414d80a4825f0e2c7b940a5844a0bec05283ff11ae22ac7c482c2824f0c5418b831901ee036411182cf05960b3416480850eb60c2c0278127046a0124aa59183092210d41199771104216440bf812f052e500c052838506f20d3a14bd18306b20d3484d8f7306d25732097c315062e0c6407b80d904460b3c16582cd059202143ad830b009e049c11a80492a96460c24884350466208417d812f06b20b547018ef3139229ec14b412fa30612440974127a58a5dc441085e90e4225bc4dc89bf0de217fc046854d042e0e1402a834903320d746cf81270e1a409a046c37d10421c840d28349015e11e41e5808d17990d2613f89fb0687244c157430b810a1d6c11182c9059a0b2c06c80f706320c5c18a882d001a0e6c1858175306228c40fe933d0b020d644dc8875015e244c0f2430b862e0c54042882d001a0e6c2d8875b04460b3416582cf0442036407b83190432460c017954b046a0d641a68491000e002499e8349066a2cac15686290c621eb4176c45f0fe23f02042c315010a460c0c7c0f712e5021611182cb04421ac407b82cf05920b3406c8319062e0c5404297eb1c661644c6b8609031e1b34119954b04364b2c1a6940321660e14052421b965640c479990c121863bac74e90bc831f0c642c886090b5a16a4bdf97eb0bd2088c16582210d6203dc167876105920b3406c8317062a06640cd818f2166426410b95ad00aa05540a782350646086a042c0f701b2))) (q (ReplayFast.packedGroup 6 0x1702043c35103660206139954880cb0fa4b68822d06a2341c11283b6809f0fa492687150e361c64b68804f24061b848fa8d2d027e0edc170808106b24b2c2989065059e01945c98afb060a340a032c3b7010e566c03289fb1165021ea50922c81030fa4b68804f23ea34b4926871b0e32480c37083b7059e1c5409f888280cb26ec057853a809f493438a83e92da2013c35d86ed249a1c540438c430102478402786070c0a17fc1f496d10d765d3c3e3919b110608bc45086670cca0c8c837801100ca024455183e527c2575a043c081045a220c02783e92da21aec92687150dd9020602783e92da21aec926871506360b3c11686ed027501961f487c70bda1bb48cd83a105d648b46c88ffb283a04f4191404f841e084c89e9830808f14445b24021840616440d8401b9db20e541cb89690645003640b960c8003013c000866101ed000602780472b36000400d804705920b3416582cf062e049c0068621055a0304518820f1f9e3a447e48f1b1f363f2c3af8e9d1f89000600d8047059a0c540279183062e60c40938001001a196ca3b820f0ebe023200dc04f008e006cacd831500420b248c18317024e196c032407f93f601fa00dc047059a0b2c1678317062a049c0008621010238ac0438d4b0ebe0baca41801a810308441d082eb1f71011e02387150001011e023806d81b24dda010d1832ab60082023d88f008e206c00040478ebe036454c8315009e460c3ad8317145a084c03685af0b7a16fc0f781ed2a42137c04e80af014a0204a02879d036a049c2b4811f0cca13242468e51008d02961e6809c80db0c5c109817500da013c10e8315024e00041f681b503fe047c07a839b0aa608bc011406d809e08740088009003201b436340858efe1fb2036c3ed0001013e06c831700da1d7c3aa860b05960b3402781eb043205d4c1881ff03960ab43108084813b09fc418804316021512027c06d0eaa182c16689bf0ebe25bc3a483171042013c04e827f13f602942618ef4814b3344bf08ce0813b206c057847901032ed452784ed175901fe51f80cd171501b636687570ea20c5c18a929b059a0b2486f8ef9202e436479f903d02060934034caff1475011e0bf839b034a0d341ab812f2135006e08f82c901a900360008715024e188c18b831510364c8cb4e96790b22036400683892f7e21fc2d6880b101e15cc16582d105ae30b4abb838f0ea2197432f9671010201fc41f8c32801b000406c881b0e2a0c543ab882f230600342d685fd0232203a006c0011036517c00d814d024e1464b3c800d0c460c543088047107e06640bc8068808f1d743ab80011036011c3ab800101b2206c9bb401b8eae000406c881b0e2a203c165937680030004036801b040602d42d78ad90ebe5a5a043c315062e0e8200dc31500da006c8c181270cb60084330802f01b2188c30f83170f5a0e8403282c9014901961d082eb0641008601f80a3013a14642c78af0803701b40938623062e0c5404387550eae197401080a30b1e59c43d183a100ca53841b2801a8043049c043865f0eae1d443aa80d9062e0c5424880ad2aee04c418b8315060202bc01040ad824e021c32f87570ea21244000806d0eaa1f2c0068317062a0bec16489130602035c0578182810f01b406c800d024e0c5c18a82fb185a0b2402780870eba1a7c4b783a10146264c06b408780da000406c8c2d059a0b2c09386270c420c5404380a32f5e14642c782ad0f7a4ea402084c6810f01b400080d9185a0b2c4dc804f059a00340938621062e0c5417d808700120ab49d4856b0aea0484056813187420982090c0d90ebe1b32056c0d912de125406b408780020b2c166912f05920b3c03680d9024e189c3108317062a1ef40b4801110ea1b8c11b856b0aea50b2036c087015a00042f781270c7e187c18a81310666063c6f1819b02e215ac2bb817b00da40f409090170d9a5f149b282cf059a397c8738f3f0056185a0cdc1270c42066c36694832f89066e0938623062e0c5432e8eb282e30c5c0b8418f862e00344164169839a0f9c42996c90da904c6043800d062e0c5402a839907021e12043c0ad0002003418b831505f6021c0988055044e20b480b413185f60c5418b800d0002021c0ba80ad024e188430f8333024204c46c8824302d21d6cbe282cb059a1654a4141699b22244c4bd919700765e02098c0ad001a0c5c19981a102431d543a8874121be439c06c832a815b0c5418b800d024e02b40004087810e072208cc2cb311d02d60ba81f705ae4daa056c6610c4220b4056811902ea497c05a93770596470415640b5808a52849ce80b4823320b406ec3a105d642ca056c213105a187c31187ad005e06d4859865b0cc2460c2f7861f03520694036833a8003003418b8001071902367e38e911e363f0c7e289fb10ad01fe00d819f02f2192a023c2c90675006e12f816900a9000606c808d00fe0004616801b0ed90006046807f008e0004093863f062a1c8416782cd0592013c05687510036037208ac4ed09e6349c66b888119f9037616490a912f60ac2056c54d12de26e44df80ad01ba3ac47518249055d037608182c109625ec480940ada1c240dc80884c3049214ba046c07f008e049c311861f062e0c5401786610cb602343a487ad01b2029416682c9015a03568548ee1215e42b4535902a815b) (q (ReplayFast.packedGroup 6 0x24a423083590d22190c87140b588c211a422490cc810300fc04082730c3e08d2032c3f1004e43941c1819b039641c4856840b218202fc87080651de63a9c75080b506ce0dac84e9037231e0b7c07b90e31e76436c0808269129a1c4205ad0c103d603dc3c64065a1ca072c2058383017e019405a90e4817f43940e5840b2182066c85680bf0f19038609a8bc2817f43941c182e1029102d6acd819e80cb479401a82f4804f43941c1819b039641c4856840b2182009c72d8065016a3a84aad90db04d229c4139878c816b41c4a4d92c3007602dc278955b21b60bbc134827314e101960138e5b00ca072c205838320e20324779949b25863cec05b81092b5e434a013c065004e032404f4027804e027e06c8ef2804f1c8410b8ac50706031c753819b215a41c4133806503961c8410b83f10086082c0bf8311116221349b780271e76014c043c2df206d01960328bcb0e42085c41181cb081643045e48bbf0f6223a40c783d70841019640e90e480c31f1c2ed8817246e003432e86988037018406c80b5046e02bc0b68ea1003602fcc018799009f0844871401b80c203640b68ea1046608dc05a806505521c6c1f49679013e16443e380870c4a18e492a804f00361342043c0af045a310c4e38eca80cb16443e38ea729be59e41f4871b027e1e1c1de83b710260bc40e7832d069a15dc0434061846602d42c880ad00c2019476c87c707d20b3c166924d0aee15cc0fc92e70645019605a9679046e02bc05a8b3302da018411080ad01b208cc15382cf059a49342b987a925ce0194c01879921c63bdc36c80c904a901962c881310bb246c2030c0ad01b208cc05a8591046e1f1c2f680610bb2019461682272d8e173c09f852b07d247d40e781d1031215dc07040658bb2070c0ac81ac80c302b406c8233016a164411b80af02da30b4017828300c20194c01905921c60ae477b4065815a03640b68c2d050608dc05a82330b2200bc030925500ca06b60568283050a16440d981ad0aee013a030c21d0f8e17b4b0f87990cca1364a6e822b0c7201841df416d816a08dcb3c86ec816b036412c820f046e06dc0e480b511521e1c3fa40b58392466405a816c83930724c3580b5859e02d4b6641b784b2083c11981b730d622a4c3387410eaa21cc056976f05064ff20dbc259046e000410781b703b2072212cc237046602bc1d187f303c22a6c0ba83eb304205cc45680c927520b7c173897701b23bac77a8eb106d60f64770800111a21604765883b2dae380a11bc0d9261608dc11980af04b2078454d8c0b3042512c00e80c9108a1e8212cc237041e610c46c42378f8e176c40b9237001a19741f496d10d3108ce11981e111b203241048dfa846708dc11987c70bda08241f581cd3042512c2ff837520ca17043678373094908de057817317e908ce15a82131419087e08a8cde83c707641db41b7841e05b20dac00118be09645ed8b6518ca29c42868b9718ce560c09e8c6880c305dc03081b2835f297496f8a8c833710440e54161866218c41564121800253c2038c03b016601c2078c1212212441c393908e81530ab4b139181236902960cd80a9014a0c4c11940a58072029410f40a9814a072c8d5819b083e106c055823301e200e48f280b7154a18a405481610ec61d9c28c86ac82c302a400985f103ae59042898121af3a41da078c19b014a072c8d5841f015608cc0d040a58072005405281af02c208dc314882501b202fc2c485d9040e004c0db9571185a101c20682ad059204844dc831310065ebc4c980f103c506be05280bf104e036413f4161814a02fc0cd816101b20a6c052819b017e25cc0b0c38304bd0296103819b02c206d40528233035e0c4c45c41af833608cc0558239001209843cc8085035e510a042c5db010909860cd8233015608e40049459250e050c1898417035e1c2a052c207033605840da8261081a029427d829901b21b3414dc2ff0dd10a660da80a5052f00e43f4427f80721b32136c5db09a9029613081b503361e642ed83170149098601c8882836b081c0b0814303360e0c41288270bfe1e640da825f8ab65cfc44141b5847251640da9199064d066e0cd80bf0cc2199412f83830396081c0a181610369097e0cd80bf04be0984103816084c3066c05f825f2dc202acb16425f8336199494380bf01b2050c7c48ab2833700e40cd8972846f176441283930c7a00e43f642278eae1d547194223853e0904150822d0c6a11ea10dd181074908661d883a4842f209c1d54211a0ea0afc77b41fd98ba46020fbcd1f0df234420f7c7590a4507ae83890db0e5643820e5c03903961a0c05b838329421c220e5c383007207267e48fa7057e3a420dad28701b21c2a0d4c77b041506969d4820a834300e4750419f8072066e1c1888282e321440b887310e4e43c20b8c17121dd063e2c28ae483072dfc5e54179851e02b20b8c72b21e505a6401863b2005004e40f8012827b36c42cd8a54827704ec0e088c082772ce45a1413182ae1f4a097c74d2331049e3ad829106350486314862b20bd047ec578812804f009c041411986fe2e4a07bc2750f3d03d640a8ceb17262fd49968cf481af28645dc40d58eb65a4a066cef9057e439205ac001106500160e683e7233600141de40ad80020c6a052cf7b0f361baca6d409da0c60ce482e408dacfa) (ReplayFast.packedGroup 6 0x3cec0888e5b274a425c038402581a2036400190e1015a009472d828502cd009606c8ef30006438407f82db1e75000e0158003004a00c40164025800600ac012803184de03a2012c031004a41c2018c0030066434c018802b0de61d94aad82752aca396c8c18ef315564332012c03321a61cb40018031005629bc139827104ea396c856808b21b5000e01990d3006200ac81b800320e21cb4012802d007a396c554803521820fcc856828b017d00d601f9037000600ac17180351d4d00fe81b8003005a00cc86980311e7643dc053809e807b40dc001802520e200ac01f955b0512436c856836b218200f40288f3a807b3b14031802a805b41c401990d30056043c08486191de64e7479d4025800641c401990d3005600940878109008100960159183219a00cc869800320e21cb401886f314de1d9432b955b046a396c012846710d5000e0748053007a396c01990d3006200ac14390db223e11ac0168f3b030e43dc30a8003118900b601990d3007a396c015828721b611ac029802d0d563bca016c02b00a600f472d803321a60a1c88f90db005a4334026939c80a700f472d803321a600ac086810700833bcc01a8f3a807b00f401540338082396c019907100a6042c77981051e7600d4015405380ca00c40348065153600cc838830521ca0194029875904a9014e019907100a642b41f990c100820a7c06c819c80a7010472d803300561bcc029828b04e207ac05f903680a700c40328068808300ac01980411d4e014c031c03f2739014e019804100565c140409036808300ac01f803320e2556c86d8041051209cc856903700a2021c79d40518056226445289290e22438c9a283532eed010601986f30056556c0f590db007e41c411a82310c4218fc0208f3b00a221ec81b4051810200aa020c05f0852588416f82e31db2582a01ec28501d100ce272803100563f2406880e905060a14143826f215a396c86d90370e6e014ca9d88a3114a213c4948033219a19140444033806200ac0268667250e113405a988d1eea0564028403180620914838803d006604c472d4033805600f48388245008223ac81b82530065010602090ad03560914015803d008a62048388dd91bb601fc86d825300c640da03fc2450056559401e4041a0e209a4133824f21b6396c1409036807b3bcc83882fd00ca01fa019d56521b500c612280e8805740440198031005600f472d805f00820b1c7504041848a37646ed88ed21b609341318041206d00f612e824b007900ae015888281071394ae6402ba022020c72d802b00660b4c1669037185a54ec059889f112e4efc86686530452039c80880831cb600cc16990372a760b3461693bf114a24a433990e5219a0e0c09390db0c8e02262348692810700cc04490ad01a200c4872988305ae09e43ca40318106396c01880890106396c0258ea0811303440bc403180664044856803104b6092401ed07105a640da018c03121b6020c72d8033215a00f416f9037010f0dac91f403da3ca034414980ac806300cc0418e5b215a00f486990110c8e19ac3948487202208a4018949b1de500f602f90110666273c1a080151eea00f4094842900e230b2041c08720e2434c0198103059a404401982d3206e092c0159057185a02cc04180eb215a0a440744083aa76228c42786bd00a6022404184f30a1619d2081c08720e2404401590d300661bcc86d94e30c8e19ac132846b0d22252c44b97ab01a202b41668c2d063e02cc81b827701cf039c856408780660bec8f2808700660bec750901104ba434c088802b10d6119c9df90cc81cf0d0407340eb8302039e8de8f7480a35734109404b807613c2020c27d215900ce06c8f3b20223bcc7508c2d0066010472d80d100a203fc05382c9206e092ca9a88a3109e217c9b780e702fe07841048fc880833a8402080d12aa901066168ea12022436c020824d02b9010602090cd21b63bcc6168ea10096396c23497851092251ca9a815c809730b475082c900824334211901121b6191c7798031014e3a8410a903700ae54d444a889f066620dc08e80d102f242b4ac094cd139d010686d8ea10082012c72d847f051e20fc7e4404ba0223a84132804b1092251ca9a903704ee03a605680d187064392025cef301fe268c808826500a2191c750936f00963dd47e4840d01a240dc13b80ac81a300c405382152a6a225444f8137106d012e80882651de64dbc0bf80ff00a200c44d18647014e085402580d1206e54d444a889f066604fc41b40d1985a0b247504041a022436c3238ef3006230b475090ad04c6010472d815d01fe404485682630c8e00c407588950d563dd4ac08461089501068569011008211fcaf59037112a0d04ac0844b1ee900ce1108f3b1de6029c37990d30206130c0b68e5b01a2436ca718033219a010407490ad04c643dc81b8279085a29a2074c041051e10b40008aba81a305b472d8f3b1de6434c08189a30986088401880a7042a1bcc14982c9206e015c87b824901d242b442e885b11ce20e442a8189219a12bc557843d01a210b409c803d1ee9062624280d521c905b679d90d31de6040c05390d302da092c0ae416d9e7643dc0aec2c9206d022e235808b0d2a0e1c4a6413f823a0572098c26b04ba436cab29010817f01cc86d8245047619b4016892d053e43344529189250e)))) (q (q (ReplayFast.packedGroup 6 0xe0c028805506a60d34005821d013e026e804858d23060614352809b0445027e1c18055069a002c04495f11792356402181a2813b0e0c01c805506a24ffc0464089905202244028383007201541a98351043a002c901871d0cce01e4046858b0a36027a044c82900160e0c01c8ea7076a014402a835306a20874409856905521fec333807880c714840314087a0e60afc77a4081a8e2002a036d72b0015015602783831fd6007a027c04f0286020402a8039010e1d1202ad2872ea206ec01c870a809f00e43a2803900ca02240cd922d231e06ec04e8055009e0d1403682bf1ebd027600580391d4e02241da805103960204943918f00f215a42b5858d1052204c17381a4811300e4043c19b245a014404381ca810300e4061800b1d4e027404083b3075e0224029409f89ce016204ec19b112602aa046c14322de1c2a040c00b0f824a1c04083bb231e44fc2ee81432de21c2a040c0510e8901b6096804e80c70adc02cc00300af045c77740538396107a01bcef1057e41ba005c00b00da018c02883830072016475387bf008a4e7402b881d00a604d417782f501021d1c0ca8037158d014e0318057103a0e0c01c805100b21efc5c1805307a9015e01c800b00ae04d4262806480af00e4005805701162f2202bc00b00ad0166036959b00b2018c02881cb03360e0c01c8089a45a021e032808306ce3b7415f905c80b3002c0318051039600e418e805902c202dc046813500ca020c044881d010e1b7c64f81251a3d02360318089103a2e0c02c8161016e0cf403181cb00a200e4041408980c6002c4148063033600e41c1805902c202dc198862300da002411a8771274a01440e583250111022e36c8064811348b4032808901050166036959b00b2022c5c18063033600e41c1922d00a2072c032808307a2022416f901907aa20745a6408b80c6066c01c8383245a002c0e58051026a01940418d55103a2fa480c82df01130dac68182bf1d61021e6ae83d3196d016601c800b0e42019436d86d9098a04d45d5400b80da018c1c180390186002c8bf917d304608b411580592b3601c448380190efd01c696c87ef028630c4385405980c60e0c01c81488017018c40c806d00b2002c65a804300b618ec1bb400b80c601b40058383007201c475380c7010e0164099881903aa475c49a808b00b6481431d849c80e3021c02c800b00c6206403681cb00e2022402181a88113022404380631032022e0298be8811301640318819104600a403680892b36022a044c06d00160224038c04900e1022e1c181df13562a1a044c05900c62064021859d06ed021e0318383007201443df806d0396566c041c0652c7a0afc775405980b22efa038c1692b8101660318b831032208c01481cb179629fc100818f2652263492480fd0bf5002e031881900da066c0058059010602245c18071010e050c2fc911c8113010c02d863b010e0f72041c05900c601b40e5800b0072020c021805b0c76082a043c79106c1020e40c8bcb070601443df80c30336021c044959b010502261158b74810f1f8c043408380a20e0c6e687bf2302206441180290396066c04393450fba2b542e080c10105021e1b08b74810737343df929d2ef6086cae0808725b207b40a185c50afa046a02ccbbf00c62064028819b070600e400b83610fc61f740418ea715aa460402c82ad018217042f78be91b99016603183830072066c40c801706c201b4061822b01063a9c8c08ad50fba1f8c3c4882300524e9402886290d96016405e87ad037a2fa40b88dcd115e17040e9812b08ee507c77580cf03ee430a02ccea70d964e940438be90f020aac02c82f6810f05c407b82f6810701b4acd80630fba1f8c40c8051070600e43e187bf17d217bc0b1407f85ee03dc04c407187a62de2036c19f00c7018c01c806d2e760192036c03900c601a6c7a959b0e89018e01c806d23020b34167800100771174aba90d8801700e419980650016007c01d8feb08725f1201dc15120ee1d1415e9483007656fc80b400b833e066c1c180650666002c11c862300c60cbc83c801901b63a9a031c333001608e4310934500c6520cb91809d0566412c19c904680c748b4027809d06720afc76e400b86660024005804500923a9c91682ad0c620cbc6df82bf066d015e0708d5480a70f4c09140518816072a026c1cb1f9d012e0e683e7077901060578a4b17962e746278ae4807f153c4fa403d839a0f9cad298bb24c203bc2b8808c806b0ad4019c721042e221a018c0d9156a2b3c7c497e0805b226c3ac896520ed00ae2c69852804b206c0098025024200049929323274a1a2c06e4025ad3a206c0908001274a00ac012836d0cb62c94750402b8002206c38a800321ce1ad483b94770242004c79f802b054600b481e828105ba397c40781050f5e26245f38a38805b000483b871521ce1fcc39080570dfe09441238e5f2ab6405a015d1e51d4e0bcc6c882752a9d00961718b251d4d00762ed800c8007019415a800321c2376401293a520e20194015802d21ca1d1c0188f3b020a040472d8fc91de600ec01980ed21b61604109820f215a064c0d381e104d2007418781e50136023c2918633100e134a019c02520e200c479d81011de604140258e5a806300ac00190e1005a43943a38878805b020c015c02520e2434c0878ef30212) (q (ReplayFast.packedGroup 6 0xbc001865b094e1abc33c867b046a163c2bc80070171000e0029183001610d402682070186076400f8009004e0b3c00985f103ae004400140098286460c01580090e160124a9682350c420062004c0c30cca587c11a8009003100ae8c18e511f1a1c2a00fc0050186002c0ec9183086a00ac1c18051003e16ec2de918103fa55b4046401f800a460c013800b0bd2004c02682050be2075c06181d907060144303860502b6016400f819b040e00b417088a105ce450c0518e3703d229c2016c099283e1aba00fcaa3003e026403f9703017a019a00fc8a10d96123422b871e8017009c002802b009a030c00580d9003e00b421f8031070601444148c5d0f8e466c031821d0e3a089422a822f01e500c6013804d01b2007c0168005087e007c005804d0e8a101c16682cf18ba00ea016c00b028e0eda015c0a5262e0152013c0330016013400280c3005a066c02880310cca1364a6e91912ac608d4aa592cb001200dc10081cd226e141c3e481f11f321324220856b03fe0b7c764874d004e00aa01bc0050062199411a80070066002c016805101861364965954b29ba0e0c022881d033601348c1820b0c22500c7cc8097048638dc3568759204900c60028033005a0e0c02280510336002c10e8031006e16b4965805d003d00de019802d033600141c1804500620144005804d2306087401b854b2012492c0a99493041615ac35b4045a62e013a01bc143005a2074028819b070600cc0029183006208d430f8661006e0114385959b067d011602682010cb6066400280c30c9a025a01bc005006208d432d86610c3e050c02691830186082c01b870b2a5600aca7082431f12052a01bc65b0c3e00146c894ab0486122a018c0450092007c1b0402d80660014016866106a900b6000806880333a9c55284168023437c39190e6800b001402883db06260f8c00584830be2036401c8ea705ca004459880f103ad004600280d9062600e475382e307b6002c052822b045a0144241818b07c6556c01680110032021408980cd1db500461ed83e3001600e475382e32ab600b402888a7086a050c17282070be20f840af870b0022180c3b381e903ae28dc7c484651cfd00b600585f101161ed401a81d68023556c75382e302b617a410e802d00220aac0be94cf04da00c4054402d9d4e46042f4808503a600b4018c0e5035e2b4a016c4bf02b60862002c005005a5cac18980a501b2013a016c0050016549c052400581b2072c1c1821d005a2064009881d000a002c02a83b711221f1c115919904160eec8cd808303a2196402b817711c200c4272805502ee23840cd8383245a001429284470b264fb43448275006e07cc1b583671d5900de0a1838300be016c88e893912c6125cb19970b175500c610e805927fe024414a402d839600c40168827104a00dc02981d90106077403240538706014a01bc383006e014e01c8ea6806f00b40e585ff0c0a20941c181d9006e01b47c4805280db02940fe835300f2493c9ff4053870620940ec88270756014c183897d1da9014e41281d9104e0eac1c182a900a63b5436c86db156d014e1c181cb0c0e20940ec8059104e0eac39687330e6a01c478582e70cee133c8a1871e806f0e0c0e5802d0c0e20940ec8059033648b4052822b045a1814103882707560874a6e835118ba3e2401b83bb233619640af891b012609d434e806d0e5a01c415480f90e3d00de0cd8383245a1f2431a824100da1cb4399873500e21a04785402d80aa08b4005821d005a18d400f83b70456014c01881cb03360e0c414820b1db20a9c42c8057004500c60e5819b0706091410e82050402002c02a801f00a600b4116822b076e18d403782e705be078c041882900561c8442c869b0eca4f2c23f84611f1200c436f86dd006e3bb411e8eb080df072c102800b003e0edc02a822b0402524c10e82a70da901b64008eaa80bf131403780319d720dbc76f402d8016087402a80530722007c1db8383077601dc89b822b0cb2015c111812f105200b40184057811e082a029c00b00aa5fbc0618391075a014c03680511046007c1db84370f82466c04380810456087432c8029259644dc154823f05ee082c525805f01e6151c1838223038a050c34480890e721b4c02b87ef03de1a74350408992be259c8bd9211249244745a592b31781021e115821d010e1962040c055018608ac10e800b003e01b402884370cb20edc4118391075a014c040808785ce0594a49408180aa030c115821d0016007c0368051086e196411f97ef10461f04014919b07220eb4029913705ee082c079854700b6020404486f9010e0c1c55c4089982e2b1c2cb8d38810f1be455c8c0501920f5c766408181024184833836720f9020602d830714ae17d420e4071810e4382036c05500da030a00fc05500160d4c00f807107060a5a038c0c3045608b41a887c106a600e4038402b9792010c6ac401f805601541a6800501020224142801e811301541a6800501020b2400f955b2166437c81e8257036900ae02a834d000a020405d9376800b0e0c02a800b011200e475383b500a2027404f809b014e00ac1158004805701541a68ea706a60d4400581450ad6162c01593a905be009e7c480271c06294c05040a78112027404d820b0395026e1c18055069a002c0288353043a026a04fc09d0112) (ReplayFast.packedGroup 6 0xdc0168025169e2e4c0069331005300a45e54037800600b40128b4f001a2b945c98023060a2bec998942b17950096001802d001a2b945c980130a860784287892b060a009457d400d8006008c016800d01ae15f42e280031726004c2a183c517aa292a006c0031726004c2a1854700d6060c001854700d62e4c0098543001a2bec8008119078a24c4525402d8006004c0118543015e172c0218bf528ba33d401b911d005a035c0068afa806f000c05780130a86008c021946117e900b600180af2bce2a6a013c0df01f607ec5d840258006205401180130a8600940578bcb169e51742e3801a804b000c07a402380062bb200dc0030fcd004e0018023006e2a6c001802300260c1c57d40138006006ca3b8023006e004c4258bf5004a33aa00dc003004600dc009884b17ea33ac00d930b004b000c67a80450279006e0018023006e2e4c009801b1059004e0018023006e335c17d8027004a1f049818515005e1a9c21a801319cd00960018023006e009c0168bf517260094599402d8006008c01b8b9319ae1754b3c8cf507ce470c54d87cb162e032c66f821f005a1464017845100fa161c23788f101ae10bc3ed813301b2363428e402d80062c5c7198f0919ce495c21940278006008c01b8cd72cf22e4c4108b33004a2fd454d8191043e0102012d6790075008e0018023015e2a6c0018023015e011c0248cd701961754000803d005a009466f849b004e2fd41f391c3162e012c0c6804d10ca23ec25d86d3009e037cc1d84cb005e113c2c785192f4e3b42027c3e70002479c9d482f7166205ecaa7827501b222f44b7404d8006008c05780470092335c0138bf507ce470c58b80cb007a083401793030081012e065886311f2083497a950523fa00bc06f8073085e163c28c91bb2751009e2aa98dc804b000c0248047004602bc0128cf503221bec01340498006011c2f8803d005a008c057802519ea2bec54d8cd70baa032c25b8c75163a337c025917b00924cd4a5d8bf512020f9c8e180fb10d22c5c8a38b57005d012e00180af0baa2c7466f86db0196218c47c895f12ea12e439c86fd085e1a2467991d5005e3e4c06b87912af5012600187a509321684057917b24224cd43fb8bf50786525a023c003004602bc4258bf519d600f4012813d19e900f60018023015e00f4675804599ae000c2818a9a807b000c01180af007a335c0228afb26060a32022c0030a0a2a6a01ec003004602bc66b8003004602bc0128b331482000c272802d004602bc54d828d09da451466f403b800602bc51e402d8006008c057803b005a2fd201dc003004602bc66b8a9b007614142768afb0e2e337a01dc0030076036401180af1536335c06785e900821f042ed804b007a0b3cc608eda8083000c2ae8b32805b0094016403b8006008c057802510962fd4016c6f30bea33d2013c2e916650096001801b0047000c5c9802d169e009c01d802515f62f2c1e7803f1496079c5d88773275e498c00f88d515ca0ff4bac819706fa02c476c80410cb2008c07982a709460364062404180064ebc4af8b930ee6007c57d822b012a05541ae831d06f608ec14e868921022ea201dc00317262d3c013803f00c259e45e4873b15f500a60578029177d00b600180af005a2efc1f384250b2a037cbc88ba8805b02bc0168bcb001605cca2583750bfe5dfa016c0af24ba2b94bb3802d17920c742944037815e0c0c5254027800602bc0138bcb07d207841e5820f1f81009e0578bbf14961dcc013801e804b02bc5e580010fa2220423c8ba9005e13fc844851717620094572925d169e0f3c2444025815e2f2c440817f0081005600180051095003640a87bb254a00541a5400b81f600da002c003001a02bc0178005177e160c21292a9127e237c005817507da00942a1982127520b7c166830319665762012c5c9078a2f52005c0af177e1094954893724de002c5724005815e00141b98bb0800b000c006802f0076150c05787b3004a2bec525830f007e0fb402283c51646431c8348ae50c0e180436b8f4f1efe03540028969008e42fa022c0af149600bc27983c531e500962288a4b09e6206c0128ba90da6126c0228905246207ec37980df1cd501162e988fb23f612d43ec842f08621ddcabd8bb88077000c01d967915f500ee00188ad015e2b94c108a4b09e60c3c48b81730c0e574489c80ad070e0a3cae4400d800602bc01d803f179200345df403b800602bc017803b0a862f240e68f1307d607340018bb1008a2bec3e385ed17520b142369155177101167478ba90de61c4c316403b815e2f24001802f26622bec8248039927e237c5ef400daeea176c40b872f001900de7a48f130e3a3b5a019c393123500c63dc85e5038255fc06c887d1af223da017c0030bd500b61e6838702d6034a015c479105500a6057818f15ca0e1c447402780061fcc05783cf0fa2588c5d88dab027a2b94284850d0bd614fc014401f8006053a00cd4b728be46ac307807b0a3d004e230877c8023145c86c400b82d613ba004cef92b9e042c72f400787922842002c00300d60ca4912400381b2001400183830341001601c8973000703640058005230610d40a180270186000c0048383000d00268c18ea706e260143c54007800600e49bb4003809a002c1028207000a460c21a85e9004e030c0ec801f0012))) (q (ReplayFast.packedGroup 5 0x141f692391efe15045998f81003606e40ab8ba10a4e035a003c003015e004c2a18b4f038e0f1caca8a4a8003000c0098543000e02bc67a800125be2fd2000c0030026150c00685f1000e005c0578cf5153607040079329130e475c0008b1700124b5c00d4009800604cc0a096db01ad000600180130a86000400380af19ea4ca44c58867130e00342f88afb002e1ee454d81c1001e00fc2c882030a8e06c406b801f00363adc011862f061a00ba003ca4b00122f2c0038011003d001e0018b930026001c2a140118006004c2a18bcb0f72000457d8b93061e003401f83f716fe2b9401080b08013000c5c980130a862f2c0008afb14960c3c9198b4e8003000c006800f0bb6004c2a1800110424c0c00d802f002213fc00a8023004a2e4c5e5801913ba2d3c990807b00661e44342866300110096001800d0036003c00880150046126c0098543015e1754065803119e9008e00181bf1761005600188210f961bea008c0350019003e001800f1536000c006801510560004008800f0046337c38b851701f64ccc571819504f6080c67140238006003400a882b003617c4009800f1726005c59985d70a8607043d981151302000c2938dd30fd6035a00ac003003600440078b331726175c009854303821ecc0068de1002a2bec3e58cdf1536178c0658a0a802b000c0e087a712fe22148928a9a8023000c0098543001e33d45fa8b931666006c4b08a9a801f000c599800d0026150c0578bcb002a003c5a7802315f61f44440801b0aae00bc5d884ff0021008e00180130a8602bc5e5896d14950056001802a801f000c057800d0026150c5258bcb001e262c484801515f6220400d802f004e0fe427e8ae4802b000c4c788df015e004c2a18a4b1f2e2f2a006c0030026150c0068029015e00b45a78015000620b40578bcb078a2ccc01185c9084a394ca0c8fcf021207d200ac003006e00a40098543015e0f140168b4f001a009401f801507da1a8c8638425003e20cc184800120d100de00180290026150c05783c5005a2d3c006806b16fe2f2c1f6814d244a431c969811e805b000c0068b330026150c01480250046000c27483c7038e1ecc2e4837f070a359c9f780b101ae222c0ac88c923f60e9c3ea831d0eee38fa014c0030026150c0068b330f66008c2e48b9310962fd409d93ef111645ec8eb91fb1266076c3eb97570962006a012c0030046003459980130a8600944258bf5162e01d4c1240258006003459980230026150c05792a715c9003600180230026150c0168b93001a063c0128b4f00762bec014800b176213d401c85fa8053000c01b802d17260034014403b8006) (q (ReplayFast.packedGroup 3 0x3c599800515f6292c004802309f20004572830f0a1e2d3c1f6876e801f000c057800715ca000400680130a8600fc2ed9775003a205c32e80e302d60e1c5a78c09247600bc446926f2352292a002c003015e0004006803f000a2f242ed868e800b003401a80030026150c057800d00020f14b4e8023003613b42ab8b4f000a0fb428c90bc800f000c0578001001a004c2a1800715f65a7440d801b00464c8c01a83c509122d3a004c0030026150c057800100162d3c1e38a4b061e0fec46b91fb0f4e006a003c003015e0004003802300162d3c0098543149605bc25e40078006000400680130a8600fc003820302ea) (ReplayFast.packedGroup 2 0x180071666001454d80130a862e4c0e0800100122fd40058023003613b424d86df31ed002600180071666001454d8b9300261bdc2a140078006001454d80130a862e4c0e08001001a00fc00383c307da2fd40b7943b1116475c892801a800f5dd400e88170cba110a002c003015e004c2a1800d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38644 : (runProg 6 (evenMask 217) (s38644,get4 s38644 0) p38644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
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
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h64 h72 h78 h87 h91 h94 h102 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s38644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3239,Z7440,(R u1 Z3 1)⟩,⟨Z809,(R Z4636 u102 102),Z809,Z809⟩,⟨Z1656,(R Z5290 u102 102),Z1656,Z1656⟩,⟨Z2478,Z6721,Z2478,Z2478⟩⟩,⟨⟨Z161,Z3454,(R Z7672 u64 64),Z161⟩,⟨Z1025,(R Z4837 u72 72),Z1025,Z1025⟩,⟨Z1877,Z5637,Z1877,Z1877⟩,⟨(R u113 Z2613 113),(R (R Z6908 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z356,Z3679,(R Z7839 u64 64),Z356⟩,⟨(R u22 Z1214 22),Z4946,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2063,Z5798,Z2063,Z2063⟩,⟨(R Z2810 u23 23),Z7018,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z579,Z3879,Z579,Z579⟩,⟨(R u27 Z1415 27),(R Z5144 u78 78),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u43 Z2246 43),Z6074,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2966,(R Z7282 u64 64),Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3304,(R (R Z7503 u30 30) u94 94),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4722 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1678,Z5341,Z1678,Z1678⟩,⟨(R u113 Z2507 113),(R Z6772 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3501,(R (R (R Z7704 u30 30) u64 64) u94 94),(R Z190 u72 72)⟩,⟨Z1041,(R (R Z4868 u72 72) u102 102),Z1041,Z1041⟩,⟨(R u109 Z1930 109),(R Z5728 u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2667,Z6935,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z417 1),Z3716,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1257 27),(R (R (R Z5033 u60 60) u102 102) u124 124),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨(R (R Z2099 u72 72) u102 102),(R (R (R Z5832 u60 60) u102 102) u124 124),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2840,(R (R Z7086 u30 30) u94 94),Z2840,Z2840⟩⟩,⟨⟨Z606,(R (R (R Z4038 u60 60) u72 72) u124 124),Z606,Z606⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5164 u78 78),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2309 45),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2999,(R (R Z7319 u16 16) u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3326,Z7552,(R u65 Z65 65)⟩,⟨(R u87 Z969 87),(R (R Z4759 u72 72) u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1772,Z5377,Z1772,Z1772⟩,⟨(R u49 Z2523 49),Z6819,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3574,(R (R Z7772 u30 30) u94 94),(R u65 Z237 65)⟩,⟨(R u22 Z1114 22),(R (R (R Z4891 u60 60) u72 72) u124 124),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1996,(R (R Z5751 u60 60) u124 124),Z1996,Z1996⟩,⟨(R u113 Z2712 113),Z6961,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z472,Z3765,Z472,Z472⟩,⟨Z1321,(R Z5062 u78 78),Z1321,Z1321⟩,⟨Z2201,Z5853,Z2201,Z2201⟩,⟨Z2870,Z7154,Z2870,Z2870⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1518,(R Z5186 u78 78),Z1518,Z1518⟩,⟨(R u109 Z2328 109),Z6486,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3141 109),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3390,Z7640,(R u65 Z116 65)⟩,⟨Z1003,(R Z4788 u72 72),Z1003,Z1003⟩,⟨Z1837,Z5410,Z1837,Z1837⟩,⟨(R u113 Z2555 113),Z6857,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z304,Z3620,(R (R Z7791 u30 30) u94 94),Z304⟩,⟨(R u87 Z1187 87),(R Z4915 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2047,Z5772,Z2047,Z2047⟩,⟨Z2755,(R (R Z6992 u30 30) u94 94),Z2755,Z2755⟩⟩,⟨⟨(R Z508 u78 78),Z3827,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1356 u94 94),(R Z5082 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2225 43),(R (R Z5870 u60 60) u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2887,Z7236,Z2887,Z2887⟩⟩,⟨⟨Z724,Z4466,Z724,Z724⟩,⟨(R u87 Z1606 87),Z5243,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6597 u30 30) u64 64) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3195,(R (R Z7394 u16 16) u64 64),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3255,Z7451,(R u65 Z20 65)⟩,⟨(R (R Z824 u72 72) u78 78),(R (R Z4664 u60 60) u124 124),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1660,Z5298,Z1660,Z1660⟩,⟨Z2482,(R Z6730 u64 64),Z2482,Z2482⟩⟩,⟨⟨Z165,Z3460,(R Z7677 u64 64),Z165⟩,⟨Z1029,(R Z4855 u72 72),Z1029,Z1029⟩,⟨Z1881,Z5642,Z1881,Z1881⟩,⟨Z2628,(R Z6917 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z363,Z3684,(R Z7847 u64 64),Z363⟩,⟨Z1218,(R (R Z4988 u60 60) u124 124),Z1218,Z1218⟩,⟨Z2067,Z5807,Z2067,Z2067⟩,⟨Z2816,(R Z7026 u64 64),Z2816,Z2816⟩⟩,⟨⟨Z589,Z3883,Z589,Z589⟩,⟨(R u27 Z1421 27),(R Z5148 u78 78),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u107 Z2269 107),Z6086,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2979,(R Z7294 u16 16),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3311 u124 124),(R Z7511 u64 64),(R u1 Z37 1)⟩,⟨Z907,(R (R Z4733 u72 72) u78 78),Z907,Z907⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5349 u60 60) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3525,(R (R Z7735 u30 30) u94 94),(R u1 Z200 1)⟩,⟨(R u87 Z1083 87),(R Z4872 u72 72),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1947,(R (R Z5735 u60 60) u124 124),Z1947,Z1947⟩,⟨(R Z2676 u124 124),(R Z6945 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3733,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1301 u91 91),Z5042,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5837 u102 102),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2846,Z7112,Z2846,Z2846⟩⟩,⟨⟨Z610,(R Z4046 u72 72),Z610,Z610⟩,⟨(R Z1490 u30 30),(R (R (R (R Z5169 u60 60) u78 78) u102 102) u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2314 109),(R (R Z6314 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3037 107),(R Z7335 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3351,Z7584,(R u65 Z69 65)⟩,⟨Z991,(R (R Z4764 u72 72) u78 78),Z991,Z991⟩,⟨(R Z1780 u102 102),Z5381,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2527 49),(R Z6828 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3591,(R (R Z7776 u30 30) u94 94),(R u22 Z261 22)⟩,⟨(R u87 Z1175 87),(R (R (R Z4898 u60 60) u72 72) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2017,Z5756,Z2017,Z2017⟩,⟨(R u113 Z2719 113),Z6972,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z481,Z3793,Z481,Z481⟩,⟨(R Z1329 u30 30),(R Z5067 u78 78),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2205,(R (R Z5857 u60 60) u124 124),Z2205,Z2205⟩,⟨Z2875,(R Z7181 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4243 u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1576,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1576,Z1576⟩,⟨(R u45 Z2332 45),(R Z6568 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3150 109),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3399,(R (R Z7652 u30 30) u94 94),(R u65 Z126 65)⟩,⟨Z1007,(R Z4792 u72 72),Z1007,Z1007⟩,⟨Z1853,(R (R Z5416 u60 60) u124 124),Z1853,Z1853⟩,⟨Z2574,Z6869,Z2574,Z2574⟩⟩,⟨⟨(R Z323 u23 23),Z3637,(R (R (R Z7796 u30 30) u64 64) u94 94),(R Z323 u23 23)⟩,⟨(R u87 Z1191 87),(R Z4920 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2051,Z5777,Z2051,Z2051⟩,⟨(R Z2782 u86 86),(R Z7000 u64 64),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u43 Z519 43),Z3842,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1362 27),(R Z5087 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2229 107),Z5981,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2891,Z7246,Z2891,Z2891⟩⟩,⟨⟨(R Z749 u16 16),Z4534,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1613 87),Z5263,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6605,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3206 u94 94),Z7406,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3262,(R (R Z7457 u30 30) u94 94),(R u65 Z24 65)⟩,⟨(R Z828 u72 72),Z4686,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1670,Z5302,Z1670,Z1670⟩,⟨Z2486,Z6744,Z2486,Z2486⟩⟩,⟨⟨Z176,Z3465,Z7682,Z176⟩,⟨Z1033,(R Z4859 u72 72),Z1033,Z1033⟩,⟨Z1886,(R (R Z5650 u60 60) u124 124),Z1886,Z1886⟩,⟨Z2651,(R (R (R Z6923 u16 16) u30 30) u94 94),Z2651,Z2651⟩⟩,⟨⟨Z372,Z3691,Z372,Z372⟩,⟨(R Z1226 u23 23),(R (R Z5009 u60 60) u124 124),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2073,(R Z5818 u102 102),Z2073,Z2073⟩,⟨(R u87 Z2820 87),(R Z7033 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z594,(R (R Z3962 u60 60) u124 124),Z594,Z594⟩,⟨Z1450,(R Z5153 u78 78),Z1450,Z1450⟩,⟨(R u107 Z2275 107),(R Z6108 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2991,(R Z7302 u16 16),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3315 u124 124),(R (R Z7531 u30 30) u94 94),(R u1 Z41 1)⟩,⟨(R Z930 u86 86),(R Z4745 u72 72),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1742,Z5368,Z1742,Z1742⟩,⟨(R u113 Z2515 113),Z6785,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z218,Z3547,(R (R Z7739 u30 30) u94 94),Z218⟩,⟨(R u22 Z1098 22),(R (R Z4878 u72 72) u102 102),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1959,Z5741,Z1959,Z1959⟩,⟨(R Z2680 u124 124),(R (R Z6950 u30 30) u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z455,Z3756,Z455,Z455⟩,⟨(R Z1306 u91 91),Z5046,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5841,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,Z7133,Z2853,Z2853⟩⟩,⟨⟨Z614,(R (R Z4110 u60 60) u124 124),Z614,Z614⟩,⟨Z1507,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1507,Z1507⟩,⟨(R u109 Z2320 109),(R Z6400 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3108 45),(R (R Z7342 u16 16) u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3359,(R (R Z7598 u30 30) u94 94),(R u1 Z89 1)⟩,⟨Z995,(R Z4768 u72 72),Z995,Z995⟩,⟨(R u43 Z1789 43),(R (R Z5387 u60 60) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),Z6843,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z269,Z3609,(R (R Z7782 u30 30) u94 94),Z269⟩,⟨(R u87 Z1179 87),(R (R (R Z4902 u60 60) u72 72) u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2022,(R Z5761 u102 102),Z2022,Z2022⟩,⟨Z2731,Z6976,Z2731,Z2731⟩⟩,⟨⟨Z489,Z3800,Z489,Z489⟩,⟨Z1341,(R Z5071 u78 78),Z1341,Z1341⟩,⟨(R u43 Z2213 43),(R (R Z5861 u60 60) u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2879,Z7191,Z2879,Z2879⟩⟩,⟨⟨(R u109 Z664 109),Z4274,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u27 Z1584 27),Z5198,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 Z2336 45),(R (R Z6574 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3179 u64 64),(R Z7371 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3418,(R (R Z7656 u30 30) u94 94),Z139⟩,⟨Z1017,(R (R (R Z4796 u60 60) u72 72) u124 124),Z1017,Z1017⟩,⟨Z1861,(R Z5609 u102 102),Z1861,Z1861⟩,⟨(R u49 Z2587 49),(R Z6885 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z341,Z3653,Z7809,Z341⟩,⟨(R u87 Z1196 87),Z4933,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2055,Z5784,Z2055,Z2055⟩,⟨(R (R Z2786 u86 86) u102 102),(R (R Z7004 u30 30) u94 94),(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z3866,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u27 Z1381 27),(R (R Z5119 u78 78) u102 102),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u107 Z2234 107),Z6046,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2934 113),(R (R Z7257 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z755,(R (R Z4543 u60 60) u124 124),Z755,Z755⟩,⟨Z1625,Z5268,Z1625,Z1625⟩,⟨Z2435,Z6658,Z2435,Z2435⟩,⟨(R Z3210 u94 94),Z7419,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3294,Z7463,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4710 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1674 u94 94),(R (R Z5307 u60 60) u124 124),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u49 Z2497 49),(R Z6764 u16 16),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z183,Z3495,(R (R Z7697 u30 30) u94 94),Z183⟩,⟨Z1037,(R Z4864 u72 72),Z1037,Z1037⟩,⟨Z1890,Z5716,Z1890,Z1890⟩,⟨Z2660,(R Z6930 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R Z378 u16 16),Z3708,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1245,Z5023,Z1245,Z1245⟩,⟨Z2092,(R Z5828 u102 102),Z2092,Z2092⟩,⟨(R u87 Z2828 87),(R Z7056 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z602,(R Z4016 u72 72),Z602,Z602⟩,⟨(R Z1460 u91 91),(R (R Z5157 u78 78) u102 102),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u45 Z2300 45),Z6218,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2995 u124 124),(R Z7310 u16 16),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3321,(R (R Z7536 u30 30) u94 94),(R u1 Z45 1)⟩,⟨(R Z934 u86 86),(R (R Z4751 u72 72) u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1754,Z5373,Z1754,Z1754⟩,⟨(R u113 Z2519 113),(R (R Z6797 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3566,Z7755,(R u65 Z227 65)⟩,⟨(R u22 Z1105 22),(R Z4884 u72 72),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1966,Z5746,Z1966,Z1966⟩,⟨(R u49 Z2688 49),Z6955,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z466,Z3761,Z466,Z466⟩,⟨Z1311,Z5052,Z1311,Z1311⟩,⟨Z2176,Z5846,Z2176,Z2176⟩,⟨(R Z2866 u64 64),(R (R Z7140 u30 30) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z618,(R Z4146 u78 78),Z618,Z618⟩,⟨(R Z1514 u94 94),(R (R (R Z5180 u60 60) u78 78) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2324 109),(R Z6448 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3121 45),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3382,(R (R Z7603 u30 30) u94 94),(R u1 Z101 1)⟩,⟨Z999,(R Z4780 u72 72),Z999,Z999⟩,⟨(R u107 Z1819 107),Z5402,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),(R (R Z6851 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),Z3616,(R (R (R Z7786 u30 30) u64 64) u94 94),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨(R u87 Z1183 87),(R Z4910 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2038,(R Z5766 u102 102),Z2038,Z2038⟩,⟨(R u22 Z2749 22),Z6980,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z501,Z3823,Z501,Z501⟩,⟨Z1348,(R Z5078 u78 78),Z1348,Z1348⟩,⟨(R u43 Z2221 43),(R (R Z5866 u60 60) u124 124),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2883,Z7200,Z2883,Z2883⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4457 u60 60) u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1596 u23 23),Z5203,(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u109 Z2356 109),(R (R Z6586 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3183 u30 30),(R Z7383 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨Z152,Z3437,Z7662,Z152⟩,⟨Z1021,(R Z4831 u72 72),Z1021,Z1021⟩,⟨Z1870,(R Z5628 u102 102),Z1870,Z1870⟩,⟨(R u113 Z2603 113),(R Z6900 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3671,(R Z7829 u64 64),(R u87 Z345 87)⟩,⟨(R u87 Z1200 87),Z4941,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2059,(R Z5791 u102 102),Z2059,Z2059⟩,⟨Z2795,(R (R (R Z7008 u30 30) u64 64) u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z551 107),Z3875,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1385 27),(R Z5126 u78 78),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u107 Z2241 107),(R (R Z6065 u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2952,(R (R (R Z7264 u30 30) u64 64) u94 94),Z2952,Z2952⟩⟩,⟨⟨Z773,Z4584,Z773,Z773⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5276,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6713,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(R Z7433 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3241,Z7442,(R u1 Z4 1)⟩,⟨Z810,(R (R (R Z4638 u60 60) u102 102) u124 124),Z810,Z810⟩,⟨Z1657,Z5292,Z1657,Z1657⟩,⟨Z2479,(R (R Z6722 u30 30) u94 94),Z2479,Z2479⟩⟩,⟨⟨Z162,Z3455,Z7673,Z162⟩,⟨Z1026,(R Z4849 u72 72),Z1026,Z1026⟩,⟨Z1878,Z5638,Z1878,Z1878⟩,⟨(R u113 Z2616 113),Z6910,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z357,Z3680,(R Z7841 u64 64),Z357⟩,⟨(R u22 Z1215 22),(R (R Z4949 u60 60) u124 124),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2064,(R (R Z5804 u60 60) u124 124),Z2064,Z2064⟩,⟨(R Z2811 u23 23),(R Z7021 u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z586 u16 16),Z3880,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1416 27),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u43 Z2247 43),Z6077,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2968 u60 60),Z7288,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3305,Z7506,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4724 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5342,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),(R Z6773 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3505,Z7706,(R Z192 u72 72)⟩,⟨Z1042,(R Z4869 u72 72),Z1042,Z1042⟩,⟨(R u109 Z1931 109),(R (R (R Z5729 u60 60) u102 102) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2670,(R (R Z6937 u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z429,Z3719,Z429,Z429⟩,⟨Z1279,(R Z5034 u102 102),Z1279,Z1279⟩,⟨(R Z2100 u72 72),(R Z5834 u102 102),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2841,Z7091,Z2841,Z2841⟩⟩,⟨⟨Z607,(R (R (R Z4039 u60 60) u72 72) u124 124),Z607,Z607⟩,⟨Z1466,(R (R Z5165 u78 78) u102 102),Z1466,Z1466⟩,⟨(R u45 Z2310 45),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 (R u27 Z3015 27) 43),(R Z7320 u16 16),(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,Z7553,(R u65 Z66 65)⟩,⟨(R Z986 u91 91),(R (R (R Z4760 u72 72) u78 78) u102 102),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1777,Z5378,Z1777,Z1777⟩,⟨(R u49 Z2524 49),(R (R Z6820 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3575,(R (R Z7773 u30 30) u94 94),(R u65 Z239 65)⟩,⟨(R (R u22 Z1116 22) u30 30),(R Z4894 u72 72),(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨Z2006,(R Z5753 u102 102),Z2006,Z2006⟩,⟨(R u113 Z2713 113),(R (R Z6962 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z475,Z3767,Z475,Z475⟩,⟨Z1322,(R Z5063 u78 78),Z1322,Z1322⟩,⟨Z2202,(R (R Z5854 u60 60) u124 124),Z2202,Z2202⟩,⟨Z2871,Z7159,Z2871,Z2871⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1572,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1572,Z1572⟩,⟨Z2329,(R (R Z6498 u30 30) u94 94),Z2329,Z2329⟩,⟨(R u109 Z3143 109),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3392,(R (R Z7643 u30 30) u94 94),(R u65 Z117 65)⟩,⟨Z1004,(R Z4789 u72 72),Z1004,Z1004⟩,⟨Z1841,Z5411,Z1841,Z1841⟩,⟨(R u113 Z2556 113),Z6858,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z307,Z3632,(R (R Z7792 u30 30) u94 94),Z307⟩,⟨(R u87 Z1188 87),(R Z4917 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2048,Z5773,Z2048,Z2048⟩,⟨Z2762,Z6993,Z2762,Z2762⟩⟩,⟨⟨(R Z510 u78 78),Z3829,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1358 u94 94),(R Z5083 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2226 107),Z5871,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2888,(R Z7237 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R Z746 u16 16),Z4514,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1607 87),(R (R Z5244 u60 60) u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3196,Z7399,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3258,(R (R Z7453 u30 30) u94 94),(R u65 Z21 65)⟩,⟨(R (R Z825 u72 72) u78 78),Z4674,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1661,Z5299,Z1661,Z1661⟩,⟨Z2483,(R Z6732 u16 16),Z2483,Z2483⟩⟩,⟨⟨Z166,Z3462,Z7678,Z166⟩,⟨Z1030,(R (R (R Z4856 u60 60) u72 72) u124 124),Z1030,Z1030⟩,⟨Z1882,(R (R Z5644 u60 60) u124 124),Z1882,Z1882⟩,⟨Z2647,(R Z6919 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z365,Z3688,(R Z7850 u64 64),Z365⟩,⟨Z1219,Z4989,Z1219,Z1219⟩,⟨Z2068,(R (R Z5811 u60 60) u124 124),Z2068,Z2068⟩,⟨(R u87 Z2817 87),Z7027,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z590 u16 16),Z3884,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1424,(R (R Z5149 u78 78) u102 102),Z1424,Z1424⟩,⟨(R u107 Z2270 107),Z6094,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2982,(R Z7295 u16 16),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3312 u124 124),(R (R Z7522 u30 30) u94 94),(R u1 Z38 1)⟩,⟨Z923,(R Z4734 u72 72),Z923,Z923⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5351,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),Z6779,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3528,(R (R Z7736 u30 30) u94 94),(R u1 Z201 1)⟩,⟨(R u87 Z1084 87),(R (R (R Z4873 u60 60) u72 72) u124 124),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1953,Z5738,Z1953,Z1953⟩,⟨Z2677,Z6947,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z443 65),Z3735,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1302 u91 91),Z5043,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5838,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2847,Z7114,Z2847,Z2847⟩⟩,⟨⟨Z611,(R Z4048 u72 72),Z611,Z611⟩,⟨(R Z1491 u30 30),(R (R Z5170 u78 78) u102 102),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2315 109),(R (R Z6316 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3042 107),(R Z7337 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3352,(R (R Z7588 u30 30) u94 94),(R u65 Z70 65)⟩,⟨Z992,(R (R (R (R Z4765 u60 60) u72 72) u78 78) u124 124),Z992,Z992⟩,⟨Z1781,(R Z5382 u102 102),Z1781,Z1781⟩,⟨(R u49 Z2528 49),(R (R Z6830 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z262,Z3593,(R (R Z7777 u30 30) u94 94),Z262⟩,⟨(R u87 Z1176 87),(R Z4899 u72 72),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2018,(R (R Z5758 u60 60) u124 124),Z2018,Z2018⟩,⟨(R u113 Z2720 113),(R (R Z6973 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z483,Z3794,Z483,Z483⟩,⟨(R Z1330 u30 30),(R Z5068 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2206,Z5858,Z2206,Z2206⟩,⟨Z2876,(R Z7182 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4244 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u27 Z1578 27),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2333 45),(R (R Z6570 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3151 109),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3401,(R (R Z7653 u30 30) u94 94),(R u65 Z127 65)⟩,⟨Z1008,(R Z4793 u72 72),Z1008,Z1008⟩,⟨Z1856,(R Z5600 u102 102),Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R Z6873 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z324 u23 23),Z3639,Z7797,(R Z324 u23 23)⟩,⟨(R u87 Z1192 87),Z4924,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2052,(R (R Z5780 u60 60) u124 124),Z2052,Z2052⟩,⟨(R (R Z2783 u86 86) u102 102),(R (R Z7001 u30 30) u94 94),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z3848,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1365 27),(R Z5116 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2230 107),(R (R Z5994 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2902 49),(R (R Z7248 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z750,Z4538,Z750,Z750⟩,⟨Z1614,(R (R Z5265 u60 60) u124 124),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6630,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3207 u94 94),Z7412,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3263,(R (R Z7458 u30 30) u94 94),(R u65 Z25 65)⟩,⟨(R (R Z829 u72 72) u78 78),Z4688,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1671,Z5303,Z1671,Z1671⟩,⟨(R u49 Z2490 49),(R Z6747 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z177,Z3467,(R Z7687 u64 64),Z177⟩,⟨Z1034,(R (R Z4860 u72 72) u102 102),Z1034,Z1034⟩,⟨Z1887,(R (R Z5651 u60 60) u124 124),Z1887,Z1887⟩,⟨(R Z2652 u60 60),(R Z6924 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z374 u16 16),Z3694,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u87 Z1232 87),Z5012,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2080,(R Z5819 u102 102),Z2080,Z2080⟩,⟨Z2821,(R Z7035 u64 64),Z2821,Z2821⟩⟩,⟨⟨Z596,(R (R Z3980 u72 72) u78 78),Z596,Z596⟩,⟨Z1451,(R (R (R Z5154 u60 60) u78 78) u124 124),Z1451,Z1451⟩,⟨(R u107 Z2277 107),(R (R Z6134 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2992,(R Z7303 u16 16),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3316 u124 124),(R (R Z7533 u30 30) u94 94),(R u1 Z42 1)⟩,⟨(R Z931 u86 86),(R Z4746 u72 72),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1743,Z5369,Z1743,Z1743⟩,⟨(R u113 Z2516 113),Z6788,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3550,(R (R (R Z7740 u30 30) u64 64) u94 94),(R u65 Z221 65)⟩,⟨(R u22 Z1099 22),(R (R Z4879 u72 72) u102 102),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1962,Z5742,Z1962,Z1962⟩,⟨Z2681,Z6952,Z2681,Z2681⟩⟩,⟨⟨Z459,Z3758,Z459,Z459⟩,⟨Z1307,(R (R Z5048 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5842,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,(R (R Z7137 u30 30) u94 94),Z2856,Z2856⟩⟩,⟨⟨Z615,(R (R Z4111 u60 60) u124 124),Z615,Z615⟩,⟨Z1509,(R Z5176 u78 78),Z1509,Z1509⟩,⟨(R u109 Z2321 109),Z6401,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3115 45),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3361,(R (R Z7599 u30 30) u94 94),(R u1 Z91 1)⟩,⟨Z996,(R Z4771 u72 72),Z996,Z996⟩,⟨(R u43 Z1802 43),(R Z5393 u102 102),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2532 49),(R (R Z6848 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3613,(R (R Z7783 u30 30) u94 94),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u87 Z1180 87),(R Z4903 u72 72),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2028,(R Z5763 u102 102),Z2028,Z2028⟩,⟨Z2734,Z6977,Z2734,Z2734⟩⟩,⟨⟨Z495,Z3811,Z495,Z495⟩,⟨Z1342,(R Z5072 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2214 43),Z5862,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2880,Z7192,Z2880,Z2880⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4301 u60 60) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u27 Z1585 27),Z5199,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u45 Z2337 45),(R (R Z6577 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7376 u16 16) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3432,(R (R Z7657 u30 30) u94 94),Z141⟩,⟨Z1018,(R Z4798 u72 72),Z1018,Z1018⟩,⟨Z1866,Z5610,Z1866,Z1866⟩,⟨(R u49 Z2588 49),Z6889,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3654,Z7812,(R u87 Z342 87)⟩,⟨(R u87 Z1197 87),(R (R Z4934 u60 60) u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2056,(R (R Z5786 u60 60) u124 124),Z2056,Z2056⟩,⟨Z2787,(R (R Z7005 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z542 107),Z3868,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1382 27),(R Z5122 u78 78),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u107 Z2238 107),Z6054,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2937 113),(R (R Z7259 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z756,(R (R Z4544 u60 60) u124 124),Z756,Z756⟩,⟨Z1630,(R Z5269 u102 102),Z1630,Z1630⟩,⟨(R Z2456 u64 64),(R Z6670 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3211,(R (R Z7425 u30 30) u94 94),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3298,Z7474,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4712 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1675 u94 94),Z5308,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u49 Z2498 49),(R Z6767 u16 16),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z187,Z3496,(R (R Z7699 u30 30) u94 94),Z187⟩,⟨Z1038,(R (R (R Z4865 u60 60) u72 72) u124 124),Z1038,Z1038⟩,⟨(R u45 Z1892 45),Z5719,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2661,(R (R Z6931 u16 16) u64 64),Z2661,Z2661⟩⟩,⟨⟨(R Z379 u16 16),Z3710,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1253 u72 72) u86 86),Z5024,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R Z2096 u102 102),(R (R (R Z5829 u60 60) u102 102) u124 124),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u87 Z2831 87),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z603,(R Z4022 u72 72),Z603,Z603⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5159 u78 78),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u45 Z2301 45),(R Z6240 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2996 u124 124),(R (R (R Z7311 u16 16) u30 30) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3322,(R (R Z7537 u30 30) u94 94),(R u65 Z62 65)⟩,⟨Z936,(R (R Z4752 u72 72) u78 78),Z936,Z936⟩,⟨Z1755,(R Z5374 u102 102),Z1755,Z1755⟩,⟨(R u113 Z2520 113),Z6801,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3569,(R (R Z7769 u30 30) u94 94),(R u65 Z231 65)⟩,⟨(R u22 Z1107 22),(R Z4885 u72 72),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1967,(R (R Z5747 u60 60) u124 124),Z1967,Z1967⟩,⟨(R u49 Z2693 49),(R Z6958 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z469,Z3762,Z469,Z469⟩,⟨Z1315,(R (R Z5054 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2177,(R (R Z5847 u60 60) u124 124),Z2177,Z2177⟩,⟨Z2867,(R (R Z7141 u30 30) u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u45 Z622 45),(R Z4156 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1515 u94 94),(R Z5181 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2325 109),Z6454,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3134 109),(R Z7354 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3384,(R (R (R Z7604 u30 30) u64 64) u94 94),(R u1 Z102 1)⟩,⟨Z1000,(R (R (R Z4781 u60 60) u72 72) u124 124),Z1000,Z1000⟩,⟨(R u107 Z1827 107),Z5404,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),(R (R Z6852 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z3617,(R (R Z7787 u30 30) u94 94),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u87 Z1184 87),(R Z4911 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2043,Z5768,Z2043,Z2043⟩,⟨(R u22 Z2750 22),(R Z6981 u64 64),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z505,Z3824,Z505,Z505⟩,⟨Z1353,(R Z5079 u78 78),Z1353,Z1353⟩,⟨(R u43 Z2222 43),(R (R Z5867 u60 60) u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2884,Z7211,Z2884,Z2884⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4458 u60 60) u124 124),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u87 Z1600 87),(R (R Z5205 u60 60) u124 124),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2358 109),(R (R Z6588 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7385 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z158,Z3439,Z7663,Z158⟩,⟨Z1022,(R Z4834 u72 72),Z1022,Z1022⟩,⟨Z1873,(R (R (R Z5629 u60 60) u102 102) u124 124),Z1873,Z1873⟩,⟨(R u113 Z2604 113),(R Z6901 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3672,Z7833,(R u87 Z346 87)⟩,⟨Z1201,Z4942,Z1201,Z1201⟩,⟨Z2060,(R Z5792 u102 102),Z2060,Z2060⟩,⟨Z2801,Z7009,Z2801,Z2801⟩⟩,⟨⟨(R u107 Z556 107),Z3876,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1386 27),(R Z5138 u78 78),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨Z2242,(R (R Z6066 u30 30) u94 94),Z2242,Z2242⟩,⟨Z2956,(R Z7271 u64 64),Z2956,Z2956⟩⟩,⟨⟨Z774,Z4600,Z774,Z774⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5282 u60 60) u124 124),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6715 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3236 u64 64),Z7434,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3242,(R (R Z7444 u30 30) u94 94),(R u1 Z18 1)⟩,⟨Z813,(R (R (R Z4640 u60 60) u102 102) u124 124),Z813,Z813⟩,⟨Z1658,Z5293,Z1658,Z1658⟩,⟨Z2480,Z6725,Z2480,Z2480⟩⟩,⟨⟨Z163,Z3456,Z7674,Z163⟩,⟨Z1027,(R Z4852 u72 72),Z1027,Z1027⟩,⟨Z1879,(R (R Z5640 u60 60) u124 124),Z1879,Z1879⟩,⟨(R u113 Z2617 113),Z6911,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z359,Z3682,Z7843,Z359⟩,⟨(R u22 Z1216 22),Z4985,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2065,Z5805,Z2065,Z2065⟩,⟨(R Z2812 u23 23),Z7022,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R Z587 u16 16),Z3881,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u27 Z1418 27),(R Z5146 u78 78),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u43 Z2249 43),Z6078,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2971,(R Z7292 u64 64),Z2971,Z2971⟩⟩⟩,⟨⟨⟨Z35,Z3306,Z7507,Z35⟩,⟨Z883,(R (R Z4726 u60 60) u124 124),Z883,Z883⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5347,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6774 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3506,(R (R Z7733 u30 30) u94 94),(R Z193 u72 72)⟩,⟨(R Z1068 u23 23),(R Z4870 u72 72),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z1939 u102 102),(R Z5730 u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2673,Z6939,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z434 65),Z3722,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1286,Z5036,Z1286,Z1286⟩,⟨(R (R Z2101 u72 72) u102 102),(R (R (R Z5835 u60 60) u102 102) u124 124),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2843,(R (R Z7098 u30 30) u94 94),Z2843,Z2843⟩⟩,⟨⟨Z608,(R (R (R Z4040 u60 60) u72 72) u124 124),Z608,Z608⟩,⟨Z1477,(R (R Z5167 u78 78) u102 102),Z1477,Z1477⟩,⟨(R u45 Z2311 45),(R (R Z6292 u16 16) u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3328,(R (R Z7569 u30 30) u94 94),(R u65 Z67 65)⟩,⟨Z989,(R (R Z4761 u72 72) u78 78),Z989,Z989⟩,⟨(R Z1778 u102 102),(R (R Z5379 u60 60) u124 124),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2525 49),Z6824,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z3578,(R (R Z7774 u30 30) u94 94),Z244⟩,⟨(R (R u22 Z1119 22) u30 30),(R (R (R Z4895 u60 60) u72 72) u124 124),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z2008,Z5754,Z2008,Z2008⟩,⟨(R u113 Z2714 113),Z6967,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z478,Z3773,Z478,Z478⟩,⟨Z1323,(R Z5064 u78 78),Z1323,Z1323⟩,⟨Z2203,Z5855,Z2203,Z2203⟩,⟨Z2872,Z7167,Z2872,Z2872⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4241 u60 60) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u27 Z1573 27),(R Z5188 u78 78),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2330 45),(R (R Z6534 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3145 109),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3393,Z7647,(R u65 Z118 65)⟩,⟨Z1005,(R Z4790 u72 72),Z1005,Z1005⟩,⟨Z1849,(R (R Z5412 u60 60) u124 124),Z1849,Z1849⟩,⟨(R u113 Z2557 113),Z6863,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z309,Z3633,(R (R (R Z7793 u30 30) u64 64) u94 94),Z309⟩,⟨(R u87 Z1189 87),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2049,Z5775,Z2049,Z2049⟩,⟨Z2771,Z6996,Z2771,Z2771⟩⟩,⟨⟨(R Z511 u78 78),Z3830,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1359 u94 94),(R (R (R Z5085 u60 60) u78 78) u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2227 107),(R (R Z5872 u60 60) u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2889,Z7238,Z2889,Z2889⟩⟩,⟨⟨(R Z747 u16 16),Z4518,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1608,Z5258,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z6599 u30 30) u64 64) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3198,(R (R Z7402 u30 30) u94 94),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3260,(R (R Z7455 u30 30) u94 94),(R u65 Z22 65)⟩,⟨(R Z826 u78 78),Z4676,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1668,(R (R Z5300 u60 60) u124 124),Z1668,Z1668⟩,⟨Z2484,Z6736,Z2484,Z2484⟩⟩,⟨⟨Z167,Z3463,Z7679,Z167⟩,⟨Z1031,(R Z4857 u72 72),Z1031,Z1031⟩,⟨Z1884,(R (R Z5647 u60 60) u124 124),Z1884,Z1884⟩,⟨(R Z2649 u60 60),(R Z6920 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z366,Z3689,Z366,Z366⟩,⟨Z1220,Z4990,Z1220,Z1220⟩,⟨Z2069,(R (R Z5814 u60 60) u124 124),Z2069,Z2069⟩,⟨Z2818,(R Z7030 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R Z591 u16 16),Z3885,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1425,(R Z5150 u78 78),Z1425,Z1425⟩,⟨(R u107 Z2272 107),(R Z6097 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2989,(R Z7297 u16 16),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3313 u124 124),Z7526,(R u1 Z39 1)⟩,⟨Z924,(R Z4741 u72 72),Z924,Z924⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5365 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),Z6781,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3531,(R (R Z7737 u30 30) u94 94),(R u1 Z206 1)⟩,⟨(R Z1093 u86 86),(R Z4874 u72 72),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1955,Z5739,Z1955,Z1955⟩,⟨(R Z2678 u124 124),Z6948,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3739,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1304 u91 91),(R (R Z5044 u60 60) u124 124),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5839,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,(R Z7117 u64 64),Z2850,Z2850⟩⟩,⟨⟨Z612,Z4078,Z612,Z612⟩,⟨Z1503,(R (R Z5171 u78 78) u102 102),Z1503,Z1503⟩,⟨(R u109 Z2316 109),Z6353,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z7338 u16 16),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3353,Z7592,(R u65 Z71 65)⟩,⟨Z993,(R (R Z4766 u72 72) u78 78),Z993,Z993⟩,⟨(R Z1782 u102 102),Z5383,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2529 49),(R (R Z6839 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3595,(R (R Z7778 u30 30) u94 94),(R u22 Z263 22)⟩,⟨(R u87 Z1177 87),(R Z4900 u72 72),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2020,Z5759,Z2020,Z2020⟩,⟨(R u113 Z2725 113),Z6974,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z484,Z3795,Z484,Z484⟩,⟨Z1335,(R Z5069 u78 78),Z1335,Z1335⟩,⟨(R u43 Z2210 43),Z5859,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2877,(R Z7186 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u109 Z660 109),Z4270,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u27 Z1579 27),(R Z5192 u78 78),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2334 45),(R (R Z6572 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3153,(R (R (R Z7368 u16 16) u30 30) u94 94),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3412,(R (R Z7654 u30 30) u94 94),(R u65 Z128 65)⟩,⟨Z1009,(R Z4794 u72 72),Z1009,Z1009⟩,⟨Z1858,(R (R Z5605 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u49 Z2579 49),Z6878,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z326 u23 23),Z3641,(R Z7807 u64 64),(R Z326 u23 23)⟩,⟨(R u87 Z1193 87),(R Z4929 u102 102),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2053,Z5782,Z2053,Z2053⟩,⟨(R (R Z2784 u86 86) u102 102),(R (R Z7002 u30 30) u94 94),(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z3854,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u27 Z1369 27),(R Z5117 u78 78),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u107 Z2232 107),Z6034,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2924 113),Z7255,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z752,(R (R Z4541 u60 60) u124 124),Z752,Z752⟩,⟨(R u87 Z1618 87),Z5266,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6638,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3208 u94 94),(R (R Z7414 u30 30) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3292,(R (R Z7459 u30 30) u94 94),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4698 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1672 u94 94),(R (R Z5304 u60 60) u124 124),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2491 49),(R (R Z6755 u30 30) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z181,Z3488,(R (R Z7688 u30 30) u94 94),Z181⟩,⟨Z1035,(R Z4861 u72 72),Z1035,Z1035⟩,⟨Z1888,(R (R Z5714 u60 60) u124 124),Z1888,Z1888⟩,⟨(R Z2653 u60 60),(R Z6926 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z375 u16 16),Z3696,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u87 Z1234 87),Z5015,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2081,(R (R (R Z5820 u60 60) u102 102) u124 124),Z2081,Z2081⟩,⟨(R u87 Z2822 87),(R Z7036 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z597,(R Z3998 u72 72),Z597,Z597⟩,⟨Z1453,(R Z5155 u78 78),Z1453,Z1453⟩,⟨(R Z2294 u124 124),Z6186,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z2993 u124 124),(R (R Z7306 u16 16) u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3317,(R (R Z7534 u30 30) u94 94),(R u1 Z43 1)⟩,⟨(R Z932 u86 86),(R Z4747 u72 72),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1744,(R (R Z5370 u60 60) u124 124),Z1744,Z1744⟩,⟨(R u113 Z2517 113),Z6794,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3555,Z7741,(R u65 Z225 65)⟩,⟨(R u22 Z1101 22),(R (R (R (R Z4880 u60 60) u72 72) u102 102) u124 124),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1964,(R (R Z5744 u60 60) u124 124),Z1964,Z1964⟩,⟨(R u49 Z2682 49),Z6953,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z460,Z3759,Z460,Z460⟩,⟨Z1309,Z5050,Z1309,Z1309⟩,⟨Z2155,Z5843,Z2155,Z2155⟩,⟨Z2859,(R (R Z7138 u30 30) u94 94),Z2859,Z2859⟩⟩,⟨⟨Z616,(R (R Z4112 u60 60) u124 124),Z616,Z616⟩,⟨Z1510,(R Z5177 u78 78),Z1510,Z1510⟩,⟨(R u109 Z2322 109),(R (R Z6414 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3117 45),(R Z7345 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3373,(R (R Z7600 u30 30) u94 94),(R u1 Z99 1)⟩,⟨Z997,(R Z4774 u72 72),Z997,Z997⟩,⟨(R u107 Z1815 107),(R (R (R Z5394 u60 60) u102 102) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),(R (R Z6849 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3614,(R (R Z7784 u30 30) u94 94),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u87 Z1181 87),(R Z4905 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2032,(R Z5764 u102 102),Z2032,Z2032⟩,⟨(R u22 Z2743 22),Z6978,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨Z499,Z3820,Z499,Z499⟩,⟨Z1343,(R Z5075 u78 78),Z1343,Z1343⟩,⟨(R u43 Z2216 43),(R (R Z5863 u60 60) u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2881,(R (R Z7193 u30 30) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4303 u60 60) u124 124),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1588,Z5201,Z1588,Z1588⟩,⟨(R u45 Z2338 45),(R (R Z6578 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7377 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z146,Z3433,(R (R Z7658 u30 30) u94 94),Z146⟩,⟨Z1019,(R Z4827 u72 72),Z1019,Z1019⟩,⟨Z1867,(R (R Z5614 u60 60) u124 124),Z1867,Z1867⟩,⟨(R u49 Z2591 49),(R (R Z6892 u30 30) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3661,(R Z7822 u64 64),(R u87 Z343 87)⟩,⟨(R u87 Z1198 87),Z4935,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2057,(R (R Z5787 u60 60) u124 124),Z2057,Z2057⟩,⟨Z2789,(R (R Z7006 u30 30) u94 94),Z2789,Z2789⟩⟩,⟨⟨(R u107 Z545 107),Z3873,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1383 27),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u107 Z2239 107),Z6058,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2942,(R (R Z7261 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z758,(R (R Z4578 u60 60) u124 124),Z758,Z758⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5274 u60 60) u124 124),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R Z2457 u16 16),Z6694,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3232 u64 64),Z7428,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3299,(R (R Z7492 u30 30) u94 94),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4714,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1676,(R (R Z5310 u60 60) u124 124),Z1676,Z1676⟩,⟨(R u49 Z2505 49),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3498,(R (R Z7701 u30 30) u94 94),(R Z188 u72 72)⟩,⟨Z1039,(R Z4866 u72 72),Z1039,Z1039⟩,⟨(R u45 Z1905 45),(R (R Z5722 u60 60) u124 124),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2664,Z6933,Z2664,Z2664⟩⟩,⟨⟨Z406,Z3713,Z406,Z406⟩,⟨Z1254,(R (R Z5026 u60 60) u124 124),Z1254,Z1254⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z5830 u102 102),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R u87 Z2833 87),(R (R Z7067 u16 16) u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z604,(R Z4034 u72 72),Z604,Z604⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R (R Z5162 u60 60) u78 78) u124 124),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u45 Z2306 45),(R Z6244 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2997,(R Z7314 u16 16),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3323,(R (R (R Z7538 u30 30) u64 64) u94 94),(R u65 Z63 65)⟩,⟨(R Z959 u23 23),(R (R Z4757 u72 72) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1756,Z5375,Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z6802,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3570,(R (R Z7770 u30 30) u94 94),(R u65 Z232 65)⟩,⟨(R u22 Z1108 22),(R (R (R Z4886 u60 60) u72 72) u124 124),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1968,Z5748,Z1968,Z1968⟩,⟨(R u49 Z2694 49),Z6959,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z470,Z3763,Z470,Z470⟩,⟨Z1316,(R (R Z5055 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2178,(R (R Z5850 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2868,(R (R Z7142 u30 30) u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u45 Z625 45),(R Z4166 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1516 u94 94),(R Z5182 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2326 109),(R (R Z6458 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3137 109),(R Z7357 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3385,(R (R Z7634 u30 30) u94 94),(R u1 Z104 1)⟩,⟨Z1001,(R Z4782 u72 72),Z1001,Z1001⟩,⟨(R u107 Z1828 107),(R (R Z5405 u60 60) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),(R (R Z6854 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),Z3618,(R (R Z7788 u30 30) u94 94),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨(R u87 Z1185 87),(R Z4912 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2044,Z5769,Z2044,Z2044⟩,⟨(R u22 Z2752 22),(R (R Z6983 u30 30) u94 94),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨(R Z506 u78 78),Z3825,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1354 u94 94),(R (R Z5080 u78 78) u102 102),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2223 43),Z5868,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2885,(R (R Z7218 u30 30) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4459 u60 60) u124 124),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1601,Z5240,Z1601,Z1601⟩,⟨(R u109 Z2361 109),(R (R Z6590 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3185,(R Z7389 u16 16),Z3185,Z3185⟩⟩⟩,⟨⟨⟨Z159,Z3451,Z7664,Z159⟩,⟨Z1023,(R (R (R Z4835 u60 60) u72 72) u124 124),Z1023,Z1023⟩,⟨Z1875,(R Z5630 u102 102),Z1875,Z1875⟩,⟨(R u113 Z2605 113),Z6902,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3675,Z7834,(R Z348 u72 72)⟩,⟨(R u22 Z1212 22),Z4943,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2061,(R (R (R Z5793 u60 60) u102 102) u124 124),Z2061,Z2061⟩,⟨Z2804,Z7012,Z2804,Z2804⟩⟩,⟨⟨(R Z559 u91 91),Z3877,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1413,(R Z5142 u78 78),Z1413,Z1413⟩,⟨(R u43 Z2243 43),(R (R Z6068 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2963,(R Z7277 u64 64),Z2963,Z2963⟩⟩,⟨⟨Z775,(R (R Z4612 u60 60) u124 124),Z775,Z775⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5288 u102 102),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2476,Z6717,Z2476,Z2476⟩,⟨Z3237,(R (R Z7435 u30 30) u94 94),Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3244,Z7448,(R u65 Z19 65)⟩,⟨Z822,(R Z4644 u102 102),Z822,Z822⟩,⟨Z1659,(R (R Z5295 u60 60) u124 124),Z1659,Z1659⟩,⟨Z2481,Z6726,Z2481,Z2481⟩⟩,⟨⟨Z164,Z3458,Z7675,Z164⟩,⟨Z1028,(R Z4854 u72 72),Z1028,Z1028⟩,⟨Z1880,Z5641,Z1880,Z1880⟩,⟨Z2626,Z6913,Z2626,Z2626⟩⟩,⟨⟨Z360,Z3683,(R Z7845 u64 64),Z360⟩,⟨(R u22 Z1217 22),Z4986,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2066,Z5806,Z2066,Z2066⟩,⟨Z2815,Z7023,Z2815,Z2815⟩⟩,⟨⟨(R Z588 u16 16),Z3882,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u27 Z1419 27),(R Z5147 u78 78),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u43 Z2251 43),Z6085,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2978,(R Z7293 u16 16),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3310,Z7508,(R u1 Z36 1)⟩,⟨(R u22 Z894 22),(R (R Z4728 u60 60) u124 124),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5348,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2510 113),(R Z6776 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3519,(R (R Z7734 u30 30) u94 94),(R u1 Z195 1)⟩,⟨(R u87 Z1082 87),(R Z4871 u72 72),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1946,Z5732,Z1946,Z1946⟩,⟨(R Z2675 u124 124),Z6942,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z437 65),Z3724,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1287,(R (R Z5039 u60 60) u124 124),Z1287,Z1287⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5836 u60 60) u102 102) u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2844,(R (R Z7109 u30 30) u94 94),Z2844,Z2844⟩⟩,⟨⟨Z609,(R Z4044 u72 72),Z609,Z609⟩,⟨(R Z1489 u30 30),(R (R Z5168 u78 78) u102 102),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2312 45),Z6301,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 (R u27 Z3019 27) 43),(R (R (R Z7334 u16 16) u30 30) u94 94),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3339,(R (R Z7579 u30 30) u94 94),(R u65 Z68 65)⟩,⟨Z990,(R (R Z4763 u72 72) u78 78),Z990,Z990⟩,⟨(R Z1779 u102 102),Z5380,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2526 49),Z6825,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z3589,(R (R (R Z7775 u30 30) u64 64) u94 94),Z247⟩,⟨(R (R u22 Z1121 22) u30 30),(R Z4897 u72 72),(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨Z2015,Z5755,Z2015,Z2015⟩,⟨(R u113 Z2718 113),(R Z6970 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z479,Z3774,Z479,Z479⟩,⟨Z1327,(R (R Z5065 u78 78) u102 102),Z1327,Z1327⟩,⟨Z2204,Z5856,Z2204,Z2204⟩,⟨Z2874,(R (R (R Z7179 u16 16) u30 30) u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4242 u60 60) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1575,(R Z5189 u78 78),Z1575,Z1575⟩,⟨(R u45 Z2331 45),Z6554,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3147 109),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3395,Z7649,(R u65 Z125 65)⟩,⟨Z1006,(R (R Z4791 u72 72) u102 102),Z1006,Z1006⟩,⟨Z1850,(R (R Z5415 u60 60) u124 124),Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R Z6868 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3635,(R (R (R Z7795 u30 30) u64 64) u94 94),(R Z321 u23 23)⟩,⟨(R u87 Z1190 87),(R Z4919 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2050,(R (R Z5776 u60 60) u124 124),Z2050,Z2050⟩,⟨(R Z2781 u102 102),Z6997,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z512,Z3831,Z512,Z512⟩,⟨(R u27 Z1361 27),(R Z5086 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2228 107),Z5953,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2890,(R (R Z7239 u30 30) u94 94),Z2890,Z2890⟩⟩,⟨⟨(R Z748 u16 16),(R Z4522 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1612 87),Z5262,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3205,Z7405,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3261,(R (R Z7456 u30 30) u94 94),(R u65 Z23 65)⟩,⟨(R (R Z827 u72 72) u78 78),(R (R Z4684 u60 60) u124 124),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1669,Z5301,Z1669,Z1669⟩,⟨Z2485,(R (R Z6739 u30 30) u94 94),Z2485,Z2485⟩⟩,⟨⟨Z175,Z3464,(R Z7681 u64 64),Z175⟩,⟨Z1032,(R Z4858 u72 72),Z1032,Z1032⟩,⟨Z1885,Z5648,Z1885,Z1885⟩,⟨(R Z2650 u60 60),(R Z6922 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z369,Z3690,Z369,Z369⟩,⟨Z1221,Z5006,Z1221,Z1221⟩,⟨Z2072,(R (R Z5815 u60 60) u124 124),Z2072,Z2072⟩,⟨Z2819,Z7032,Z2819,Z2819⟩⟩,⟨⟨Z592,Z3886,Z592,Z592⟩,⟨Z1430,(R Z5151 u78 78),Z1430,Z1430⟩,⟨(R u107 Z2273 107),(R Z6098 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2990,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3314,Z7527,(R u1 Z40 1)⟩,⟨Z929,(R (R Z4743 u72 72) u102 102),Z929,Z929⟩,⟨Z1731,Z5367,Z1731,Z1731⟩,⟨(R u113 Z2514 113),(R (R Z6784 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3545,(R (R Z7738 u30 30) u94 94),(R u1 Z207 1)⟩,⟨(R u22 Z1096 22),(R (R Z4876 u72 72) u102 102),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1956,(R (R Z5740 u60 60) u124 124),Z1956,Z1956⟩,⟨(R Z2679 u124 124),Z6949,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z449 65),Z3741,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1305,Z5045,Z1305,Z1305⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5840 u60 60) u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,(R (R Z7128 u30 30) u94 94),Z2852,Z2852⟩⟩,⟨⟨Z613,(R (R Z4109 u60 60) u124 124),Z613,Z613⟩,⟨Z1506,(R Z5173 u78 78),Z1506,Z1506⟩,⟨(R u109 Z2317 109),(R (R Z6366 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3105,(R Z7339 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z87,Z3357,(R (R Z7597 u30 30) u94 94),Z87⟩,⟨Z994,(R (R Z4767 u72 72) u78 78),Z994,Z994⟩,⟨Z1784,Z5384,Z1784,Z1784⟩,⟨(R u49 Z2530 49),Z6840,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3596,(R (R (R Z7781 u30 30) u64 64) u94 94),(R u22 Z267 22)⟩,⟨(R u87 Z1178 87),(R (R (R Z4901 u60 60) u72 72) u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2021,Z5760,Z2021,Z2021⟩,⟨(R u113 Z2726 113),Z6975,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z488,Z3799,Z488,Z488⟩,⟨Z1337,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1337,Z1337⟩,⟨(R u43 Z2212 43),(R (R Z5860 u60 60) u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2878,(R (R Z7187 u16 16) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u109 Z663 109),Z4272,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1582,Z5195,Z1582,Z1582⟩,⟨(R u45 Z2335 45),(R (R Z6573 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3158,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3417,(R (R Z7655 u30 30) u94 94),(R u65 Z130 65)⟩,⟨Z1016,(R Z4795 u72 72),Z1016,Z1016⟩,⟨Z1859,Z5606,Z1859,Z1859⟩,⟨(R u49 Z2586 49),(R Z6880 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3652,Z7808,(R u87 Z340 87)⟩,⟨(R u87 Z1195 87),Z4931,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2054,(R (R Z5783 u60 60) u124 124),Z2054,Z2054⟩,⟨(R (R Z2785 u86 86) u102 102),(R (R Z7003 u30 30) u94 94),(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z3861,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1371 27),(R Z5118 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2233 107),(R Z6037 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2928 113),(R Z7256 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z753,(R (R Z4542 u60 60) u124 124),Z753,Z753⟩,⟨(R Z1621 u91 91),Z5267,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6650 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3209 u94 94),Z7418,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3293,(R (R (R Z7460 u30 30) u64 64) u94 94),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4700 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1673 u94 94),Z5306,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2495 49),(R Z6763 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z182,Z3489,Z7695,Z182⟩,⟨Z1036,(R Z4863 u72 72),Z1036,Z1036⟩,⟨Z1889,Z5715,Z1889,Z1889⟩,⟨(R Z2654 u60 60),(R Z6928 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z377 u16 16),Z3707,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1236 87),(R (R Z5018 u60 60) u124 124),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2083,(R (R (R Z5825 u60 60) u102 102) u124 124),Z2083,Z2083⟩,⟨(R u87 Z2823 87),Z7049,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z599,(R Z4006 u72 72),Z599,Z599⟩,⟨Z1456,(R Z5156 u78 78),Z1456,Z1456⟩,⟨(R u45 Z2299 45),(R (R Z6198 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2994 u124 124),(R Z7308 u16 16),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3319,(R (R Z7535 u30 30) u94 94),(R u1 Z44 1)⟩,⟨Z933,(R (R (R Z4748 u60 60) u72 72) u124 124),Z933,Z933⟩,⟨Z1746,Z5371,Z1746,Z1746⟩,⟨(R u113 Z2518 113),Z6796,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3563,Z7742,(R u65 Z226 65)⟩,⟨(R u22 Z1102 22),(R (R Z4881 u72 72) u102 102),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1965,Z5745,Z1965,Z1965⟩,⟨(R u49 Z2687 49),Z6954,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z462,Z3760,Z462,Z462⟩,⟨Z1310,(R (R Z5051 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2175,(R (R Z5844 u60 60) u124 124),Z2175,Z2175⟩,⟨(R Z2864 u64 64),(R (R Z7139 u30 30) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z617,(R Z4126 u78 78),Z617,Z617⟩,⟨(R Z1513 u94 94),(R Z5179 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2323 109),(R (R Z6416 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3119 45),(R Z7347 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3375,(R (R Z7601 u30 30) u94 94),(R u1 Z100 1)⟩,⟨Z998,(R Z4779 u72 72),Z998,Z998⟩,⟨(R u107 Z1818 107),Z5399,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),(R (R Z6850 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3615,(R (R Z7785 u30 30) u94 94),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u87 Z1182 87),(R Z4908 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2035,(R (R (R Z5765 u60 60) u102 102) u124 124),Z2035,Z2035⟩,⟨Z2748,Z6979,Z2748,Z2748⟩⟩,⟨⟨Z500,Z3821,Z500,Z500⟩,⟨Z1347,(R Z5077 u78 78),Z1347,Z1347⟩,⟨(R u43 Z2218 43),Z5864,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2882,Z7195,Z2882,Z2882⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4304 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u27 Z1591 27),Z5202,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 Z2339 45),(R (R Z6582 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7380 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z151,Z3434,(R (R (R Z7659 u30 30) u64 64) u94 94),Z151⟩,⟨Z1020,(R (R Z4830 u72 72) u102 102),Z1020,Z1020⟩,⟨Z1869,(R (R Z5622 u60 60) u124 124),Z1869,Z1869⟩,⟨(R u113 Z2602 113),Z6895,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z344,Z3663,Z7827,Z344⟩,⟨(R u87 Z1199 87),Z4939,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2058,(R Z5789 u102 102),Z2058,Z2058⟩,⟨Z2792,(R (R Z7007 u30 30) u94 94),Z2792,Z2792⟩⟩,⟨⟨(R u107 Z547 107),Z3874,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1384 27),(R Z5125 u78 78),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u107 Z2240 107),Z6062,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2946,(R (R Z7263 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z772,(R (R Z4580 u60 60) u124 124),Z772,Z772⟩,⟨(R (R Z1647 u30 30) u64 64),Z5275,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6698 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),Z7429,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3300,Z7502,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4716,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1677 u94 94),(R (R Z5311 u60 60) u124 124),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2506 113),(R Z6771 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3500,(R (R Z7703 u30 30) u94 94),(R Z189 u72 72)⟩,⟨Z1040,(R Z4867 u72 72),Z1040,Z1040⟩,⟨Z1913,(R Z5727 u102 102),Z1913,Z1913⟩,⟨Z2666,Z6934,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z414 1),Z3715,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1255 27),(R Z5032 u102 102),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z5831 u102 102),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2834,(R (R Z7073 u30 30) u94 94),Z2834,Z2834⟩⟩,⟨⟨Z605,(R (R (R Z4037 u60 60) u72 72) u124 124),Z605,Z605⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5163 u78 78),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u45 Z2308 45),(R Z6256 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z2998 u124 124),(R Z7315 u16 16),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3325,Z7548,(R u65 Z64 65)⟩,⟨(R u87 Z968 87),(R (R Z4758 u72 72) u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1771,Z5376,Z1771,Z1771⟩,⟨Z2522,(R (R Z6809 u30 30) u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3572,(R (R Z7771 u30 30) u94 94),(R u65 Z233 65)⟩,⟨(R u22 Z1111 22),(R Z4887 u72 72),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1969,(R (R Z5750 u60 60) u124 124),Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z6960,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z471,Z3764,Z471,Z471⟩,⟨Z1317,(R Z5060 u78 78),Z1317,Z1317⟩,⟨Z2198,(R (R Z5851 u60 60) u124 124),Z2198,Z2198⟩,⟨Z2869,(R (R (R Z7144 u30 30) u64 64) u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u45 Z627 45),(R Z4168 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1517 u94 94),(R (R (R Z5184 u60 60) u78 78) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2327 109),(R (R Z6460 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3139 109),(R (R Z7361 u16 16) u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3388,Z7635,(R u65 Z115 65)⟩,⟨Z1002,(R Z4786 u72 72),Z1002,Z1002⟩,⟨Z1833,(R (R Z5409 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2554 113),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3619,(R (R (R Z7790 u30 30) u64 64) u94 94),Z300⟩,⟨(R u87 Z1186 87),(R (R Z4913 u78 78) u102 102),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2046,(R (R Z5771 u60 60) u124 124),Z2046,Z2046⟩,⟨(R u22 Z2754 22),Z6988,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R Z507 u78 78),Z3826,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1355 u94 94),(R Z5081 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2224 43),(R (R Z5869 u60 60) u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2886,(R (R Z7229 u30 30) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4460 u60 60) u124 124),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1602,Z5241,Z1602,Z1602⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z6594 u30 30) u94 94),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3186,(R (R Z7391 u16 16) u64 64),Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z160,Z3452,Z7669,Z160⟩,⟨Z1024,(R Z4836 u72 72),Z1024,Z1024⟩,⟨Z1876,(R (R Z5635 u60 60) u124 124),Z1876,Z1876⟩,⟨(R u113 Z2612 113),Z6905,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z354,Z3677,Z7837,Z354⟩,⟨(R u22 Z1213 22),(R Z4944 u102 102),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2062,Z5797,Z2062,Z2062⟩,⟨(R Z2809 u23 23),(R Z7015 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z565,Z3878,Z565,Z565⟩,⟨(R u27 Z1414 27),(R Z5143 u78 78),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u43 Z2244 43),Z6073,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2965,Z7279,Z2965,Z2965⟩⟩,⟨⟨Z776,Z4616,Z776,Z776⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z5289 u60 60) u102 102) u124 124),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2477,Z6719,Z2477,Z2477⟩,⟨Z3238,Z7439,Z3238,Z3238⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38644 ok38644)
