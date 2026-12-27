import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s32028 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506477) (lf 891820483057057842) (lf 57349)) (node (lf 3288702989) (lf 7379535382582227583000) (lf 3288702989) (lf 3288702989)) (node (lf 8634058124478159274122) (lf 9372063014101892137072) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1810593) (lf 1062926485121302540) (lf 1810593) (lf 1810593))) (node (node (lf 112711552966797) (lf 3473761) (lf 134153707094086) (lf 112711552966797)) (node (lf 31339772796951) (lf 7379535384781250838556) (lf 31339772796951) (lf 31339772796951)) (node (lf 7583965257) (lf 2105364) (lf 7583965257) (lf 7583965257)) (node (lf 16443662547) (lf 7305586271203111387150) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182836931263069331460) (lf 878288799225069596) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12685107381) (lf 8043708244528061857822) (lf 12685107381) (lf 12685107381)) (node (lf 103367511432038939215052822) (lf 13288874054) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410180837560) (lf 1107976775717404692) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 990895282853224588) (lf 6420169578360718196752) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1663171) (lf 9372062982216054931510) (lf 1663171) (lf 1663171)) (node (lf 1126021967399051474) (lf 7231799291609604079624) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3318163) (lf 9002893895968383074326) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543626759) (lf 3408193) (lf 1098989367538040882) (lf 1543626759)) (node (lf 4228243495) (lf 9298113859841822457880) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871749) (lf 1125988426656464904) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 8707610877302113878028) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593105863934074886) (lf 3178869) (lf 9076897073632771997770) (lf 9961593105863934074886)) (node (lf 1107989974287310998) (lf 7896125283639350624284) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 185823237144659) (lf 1107974029086474262) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664576181) (lf 909805195020877838) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84023517546408279848181766) (lf 963877533244899358) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228309039) (lf 9371783753541599313964) (lf 4228309039) (lf 4228309039)) (node (lf 135804116066455) (lf 1157560358258262098) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 1107993268392067092) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 999903581619609750) (lf 7895918111459421437968) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 47834058006599) (lf 9298086856935755857978) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832853197) (lf 909801896485994504) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 9224317875248083648534) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110511187435657) (lf 3539273) (lf 7453376426261984362564) (lf 110511187435657)) (node (lf 3288702993) (lf 7600770212876601507868) (lf 3288702993) (lf 3288702993)) (node (lf 8707854107422429315212) (lf 88520215658510) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307900154029) (lf 9076680866765797359628) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 927837191354310794) (lf 3277179) (lf 135256305746036) (lf 927837191354310794)) (node (lf 12416622761) (lf 9372080982320913285148) (lf 12416622761) (lf 12416622761)) (node (lf 1744981) (lf 1157560355305472038) (lf 1744981) (lf 1744981)) (node (lf 66528440148023) (lf 111060204470286) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963870386419851410) (lf 954870335869190202) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9371806279240076607646) (lf 8043618184630142189620) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 5973286937) (lf 630578717978099720) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345131228) (lf 1062964968028782612) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1474728) (lf 6641530511643681980440) (lf 1474728) (lf 1474728)) (node (lf 40136939708425) (lf 9371864833728054919240) (lf 40136939708425) (lf 40136939708425)) (node (lf 6375989279) (lf 8707754990291166740488) (lf 6375989279) (lf 6375989279)) (node (lf 3375385) (lf 7453367402570055188518) (lf 3375385) (lf 3375385)))) (node (node (node (lf 24740957888517) (lf 3227987) (lf 9003074065242245660740) (lf 24740957888517)) (node (lf 1378133375436881971) (lf 6715425576528734748700) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 122609439695047) (lf 1107974028549603342) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114456239) (lf 9076897039547911536652) (lf 17114456239) (lf 17114456239))) (node (node (lf 7674566190327676371080) (lf 3539327) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 137451705696443) (lf 9371765731446508404766) (lf 137451705696443) (lf 137451705696443)) (node (lf 990910679573217476) (lf 891820489163980868) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1117028513516011702) (lf 882787994900283412) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 155035032076316) (lf 1135023667417153620) (lf 155035032076316) (lf 155035032076316)) (node (lf 1564849) (lf 9298122882434240004148) (lf 1564849) (lf 1564849)) (node (lf 6376087627) (lf 8707502788712033533960) (lf 6376087627) (lf 6376087627)) (node (lf 2105473) (lf 8707610882799672016918) (lf 2105473) (lf 2105473))) (node (node (lf 10920724719606218145800) (lf 7600770210677578252312) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 972888033719779464) (lf 9372062994310682837068) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 761945) (lf 137448081276936) (lf 761945) (lf 761945)) (node (lf 3490079) (lf 8707773021182350671910) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597587) (lf 3162419) (lf 1062957271447273522) (lf 1597587)) (node (lf 11068532865974057410572) (lf 8043618169236979400728) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 42336231399437) (lf 137449759055994) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105553) (lf 675616913275142156) (lf 2105553) (lf 2105553))) (node (node (lf 918828892453707914) (lf 3506535) (lf 9224471024023693590598) (lf 918828892453707914)) (node (lf 65424633258023) (lf 7896044218846057807900) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027448521) (lf 141303619682324) (lf 14027448521) (lf 14027448521)) (node (lf 1126035163149394130) (lf 9224047654872394416142) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 1237015) (lf 918841536836894748) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 8855419026968287068190) (lf 12685058221) (lf 12685058221)) (node (lf 135804250415303) (lf 945866977925742625) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727731871803) (lf 111055640870932) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 6375596055) (lf 7379400270195359711248) (lf 6375596055) (lf 6375596055)) (node (lf 46734412128261) (lf 7822320309438543102010) (lf 46734412128261) (lf 46734412128261)) (node (lf 1810525) (lf 82472499068936) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 108861718052886) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 1062964968028782642) (lf 4764917767)) (node (lf 97318524477583) (lf 9371909843336049639448) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886871693) (lf 747686058225090572) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250187) (lf 891789696731332620) (lf 16846250187) (lf 16846250187))) (node (node (lf 113809185431691) (lf 3211639) (lf 134154512400466) (lf 113809185431691)) (node (lf 3825655861) (lf 8043708243428550230044) (lf 3825655861) (lf 3825655861)) (node (lf 118211795902611) (lf 882796795087323174) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641074869) (lf 1125977980355887118) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118207768879251) (lf 918841537910636588) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341871) (lf 9372080991117006307372) (lf 8523341871) (lf 8523341871)) (node (lf 9076770979996205891734) (lf 16510099574) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727732084797) (lf 13288128532) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 270367) (lf 7822230214356251344912) (lf 270367) (lf 270367)) (node (lf 5839118407) (lf 9298113878533520130106) (lf 5839118407) (lf 5839118407)) (node (lf 16980353237) (lf 1107960283043086344) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 137449020801046) (lf 3440913) (lf 3440913)))) (node (node (node (lf 109961364504713) (lf 3260747) (lf 9224263857341322543172) (lf 109961364504713)) (node (lf 7583703057) (lf 8855148809891132719132) (lf 7583703057) (lf 7583703057)) (node (lf 44535523139599) (lf 1157516373229092878) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104127393965) (lf 108861046964236) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 26939175837705) (lf 3391869) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711622825) (lf 6862972508620426952734) (lf 16711622825) (lf 16711622825)) (node (lf 64327135158293) (lf 108862456250418) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 115458251046926) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107210760) (lf 981894683016511560) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1056831) (lf 9298059832039456702516) (lf 1056831) (lf 1056831)) (node (lf 16711885015) (lf 7748263089678137262088) (lf 16711885015) (lf 16711885015)) (node (lf 9445872510601273245884) (lf 16375513108) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3154452519) (lf 7526974227183351070744) (lf 3154452519) (lf 3154452519)) (node (lf 12101460473106039095364) (lf 9298140907827865796680) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 17114587355) (lf 111059801817096) (lf 17114587355) (lf 17114587355)) (node (lf 3490073) (lf 9002893904764476096550) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9887797112474236461060) (lf 3391829) (lf 9224471022924181962820) (lf 9887797112474236461060)) (node (lf 1482805) (lf 7822230220953321111580) (lf 1482805) (lf 1482805)) (node (lf 122609439694991) (lf 91270269943828) (lf 122609439694991) (lf 122609439694991)) (node (lf 139654084542638) (lf 78068681179150) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 14161207443) (lf 981891930814890000) (lf 14161207443) (lf 14161207443)) (node (lf 16778772667) (lf 7822257243650597011486) (lf 16778772667) (lf 16778772667)) (node (lf 1098999269854716100) (lf 17248583748) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 66528440393817) (lf 10066509844) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1286173) (lf 1144031966183538774) (lf 1286173) (lf 1286173)) (node (lf 1548465) (lf 9372080995515052818484) (lf 1548465) (lf 1548465)) (node (lf 8255135827) (lf 675614712372822024) (lf 8255135827) (lf 8255135827)) (node (lf 1056881) (lf 909809593067388950) (lf 1056881) (lf 1056881))) (node (node (lf 12416524455) (lf 9150296712871999160344) (lf 12416524455) (lf 12416524455)) (node (lf 50033081294923) (lf 9298276019115222040654) (lf 50033081294923) (lf 50033081294923)) (node (lf 729121) (lf 7748272099076415275020) (lf 729121) (lf 729121)) (node (lf 3424553) (lf 8707809049979369701414) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 4630585349) (lf 3309875) (lf 909835981346619442) (lf 4630585349)) (node (lf 12684992653) (lf 9298059816646293913624) (lf 12684992653) (lf 12684992653)) (node (lf 59928551661581) (lf 88519813251080) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925315) (lf 82472767504396) (lf 1925315) (lf 1925315))) (node (node (lf 25839664226311) (lf 3285391) (lf 9002956974950468698186) (lf 25839664226311)) (node (lf 101717107859607) (lf 9297996768450533867548) (lf 101717107859607) (lf 101717107859607)) (node (lf 16174948557) (lf 88520752775190) (lf 16174948557) (lf 16174948557)) (node (lf 68727329169461) (lf 7748380186566983991310) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238247673863) (lf 1135014318951071772) (lf 30238247673863) (lf 30238247673863)) (node (lf 16980091053) (lf 9372026940224896368670) (lf 16980091053) (lf 16980091053)) (node (lf 135804653068499) (lf 1098989367538040865) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204713140467) (lf 134148203626516) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 34636696838159) (lf 8043483056850111528976) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459212463588810756) (lf 9298059835337991585850) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6241869853) (lf 747672308289945608) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 7748542320551616135190) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40133852209159) (lf 3260741) (lf 15838576690) (lf 40133852209159)) (node (lf 12819226791) (lf 9372026936926361485336) (lf 12819226791) (lf 12819226791)) (node (lf 130306960629957) (lf 945844441829752844) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722466349) (lf 1098955282677383180) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911371) (lf 3424633) (lf 9076861049233799479378) (lf 96217938911371)) (node (lf 8120639541) (lf 9371900838335818137628) (lf 8120639541) (lf 8120639541)) (node (lf 120410953375891) (lf 909818394999078950) (lf 120410953375891) (lf 120410953375891)) (node (lf 1117027414004367540) (lf 8707745986390446866446) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 100615985488019) (lf 981891932828155950) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819325087) (lf 7379517383576880857140) (lf 12819325087) (lf 12819325087)) (node (lf 5973401685) (lf 1157559260491448428) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 1126008766681628692) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319071) (lf 9150422809263519252496) (lf 1319071) (lf 1319071)) (node (lf 12027664488512367419398) (lf 8855419042361449857082) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16980353181) (lf 7748515291257270468616) (lf 16980353181) (lf 16980353181)) (node (lf 3178773) (lf 891803990382493734) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13624254603) (lf 3457357) (lf 9076707919149887209540) (lf 13624254603)) (node (lf 16174686383) (lf 6862945485923151052828) (lf 16174686383) (lf 16174686383)) (node (lf 100948774286038799349235726) (lf 891790796242821134) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930401964) (lf 111060070252556) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 82209907429036952849072140) (lf 3506557) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8254890043) (lf 6862999530218191224862) (lf 8254890043) (lf 8254890043)) (node (lf 102762974726248130400632852) (lf 409633) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204444672215) (lf 134149948997646) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 972865490711134344) (lf 963882483530252364) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 466993) (lf 8043699249423435006004) (lf 466993) (lf 466993)) (node (lf 14564368537) (lf 639585915219591176) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002893577273406) (lf 1126029657402867732) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 3691307015) (lf 8043483061248158040088) (lf 3691307015) (lf 3691307015)) (node (lf 119310502125765) (lf 8043735291414593568844) (lf 119310502125765) (lf 119310502125765)) (node (lf 14967038111) (lf 115457848393736) (lf 14967038111) (lf 14967038111)) (node (lf 3293467) (lf 7748524314949199642662) (lf 3293467) (lf 3293467)))) (node (node (node (lf 95117487743115) (lf 3359063) (lf 9002920943954426413126) (lf 95117487743115)) (node (lf 11363464596172608782356) (lf 9371756723147742019612) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 13893165199) (lf 107762944606228) (lf 13893165199) (lf 13893165199)) (node (lf 1657395039200477232) (lf 945833992576466958) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 46731190542357) (lf 878304192119652376) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124061) (lf 9150422816960100646942) (lf 4094124061) (lf 4094124061)) (node (lf 65427317907539) (lf 1107993271278157892) (lf 65427317907539) (lf 65427317907539)) (node (lf 13872528070710125068344) (lf 91262820859924) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 4093878285) (lf 1144052856904466556) (lf 4093878285) (lf 4093878285)) (node (lf 1515681) (lf 9371846809433940754486) (lf 1515681) (lf 1515681)) (node (lf 138003542139091) (lf 891787497707831304) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105585) (lf 1098960780235522070) (lf 2105585) (lf 2105585))) (node (node (lf 828759099802173576) (lf 7379508360984463310872) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 120410416455883) (lf 9372081013107238862932) (lf 120410416455883) (lf 120410416455883)) (node (lf 1827037) (lf 9076437672385918910476) (lf 1827037) (lf 1827037)) (node (lf 3162411) (lf 129753513033766) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1006706695) (lf 3359031) (lf 1098987168514752562) (lf 1006706695)) (node (lf 1062952877965025420) (lf 9298077831044803428376) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912724082885) (lf 10805641224) (lf 114912724082885) (lf 114912724082885)) (node (lf 974887) (lf 7231871351402665394188) (lf 974887) (lf 974887))) (node (node (lf 25840603750407) (lf 3457393) (lf 137452510462026) (lf 25840603750407)) (node (lf 135802505322647) (lf 8043681221830785957916) (lf 135802505322647) (lf 135802505322647)) (node (lf 16174948497) (lf 10805755926) (lf 16174948497) (lf 16174948497)) (node (lf 1675407238955171892) (lf 9076545759876487626766) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 47832447049751) (lf 878304192522305566) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341815) (lf 7527109346167288709164) (lf 4228341815) (lf 4228341815)) (node (lf 135804116164759) (lf 17248698450) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204578660539) (lf 909834881834975252) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 122606218043535) (lf 6862900443329807499280) (lf 122606218043535) (lf 122606218043535)) (node (lf 112163609419970) (lf 9298077849736501100602) (lf 112163609419970) (lf 112163609419970)) (node (lf 8389369933) (lf 91268592222216) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 115458787917846) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79790579942186610048679940) (lf 3375433) (lf 1108015258624950322) (lf 79790579942186610048679940)) (node (lf 3288719405) (lf 6641539521041959993372) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132676) (lf 1098966829160628236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639378441399271468) (lf 7748515293456293724172) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 783713206245908618) (lf 3539321) (lf 9224480037820018114642) (lf 783713206245908618)) (node (lf 12416639157) (lf 9150566931048665137180) (lf 12416639157) (lf 12416639157)) (node (lf 8043744303020015894674) (lf 17248337958) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523817079) (lf 108861181181966) (lf 8523817079) (lf 8523817079))) (node (node (lf 819742003801809042) (lf 1144021519816441908) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 17114325175) (lf 7379535397975390371892) (lf 17114325175) (lf 17114325175)) (node (lf 5973385289) (lf 1157562559697469558) (lf 5973385289) (lf 5973385289)) (node (lf 139105067245789) (lf 1098989367538040852) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12148121769) (lf 9372026932528314974224) (lf 12148121769) (lf 12148121769)) (node (lf 117661167575234) (lf 9372026955618059157562) (lf 117661167575234) (lf 117661167575234)) (node (lf 6376087583) (lf 9224254817156718952456) (lf 6376087583) (lf 6376087583)) (node (lf 3326229) (lf 1062940778772709414) (lf 3326229) (lf 3326229)))) (node (node (node (lf 42332338626565) (lf 3457359) (lf 9076743947946906239044) (lf 42332338626565)) (node (lf 11879653521) (lf 9297933718055750565916) (lf 11879653521) (lf 11879653521)) (node (lf 114912858300559) (lf 10805690382) (lf 114912858300559) (lf 114912858300559)) (node (lf 16174932143) (lf 9076743917160580661260) (lf 16174932143) (lf 16174932143))) (node (node (lf 97316511015049) (lf 3408255) (lf 97316511015049) (lf 97316511015049)) (node (lf 8254873651) (lf 8043591150937750011934) (lf 8254873651) (lf 8254873651)) (node (lf 121510330785989) (lf 141303619682354) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204310421687) (lf 9224470993237368012814) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3959676957) (lf 981897981551394894) (lf 3959676957) (lf 3959676957)) (node (lf 1056817) (lf 7896161325630509187124) (lf 1056817) (lf 1056817)) (node (lf 1794139) (lf 7305550239107557474312) (lf 1794139) (lf 1794139)) (node (lf 17114816703) (lf 747680004871340054) (lf 17114816703) (lf 17114816703))) (node (node (lf 11678318759) (lf 6420178589958019465240) (lf 11678318759) (lf 11678318759)) (node (lf 119310502109321) (lf 9298140910026889052236) (lf 119310502109321) (lf 119310502109321)) (node (lf 778333) (lf 9224317867551502254088) (lf 778333) (lf 778333)) (node (lf 3440925) (lf 9076689888258703278118) (lf 3440925) (lf 3440925)))) (node (node (node (lf 112711552835723) (lf 3318163) (lf 8707809067571555745862) (lf 112711552835723)) (node (lf 16443187381) (lf 7822239228152575868956) (lf 16443187381) (lf 16443187381)) (node (lf 7583965263) (lf 111061479538708) (lf 7583965263) (lf 7583965263)) (node (lf 16174948529) (lf 1125977980355641358) (lf 16174948529) (lf 16174948529))) (node (node (lf 29139004465157) (lf 963877532842246168) (lf 29139004465157) (lf 29139004465157)) (node (lf 8389107765) (lf 8043681222930297585694) (lf 8389107765) (lf 8389107765)) (node (lf 65426781003799) (lf 909835987185123398) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410315284696) (lf 945847186716147732) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 103364831715468) (lf 6420151563962208682000) (lf 103364831715468) (lf 103364831715468)) (node (lf 2105505) (lf 9371900852629469298742) (lf 2105505) (lf 2105505)) (node (lf 138003676356811) (lf 1098953083653881864) (lf 138003676356811) (lf 138003676356811)) (node (lf 3227907) (lf 7453367393773962166294) (lf 3227907) (lf 3227907))) (node (node (lf 19998818348) (lf 8043591147639215128600) (lf 19998818348) (lf 19998818348)) (node (lf 8634058124478226456770) (lf 9372081014206750490710) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1826977) (lf 882782497342128140) (lf 1826977) (lf 1826977)) (node (lf 3309867) (lf 9076861025044543668262) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 17314136068) (lf 3359023) (lf 909834881834975282) (lf 17314136068)) (node (lf 7315267629) (lf 7527109335172172431384) (lf 7315267629) (lf 7315267629)) (node (lf 1679437) (lf 9372081028500401651824) (lf 1679437) (lf 1679437)) (node (lf 1777873) (lf 1107962482066096140) (lf 1777873) (lf 1777873))) (node (node (lf 774704907479523466) (lf 3490145) (lf 135253218738246) (lf 774704907479523466)) (node (lf 65424767508531) (lf 7527109337371195686940) (lf 65424767508531) (lf 65424767508531)) (node (lf 5436416017) (lf 141303082745876) (lf 5436416017) (lf 5436416017)) (node (lf 16846348531) (lf 7748308128972945932302) (lf 16846348531) (lf 16846348531))) (node (node (lf 10182981046451145187332) (lf 878300893853155356) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12685107373) (lf 8043735266125826129950) (lf 12685107373) (lf 12685107373)) (node (lf 119311441748167) (lf 13288611910) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056315) (lf 1125991174495322132) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 6641530507245635469328) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 9372080996614564446262) (lf 1728707) (lf 1728707)) (node (lf 1126021967399051466) (lf 7305586267904576503816) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3326211) (lf 9224254824853300346902) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 1107996566926999602) (lf 2617368583)) (node (lf 3154436111) (lf 9371900836136794882072) (lf 3154436111) (lf 3154436111)) (node (lf 112713566560397) (lf 725157614727577612) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 9076545758776975998988) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961593105864873598982) (lf 3277173) (lf 9224471026222716846154) (lf 9961593105864873598982)) (node (lf 1107986675685179542) (lf 8043699236229295472668) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 185823505580115) (lf 1125988427595989014) (lf 185823505580115) (lf 185823505580115)) (node (lf 134706483601589) (lf 945833992576712718) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10256777044239291965446) (lf 981891931754414110) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228309023) (lf 9371864818334892130348) (lf 4228309023) (lf 4228309023)) (node (lf 9076798002144061571270) (lf 1126015363751493665) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372076526007534436538) (lf 1126007667169984532) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 999903581619609742) (lf 8043492064049366286352) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 43435608825863) (lf 9371873833230728282170) (lf 43435608825863) (lf 43435608825863)) (node (lf 16980353243) (lf 945830694041829384) (lf 16980353243) (lf 16980353243)) (node (lf 3293455) (lf 129752439291926) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110512261177481) (lf 3162443) (lf 7748524331441874059332) (lf 110512261177481)) (node (lf 7583703085) (lf 7822131141761518780444) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898083468) (lf 675618011645919246) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091597) (lf 9224254819355742208012) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1187857) (lf 3309947) (lf 137455329034356) (lf 1187857)) (node (lf 12416622745) (lf 8043537107742221467678) (lf 12416622745) (lf 12416622745)) (node (lf 51132995625029) (lf 1125991177113255974) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523800663) (lf 8707773007988211138574) (lf 8523800663) (lf 8523800663))) (node (node (lf 1253401) (lf 981891933633462330) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 7822320306140008218676) (lf 516153) (lf 516153)) (node (lf 8120901657) (lf 7231754255613330292744) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513900345131196) (lf 1108000964973576212) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1474732) (lf 6715317487938654404632) (lf 1474732) (lf 1474732)) (node (lf 48933166964745) (lf 9298113886230101524552) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523603999) (lf 9002902895471056437256) (lf 8523603999) (lf 8523603999)) (node (lf 3408153) (lf 7748515307749944885286) (lf 3408153) (lf 3408153)))) (node (node (node (lf 42333143932933) (lf 3277139) (lf 9076861041537218084932) (lf 42333143932933)) (node (lf 168228903354419) (lf 6862999529118679597084) (lf 168228903354419) (lf 168228903354419)) (node (lf 13893198023) (lf 1125988427059118094) (lf 13893198023) (lf 13893198023)) (node (lf 139654084772046) (lf 9224470992137856385036) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 7674638256168252850316) (lf 878285499884830736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 137451705696443) (lf 7379535385880762466334) (lf 137451705696443) (lf 137451705696443)) (node (lf 1098999269854716114) (lf 945863679390810145) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144050661371592886) (lf 891795194289242132) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 155037179559964) (lf 1144030866671910996) (lf 155037179559964) (lf 155037179559964)) (node (lf 1564833) (lf 9371909858729212428340) (lf 1564833) (lf 1564833)) (node (lf 8255168603) (lf 9002650693891923230728) (lf 8255168603) (lf 8255168603)) (node (lf 1056895) (lf 9076545764274534137878) (lf 1056895) (lf 1056895))) (node (node (lf 10920724719606218145800) (lf 7822131139562495524888) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 972891882211819656) (lf 9372081008709192351820) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 761937) (lf 639588116256112652) (lf 761937) (lf 761937)) (node (lf 3522847) (lf 9076707902657212792870) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 13020315786) (lf 3195187) (lf 1098986069003108402) (lf 13020315786)) (node (lf 11879686285) (lf 7822320290746845429784) (lf 11879686285) (lf 11879686285)) (node (lf 59929625469003) (lf 725157614459142152) (lf 59929625469003) (lf 59929625469003)) (node (lf 1712289) (lf 7231799293808627335180) (lf 1712289) (lf 1712289))) (node (node (lf 918828892453732493) (lf 3178861) (lf 9224480031222948347974) (lf 918828892453732493)) (node (lf 65424633258007) (lf 8043618171436002656284) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948559) (lf 135250735710228) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 747675606824828942) (lf 2007157) (lf 2007157))) (node (node (lf 17044108140551) (lf 954870333855924252) (lf 17044108140551) (lf 17044108140551)) (node (lf 12685058205) (lf 9150566932148176764958) (lf 12685058205) (lf 12685058205)) (node (lf 119311441649815) (lf 13557309514) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827243499579) (lf 115454224252948) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 4228112399) (lf 7600761199080276983824) (lf 4228112399) (lf 4228112399)) (node (lf 1459212463857270853) (lf 8043681238323460374586) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241869909) (lf 8707538817509052563464) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 8707754997987748134934) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 1098993765584617522) (lf 4765048839)) (node (lf 11879702695) (lf 9150566928849641881624) (lf 11879702695) (lf 11879702695)) (node (lf 130306155323589) (lf 88520081686540) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 945832893065084940) (lf 1941613) (lf 1941613))) (node (node (lf 96217938927759) (lf 3252619) (lf 135254024044626) (lf 96217938927759)) (node (lf 3825655833) (lf 7896161312436369653788) (lf 3825655833) (lf 3825655833)) (node (lf 133605361361107) (lf 891803990382395425) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664330421) (lf 7305793436785970806798) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615985504407) (lf 954870334929666092) (lf 100615985504407) (lf 100615985504407)) (node (lf 8523341855) (lf 7822257252446690033710) (lf 8523341855) (lf 8523341855)) (node (lf 9076798002144061472918) (lf 17248993398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732019261) (lf 1062958370958917652) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 270365) (lf 9371765723749927010320) (lf 270365) (lf 270365)) (node (lf 47834057990151) (lf 9371900854828492554298) (lf 47834057990151) (lf 47834057990151)) (node (lf 14832803997) (lf 1125974681821003784) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 9224434968838395494422) (lf 3457297) (lf 3457297)))) (node (node (node (lf 109962438246537) (lf 3293515) (lf 7748542345840383574084) (lf 109962438246537)) (node (lf 11879702701) (lf 9150296715071022415900) (lf 11879702701) (lf 11879702701)) (node (lf 43435743043599) (lf 78068681285646) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135039063399416012) (lf 8707754992490189996044) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 44531361882121) (lf 3416479) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711622809) (lf 7822203200455068467230) (lf 16711622809) (lf 16711622809)) (node (lf 64327135043605) (lf 141300532297778) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086666477617206) (lf 8707809036785230168078) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 84628054252200188107194376) (lf 1135017070347386952) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 499769) (lf 9371846808334429126708) (lf 499769) (lf 499769)) (node (lf 14564384921) (lf 76974940848136) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 16509747220) (lf 2089087) (lf 2089087))) (node (node (lf 30239724199943) (lf 7600761203478323494936) (lf 30239724199943) (lf 30239724199943)) (node (lf 12101460473106039095304) (lf 9371927884122838220872) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 14967070879) (lf 8707773004689676255240) (lf 14967070879) (lf 14967070879)) (node (lf 3522841) (lf 9076680881059448520742) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9887797121270329483268) (lf 3424597) (lf 7748542346939895201862) (lf 9887797121270329483268)) (node (lf 31339638579221) (lf 7896017197248293535772) (lf 31339638579221) (lf 31339638579221)) (node (lf 13893197967) (lf 141298384551956) (lf 13893197967) (lf 13893197967)) (node (lf 139653681889454) (lf 882783596853755918) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 14094090387) (lf 878287699444989976) (lf 14094090387) (lf 14094090387)) (node (lf 1548349) (lf 7896044219945569435678) (lf 1548349) (lf 1548349)) (node (lf 1761367) (lf 1157554859760517188) (lf 1761367) (lf 1761367)) (node (lf 66528440393785) (lf 1062931982679457812) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1946329101) (lf 1135026965952036954) (lf 1946329101) (lf 1946329101)) (node (lf 1548449) (lf 8043618185729653817398) (lf 1548449) (lf 1548449)) (node (lf 8255135819) (lf 747672307484491784) (lf 8255135819) (lf 8255135819)) (node (lf 2105599) (lf 945838390623223830) (lf 2105599) (lf 2105599))) (node (node (lf 11342766217) (lf 9297870665461944008728) (lf 11342766217) (lf 11342766217)) (node (lf 181424653697099) (lf 9298122900026426048596) (lf 181424653697099) (lf 181424653697099)) (node (lf 1056849) (lf 78074720927756) (lf 1056849) (lf 1056849)) (node (lf 3457321) (lf 9002956955159259398182) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1409392645) (lf 3326259) (lf 945864778902454322) (lf 1409392645)) (node (lf 15906349229) (lf 9371846792941266337816) (lf 15906349229) (lf 15906349229)) (node (lf 100344827939109294114947140) (lf 882794046778015752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1990851) (lf 8707538819708075819020) (lf 1990851) (lf 1990851))) (node (node (lf 25840603766799) (lf 3375473) (lf 129755928952906) (lf 25840603766799)) (node (lf 135802102669479) (lf 9371783744745506291740) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027432081) (lf 882794047717539862) (lf 14027432081) (lf 14027432081)) (node (lf 1675407239156768852) (lf 91268994875406) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 47832447000599) (lf 1144021518205829148) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091037) (lf 9371765736944066543656) (lf 16980091037) (lf 16980091037)) (node (lf 122609976631447) (lf 1126010968322555978) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204713140459) (lf 135247849472020) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 52231030431767) (lf 6346391609265000529936) (lf 52231030431767) (lf 52231030431767)) (node (lf 1459212463857246212) (lf 9371846811632964010042) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6241820749) (lf 7231871349203642138632) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 111060741341206) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13745036271621) (lf 3293509) (lf 16375513138) (lf 13745036271621)) (node (lf 11745419407) (lf 6198817663272125448220) (lf 11745419407) (lf 11745419407)) (node (lf 121509793800333) (lf 1157540562351046668) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792233005) (lf 1125976880844259340) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124955787) (lf 3449251) (lf 9224435001823744327762) (lf 113810124955787)) (node (lf 3825541145) (lf 8043744272225569259548) (lf 3825541145) (lf 3825541145)) (node (lf 133605092909203) (lf 945847192018108454) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135041812513849524) (lf 9224254820455253835790) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118208171532435) (lf 900827139937992756) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325179) (lf 7527091336166825705524) (lf 17114325179) (lf 17114325179)) (node (lf 5973401673) (lf 1108015261510713452) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672121417788) (lf 945866977925742612) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319069) (lf 9371864802941729341456) (lf 1319069) (lf 1319069)) (node (lf 118211393167559) (lf 9150566947541339553850) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087639) (lf 107761266884616) (lf 6376087639) (lf 6376087639)) (node (lf 3195157) (lf 909818389160411174) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13624270987) (lf 3490125) (lf 9224281871739832057924) (lf 13624270987)) (node (lf 11879686313) (lf 8043537106642709839900) (lf 11879686313) (lf 11879686313)) (node (lf 12322848423588720590862) (lf 891801246435426318) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1135039063399170220) (lf 9002920912068589207564) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 82209907429036952849072136) (lf 3539325) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 516155) (lf 7527082316872943042590) (lf 516155) (lf 516155)) (node (lf 102762974726248130400518164) (lf 1318962) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204444672183) (lf 135249460641806) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 972878685320454294) (lf 981896882039767116) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 466977) (lf 9298077846437966217268) (lf 466977) (lf 466977)) (node (lf 16711885001) (lf 5534662808028219293704) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893308837950) (lf 1108019656671526932) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 10846928735012546469894) (lf 9297861658262689251352) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 110514274869385) (lf 9298113888429124780108) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114587343) (lf 8707809033486695284744) (lf 17114587343) (lf 17114587343)) (node (lf 3326235) (lf 108862791794726) (lf 3326235) (lf 3326235)))) (node (node (node (lf 112709673787531) (lf 3424599) (lf 9076707920249398837318) (lf 112709673787531)) (node (lf 11363716799950966136882) (lf 6863008536317934354460) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14966972559) (lf 107760797122580) (lf 14966972559) (lf 14966972559)) (node (lf 13577380161132188794928) (lf 9529622542) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 29138736029701) (lf 918841536568459288) (lf 29138736029701) (lf 29138736029701)) (node (lf 8389107771) (lf 9297996769550045495326) (lf 8389107771) (lf 8389107771)) (node (lf 52232641470487) (lf 1126007667169984545) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775554777) (lf 882796790993436692) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6241361933) (lf 5756068777307456864272) (lf 6241361933) (lf 6241361933)) (node (lf 2105529) (lf 9298077847537477845046) (lf 2105529) (lf 2105529)) (node (lf 138003542139083) (lf 945830694041583624) (lf 138003542139083) (lf 138003542139083)) (node (lf 3162371) (lf 1107967979624480790) (lf 3162371) (lf 3162371))) (node (node (lf 3959808045) (lf 7527082313574408159256) (lf 3959808045) (lf 3959808045)) (node (lf 113813212455051) (lf 9298140915524447191126) (lf 113813212455051) (lf 113813212455051)) (node (lf 1827033) (lf 9224011624975863758860) (lf 1827033) (lf 1827033)) (node (lf 3195179) (lf 134151559610406) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1543577607) (lf 3522871) (lf 1126008766681628722) (lf 1543577607)) (node (lf 1433647) (lf 9371864807339775852568) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 17248092168) (lf 130306155323595) (lf 130306155323595)) (node (lf 581671) (lf 7305658327697637818380) (lf 581671) (lf 581671))) (node (node (lf 43433863536647) (lf 3482023) (lf 9003074068540780544074) (lf 43433863536647)) (node (lf 135801968320663) (lf 9298059818845317169180) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728595) (lf 17248206870) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 9224119712466432475150) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 47832446984199) (lf 900827138461597726) (lf 47832446984199) (lf 47832446984199)) (node (lf 4228341807) (lf 8043618180232095678508) (lf 4228341807) (lf 4228341807)) (node (lf 135804653068487) (lf 1062964968028782625) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372081034555501134042) (lf 945863679390810132) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 122608365592727) (lf 7526983229984559317008) (lf 122608365592727) (lf 122608365592727)) (node (lf 116561655931074) (lf 9371864826031473524794) (lf 116561655931074) (lf 116561655931074)) (node (lf 6241755165) (lf 9224119709167897591816) (lf 6241755165) (lf 6241755165)) (node (lf 3293453) (lf 8707809041183276679190) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760605864921497911300) (lf 3424585) (lf 1126029657402867762) (lf 79791760605864921497911300)) (node (lf 3288719401) (lf 6862900449926877265948) (lf 3288719401) (lf 3288719401)) (node (lf 8117504253868195217548) (lf 1157559254048997388) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091627) (lf 107761535320076) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 927828394321764490) (lf 3187075) (lf 134156257230956) (lf 927828394321764490)) (node (lf 12416639145) (lf 9298140883638609985564) (lf 12416639145) (lf 12416639145)) (node (lf 8929188018558074372242) (lf 1062940782329954342) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69827109511223) (lf 8707754993589701623822) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963857191877664914) (lf 954870335600754742) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819226783) (lf 7527109350565335220276) (lf 12819226783) (lf 12819226783)) (node (lf 8120901717) (lf 5239505895649074839560) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245757) (lf 1107996566926999572) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12081004712) (lf 5829873772398985314328) (lf 12081004712) (lf 12081004712)) (node (lf 117661570228418) (lf 9372080998813587701818) (lf 117661570228418) (lf 117661570228418)) (node (lf 6376054863) (lf 7453376393276635529224) (lf 6376054863) (lf 6376054863)) (node (lf 3211543) (lf 1107976775717503014) (lf 3211543) (lf 3211543)))) (node (node (node (lf 24740957921293) (lf 3539279) (lf 9224317900536851087428) (lf 24740957921293)) (node (lf 16174686377) (lf 6862972507520915324956) (lf 16174686377) (lf 16174686377)) (node (lf 14027448519) (lf 17248141326) (lf 14027448519) (lf 14027448519)) (node (lf 17114685647) (lf 9224317869750525509644) (lf 17114685647) (lf 17114685647))) (node (node (lf 114908697059465) (lf 3441023) (lf 114908697059465) (lf 114908697059465)) (node (lf 8254873651) (lf 6863008537417445982238) (lf 8254873651) (lf 8254873651)) (node (lf 134704470319301) (lf 141303753916466) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310192311) (lf 9224480000436622770190) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6107160605) (lf 963886881576763476) (lf 6107160605) (lf 6107160605)) (node (lf 96718788214909369626001440) (lf 9298113875234985246772) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869907) (lf 7453124191697502322696) (lf 6241869907) (lf 6241869907)) (node (lf 17114783967) (lf 7305658333195195957270) (lf 17114783967) (lf 17114783967))) (node (node (lf 12215189671) (lf 6641539518842936737816) (lf 12215189671) (lf 12215189671)) (node (lf 972891882211819716) (lf 9150666036628746534988) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 778329) (lf 129751499767816) (lf 778329) (lf 778329)) (node (lf 3473693) (lf 9224263840848648126502) (lf 3473693) (lf 3473693)))) (node (node (node (lf 95118293082253) (lf 3375457) (lf 9002956972751445442630) (lf 95118293082253)) (node (lf 16443220149) (lf 8043600157037493141532) (lf 16443220149) (lf 16443220149)) (node (lf 5436465169) (lf 115454224113684) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011597390000) (lf 6124994650483552600078) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 46731190509573) (lf 981891931351760920) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094009373) (lf 7896125284738862252062) (lf 4094009373) (lf 4094009373)) (node (lf 65426780905495) (lf 945864784204152902) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410315284664) (lf 11140382740) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120957017759884) (lf 6862873421732043227152) (lf 120957017759884) (lf 120957017759884)) (node (lf 9445588753034933305504) (lf 9371909859828724056118) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138003407855819) (lf 1107960283042840584) (lf 138003407855819) (lf 138003407855819)) (node (lf 3260675) (lf 7748515298953851863062) (lf 3260675) (lf 3260675))) (node (node (lf 19998916652) (lf 9297969744653746339864) (lf 19998916652) (lf 19998916652)) (node (lf 8043708269824413548682) (lf 9298239996915272777818) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1810649) (lf 891789696731086860) (lf 1810649) (lf 1810649)) (node (lf 3326251) (lf 9224434977634488516646) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 1204363) (lf 3457327) (lf 945863679390810162) (lf 1204363)) (node (lf 7315365933) (lf 7822257240352062128152) (lf 7315365933) (lf 7315365933)) (node (lf 59928820162635) (lf 88520082333708) (lf 59928820162635) (lf 59928820162635)) (node (lf 2105561) (lf 1125976880844013580) (lf 2105561) (lf 2105561))) (node (node (lf 918820095555379338) (lf 3514795) (lf 137452242026566) (lf 918820095555379338)) (node (lf 65425170161715) (lf 7600896313666168111132) (lf 65425170161715) (lf 65425170161715)) (node (lf 7583965201) (lf 134148203487252) (lf 7583965201) (lf 7583965201)) (node (lf 16577880275) (lf 82472901722126) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981059645284720644) (lf 878304192388087836) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685107357) (lf 9298113863140357341214) (lf 12685107357) (lf 12685107357)) (node (lf 135804250415315) (lf 17248600134) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827377979483) (lf 107756703334420) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 2080563215) (lf 6715317483540607893520) (lf 2080563215) (lf 2080563215)) (node (lf 1613893) (lf 7527172404258653405242) (lf 1613893) (lf 1613893)) (node (lf 1126020867820241098) (lf 7453160220494521352200) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3350935) (lf 7453376400973216923670) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3473729) (lf 1126010965704917042) (lf 4764852231)) (node (lf 4228243471) (lf 8043744270026546003992) (lf 4228243471) (lf 4228243471)) (node (lf 130306960629963) (lf 88520081440780) (lf 130306960629963) (lf 130306960629963)) (node (lf 2056427) (lf 9224119711366920847372) (lf 2056427) (lf 2056427))) (node (node (lf 87420906365067) (lf 3309941) (lf 9224480033421971603530) (lf 87420906365067)) (node (lf 1107989974220062870) (lf 9298077833243826683932) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 185823505596499) (lf 882796790993436705) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028053) (lf 9529868302) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 87421443301523) (lf 1135014319085289502) (lf 87421443301523) (lf 87421443301523)) (node (lf 8523341879) (lf 9298140892434703007788) (lf 8523341879) (lf 8523341879)) (node (lf 8191327264458147414166) (lf 17248911468) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 909835981346619412) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843072142) (lf 8855148803294062952464) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5839069255) (lf 7896161328929044070458) (lf 5839069255) (lf 5839069255)) (node (lf 14832853149) (lf 9127215112) (lf 14832853149) (lf 14832853149)) (node (lf 3375377) (lf 134150485868566) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110512261243017) (lf 3195211) (lf 108864805060676) (lf 110512261243017)) (node (lf 3288670225) (lf 7895918118056491204636) (lf 3288670225) (lf 3288670225)) (node (lf 1695823) (lf 725162012908371982) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 7453376395475658784780) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9346855575561) (lf 3342715) (lf 137455463252086) (lf 9346855575561)) (node (lf 16711622837) (lf 6862963501421172195358) (lf 16711622837) (lf 16711622837)) (node (lf 64327135158341) (lf 107762944606258) (lf 64327135158341) (lf 64327135158341)) (node (lf 8523800631) (lf 9076707889463073259534) (lf 8523800631) (lf 8523800631))) (node (node (lf 13745439023113) (lf 954873085252239432) (lf 13745439023113) (lf 13745439023113)) (node (lf 516145) (lf 7896107282434980642868) (lf 516145) (lf 516145)) (node (lf 14564384981) (lf 7305541231908302716936) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513900345000124) (lf 1126015363751493652) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368103) (lf 6862891440528599253016) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 9298122893429356281928) (lf 44535120437257) (lf 44535120437257)) (node (lf 14967070935) (lf 9224263824355973709832) (lf 14967070935) (lf 14967070935)) (node (lf 3424537) (lf 107763280150566) (lf 3424537) (lf 3424537)))) (node (node (node (lf 42334217805837) (lf 3293523) (lf 9224434994127162933316) (lf 42334217805837)) (node (lf 168229171789875) (lf 7379508363183486566428) (lf 168229171789875) (lf 168229171789875)) (node (lf 113813078204559) (lf 1157562552718147598) (lf 113813078204559) (lf 113813078204559)) (node (lf 139654084772014) (lf 9224479999337111142412) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 7674638256168252850312) (lf 878288798419763216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 137451705696443) (lf 7527109338470707314718) (lf 137451705696443) (lf 137451705696443)) (node (lf 1098997070630109380) (lf 945863682545041476) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1144050111280234678) (lf 909809593067159572) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 155037179789340) (lf 981902379597906006) (lf 155037179789340) (lf 155037179789340)) (node (lf 2105535) (lf 9371927873127721943092) (lf 2105535) (lf 2105535)) (node (lf 67626072694859) (lf 9076437670186895654920) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056893) (lf 9224119716864478986262) (lf 1056893) (lf 1056893))) (node (node (lf 1333096279248805896) (lf 7895918115857467949080) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 972891882211803272) (lf 9298140911126400680014) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 761889) (lf 7231763265011608305676) (lf 761889) (lf 761889)) (node (lf 3309863) (lf 9224281855247157641254) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 872488965) (lf 3227955) (lf 1107993268392067122) (lf 872488965)) (node (lf 15906250925) (lf 7896107267041817853976) (lf 15906250925) (lf 15906250925)) (node (lf 59928551710733) (lf 88519813005320) (lf 59928551710733) (lf 59928551710733)) (node (lf 9445732885817342951584) (lf 7305586270103599759372) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1171471) (lf 3244397) (lf 115462277578826) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 8855274910680699322396) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027448465) (lf 137449758998548) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867093) (lf 7231871352502177021966) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 30238650343447) (lf 963877533110681628) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091061) (lf 9298140884738121613342) (lf 16980091061) (lf 16980091061)) (node (lf 135804250415255) (lf 17248632906) (lf 135804250415255) (lf 135804250415255)) (node (lf 1702428837122097210) (lf 409620) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 6375596047) (lf 7822122127965194256400) (lf 6375596047) (lf 6375596047)) (node (lf 11953868503918762827780) (lf 8855337977568157040698) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6241869901) (lf 9002686722688942260232) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 9076689879462610255894) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3178821) (lf 1108000964973576242) (lf 1122313)) (node (lf 11879702671) (lf 9298140881439586730008) (lf 11879702671) (lf 11879702671)) (node (lf 114912724033677) (lf 882794047046451212) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930637) (lf 9395650572) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113810124972175) (lf 3375481) (lf 137453047332946) (lf 113810124972175)) (node (lf 8120639543) (lf 8043735265026314502172) (lf 8120639543) (lf 8120639543)) (node (lf 133604958691475) (lf 891803996489564198) (lf 133604958691475) (lf 133604958691475)) (node (lf 1135043461982863572) (lf 7748515294555805351950) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 118208171548823) (lf 954870335063883822) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325111) (lf 8043618181331607306286) (lf 12819325111) (lf 12819325111)) (node (lf 9076798001593970114710) (lf 16778535034) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 1098987168514752532) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270361) (lf 7379535378184181071888) (lf 270361) (lf 270361)) (node (lf 5302181895) (lf 8043744288718243676218) (lf 5302181895) (lf 5302181895)) (node (lf 16980353229) (lf 7305793433487435923464) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 9224470997635414523926) (lf 3490065) (lf 3490065)))) (node (node (node (lf 109962438312073) (lf 3342667) (lf 111063828348996) (lf 109962438312073)) (node (lf 11879702697) (lf 9297870667660967264284) (lf 11879702697) (lf 11879702697)) (node (lf 52232104534031) (lf 88520215904270) (lf 52232104534031) (lf 52232104534031)) (node (lf 1135039063399415980) (lf 9076689873965052117004) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 44533509398537) (lf 3441021) (lf 44533509398537) (lf 44533509398537)) (node (lf 1531963) (lf 8043564129339985739806) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632900) (lf 111055640870945) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204444672243) (lf 9002956941965119864846) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 119307280507017) (lf 1144024269602144328) (lf 119307280507017) (lf 119307280507017)) (node (lf 499761) (lf 7822338320538517733428) (lf 499761) (lf 499761)) (node (lf 14564368585) (lf 9076428662987640897544) (lf 14564368585) (lf 14564368585)) (node (lf 14093889002893577470014) (lf 16778215444) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 3691372583) (lf 7822122132363240767512) (lf 3691372583) (lf 3691372583)) (node (lf 12101460473106039078920) (lf 9298239987019668127816) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 14967038159) (lf 9076707886164538376200) (lf 14967038159) (lf 14967038159)) (node (lf 3244315) (lf 9224254833649393369126) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9887797121271134789636) (lf 3473749) (lf 111063962566726) (lf 9887797121271134789636)) (node (lf 33538661834773) (lf 8043591149838238384156) (lf 33538661834773) (lf 33538661834773)) (node (lf 14966972615) (lf 10804936724) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 891790796242714638) (lf 1974385) (lf 1974385))) (node (node (lf 15944596496389) (lf 878296495538143256) (lf 15944596496389) (lf 15944596496389)) (node (lf 4094124085) (lf 8043618172535514284062) (lf 4094124085) (lf 4094124085)) (node (lf 48934106587207) (lf 1098986069003108385) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950812216) (lf 1098960780235292692) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 4093878293) (lf 1144034165206794330) (lf 4093878293) (lf 4093878293)) (node (lf 2105533) (lf 9150422830154240180278) (lf 2105533) (lf 2105533)) (node (lf 104576584825608357357961290) (lf 74770146295816) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105597) (lf 10066739222) (lf 2105597) (lf 2105597))) (node (node (lf 11879653513) (lf 6715425574329711493144) (lf 11879653513) (lf 11879653513)) (node (lf 181425459003467) (lf 9371909876321398472788) (lf 181425459003467) (lf 181425459003467)) (node (lf 663585) (lf 8707502790911056789516) (lf 663585) (lf 663585)) (node (lf 3506473) (lf 9076743931454231822374) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 4630618117) (lf 3391797) (lf 13288128562) (lf 4630618117)) (node (lf 15906218125) (lf 7822338305145354944536) (lf 15906218125) (lf 15906218125)) (node (lf 100344827939109294114947084) (lf 891801246032773128) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16242262210) (lf 9224047653772882788364) (lf 16242262210) (lf 16242262210))) (node (node (lf 43432789811215) (lf 3408241) (lf 134153975529546) (lf 43432789811215)) (node (lf 105015642742935) (lf 7822320292945868685340) (lf 105015642742935) (lf 105015642742935)) (node (lf 16174948553) (lf 891801246972297238) (lf 16174948553) (lf 16174948553)) (node (lf 1675407239156768820) (lf 8707610878401625505806) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 30238650327047) (lf 878296495940796446) (lf 30238650327047) (lf 30238650327047)) (node (lf 9298010295745849426076) (lf 8043618178033072422952) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 135804116164807) (lf 14093533217) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578857179) (lf 137447141163028) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 86441664369572614550765582) (lf 6420178585559972954128) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117111747322053) (lf 7822338323837052616762) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369941) (lf 7305658325498614562824) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 9076707893861119770646) (lf 3211529) (lf 3211529)))) (node (node (node (lf 22541666230281) (lf 3342661) (lf 16509747250) (lf 22541666230281)) (node (lf 12819226767) (lf 6346391615862070296604) (lf 12819226767) (lf 12819226767)) (node (lf 130305886822541) (lf 10805673996) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639378441600868428) (lf 7305793435686459179020) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 113811198697611) (lf 3473785) (lf 9076897078030818508882) (lf 113811198697611)) (node (lf 8120639529) (lf 9298122869240100470812) (lf 8120639529) (lf 8120639529)) (node (lf 133605361344659) (lf 11140382753) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982617780) (lf 7453376396575170412558) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118209782145171) (lf 918841538447507508) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292335) (lf 7896026217641687826484) (lf 12819292335) (lf 12819292335)) (node (lf 8120901719) (lf 1108019659557224564) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792886373586534460) (lf 13556596756) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319065) (lf 9298113855443775946768) (lf 1319065) (lf 1319065)) (node (lf 963883583378350274) (lf 9298140900131284402234) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6376087631) (lf 8707745983091911983112) (lf 6376087631) (lf 6376087631)) (node (lf 3277077) (lf 945847186716246054) (lf 3277077) (lf 3277077)))) (node (node (node (lf 111060205011083) (lf 3359055) (lf 115461874925636) (lf 111060205011083)) (node (lf 11879686289) (lf 6862963500321660567580) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300615) (lf 909805195020738574) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114734799) (lf 115458116829196) (lf 17114734799) (lf 17114734799))) (node (node (lf 82209907429036952849055752) (lf 3359103) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8254906427) (lf 7822230222052832739358) (lf 8254906427) (lf 8254906427)) (node (lf 119311307530437) (lf 1056818) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775308983) (lf 137448483930126) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7969822190145161576584) (lf 1135019269370642508) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1056825) (lf 9371864822732938641460) (lf 1056825) (lf 1056825)) (node (lf 14564270233) (lf 639585917232857096) (lf 14564270233) (lf 14564270233)) (node (lf 17114816759) (lf 1126034055449444372) (lf 17114816759) (lf 17114816759))) (node (node (lf 100617059377319) (lf 9371648634557661675544) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125705) (lf 9371900864724097204300) (lf 119310502125705) (lf 119310502125705)) (node (lf 14966972575) (lf 9002956938666584981512) (lf 14966972575) (lf 14966972575)) (node (lf 3375389) (lf 8707755006783841157158) (lf 3375389) (lf 3375389)))) (node (node (node (lf 95118293049483) (lf 3539287) (lf 9224281872839343685702) (lf 95118293049483)) (node (lf 93091568025198314593337364) (lf 7379517370382741323804) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191291231262545068174) (lf 108862456250388) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177937) (lf 1062927584632930318) (lf 16175177937) (lf 16175177937))) (node (node (lf 46730922074117) (lf 927848735823216664) (lf 46730922074117) (lf 46730922074117)) (node (lf 4094074925) (lf 9371783745845017919518) (lf 4094074925) (lf 4094074925)) (node (lf 65426781003847) (lf 1126007669787672644) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554745) (lf 891803990382395412) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663781805736230924) (lf 5829855753602429288464) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 9371864823832450269238) (lf 1450145) (lf 1450145)) (node (lf 122610245066955) (lf 9126969352) (lf 122610245066955) (lf 122610245066955)) (node (lf 3187075) (lf 1125982378402398230) (lf 3187075) (lf 3187075))) (node (node (lf 163831125229612) (lf 7822230218754297856024) (lf 163831125229612) (lf 163831125229612)) (node (lf 129207314784459) (lf 9372026971011221946454) (lf 129207314784459) (lf 129207314784459)) (node (lf 1827025) (lf 675616911396077580) (lf 1827025) (lf 1827025)) (node (lf 3244331) (lf 135251071254566) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 2617319431) (lf 3350935) (lf 945866977925742642) (lf 2617319431)) (node (lf 3288719399) (lf 7896161310237346398232) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082829) (lf 1098966828892192776) (lf 114912724082829) (lf 114912724082829)) (node (lf 196820500791334) (lf 7748380185467472363532) (lf 196820500791334) (lf 196820500791334))) (node (node (lf 43433863667727) (lf 3506545) (lf 9076861044835752968266) (lf 43433863667727)) (node (lf 855785096552431766) (lf 9371846795140289593372) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 50033618231379) (lf 1062938032812687382) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641320661) (lf 882783596854001678) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10256632915856673923078) (lf 918841536971112478) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4228341791) (lf 8855274919476792344620) (lf 4228341791) (lf 4228341791)) (node (lf 122609976533143) (lf 1098993765584617505) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372081034555501134010) (lf 13153894420) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 855771900802154638) (lf 7600770206279531741200) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 116561924366530) (lf 7822347331036307374138) (lf 116561924366530) (lf 116561924366530)) (node (lf 8389369885) (lf 882780298319118344) (lf 8389369885) (lf 8389369885)) (node (lf 3326221) (lf 9002956946363166375958) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605869319544422404) (lf 3457353) (lf 1126034055449444402) (lf 79791760605869319544422404)) (node (lf 3288719377) (lf 7379409283991684235292) (lf 3288719377) (lf 3288719377)) (node (lf 8707800064226900869260) (lf 1107974028415385612) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873101) (lf 8707745985290935238668) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 927837190414786698) (lf 3219847) (lf 135255768875116) (lf 927837190414786698)) (node (lf 12416639129) (lf 9371927859933582409756) (lf 12416639129) (lf 12416639129)) (node (lf 8929206032956583854226) (lf 1157554857747251238) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 9224263827654508593166) (lf 8121147479) (lf 8121147479))) (node (node (lf 963870386017198226) (lf 963877534855512118) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 17114325167) (lf 7822257255745224917044) (lf 17114325167) (lf 17114325167)) (node (lf 5973385241) (lf 630578715964833800) (lf 5973385241) (lf 5973385241)) (node (lf 139105067180253) (lf 1126010965704917012) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12081004712) (lf 6346382606463792283672) (lf 12081004712) (lf 12081004712)) (node (lf 1646665) (lf 8855355999663247949896) (lf 1646665) (lf 1646665)) (node (lf 8523604055) (lf 7748524298456525225992) (lf 8523604055) (lf 8523604055)) (node (lf 3227927) (lf 1125991174495420454) (lf 3227927) (lf 3227927)))) (node (node (node (lf 42333143965709) (lf 3162451) (lf 135253084520516) (lf 42333143965709)) (node (lf 16174686353) (lf 7822203199355556839452) (lf 16174686353) (lf 16174686353)) (node (lf 114912858267791) (lf 1098966829294845966) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114685615) (lf 135249326424076) (lf 17114685615) (lf 17114685615))) (node (node (lf 97316510998665) (lf 3473791) (lf 97316510998665) (lf 97316510998665)) (node (lf 1007675) (lf 7527091324072197799966) (lf 1007675) (lf 1007675)) (node (lf 134704738771141) (lf 137449758998578) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050661371822294) (lf 747680004065902612) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 6107389981) (lf 981901280086278228) (lf 6107389981) (lf 6107389981)) (node (lf 1564861) (lf 9371900851529957670964) (lf 1564861) (lf 1564861)) (node (lf 6241869899) (lf 7748272096877392019464) (lf 6241869899) (lf 6241869899)) (node (lf 17114783935) (lf 7748380190965030502422) (lf 17114783935) (lf 17114783935))) (node (node (lf 12215238823) (lf 6862900447727854010392) (lf 12215238823) (lf 12215238823)) (node (lf 7969930299079227113608) (lf 9372026965513663807564) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 778321) (lf 134149546344456) (lf 778321) (lf 778321)) (node (lf 3490077) (lf 7748542329347709157414) (lf 3490077) (lf 3490077)))) (node (node (node (lf 112710479126669) (lf 3408225) (lf 9224317901636362715206) (lf 112710479126669)) (node (lf 134153036562613) (lf 9297978754052024352796) (lf 134153036562613) (lf 134153036562613)) (node (lf 5436448841) (lf 115459526115348) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 675618012786769934) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 1135014318682636312) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107757) (lf 8043699237328807100446) (lf 8389107757) (lf 8389107757)) (node (lf 103367511432038939215151174) (lf 1157540566243360838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854497302812229816) (lf 1062940778772611092) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120958896832669) (lf 7822104113566684741648) (lf 120958896832669) (lf 120958896832669)) (node (lf 1614019) (lf 9371927874227233570870) (lf 1614019) (lf 1614019)) (node (lf 9224371956933029675210) (lf 1125974681820758024) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3285391) (lf 107762206408726) (lf 3285391) (lf 3285391))) (node (node (lf 19998916654) (lf 9371756720948718764056) (lf 19998916654) (lf 19998916654)) (node (lf 8634004080183119200394) (lf 9372026973210245202010) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1810641) (lf 945832893064839180) (lf 1810641) (lf 1810641)) (node (lf 3391789) (lf 9224471006431507546150) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 1597579) (lf 3522863) (lf 13153894450) (lf 1597579)) (node (lf 7315234829) (lf 7896044216647034552344) (lf 7315234829) (lf 7315234829)) (node (lf 59928551710789) (lf 88520216551438) (lf 59928551710789) (lf 59928551710789)) (node (lf 1777825) (lf 6124994649384040972300) (lf 1777825) (lf 1777825))) (node (node (lf 918828891648401546) (lf 3539297) (lf 9076861042636729712710) (lf 918828891648401546)) (node (lf 30239992635415) (lf 7822257242551085383708) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027448525) (lf 134151224066068) (lf 14027448525) (lf 14027448525)) (node (lf 16846315731) (lf 9076473702282449567758) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981059645553156100) (lf 900827138327379996) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16980091067) (lf 8043744273325080887326) (lf 16980091067) (lf 16980091067)) (node (lf 119311441748119) (lf 1098987171535028294) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827377979451) (lf 108856349179924) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 4228112407) (lf 6862891436130552741904) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 7600959380553625829434) (lf 46734412161093) (lf 46734412161093)) (node (lf 1126021967331868874) (lf 7748308125674411048968) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3416479) (lf 7748524306153106620438) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617434119) (lf 3506497) (lf 14093533234) (lf 2617434119)) (node (lf 11142112670088899641358) (lf 9298122867041077215256) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 121509793849485) (lf 725162012774154252) (lf 121509793849485) (lf 121509793849485)) (node (lf 1925323) (lf 882782497342373900) (lf 1925323) (lf 1925323))) (node (node (lf 96216999387275) (lf 3342709) (lf 129756465823826) (lf 96216999387275)) (node (lf 1515577) (lf 9371864809538799108124) (lf 1515577) (lf 1515577)) (node (lf 120410953392339) (lf 882796797234806822) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028021) (lf 1062927584633176078) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100615582834835) (lf 954870334661230632) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243487) (lf 9372026947921477763116) (lf 4228243487) (lf 4228243487)) (node (lf 9076798002144061571222) (lf 17248977012) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732084845) (lf 945864778902454292) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1318945) (lf 9297870661063897497616) (lf 1318945) (lf 1318945)) (node (lf 4899528711) (lf 8043735281518988918842) (lf 4899528711) (lf 4899528711)) (node (lf 14832804045) (lf 1062924286098292744) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 135249997512726) (lf 3408145) (lf 3408145)))) (node (node (node (lf 92369178460297) (lf 3244363) (lf 8707755023276515573828) (lf 92369178460297)) (node (lf 7583703081) (lf 8043492070646436053020) (lf 7583703081) (lf 7583703081)) (node (lf 44535523139655) (lf 747686058359308302) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057627309) (lf 7748524300655548481548) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 26939175854089) (lf 3375485) (lf 9224471044914414518380) (lf 26939175854089)) (node (lf 12416524441) (lf 8043555122140730982430) (lf 12416524441) (lf 12416524441)) (node (lf 46734814781461) (lf 108856349179937) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975031351) (lf 9224281842053018107918) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84628054252200188107210772) (lf 963880284506996808) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516129) (lf 8043681235024925491252) (lf 516129) (lf 516129)) (node (lf 14564384969) (lf 7453115184498247565320) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513899808129212) (lf 15838576660) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 30239724216359) (lf 7379400274593406222360) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166948361) (lf 8855419050058031251528) (lf 48933166948361) (lf 48933166948361)) (node (lf 14967070927) (lf 7748542312855034740744) (lf 14967070927) (lf 14967070927)) (node (lf 3473689) (lf 8707745999584586399782) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9887652997286160605188) (lf 3342675) (lf 9076897070334237114436) (lf 9887652997286160605188)) (node (lf 168229171806259) (lf 7527082315773431414812) (lf 168229171806259) (lf 168229171806259)) (node (lf 14966972619) (lf 88520752545812) (lf 14966972619) (lf 14966972619)) (node (lf 131957100495022) (lf 747675606019375118) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 7674638256168252833928) (lf 963877532305375248) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16778756283) (lf 7600896314765679738910) (lf 16778756283) (lf 16778756283)) (node (lf 1098999269653364932) (lf 13154656324) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2039929) (lf 945838390622994452) (lf 2039929) (lf 2039929))) (node (node (lf 155037179789342) (lf 1135024766928781398) (lf 155037179789342) (lf 155037179789342)) (node (lf 1548473) (lf 9372026952319524274228) (lf 1548473) (lf 1548473)) (node (lf 6107586635) (lf 9224011622776840503304) (lf 6107586635) (lf 6107586635)) (node (lf 1056889) (lf 891795194289471510) (lf 1056889) (lf 1056889))) (node (node (lf 11879653543) (lf 8043492068447412797464) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 9371927887421373104206) (lf 1663051) (lf 1663051)) (node (lf 1056857) (lf 7305550241306580729868) (lf 1056857) (lf 1056857)) (node (lf 3375401) (lf 115459861659686) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1409359877) (lf 3277107) (lf 1126007667169984562) (lf 1409359877)) (node (lf 130304007577741) (lf 8043681219631762702360) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 725162012505718792) (lf 44535388872717) (lf 44535388872717)) (node (lf 1990891) (lf 7748308127873434304524) (lf 1990891) (lf 1990891))) (node (node (lf 17043571204103) (lf 3342701) (lf 8707809069770579001418) (lf 17043571204103)) (node (lf 93696104730989123407757334) (lf 9150422815860589019164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027432137) (lf 747686058896179222) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 7453232281387094294542) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47830836387863) (lf 981891931620196380) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992669) (lf 9371927861033094037534) (lf 12684992669) (lf 12684992669)) (node (lf 122609976631495) (lf 1062960569982205985) (lf 122609976631495) (lf 122609976631495)) (node (lf 1702429936633724986) (lf 129749620244500) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 6375858207) (lf 7895909104260166680592) (lf 6375858207) (lf 6375858207)) (node (lf 1459208065542299652) (lf 9150485882748046737466) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8389369947) (lf 9224047651573859532808) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 9224263832052555104278) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271623) (lf 3227973) (lf 1126015363751493682) (lf 13745036271623)) (node (lf 105015105872015) (lf 9371927857734559154200) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323533) (lf 891801246301208588) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930605) (lf 1062926485121548300) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198713999) (lf 3408249) (lf 9003074072938827055186) (lf 113811198713999)) (node (lf 3825639449) (lf 9298113862040845713436) (lf 3825639449) (lf 3825639449)) (node (lf 133605361377491) (lf 909818389160312865) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863540) (lf 107761669537806) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 118209782161559) (lf 963877534318641198) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325103) (lf 9372026949020989390894) (lf 12819325103) (lf 12819325103)) (node (lf 1777753) (lf 17249026170) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419772) (lf 1107994367903711252) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270353) (lf 8043618164838932889616) (lf 270353) (lf 270353)) (node (lf 5839052807) (lf 9298122885732774887482) (lf 5839052807) (lf 5839052807)) (node (lf 14832738461) (lf 7453367386077380771848) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 882796790993535014) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597722763) (lf 3391821) (lf 9002920942854914785348) (lf 9597722763)) (node (lf 11879702673) (lf 9371657643955939688476) (lf 11879702673) (lf 11879702673)) (node (lf 12322848423588720623686) (lf 882794047180668942) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1080994218401956012) (lf 9224263826554996965388) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 82208726765350394861289480) (lf 3473789) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 499771) (lf 6715425577628246376478) (lf 499771) (lf 499771)) (node (lf 102762089264516544363790356) (lf 115459526115378) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775538359) (lf 129751902421006) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 828750302635278472) (lf 954875284275494988) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 499745) (lf 7896125296833490157620) (lf 499745) (lf 499745)) (node (lf 16711885013) (lf 9224002615577585745928) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634616894) (lf 1099008059235991572) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3154436103) (lf 7895909108658213191704) (lf 3154436103) (lf 3154436103)) (node (lf 114912455614661) (lf 9372081006510169096264) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114587351) (lf 9224281838754483224584) (lf 17114587351) (lf 17114587351)) (node (lf 3277083) (lf 7453376409769309945894) (lf 3277083) (lf 3277083)))) (node (node (node (lf 86321394720907) (lf 3539285) (lf 8707773038774536716358) (lf 86321394720907)) (node (lf 64324987412501) (lf 9297969746852769595420) (lf 64324987412501) (lf 64324987412501)) (node (lf 122609439662223) (lf 107756703195156) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577380161132188794928) (lf 909805195020632078) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 29139004497941) (lf 878297595049787416) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124077) (lf 8855274911780210950174) (lf 4094124077) (lf 4094124077)) (node (lf 65426915254355) (lf 1098986072023400516) (lf 65426915254355) (lf 65426915254355)) (node (lf 13872528070710259286072) (lf 1107967979624251412) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 6241361941) (lf 1144046259834699888) (lf 6241361941) (lf 6241361941)) (node (lf 1515697) (lf 9371783759039157452854) (lf 1515697) (lf 1515697)) (node (lf 121510733439179) (lf 882780298318872584) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105593) (lf 1062931982679687190) (lf 2105593) (lf 2105593))) (node (node (lf 12416524425) (lf 6862999526919656341528) (lf 12416524425) (lf 12416524425)) (node (lf 181425459019851) (lf 9372026969911710318676) (lf 181425459019851) (lf 181425459019851)) (node (lf 106390194915959185433296928) (lf 9002650696090946486284) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522857) (lf 9224317884044176670758) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 4630683653) (lf 3424565) (lf 1062958370958917682) (lf 4630683653)) (node (lf 130304812884109) (lf 8043699234030272217112) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114897932) (lf 945844441561317384) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974919) (lf 747674507313201164) (lf 974919) (lf 974919))) (node (node (lf 43433863553039) (lf 3441009) (lf 135253487173706) (lf 43433863553039)) (node (lf 135802505322663) (lf 7896107269240841109532) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027399313) (lf 909815645481811990) (lf 14027399313) (lf 14027399313)) (node (lf 1675405039931916340) (lf 9002758783581515202574) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 47830836371463) (lf 878297595452440606) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564735) (lf 9371765739143089799212) (lf 1564735) (lf 1564735)) (node (lf 118211661586583) (lf 14094180434) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578791643) (lf 891820483057057812) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 105014031999119) (lf 6641539514444890226704) (lf 105014031999119) (lf 105014031999119)) (node (lf 954875284611965122) (lf 8043699252721969889338) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6241820701) (lf 7748380183268449107976) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 9224281846451064619030) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133852274697) (lf 3342663) (lf 16778215474) (lf 40133852274697)) (node (lf 855780697969049742) (lf 6420178592157042720796) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306960629901) (lf 17248124940) (lf 130306960629901) (lf 130306960629901)) (node (lf 1639371844329504812) (lf 7453367388276404027404) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 113811198828687) (lf 3506553) (lf 9224471030620763357266) (lf 113811198828687)) (node (lf 8120639513) (lf 8855419025868775440412) (lf 8120639513) (lf 8120639513)) (node (lf 8929206034056162730178) (lf 11141128230) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 7748524301755060109326) (lf 2023543) (lf 2023543))) (node (node (lf 118209782210711) (lf 981891933230809140) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 9371765743541136310324) (lf 12819292319) (lf 12819292319)) (node (lf 5973401625) (lf 1157562559563251828) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245805) (lf 1062960569982205972) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319057) (lf 9150566924451595370512) (lf 1319057) (lf 1319057)) (node (lf 113263121064130) (lf 9371927876426256826426) (lf 113263121064130) (lf 113263121064130)) (node (lf 8523604059) (lf 9076680864566774104072) (lf 8523604059) (lf 8523604059)) (node (lf 3293461) (lf 11140481062) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1155085) (lf 3440975) (lf 8707809066472044118084) (lf 1155085)) (node (lf 16174686381) (lf 8043555121041219354652) (lf 16174686381) (lf 16174686381)) (node (lf 14027448523) (lf 945844441963970574) (lf 14027448523) (lf 14027448523)) (node (lf 17114734767) (lf 8707809035685718540300) (lf 17114734767) (lf 17114734767))) (node (node (lf 79724190736521) (lf 3383707) (lf 79724190736521) (lf 79724190736521)) (node (lf 483379) (lf 7896017198347805163550) (lf 483379) (lf 483379)) (node (lf 134704738771155) (lf 2105394) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310421719) (lf 9076897040647423164430) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 972878685320454280) (lf 1144026468625399884) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 401441) (lf 7822347327737772490804) (lf 401441) (lf 401441)) (node (lf 16711884953) (lf 7231763262812585050120) (lf 16711884953) (lf 16711884953)) (node (lf 17114816735) (lf 1126035154961088532) (lf 17114816735) (lf 17114816735))) (node (node (lf 100067236446375) (lf 6346391613663047041048) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912455598217) (lf 9298122895628379537484) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114587295) (lf 9076743914961557405704) (lf 17114587295) (lf 17114587295)) (node (lf 3391773) (lf 9002902911963730853926) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112710479093899) (lf 3359067) (lf 115462009143366) (lf 112710479093899)) (node (lf 11363716799950966136852) (lf 7527091322972686172188) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5436465229) (lf 111055640731668) (lf 5436465229) (lf 5436465229)) (node (lf 16175177905) (lf 1107963581577723918) (lf 16175177905) (lf 16175177905))) (node (node (lf 46732801155093) (lf 954870333587488792) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074909) (lf 7896107270340352737310) (lf 4094074909) (lf 4094074909)) (node (lf 47834326425623) (lf 909835981346619425) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641107641) (lf 909818389160312852) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 121508719730829) (lf 6346364587667236257808) (lf 121508719730829) (lf 121508719730829)) (node (lf 2105521) (lf 9298113876334496874550) (lf 2105521) (lf 2105521)) (node (lf 138003676356819) (lf 1062924286098046984) (lf 138003676356819) (lf 138003676356819)) (node (lf 3195139) (lf 7305793441184017317910) (lf 3195139) (lf 3195139))) (node (node (lf 163831125229612) (lf 7896017195049270280216) (lf 163831125229612) (lf 163831125229612)) (node (lf 120410282221707) (lf 9298276023513268551766) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105567) (lf 747674506507747340) (lf 2105567) (lf 2105567)) (node (lf 3260715) (lf 137450094542886) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 4764803079) (lf 3375425) (lf 13556596786) (lf 4764803079)) (node (lf 3288719375) (lf 8043735262827291246616) (lf 3288719375) (lf 3288719375)) (node (lf 121509793849541) (lf 1157559253780561928) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941739) (lf 91268860657676) (lf 1941739) (lf 1941739))) (node (node (lf 9961593097067841052678) (lf 3539313) (lf 9224434997425697816650) (lf 9961593097067841052678)) (node (lf 1107989974287311014) (lf 7822338307344378200092) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1522266157846528083) (lf 1098966829831716886) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664576213) (lf 891790796242960398) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10256777044238889312262) (lf 954870333990141982) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8523341883) (lf 9297996777246626889772) (lf 8523341883) (lf 8523341883)) (node (lf 135804653068439) (lf 1108000967859552338) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372081034554964132026) (lf 1062957271447273492) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 999887088878010510) (lf 7822131135164449013776) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1630279) (lf 8043708259921224646714) (lf 1630279) (lf 1630279)) (node (lf 14832853205) (lf 891787497708077064) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 9076743922658138800150) (lf 3211535) (lf 3211535)))) (node (node (node (lf 92919001391241) (lf 3490121) (lf 1126035154961088562) (lf 92919001391241)) (node (lf 7583703087) (lf 7526983236581629083676) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898132620) (lf 1125988426924900364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639725) (lf 9002893890470824935436) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927837191354318991) (lf 3244411) (lf 137454792163436) (lf 927837191354318991)) (node (lf 16711622839) (lf 9372026939125384740892) (lf 16711622839) (lf 16711622839)) (node (lf 8929206034056095482002) (lf 1098969579348983846) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 7748542316153569624078) (lf 8121147447) (lf 8121147447))) (node (node (lf 963870386419859607) (lf 1144021519950659638) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17114325151) (lf 7896044232040197341236) (lf 17114325151) (lf 17114325151)) (node (lf 8120901705) (lf 5534653800828964536328) (lf 8120901705) (lf 8120901705)) (node (lf 139105067180221) (lf 14093533204) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1409192) (lf 6420169582758764707864) (lf 1409192) (lf 1409192)) (node (lf 48933166964805) (lf 9298077857433082495048) (lf 48933166964805) (lf 48933166964805)) (node (lf 6376054815) (lf 108860778528776) (lf 6376054815) (lf 6376054815)) (node (lf 3277079) (lf 7305793449980110340134) (lf 3277079) (lf 3277079)))) (node (node (node (lf 42334217707533) (lf 3195219) (lf 137452107808836) (lf 42334217707533)) (node (lf 32439284441139) (lf 8043564128240474112028) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448463) (lf 1157559254183215118) (lf 14027448463) (lf 14027448463)) (node (lf 15772278959) (lf 137448349712396) (lf 15772278959) (lf 15772278959))) (node (node (lf 114908697043081) (lf 3506559) (lf 114908697043081) (lf 114908697043081)) (node (lf 12752224443) (lf 8043600158137004769310) (lf 12752224443) (lf 12752224443)) (node (lf 134705007206597) (lf 141304022384690) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144050661371822262) (lf 82466727706644) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 6107389983) (lf 1117009268907638868) (lf 6107389983) (lf 6107389983)) (node (lf 1564857) (lf 8043744285419708792884) (lf 1564857) (lf 1564857)) (node (lf 8255152219) (lf 78074452492296) (lf 8255152219) (lf 8255152219)) (node (lf 9445881521099733975230) (lf 91269531746326) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1384489) (lf 7526983234382605828120) (lf 1384489) (lf 1384489)) (node (lf 936859236700815496) (lf 9298276018015710412876) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 778273) (lf 135249057988616) (lf 778273) (lf 778273)) (node (lf 3359007) (lf 111061815083046) (lf 3359007) (lf 3359007)))) (node (node (node (lf 112711552868493) (lf 3440993) (lf 129755660517446) (lf 112711552868493)) (node (lf 1499191) (lf 9371765730346996776988) (lf 1499191) (lf 1499191)) (node (lf 5436448785) (lf 1318932) (lf 5436448785) (lf 5436448785)) (node (lf 16846332147) (lf 7231799294908138962958) (lf 16846332147) (lf 16846332147))) (node (node (lf 46732801122309) (lf 1144021517937393688) (lf 46732801122309) (lf 46732801122309)) (node (lf 8389107741) (lf 9371864810638310735902) (lf 8389107741) (lf 8389107741)) (node (lf 103367511432038939215151126) (lf 13288128545) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315055288) (lf 1098969576328445972) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 990895282853224588) (lf 5829873768000938803216) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1630403) (lf 9372026953419035902006) (lf 1630403) (lf 1630403)) (node (lf 999920078253867210) (lf 675614714251886600) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293443) (lf 8707745990788493377558) (lf 3293443) (lf 3293443))) (node (node (lf 1417261) (lf 9371765728147973521432) (lf 1417261) (lf 1417261)) (node (lf 8634058123378647646346) (lf 9372081016405773746266) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2105565) (lf 9395404812) (lf 2105565) (lf 2105565)) (node (lf 3457325) (lf 9224480013630762303526) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p32028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x306c3b5876f17022de429d876d17061a343b086f1116a1e2c3f5877116fe475c3178b1723aa349c0f286b523b306e4589516f80ae01fc4d581af22dd475e5b78d24a3ab091c1248b13008626aa8e9cb6f0ed61dc45bf876d17060e548e8cb750c5a34928e7cb6f0ed61dbc5c0877116fe1db45c187610c1218142ff837906da13a40be868b14fe1bc48e4816b116218bc3168789162e2dd43d4844300fe26ac124916f890a03525b7c61f0ed61dbc5c087710eda18142ff864b16de45bc29d853f16f22dc41ca84e0a39b09242428672a3970be439a516f96de1dc43b6861f0c9619343b585ff06f20db48e591cd22de29fa8e6c62b0ed61dbc5c0877116fe1db45c187610c0a0de41b9859d05fe1cd48e488c906a20ad415b8787162627fc44a81570ce601142408b70a3971dac3b78b810eda2e0c30285ff0d161a342718b78a3930bfc2ce86f10e6a22bc69bc8cb11912dbe3b8876d0c3e192c326862b0ed61dbc5c08b7f17061d842ff837906da2dbc58982b5048e471c8e486f1115e22c43c387891192225c33985e3090a1cd44d582ff00fe34da8e4c7710eda187c325876b0ede2e04304860506f20dcc29a853b0a7e150c5bd8b7916e227fc1ca81530a2e0f6a8e3c76d0ed61dbc5c08b8306e60db4345868f04fa2cda8e2ccd9135600d40ab89fe99b318241bc837700fe039a419c87910652dbe3b8876d0c3e19343b5876f17022e0c49f836d06ca470c30a868703722cdc3478cd916dd470e3408614a38322cc46647cb8f1e1f2a69bc18114fd2df66868d2f0ed617fc2fb857d1a3215945be4b6f85c22dba66ccd3705b2336261dc76b06da17fc1bc818114fe30ec0b58c888e3f189438f4c1f98be1dac304837906ee307c07280c5135546fe1b6836519960b8a8dec2d921dd46ee3b8876d0c3e192a8dcc4a510c7000c43188910ef5445e3b8876b222d46de0a28003007a1dcc3c9c8bb0f2546d628b8864a367159425151b185b209928d7c76b0ba618328d6c5a502fd46ae19881a294b346ac17982ef14b146ae52a82fd15210f7624783dca2e745cc0ba51a986ca17dc0d151918a8e46428d3c1d5046d220e2f7888309a5468e2f791a30e9d46962f791152347459c43d51a18616466a8c7c1b30b4a463a8cfc24d03aa07c246ac8d511ae231a8cec305233706cc0be519983660c14196837aa32312248c85197866a43aa8cac67f0c29464e1258218a3230ecc1f143dd872a0f728c7c5c70c1946361be84890b8e46248bd860d07e215341ce51518ee245428c5c3950b4e10ea33dc7710cf546262cf85a10739461e341911ca30b0fc423a518390420d6a8bdc48922f618328c0c4b9097645fe3438582a2fb0df41cd5169a2d20d6a0cfc1b1033d45ee1e88474a2f30b6413351778f1e221a875c1d505391eee87587baa2eb1e2445851738bde1f5c465887ca2db162c8b6517191961ff28b6c5b322d909c618c8270a2df02040bf516d8a6212742f784cf110721f4434c8cb10d11e363c688830bdd1df62b5877c90a70bf4429516b8be611d2429c5990c66082420b8801110a214a8b4c81f22cf235c46a516587e215fa8b0c8bd0f7509c617682a904be0d6c8b08270a2c7232c40a5161902a232c410515f8aa61bfa8aec32d22b70cbc0ee51598946455e0b388610f9b22ac3e651558bf60f928a9c2dd13b944f6161913ca2a3125433d514f8c4219424f4c9eb0d1e27a28a6c6210c9d452e0ba82770fb2205e4598816a2931a0c30a414f836a053a8a3c301038506760d8819ca28b0e541f251438c4218528a0c33706760772635cc6918d60dea89fc5cb0afd44f616381c0a2771d64332513982ce44bc0fd513783d2076a89ac32d05bd44ce1bf800aa26307a40e05103a2061eea897c7cf225b22443fb512b87d6436e86d81fa82ab06d40aa512986fa002a893c4a3224b0fb4891c84710c1448643c88c29c6f0df41c08e36a23f22ac3d047538ec616f43a9511d8c4a185288dc7550dc90ed61bf83b4a2331d5488bc6250cc544563b18752a2271d942ce835b02ea2084888c8cb0fad443e3b4867106b6226444d88248efb059c3e7877d10920fba886c861117f22ac45f43bb800e0eea438c8d710e1224e449885591ae2152432c37f07751e0625188650d321e04452510b8fe2222e45d888a8eeb1fc43ba888b0c711efe44887bea1c343841f75109a1d207f23bcc7790005441e11181fc8ff7437c3e647858f0a1fea874c7f90eff000c3c0877e99fb0fbc86d81fc999718940e287710ede1db43b585ff0bee441c341871b0e3a43a433186dd0dbe1564166857f09d609fc2318ccb21de186c67e4ccb8c36332a883c6191a551e7e45e879ea20b145c0a05103917a217a423c8ab108d20b641688bb101143c63b8876d21e144061c08423073943fe869885ca1fb05ac009806c8f6322ec3d850fb82d6059287cc68f0d1a43de13290ed094543d643c8864a1e7224443150f18842192a877c4a504ce43b64328879102143ae45e880aa1d31dbc3b5837306ca1b7436f85190539439e0b58013020d1e5e45d8796a1cb224440750e387da4386001884721bf22ac3bc50dda1aa0e3a86dc7f921b321e442550d7880e0fb286ac84321a722ec41650d18ede1dac28a86dca19f013c06b80bca19b013c00547f591561fd2865c517097d432624082470ce1) (ReplayFast.packedGroup 6 0x24fc4d581090ee21dac3b68c030ede30043b08125102a04a409380e916222afc5fa80810dc614d436082ad0646348466d815b02b243e45dc86ed237e206e45c828f0f1e206a4d5c7710ed625bc1bc836d06ca002c027881523522afc4d58b1094ff1c0c1728bb893671dac3b889b293ff235c40c49b386da0d944d5c15905be2ee249fc37906e618140a947c9910a1f22458c053001522a63b8876b0466199244cc7710ed6187c331489585fe05d241ec68f23950ac61588ce88fbf1f7c43d483b8bde1eae3e288b310fd1e2e3c587aa8fbf235c3ef47fda38221aa3ebc61f0cc90e761be839c8a7f052c29f81748f5f22f4454478983d6070217ec4a121da098a158c2b11835091e3b8876d0ed6091c17e8c028ce715948de44818a4a1b7217ec6311651091e3b8876b048d0ac61e08d04848f18b43198b2684871e3c3d741918322335c3b5836d06ca34bc17082d9173506463b5824303221e244ab911c848706441b9836d04f906460e087d700ae1dac4ab876f17c21db45f1877117ba1d840c88bc10902090c59181b916aa0e643478d270ede1db430285ff0d5e1ad434084e08487090c31782fc83231f5c02b876b0eda2f8c3b88bdd056200b402189b3035e092424280d50f4e1e1c3fe819116aa06e4591862f048d06463b582b1008a286c02189b30ede2f843b68be30d1e0642158c7d70ed61dbc5f0876d17c617fc1bc836d05621a3c5aa81b902fa18241bc83770116022402780e485631f5c02b876f0ed62f843b68be30c1218141bc837706e619cc4d980e5009e205455380890b3a0bfc0dc8b5505622084077883a904306ac8a5481586f217fc1b6817c8ce71f5c2ff837906da030c33981b902fa022a339c76b0c0a0de41b98b55107606463b585ff06f20db40c880ef0ce506463b7876b17c2150c158876d17c60be43b88bdd090a09240d787d700ae1d842fb837906ca09dc40a87870f4e1f0c41080d1028e0d6c04681090322069457f483b82ae286a3ebc36d23760ddc3b5877117ba1db45f18d250c5e086459147898d0234643b5895719021a8c1ce8bd5098e33a2339c17d154d14fe3eb88cb0f8514ee3c588988953226c41e419381ee03c453840818ee21dbc3b6876b0ec218142ff8b8316fe2e042548b71090214fc29d8b7b01022c5c121862f0ce6225c3c4883b112a064c1e64895912a015c3b5893f13fe12a45b8860906f20ddc016803701ce26aa44ac76b0ee22dfc2548b7109021db45c18081162e18bc3b0824305fb19cc44a87870ffa091e17e820881031dac3b88b7f16de1db45c1808123a1064e1c284e881031dac3b78b81127e27fc15b81ad09522dc429f877116fe12045708247010201fc53f89ab049245bc3d487ab0f121e2c3e288251102064c0a4424795c21dac3b78b810eda2e0c458868f166e24fc4ff82b70ee22dfc2548b710a7e12045b786090bfe110c1c281b9079a2c4c420824716eb07943f7c78f0fdd22c63b5876f170224fc4ff82b716f61dc45bf84a916e214fc2408b6f0eda2e0c3b086090bfe34c4378862d116a2dd43c5883d15c20f34458838508852b863b5893f13fe12a45b8802d006e33644d5493f8ed61dc45bf876d17062dec5b791c71a6218b45ba8ae10a7624fc30285ff06f20dcc271815301d2002c03c8c3a95c31dac3b88b7f16de1db45bc8b829163015c3b5877116fe1dbc5c084a916e214fc2408761056e1bc4458878915c206b43d48a7f00f626ac12480d495c3015c3b5877116fe1dbc5c084a916e214fc3b68b830ec24724570862d135601fc5ba4b7b8d161dac3b88b7f0ede2e042548b710a7e2dbc3b68b830c1217fc692862f0c5a2c5c5ba8b7b0886015c03f8081135629fc8ed8ae096f71dac3b88b7f0eda2e0c5b7876f170212a45b88d250c5a2dd43178b170d1614ec29f84db16f6015c211807f01022df44d58a7f0cfe2b8435782b523b12dee3b58c810bfe0de41b68c37030205ac53f453b8ed612a449f839b0a752de658b862f1a4914ee3b58b790bfe18245b7876b0eda2e0c3b88b7f09522dc45bd8b750886015c3b78b811a4a18bc58b807f010226ac53f91db0a752dee316838719d512a65b7876b0ee22dfc3b68b8323a21dac3b88b7f16f62c4c254802d0eda2e0c302837906e6475c31791c5162d2dee254802d16de1dac30486050bfe0de41b9836d183e0f941ca8b791906055c4ff80f116f5473e008838e98bf01440054c1f895200b43048605183e0f92570c76d0ed62e0c2ce877116fe121412481af0ede2e043b0837915c114ee3b6876b170616743b88b7f090a09240d7876f17021d841bc868d0a762b8637888b10f121ea443f80d10bde063404691a915c1307e3b6876b17060e545bc85950ede2e0429d868d0ee22dfc254802d0c5e2c5c66c89ab090a06bc5b7876106f20ddc1b9836d03e206e40ee8b370d6a0be4119821918be307c0408a7f01fa46a48b9818d15c12dee0be8a7e832704243b6876b17061d842fb837906ca167417f85ef06b6064c0d08ae089532dbc3b5876f17021dc45bf876d170624fc30486050bfe475c317862d162e2dd48ee91d523a610e4221805100ae01fc04089ab14fe06bc124859d05fe45bc3d387870fae05d48e784e10a6a2dec254800aa3bb1dac3b88b7f0eda2e0c3178b170ede2e048edc2b505622c4c0dc8b36a3ab)) (q (ReplayFast.packedGroup 6 0x6ac44a482185ee2082448c2bb232d22361c19180911306ac88948858a7a26e243cc53d16f920fe3b28b26907b1d9c41e482b857643aa378c7670de11bbe3b386ee82eb06ac0ba474f8ec61d3a3a8c7630ea11d363b1874c819f06bc06746ed8ece1bb2397c7650e5d03560d780d481a306bc068414b835a052a0a3c1ad028d05260d681488e631d9439847358eca1cd2396c7650e591cce3b287328cdf1da433748079056201a40ec885107d1f8644287e08f0720743c14813903a204a3e9c81d0fa51ee640e87b88f3b20743ce47d190f21f423dbc8790f6d1e6e43c879a90b3226c42c485191362142402c89b10091ffe44d87fe90e722cc439486b916621aa427c8cb109d21de46b8876910f224445147cf91221f3a3dac8910f692206455888c8f3322ac3cc4795917a1e5243fc8bb11411876444861c8bdf221c2f7487d910217ba43dc87f0bdd209e43e85ee904b21ec2f7435b904e0d6a3b9c82506b5000e3b980028f071e0c00147778eee000a65ec37d2199034e0d780d2832b06a40ca4b718b8e2dc259bc76d166d32263b7915e96f306dc5bc4b67836e2d9a570c38115c12bfe17c8afe935706bc4d54c838ed24732632c37d23110f762a683dc989306cc8d64c3b836246aa60fc48f2315039e0db80e681c306dc07040e5836e03921ccc37d0731038e0db80e282f706cc0bd4179836605e21fec38107f906960d881a4834306c40d044bb870612ea25cc383097112de1c184b698071da4864439786fa0e5a1dcc37f07710ede1bf83b6897b0e0c25e44bf870612fa1fcc38107f110061c0840082af06d40ab4151836a05420a9c1b502a50fee1c083fa87ff0e041ff4c018c4643c23a4c76d0e911c063b787008dff1dbc37f46fd8ede1bf237dc76f0df51be63b786f8834706c40d1475f8ed61d7a3a3c76d0e8d1d163b687448e871db43a147418eda1d0255fc1b5157d2ff62d291a08fd322cc3f44bfb84ce203c0fd482986b617bc8bb8828903f207c1ad4bf586b620ac4144bef84ce2f9e0fe880fa25a203a5f2c47110c92f8602780d7010d200e46b8802970709fc13344818dbe0a6c240484ba242212a3bdc77b00052af63b6876b15792e065c08b9b0eda1dac5c140a1818a02825eec2cd21dd1e8e43c87a297ab186c68248c1912223025e0cd051a5613d468c4bbb8bfe17dc2c14bb98ee21db40408bfb0e0e2ec25dbcd0d174715ac1f74ba18e1e44342524b9b8e161c245494b8397022f9c3838be497031db43b58b9f17461c145d04b1f8e0a2c7a592cb1b0e0e2c925bfc095012e2b323d0c1850042028c00190df0f412df60d580f10566052a5bdc0370482016c29a469f8d3e18525bcc25501c50f862e7852287bf0f7c30183e096e3121c8c24b6f891e168430646718ed219c25b3c49701c52cde35585a90e892cbe3b682c50d4e1bf20c0c1b303012ca612a8218964f0bfc3994abf825e0af455f4b238a8e1734244860c962f187c33547df835211dc04e85ef0fbe0652589c1af00ba166c0ba4b1183560bec02d817495ff1d942ca86910e691fee00187fb02c11eae15b85430bde1eac0a34ae180a20fea55fc54b02a52af6341871c95271db43b5836d06ca335c16f82d7177529fe34290d09463108c0288084937303c42cb853e856b0ad40f249b3913a1eb644287ac9357092424280d0919318942c148958b3a2254464873492df145c09d493f86fe0f4c1cc48c991a21f7644287dc915b19f430a47c58f8a2af4549815f149d1f163e28af502b62eda411c395088520661bf80e90d02432a40ac2dd05ae337a3f1c21b0cd11e3e3c787e28f8b05740ac8b0e86f30b740fd417f8ee21dac33140818ee21dac2ff837906da02043e2817f157d1fae1e980488f8b0204640816b186d1e460d6859d01de22523c3c1e10f8e1d8644d87ea8a7f06b429f417d8d6e0a82040c76b0ee2020458885ff06f20db40be89b3157d1b063b7876d09b61a04356419386b60524411812591661f12040c1930ee21dac4b7837306ca020409282a1048f04c400541258102091c2fb837906ca0a6c0d040818102064c3b5877112de0494005413390460d6a092c76b0ede1dc460085f706f20d9409286c117ea04cc0d0419386f2013c8d441258bee0de41b281a10212091c0e2876b0ede1dc4600812514620adc2a1876d18061d842ff837906da0d940c9817d0d162afc376859d05fe22b445787910f0e2064464828f0e620c6453f42478ee21dac4b7876f180226ac123800b102a2c44098813301022fd437186c11982336c66591bf1a720b6c5dc48158ed61dc44d5896f048e002c0928a3103261a2c3b78c01056e150c3b088150f0e22bc37848158eda1dac3b88c0306da26ac4b78247001617fc1bc817d157e0bfc2ce81251462064c34580e90ec217dc464873102b61c0c2c08bfc848f1dc43b6876b06f20ddc1b2804f127e08dc8d48b2f1622024c4dc807300e206443298247102a32f20c9c76d0ed61dc4601876f180218142ff837906e60db4074827d09c605f45b38bef03261a3c64449ab824a326c3b5877114621dc43b585f706f20dcc1b281a1053a2c440868080927f1db43b58771180617fc2fb836d06ca013c0288c4919960b942c18c6517721c245fe48158ee21dac1bb8365011a088c11b8b2e8a6b06b40a580d502531f1445987a8824b) (ReplayFast.packedGroup 6 0x27410f862b03f21fe43f887f70f36436444590e50c2e482c83b8d171a321c6420291f90cf6409c6e8922903d244ec1bd922f081a003490b83ed07d618dc23d80c5019216d422988930ce148be72a8211038648b6134922b85ae099289dc625046244ea914c719037e07040ec81db061208c415c837aa44f43a40fc409d8c320272912cd1504b60e64911c4910cf54886291813a9dff131477f51df881a101c70c438b871620bc42383eb088a477c43242718006434c8ff409d8c5609c404e521f9d3a0f046aa521d89160eda35ec01d0d7945a68b48750a437211c1f6520d83fe06fc0e19207858207c28f4c62508e20edc43286670cd6151c8a884950eae0f9412d825d0a4e011c09680bea2f713ac4324d15a2a2096c12b81be843f18ac30b821f1a2a09c483b4d15843e211630c91e88f5f005c8e088ca8dd709e40e046cb89f2481a31ad1ad044b1fe44088cd8843f086c315821f241a07640f382711d92189423886ca843f086c315821f044a45ec90681d903ba079c0f481eb04fe09c482a8d171a3234546e88625196a101c854863507d61114365c3b722a2199a31ac011080e1894315884510861ebc869888b22ee47fc1de83c5076e0ee422d84eb0cf619943a587590d960dec34686eb05d6443c31a5219802e132c8ff438b87160ef41dc91df89d6477a90bc20700d54856250920f877a13ac1dc517b811a0dfc315920d03b2079c0f481eb04e2345c68c8dd10c4a47e433d80e50cce1994813844508da1d641bd920f22f60fac909c84d0f0a2124908d0e519b145ee68c8d1707ce100c20683991caa45ec10885ab0115483e2228d191a2e02341f3839d0736100c8bd83eb230a210c72a879722e7081c8b9520d8c56482e30c809d1fcd4826201839ca397472c4264b8397060772903c28b16f9481616b8beea4070e4c26084bca403004400d8778a3ff101c1c951eb8ef2477442391ea905b20b413251fd84ce47ee872877aa3f3116c8e351f78e461c6c1838748a3eb0c343a4493f8516099a202c93f07a6100c202480f83f6203c13242a587a60ee2151c2a506be0a8a8f9c559097a13048f8d1c1072547be3fc883321b247b61c791eb9a420faa2bbc4950a9a0f6a2b8c5710aee18328f4c6171fa5479e30c8fc4a3cb18647f351e389b60e728f0c687097d477e250886110ba211c86983eb1a420e2a8eed1c1071d476e00d800f0ef547663cd806ca3af0fbc89184a2a3ab189466d51d3803239fa3d1c7a30ff1474643184a0a39f21941dc8445077a473686e83eaa3971e140fc51c9856e20a28e3c3cf076d47163f0835a8d7f1afc34b51c1a1a6000a8dfc0130efd46ee11181f8a35b43d486c856707da128c8c4c40309820e72898c1df037d444e0f581ba99ab1fe40fc4cd18f1207ac13d81d903b60cd41bd4b7d828a003c00d89b7823e1efc3bd485f80321dfa39dc77f1022098a374c783109a0faa35ec00f0f051a5615d82a089df14ec338444d8cfe189439187210eb21cec1bd444984f244c2205c26f04c509c630b8271202a185c681856705ae34e436484ef09f213c413388bd17de20443e890d902ce2df41f642718e32189465a86bd2312080c10289b72226462c22283b722a2199c331821b04661d2c459886110ba219c20587f510fe09fc35f81fd03b607ac6d2903319a2335475280190ace1e0c1f6800f0c6609c434a440b90be21843d787f50d9607f43b3903319a23a9437486eb089211342b382d307da102c41451ab890a443a388c7110c2946a6889918aa32f1d5c33151898d7a1c643129113231611141db91510cce086c0fc87f921ea22ca4dbc6bd1a711c6611581e703b11af635b84eb0d9213e435e8865088a1c6445e8f6c936321fc4044719a312081c275886508e2116c22283b90c4a465c45e856707de33f4424821b0f9e07740ec81670522079c0f58ea51912039433d80930cca26dc38c89b0a32f21942368471088a0ee465a83e705ae159c1f7884921e6128c260903319a6335c262900722f64614716518989d62194222918903f61fe486c918b8ace0fba8c4c4eb10ca11148c488610ace43c28c4ccb505ae159c251903309923c328c2c43307394606007877ea2ef101c8e75173801a0314035516f891645ba202c405076d45be12d867a9197101c26388caa2bf09fc0ee514b89d644b62228864a243159c1db83b9088a13ac1f79113a24622ca87cd125116543c642383eea1d7006c3bf50df8f361fe2868c23303b1432e23883b6a1930c443a44d398ace22cc16b886121de1fd413f8d3183fa086c0ee4d21877a33ae22283b68e7319fc39c872099bf0064062800d0ef21e640354cdb86fa465266cc2d7199709940fd8cc184d232de0ff81c2996b18941bf919496fb102c3efc3270fbd2dee3c688de964f089c40287729197005c1c947bb840e103431c4405888a0faa04ec09d1f6d0a162508283a1fe0e4a04ec6171fe2232c65b8cb505ae159c45990ef10c20a1414187cd0fea211c0b3816503f607f41f783ed05f6080c2e0809d080a2fd442d845281ff1a4413240f5800203fc07a82630f76047a4dcc40d07d5235e333866d0c6d232e30b8fd309d61b2443284451f6e22f62b382d707de099c45dc813109922ce2b384a4915719bc29d887c914716842c048a1835645ca44dc48316f51eae0d687aa912b))) (q (q (ReplayFast.packedGroup 6 0x204256821902aa01445e0860f0ee21dac3328c3724ea34bc1c086090c0a0d94170817f03221c142fb83db07e60ac40f5927f001649840ed43f3971a18b45c2417f82aa2f0430787710ed6199461b817f08d649d469786090c0a2dc421183db164a0ac45c98b8a810305545e0860f0ee21dac3328c3702fe11ac93a8d2f0c1218140ff83f324fa0f6c1588bbf177a2dc43b6862f178e0202256cbc10c1e1dc43b58665043605540bf846b24ea34bc1b6836503ee1fc43fb888b118212b42018b710c720b845908705163512b65e0860f02aa34bc3b8836d06ca064458f85590e1a0b8458c8b1c87e705545e0860f0ee21dac3328c3702fe49d41c086090c0a17fc93e81c307c60e648be83f30d46002c25684e28edb181430481551782183c3b8876b0cca30dc93a83db0fae1db42ff8443164a0ac493b8b90964b49f40f5807f009517de0aa8bc10c1e34bc2ff85f7164a0e7458f84ab0b012c960aa8bc10c1e05fc23592751a5e1f5c3b6837706da0d945b8842304320b845924bdb8ab22c7a5ead29d16192f360ad8a90978305545ddc3811773189c30a4bb7906622925c1c81304c912060f581da82ab12040aa8d2e9703081c0fc4ac78b860cac8d14ac586561d4253fd1db0f7e047251ac4c5050928ae8b387508edf2a8c57e8159172d1b0651a8ac702ba2b12240c4810eda1dac2ff85f706da0d94942868705be15fc38f46bb84362e0a0c8d29303211a4e007801b236d127e1f78445180221921b9c8bf0fea07ec319870c82ab1c0c24087d71a4a1a4c222886509d62edc5dc8b8108064a4c1ce84c124f2055468c82dd093e21843fa88bf0d81055624083b707a6306c43284eb0ede18141bb837306da0d9453f91b5190234ac64c81551936051435d8a2a97032edc68683ed109a1e1442488c1176e1c0c2ff85f70b062e025dccbb70fae349468687030c1217fc2fb836d06ca10e4674840705ca160c16e8b96976f15ac6864693976e343438185ff0bee212442688c10f0a1a4c2be8d190aca2e0616e86c18fae3494381836d06ca1c340fd862f05c22ee2349c84d0f0a210c43f87d71a4a12043b7876d14fe34ac5c086c10d26349c3938a930d722fa25c0c7d71a4a34343b8876f0eda18242ff843919d2101c0c886b917be2f6c383862f03f51a4e2408a7f1a561f5c692876f0eda1b04693872715261ae43618bf70d260ecc260917c89032f5424048a985ba07f2240c6090bee2e0423a8cb9046622a49348481178122a630485f708ea22a43128d2f1a1a08cc3eb8d25088a0b748958403080e33a43048605073249a41f14b8199722f3488b8d2f177649dc5c04bcd9a0a34343b8876b089619a41198c5a9783182430283e30fae349468685ff087233a41588bcc890334140ff927d1836007c304860507c6070c2ff917d2546130468c8c8109c6003c35187830902219c5e084a0a5470dcc1b686c104f94a864198390a53f1a0c9424bc78e0a2f1a94ecbb502b22aea94dc517097d4a662b582dd19f94986302837324c14a5e2b384a2a52b439413150dba1b60fb255ed275157912063b7876b0c0a17dc24051bd8ad246f25cdc8810c6d2c7e38187d70eda0ddc1b6836507fe01441728219164a2e6c58f5293810218b4549529180a603023d1c7a301454a3e5758adb02262772946c70515e92c663168b18a517014421183fca51308cc9344bbf8ee21db45df4bcd880e2ef25dfc6310c662f325dec7710eda2ef43178bbea50f1a1c942c37f22394a0e35b874ea5031a0c293527f83d60132600c4eb09491f5e60087d71a19326e60d8c9b16fa320293ec1eb037d49ee1c790d30fe122661c186850c291f5e30f87710eda193432581ff08061f5c10d81f90ff243641f58445113149e62ff85f7094e15f28e5d1cb07d549de1b6836505c9335e30f861497272e6c3b6876b17261c145c848dd91ba19ba61bc7710ed60ddc1b2823708d6198a600c62324ee300455ec36d06ca341469786171a560b7c55e4c018c461dc43b6864b24ee300431187d704361dc43b584291a0a30dc331846b002a316c0128cd705b24422600cc0119d149de31192758ee21dac2318662a4e723043fb52718c460e0430a526f898a127a936c131034149ae69b882691bb14ec46e526983d60762933c62123294996311805108520ff2931c2d917f51f5e3b8876b0fad49860938152a4bf188c1fe525d857e1bfa070c0e301c20964026525b8b3e160a92cc30f0431495e19d81a2a4ab01141638156a4a7093c0735251803a36f2927c21b22bd49360df81c103fe09a44074c99993632641bd524b8a96055a924cd372305491e774800f1b1149163fa9200a487101c1c983ed0982156425e5241a1d207ea91fc16b00da48f63cc8778a477076c10d827f17dd460600d9180a26307fc898523984a6086291bc625246b1a1c30a409da4160272919c445236948c631283832329482e31291e98d0e0e0c30a41638ef61f3c0b144058342030210fc30904960dea04ec405043e027431586b70c2e482c83b905503d6101c6e8801123d23b24917c01923d547a611991e898671c8c38e85a323e9087e04e821f0c56482c0ed827f240a409a202c40503fe081c0df922f038530c66198c3106f548be160862b244a027410f920b1a2e346438c913b06f6409c917880d0fea48a616b81fc880b) (ReplayFast.packedGroup 6 0x9245465335836e06c44cc824915dd0d26300836b0e061d1c5e6932d0bf20d8c3af86b7266a0d22547c1b103662bc40ad8a8e979b06c40d98bcca66b06dc0d9933302b60c9c4c38a5b090a195c5465333836e06c44cc848508f62bbc32a8ae6a65b06c40d981b5138a056c4ee4349868a0d0c1a485630abe06c40d381b30c160dd42a1878d116e227433d86ed0e4e19bc577815b15190b5638185f906c62dec3af86b70c020dac3a381b70362069c3058375036a19ec99882d515da26bc5da8a0917662ec43b282ff056e150c1248485265a090c3e58bf50316061c997c9ab02d6051a16ac1b70362069c16882d5264a05645858b0d13464cbc5845331836e069c0d981b515162aec55c899113a22adc16882d5265f1d9415b8543049212145fa932d9172227c37687270cdd4cae55c815916154ca60ac859d16194c960d881b3036a279c0ac89d096f718041b587030e8e06dc0d881b30c160dd43e2931f263a26bc5bd8249264d2dee0d98a8b0c020dac3818747176a167417f81b115da170c1958763034e182c1ba8b7b17ea238488a86b7264a4c9e33d8bb0a64b069c0da8a09036e26bc3038371090a20a42a186ff17652dee0d88aed0b860cac0da8a09036e26bc3b1860706e2069c15582b7055e2dac5d98b4126462ec424286ff26261adc36a8ba7222a2eb42988b7aa647182c1ba867aa643034c3c58772a38b043415591c503294c7e0d881b30e161c1c5ea531d836206cc3828bcd979a2bca682c7550dbe341488d47398b421ce298dc3b710ca0ef427592bea1e343c443052ada6164ab251ec1ab035e06a44bf804114794c662e28524a62f0b0c98ac55102ad4c4e16286a90e01137626e84df03ed4c4621083fea61f00ac3c1530d853634aa985c3b909122192984c6830c421c8a3d1c7a303f9455e969856922ad4c1e1ff848708014c16310867f0e6e1c82981c207081a436a5efc21525aa10d43278bdf0ca1470e1c191c2a60321341f7479f8f3e040a97fd0f325ed4bf62eb875ea4f316848be848f24f14bee30786ad058a1aca8fbc62923ed4be61e8917ca5ef131c25152f58a2a2192979c62708014436251910d0e194bc63eb85c707fd4bbe305860108724bb60db81b3010949be26290ff24dd4bae30c8c8ea5d313ac09d52e7836e06c405d52e5836e06c4971c46501754b861de804892df06c40da80e912dd33ee659861b19f54b7e0928132a5bb0dac1b182e4a5b70bfc39852a1a5422042130c0ef04c102be24680aea5b30b0415c81daa5af183c184830d0ca100c63db88330efe04140188390a5ab08540e152d38ad21292968c047009a125c5bc52cf85720702296c249090a19c2094c2b70a86052409480d28a5314b42f98528a59b0e0c1bf83810b9a11d43018522a33f0aec8cf52cb856e1bb2964c5d703494b1e2b484a2a58b15342a283b8a587143c43252c1842608340c8420b841608440c852bf894243fe87f8390966f0c3459b52bd8616020a93bc05308ca0ff21cdc37f076649dc1cc85a707354aee43286670cd2189440a521da2a2487433d52b9876e21942a383e4a56f18a48a452b58c4e4ace23583fca5630a540ee52af89ee12825b3c1eb24fa49a438c81c1046202045b382bd03b52d9e0238b6724fd4ab61f283b8a5570cfc2eb81a2a2ab123c8aa8442a553444c15c8480815f093c05780e2a54f154c2a7839aa54b1c7c391867f0e914a8e2e9929386721d7a942c6630cd6094433d52798b8a07dc2a38545073549de1b285cd073615140fb5275873a0ffc1cc854d0b8e167c24481f6a4c30edc432836d8b8a0db292fc49301cd478615e829ca383174492b51b7a4d61cc28d1c5af030146663dc8106a31f16ac0c0518d83860b040df516f83de06fa895c1ef0381445e3e9884c9a5f07ac2204d2b84660772693d0150782401a692c5a703ed11060df8309038110f622085fd0879346601f81569a1b1b7c3728d058a921c02674c145007933462bd91e086db151c1b64cb9a4ba1b3c30a4c9b883e0f440fb4137866e04dc2e881a4993317542eb866a9903094c181819098b715ac3874c3789960e4260dc7b910cd300624a83e297ef303c5f4c1b7036a07ac0234bdf861a190c59b839c97b717440cf4bc78b9a07da5e0c7550db92efe332866b22de07625dec57b07fd2e4e20383ea971b013c06b8be1010a2e16187919a96e3014c5b7c62907fd2c9615f87009647152437f4b2181d2146434284ba963f0b243804b1d81de14dc0a34b198b3a34dc16e8732902b173c40a4abd817e2a4e2e88137066e068240ac3390db61d7a3ebc42124bd1e7e01780688ee30c4432487468edb155c16581568ed7097407346a18aae152c371462d8aae054a306c52110c918262ab87008c0b1a8418686150c4a1d1a2ffc57b0d0e0ffc00284bc8bef10d41cc45718b42169c25e44ad8112021412a80e4889b189c028842707f9028e010879f22c2028c8a58122843f0a4c0ed40818102087a1f9c08119a10dee040844c86ef02042b8436d81022dba1b2c08116450ba6040918c85cf02048c742b1810246620fbc0810c190646040837a82ab0b9c1ae82e88103055404086290e062af20bfd1c10721020640a87d71a4a2f0430787710ed6199410d8d2f02aa02040fb87f10fee222c460817f152618e4386840317b505fe1bb836d0fae)) (q (ReplayFast.packedGroup 6 0xb543038371036206d45628a8f1572133c539813f021a328c603c7550dfd2b160db81b302b6261c24282490ed216e499681a70a862b140d9836b0c02163c54887470e2606cc482836b0c02163c2c58a91150e2dee34f8748958b1e3444e8670868b06dc0d982b502b6261c99682d503620d14195818b030e0c9c19187c514b629cc32b8ab9151a2a3c2428129005e00d4019877f14a21f940ea81d319861d54696434386560c9c3e2865716590ad615a860b06ea0d0c9934abb973e196459645638b862b121a1c1b5056a28241a18bb30a860adc2b181b3151606dc4d781b115da069c12484851576063c17b82fb02da05c45a08b1b0a6a2b0e01a81b916292aee0da8a09036e26bc0d88aed0316061c193832302522cb45b589ab805a00d48cf8b14831f063c242824910520d6c0b781730f5a1f244d58185028d063e124818e90f309242a182b705fe21e40c7c18f031a06241ad87ad0f924cba43cc2ff0b3a12141248543056e20a42f7818b030e090c4d5816b0f550d0e2b182b5036a28240d981b7135e06c457682d50c0e2b0c1a182b305560abc58a8b6b16824c8c55c8bb10f8a12142e18b1f036a28240d98a8b03622bb40d3868b0d521a9c5d3929d0b2e14f48db4563856a182c1ba8769264d0d0e15a8b0b15860d0c0da8a0903662a2c0db89af03622bb416a860706e2069c1ad91830f9234dc55d8b15006a21e45d385630e012aee15a8b0b15860d0c0db89af05aa4c8c55d848517612c2e0d88aed03660cac19187c515722daa561c1b3056a2a2c0d88aed06d6180417b82ff16824cdc94e4abb836a28240d98a8b03622bb430381a706b6460c3e48d37163e158c5d385970a7a03c44148189028d18be3e487ad0a8246aa2b1c68b0d4a4a742ce8730868706dc4d7824926462ec215ac2d5036e06c40d381b3264a158c0ac82f113460ad42ed85e70bc214f429b854316062c1c5858343099e1f143d488730c5e2fd2439c60703620acc1578ac315b21aa458f47a98c0e0dc40d888e111a61d3c35b86fd0d161a9496f44cf8c0e0dc436886fe868706c40d98319063e2b7c55c87c4856b06c42b18159036e268c178932505aa069c0d98343158600d412282b3099e1f1455d8b090ed21214439831915be2ae45858b7b01aa1ea43f482b496f70acc122803502d6052c3e38761056921ce1598245006a0d6c43987ad16f52aee0db81b11346069c32a8657160202fc566847b16fe0c6c6039320899f4c9415981b7036205644d18245006a0bc40d38763063e21cc5fa835b02d623843d680d50bba1d421a1c1b10ac605640db89a3264a0b540d381b306d6180455d84cf06860aac15b82af15be2c2c56c93231612121455c87c525c61adc36a8b070b7a1d3c46f878d26524cde3538748a5c7181c1b886fe9573181c1b886d30dfd133e2b1815903620b540d984cf06360c6418f8acd15be1f140ea8ab91a5b0dc41b1829e95731d5469644cf8ac605640db81b11346133c317c2491571133e2b18159157606c417882d50c0e069c5fa88d3099e2b643178b0b163e1a2c353932925bf1cc4586462f8ac605640d884cf15b24c940db89a3034e2aec1788133024a0d6c3d691ab26462c243ee8bf510de234c1b586010c5e1d2434586ab1606165c58944cf834e158c0ac8abb05e204cc092932501de133c0a54b1381e2052c58984d3005e00cc8ee462f8ac60bc40ac82d5036206cc9948b0d107e1cc4347862f15b206e436051ab806e120c5d6c14b16f705ac06a4abb83621da455cd3231611133e0d8856302b2182c1ba84cf0ed219ec58444cf8ac606c40ac9325036e268c01780330f06219c01b8af9005a03bc1788607034e06cc3058bf502660d6c43781250fba051c589876f099e451458144cf962606dc0d8860b0c02165c588817500ae337c221843f18820e1402992e3099e31d427b84a49513205c13b4873806a091496f814a8ac718041b581b30ac62aec3a387490cfe243c43987130c2921d601683e290e706cc2b18abb0c020dac3a387490cfe1894391472b8d721d3a2b1c1b10366291c18e932505e6158c55c82b7036606dc4c881a70c160dd433d8ab7049246aa2b1c2f30eca06c40d98a47063a06dc4c8932505aa181c1b881a70c160dd42b187c50cf61bfc3808ab70d6e1a2c124874d11b2238469b8bf50e620abc2ca8a6d0ddb1aa455645638e4a181c2fc837106c6158c3af86fd0c4a19fc3904563836206cc523932505aa06d436986d114f604fc086875519450b562fc83630e062dec3af82d50da61b442b182dd036206d4300836b0e061d1c0db81a70366182c1ba8aed135e2ed45458a09175a2dac3b2859d05fe14dc2df82ab064619ec5d88249090a20a22b1c7030bf20d8c3af86b70c020dac3a381b1034e06d42af85690ac60d249968bcd0eca1bb40ad9333251e2bac29b887b09ff21cc27f46ed8eca06c40da813f036e069c0d98a3b130e29cc544810d05560c8c29b84ff193a21d4438872b0f96207c41280cd02910d260d881b30dd90b565bd860106d61c0c3a381b103660b541a486ed82be05743848a4c86931c0c2fc83630ebe1adc0db81b3151e0d24376933302b6261c242847b151a195454246eda65a150c15b860106d61c0c3a38bcd0eca158c2af81b7034e06cc30583750f1a22dc33d86ed0e5220a499a815b130e) (q (ReplayFast.packedGroup 6 0x51c0b681b7135e06c457682b50c56069c0d98241047a2c6c5968ac30c8e195c5ea8b970f8a167439a847f0b8649aa29ac60706e21c0415a894322210d560a3816d036e26bc0da8a0903622bb415a862b034e06cc1aa82ab056e0abc5398adb16822ae43e285c30a6a1a9c3548bd5174e167429e80f10e6a2254468805b00ba1e3458d876f090a191c5d84535836a282415b8adb055629cc3038b24828f06d450486070d16051c15582b714e62c9456d4147856a0dac300868b0fb62ed43a28621036a28244a18607028e03c45d3923509c5051e0db89af0d1e2c6c120816d036a28240d381470bce17842a18b1115b61f74585835a828f06dc4d7868f1636016c12081b51412181c0d881b30c16226c5c581470bc6166c2cb85350ede2e9c3ecc02d2289051e0db89af036a28243478b1b00b60904345816d03622bb430381a7162214fc3ec87dd006a049458a8147163e061c56d876706b51f6e43c8adb0d1a2e9c0da8a09056e1f6c0db89af0d1e2c6c02d82410d1605b415a862b0c0e1804274839504122e2c317880090f31a2c30383710e011f6e345860706e22e5c94e81b7135e11fc3478b1b00b6090434586070c021a345d384e9070a214a347c68b036e26bc303837115862f543c88245162a1c0456d868f03722d023c8cac317aa06dc4d781b115da0ad443c8bb10c8e2e5c23f805d0f221e2c0688093012a2aea3c8c1b7135e0ad45618bd510f22ec43238b9700ba06d4504837106d61f6c3c8827d168121e63b281b7135e06d450481b115da181c1b881a710f24a763808ada958705b40db89af036a282415a86450c922ec45cb805d0b362b0c3ed8175251a03bc5a0528d86e20dac13e4ac3836e26bc2428249056a18ac0b8c53b0cdd05b615a834b069a0bec0b882f702da0bfc58d8b41176a19145d88ac3036e26bc24281b51412181c29a853d0a862e9c9898ada95872c6c5a081b7135e06d45618a08a39321ac26951b78e6a11fc9354c79836606dc4c88a8b056a09041248a570c8a2ada3a4c6432639032e8db932d056a4c14345862b036e06c40d381b3120a261c51d910f0b721f143b191c90d4a1a9c5438a630b1614f415780f7191a15ac2b48c7909a2188c3a4886f10d230943e588270196052a8e4c1b1036628ec19585b9179a4c742c791c90e5946de15a93050d1618ac0d881b302ba057c480910f0f8a1c2c2db831f236e2934179872f239328ac46351b7836206d40d989bb0d4a1a9c5218a3922c703dc6464b09836206cc15a9305121e443c3e28a47063a4c9434581a705a24c7c16d86a50d4e2ab453682af01ee460c8b18274956f06c40d98ab702b22c22888cbb325c5443e2fc83630ebe2ece30f88ac95b72b6c5d94bd5836206cc5ea4d2d8c0e0dc41b5860101e203bc13e84e31679342e0ac8a6c95b706c40d9932a94e706c40d98b6b15b6056c5394cc380a20ffa651c7550e452eb63108710961f1a1428a84be958b092433748ab8492121445548898a864722411c6230e93014421483fe8e27182c300838106fa10e234fc05308d64b9a302c1b7036601440414345868a1c243838b0e868b4a3457642d5843602e215ac60706e206dc0d881a703660dac30081b505aa0ad41a2815f02ba26ec4bf932314921da424286050d3e1f14661831f0e8e1d4452688d922ce163c1798d37104a1cc42a1868b0e02292a34fc60503660ad41a2815f036e06c40ae897f2646292424287691202069c1b58601104614b444e878d0b1e162c5268a430e8e1d24389869e904706cc0d881b5137614dc2a18a45099e292a302c1b3056a0d140ae815f036224041b5860110460bcc1768a4d147218143a44823868a0ad40af815d036206cc2db87c50b6a29043308a37063606d44dd85b3148a133c52582b7036e25fc9918a49090a09240d3910e868b06dc0d8860b06ea0d144cc8ca326460ad49968823151e150c0d381b103660d1451d859111122b143e285b717592b1630583750cf606c41a28889056a4cb44118a8f0a8606cc51d8591034e2b145d6c78d113a2bbc99a867095d71f2c1218bac958b0ad40d88345123217e41b185b30ac216d45758ae70cb62c4c562875f16f71b5c30a4ac58eaa2b12589c4631a152b1630385f906d61804291852b0d0e03a43908b7b0979208e44481b1068a0ad40d98d2d10462b142d985b715d6133c3e2488983620d1430583750ed22c4a411c1b1068a06cc51d82b5265a181c1b8853d0a6e15045748aeb15c6133c3e29323266a208c37f870126261b543528ad115b62f3417c80ef055e0c944444823836206dc4cc81b31476182c300805700ba208c5724d2d836206dc4cc860b06ea328e2428b12958b0ad40d881b3068a28ec2c881a70c160dd43c688270bde2344888886904861f2c5628b138cf62bba562c2b5036206cc1a28a3b0b2206dc4cc932d05aa181c1b88249158a1a2c3804ac5836206dc4cc81b314760dac30092db15e61d2435286a715d22b4415782f723562c4a1a2c1b703660ad40ad898726462a3424281b1158a1f143b183450b724cb416a860706e2069c1b586010ea2237c6618747179a163c3c68543151e328c3804cc386d6180431292a499471a2c46c8d3711be069c0d9858f0e621e3417c853d14c61aa45434ac583660ad40ad860b06ea2b1433d8a8c958b06cc15a815b265a) (ReplayFast.packedGroup 6 0x3440948a47036e26440498a5f012a2aa433087c50ec60b3c0c6818515160c740da89d10c0e0dc40d38189031e2b6c1a1881f0266459c092874f02921adc29e86fd0d4a2ab20c7c543056e064a0c4c2cf0366051c0d88a47036e2644094818d01a22a2c18e81b513a2243c15a81a7006a294c0c48adb0ece0adc40f813322ce45d40c786210ea21c443e242cf8366051c0d88a4701a22a2c18e81b513a2243c15a81a706d61804167412981a206cc0a38a8b0362291c18e81b513a2243c15a81a706d6180409482cf8e060b443a2868b221e1f143b18b0915b6150c15b813322ea1bc2094c1b3028e2a2c16781b50366051c4e880d1036e2644094803514a6062456d82b70ece2a2c0d88a47063a243c15a81a706b604cc3f09175031e188438882b50366051c54581b1148e0c740da89d106e2069c1b187c52612170c0ca91c502120d120c7c1b50366051c4e88a5303122b6c15b854306d618043a2868b0de106260da81b3028e274415a8607163e4c1435386a514da458c556412981a2063c0d98147151606c4523831d036e264415a860706e2069c06987ad031204a456d86fd06862cbc9828a6d18120bb41ad4129836606dc0a38991031e06c452381b513a20dc41b18129021204341a2c2a114f506260d981b7028e26440c780d30f4a459c3d68a8b0362291c18e81b513a21adc1a28adb02520434087818914f62acc3a786db0f890d1606881b3028e2a2c0d88a47063a243c15a81a706860d141ad82ef05da295c536863f02e61b3430a43458366051c48782b503621d8c6048bad0f890d0e0da81b3028e274415582af14f629b455c817281a3063c0d98147151606c4523831d036e26445ea83430bb216642ca876f155a0d1406887c50e3e0d5426780d30f4a0ecc8b39282899f06d40d989d1036e264401b8033005e2a648ee8451872a33d21d9c3450366051c5458bd505e61d940d88a47063a06d44e882b50c56181c1b881a70f4e1eb469b835b0e5e0adc34586fd15b50d560a381b30362291c0db8991012a2aa40498a5f01a21f141a2818f15160ad431586590ac6237455b40d1836606c40a38a47036e26440688aa906aa024c3308a5e86ab051c0d980d115522f541a18595155a06c42cc876f0bb22a2c1798765031e291c18e81b513a206dc4c881a7238a29ec55c8adb056e1dcc1ad878b0fc2034c0ca802d006e043c54c8ab307660f72068c1b3028e2f541a18595155a06c42cc876f0bb22a2c1798765031e291c18e81b513a206dc4c881a7012a471453d8ab915b60adc3b9878b10b2034c068802d006e015c54c8c1f07ba0f9c1cf8450868b06cc0a382dd15150d0e0d9814715162f541798765031e06c4523831d036a27440db8991034e0d0c38387c503162aa404a85c1238a222453d8ab915b5062e38185f906c606c40d98bd5028e2a2c38387c50ebe1adc487860706e2062c32d88ad0e024cc21a1c1b3028e2a2c1798765031e06c4523831d036a274415a862b0c0e0dc40d38733118e2344469916717ea0aac15b82af14f62b6c5368ab90f8a170c3a7878d0d6e14f437686fc831f06cc0a38a8b0362291c18e81b513a206dc4c8890f056a18ac30381a70bd6178c23f848508f61dbc55b8aa90c8e18f43218bd514b2062c39988d317ea0aac15b8a7b19722b6a0c5c1b103661c1c0b6c6550f89051e0a3818b031e0b4c0b6418f836e06c40a3815913460ad40d987690eca2adc58686430c8a2bf4045805d1809062e0db81b1028e05644d1823d04922b3455b8657036e06c40a381591346092455b82b503660904360864517aa1c7c1a282d719b905b60d8814702b20bc499281a703660dac300816d0bb6178429b853d0a862c1c5818adb099e21cc3e28bf50f521c0c98f86a50e8905b60d8814702b24c9415a862b036605b415582b7055e2b7c56d8ad915721f140b98bd526524c7c41f88c722ce062c2de8b070daa4b8a0c5c74f0d6e4b8a0b9c2b50c0e0dac3008b2f0d4e4c243a2416d836e06c40a3815913460bc49928607034e06cc305877317ea460c1ad87ff0a76234c3e4862f15f205b40b9818b1052166c0b785970ede052c3ec8b028317051c0ac81b1036e268c17882b50c5617643378ab703162f5439983450caa195c5bf8b00831706dc0d8814702b2268c17882b50c5606cc32286c100b608220b9c1a7028e0bc48c1816d0ee614ec3c581b7036205644d182b50c5606cc068805b00ba1b043b78647158a2ada0b6c1b70362051c0ac89a305e20ad431581b308fe12143b78ab70c862c645ea4147856a0dc40db81b1034e06cc1b181b512862bb450489af02da0d5429a8adb0ece150c0c59305221e1f1419585c3031e2ec430f8147173e196459688ad047a024c3b991c5100a29cc11381c5053d051e0d381b115da06dc4d781b5141214d456d87670a860d540b681b3056a062c4a19305221e1f14195818f1762170c0a3862b08f602540b98241163619145ea859d0f1a234439a41738ee620a43c5817301a1062e0da8a090a6a2b6c2a1876706aa05b40db89af03622bb40d3834317620924242818f0316061c193832302522cb44d58a72868706c457681b3068614d456d876706aa051c0b681b7135e0ad431581a70366179c5fa879111a62c6c02d8c390116190c5ea868f8b3a1cd22f3c1b5141214d456d85430ece))))) (q (q (q (ReplayFast.packedGroup 6 0x6cc0af89bb056e06dc4bf8767056a069c02d858d147e190c3248a490d820924177916880b70ad4063803302ba057c01a831f0b6e1c2c06581b1036a06cc4dd85430ece069c41291670e5500d60d981b7036225fc23f8485147e190c524403381961d9c06382b50c5606dc0d881a703664cb42a182b700be1a2c982803502b616444cc8919221e1f142db8033006e120c0c680d50f1a0d3412088d10e6a1b043228bcc8067031c0d881b3056a017c982803502b6246488787c50b6e06dc4cc85910d16032c99685430ece069c019847f0f1a22dc0664033818e00d40ad81b103660ad402f93051232443c3e285b7036e26642c8868b01964cb415b85430ece2b9401980d50c8e18f436082fb00b614fc0778ad1110a18543518ae881ab06c40db8999034e2bbc99a8485031500ce0d88ae515c606dc4cc85430c0e182c0168033005e477406a83e5115e0e544348ae901e2134a01ac2b500be4c14063932d036e06cc4c38129006e00cc0178a81006a16342c5855f150647742288a86806b031c0d881b3147606dc4c3932d056a017c9828905221e1f1419585b90d16032c15b85430ece069c01a80d5116e22e43c68bf508fe12145418a8d0c8e190c52c40d58a86033635c92ca806b06cc0db8987018e4cb4094803514a206c451d82b500be4c14482910f0f8a0cac2dc80cb0a861d9c31581a70492090411e80cd151a295452d88250f1a19144ff88d1179a20f406a4129836206cc15a805f260a241488787c5018e28ec2dc81b7130e1a2c065932d056e150c3b3862b034e04cc0b68a8d02520d341208a550c8e191454191b7179904a60d981a7265a06dc4c381b1147616e40b68a8d065604a423f82cf0e922a0a0b6c249090a04a2099c1b1036628ec15a805f260a241488787c50656031c0db8987265a032c3b381a70b1e16342c5855d0abe0c745e68a83150e344c54686490d5610841248a5514c633d464682f501e60e4c0c7883502161e0a02fc1b3018e04cc0ad932d02da16342c58a8703120ad4063813302b606cc0db898700be2a34242824901964cb415b85430c56064c0c2814902e21f1a0c4c1b303122a0a0c9c1b70366261c242824901a61eb444e8c82831306dc0d989870c0e182c0168037228a2a020b6c1b70366031c099815b130e017c54685b901964cb42a1876703120ad206ac1b3018e056c0db898701964cb415b837106ea00b4019802f03e2467c3bf81c514e6204408682650519017e0db81b3018e04cc0ad89870b72032c99682b70a861d9c15a862b0362069c18e816d14a2064c2f7887d0f1a090c42888d101aa2954120805f1506190c1228bcd14b21c1441487c5064e195c52d40d5863a06cc3158645179a20f40dc8a6280bf06dc0d989870c0e182c120805f01aa105c0168037070a0f945404245863a18ac0d986470c8629643998bcc8327031c099815b036606dc4c380cb265a0adc3b382b5036211fc23d8a83150a191c52a865504821f141958193059d05b615a80c702b60c740db81b3130e16e4065932d056e150c3b381b1034e0b4423f847b15062a143218bcd048a1c140b6424582b606cc0db8987034e4cb42dc831d05a211fc5418643179a191c52c8035048a18ac1678733030e23340928148863b06cc2c7858d179a190c54142d1806a0914094c1290bde090c06942cf836e06cc4c3862b034e178c23f8a830c8e190c52c8bcd17ea234c3994133836206dc4cc82b5036604cc99a8241047a1b04564864715ca11fc32b82ce8267031c0d881b3147616440db899901964cb415b8767056a18ac0d381330f8a064c167847f090a11ec5728aef15ce191c32186590d822f3456482fb0e660ca492442cf818e06c40d987c5032616dc51d859101964cb42a18767056a18ac30385f906e2069c1b5860106c606d43c688d1107e2f343a2862126121c8c3438d2d0f5604241508527251d064e1b586010e061d1498e418d806e120c0c5caeb0bdd04ce06381b1036628ec2c880cb265a0adc2a18767056a04cc0d881b3147606dc4cc8607034e182c0c48aef0caa4ccc32b8ae7104a17bc564885504861f2c575809708a646ac016839f07c62b8a0c4c62b034e22aa099c1b1018e4cb406582b50c5617742b085b515ce195457781b1036628ec0db8999056e150c303860b16262b1444e889f0c5e2bac43a8ae28197031c30383710362032c0ad815d15e21c0406580c702ba056c0d88af1056a06c448c91108197031c30383710266032c38041738a420ee20a3c01523e104ce0d881b3151e057c52540c7856a181c1b881b3028e243c0638adb0e0203465d986fe818f0ad40a380d1036606dc4c880c7048a294c11e8a5f06a206c452381b513a20d8c2a1813302920424086882b14f504ce0a380d118f22f540d981b71322090452b82b51516092455b86471546166423f834d06b206c4523862b034e1f0c0928d3710f61ccc2e0818b155104a60c2818d10760522063c1b3036e26441228a53047a297c1208a5706e20dd401680c9018e07c410a8233184503460d881b3028e291c0da89d1036e264454580d102520614049809514be2aa4330813306960bbc1768a5714da05cc56d85430312052401a81b914a506260d98147025206c452381b71322024c52f80951552198454587c5059e063418e8a2b0f8104ce0d881b3028e) (ReplayFast.packedGroup 6 0x2dfe2038b0296cf3da4074901c93ff112c4ff93009683409c0748f6c966b3c2c0748ede965f100c5f04b2d81f6059258ecedd01d23be258dcf3f01d23ba258cc8b307520fba58ac4f711652c4e33691189043048c0af826685530aa441048039006089a588c2d903f92c367c980e921192c2e79980e91dc90eae1d588b296133d040748eea960f21ac2684b038ace2c068928afd898a4a5a57cc20700d92bc6137826495df081c0fd4aeb9bfa03a46fa4ae58baa068256fc4c70c7f2b3c3c1863e95b710448f84ad985ae2a32568c7b1101129ce3ed82d714e52b3e1d783a7257d2b360c2812295932b2400a80131dc12b2670580171be92b1e563801500263c8a563ce43002e3812562c233177d2b0e26384c51e9d2aee26384c51e912ae612b867a956f042407548d38f96234a559c4c9255d2aa60b387d110212a6616b87aa951f09bc915476989961da2546d26903d648ea545c61b1fe51da61378768950b1e5401e49b1803e26c2541c617215529ee35d81fc94e71fe40fd4a5f8ff246ea52dc21b025118be264862e94b30b5c5c14a57804a1dfa52ac2d7201d294e30d8fc494a31d7c5df4a47a1da1292515c2db22ad282606b808293ff00943c149ed85ae07ea4d8c0291afd26be08a90ee93570a6c0ed499184de04124c3c8131189237600783c1186d22e62638390916f00a427b8608915f132c85745358ace14d2455c56721c1228e60d81048317062c025489f90ea011a44ecb9b105d226e16e9240912b093c0c84885800a2212444c4c5098e3cb2442c0d7219e02ec43ec33b034121e690d882e90eb053c0a98555009521ce2a284e090d317c42fd852490b3020c04385af233520fe2e3925a907b0394045483b906643d4415d215072120a630c8ed2903f145c1dc45d98bb23b22402c40723d5200620083fd0b8a228a3ffc2c50e011f860d981b70105124e185830909260da4185830901ca020a3eec54509d11f6e014877e8fb31c9c38645eb8bd63ae23e1d0ed09411f065fe8088885f10bc06f80868f5b0b5c40987830236099a3d5d1fb04c91ea61e091dc8f4f0a5c3cfc23103b91e4619e86de8927022424980828bc70cb40c8441d883a178a230c46125851a560ee869503b11e2e5c280868ee31dc43c58a3902ba2b623c5c15f1a151dc65318b4102b62b421eac3d507711dbe2009307178d1dae16b8769a54209923a4d13522b60b7a3a0c5f10be613a2397c5fd0c0613a2395c7550e351c4659a8acf021e27b2385c5cb033d1bb63768ad7021a27da378c2bd02a51bb608c811313b51b0625d86c1097d1b9e22d867525751b062cf84e88d57168c3a046a99d72185c7694217842e083c0c846a58782357a351c3bd21fd19c64d886988cdf159c330c2d721ed19262b383ec823f440c08f463f802e18f6433883509420e941c8462f8dce1a5a316c59f0b4e0ffa304c78310ce22ca2ffced30c323a4a22bc05108ae10741fe45ef877a05ca273c56721c5139627385fb09c917ae30d8e928bcf099c387827f0e961b922f1c42703ed17862c080328bb70b6c2b490f68bb3131476845618ab215822dcc46307fa161e93084008b0b118c98d4563805213dc8e8456188060ffa2afc1690abb07fc044453b88060ef48ee453590c6128a267c0130f3d063e0d6818e88ff06a4563445186fa49e220bcbe916cd0ece1e78c9a86f749d41fe435b80660dea1acc7670f550d5617f889486a30aec967434988424bc21a2c2af1639035635380d481970b2406543438aa2054a193c62326210c76074929a85f718a45de42f58c5217fa177c68322350b4e3418bc085a3167441f42cf80a64b9215ac33f25f90a3e19f92c8851b154c58f424585961822121c37d254d090624c876a847f0b2c31641938b5a1dc20c6c55524a9062e163815283130c442d4874682e3136c8be416d8b0e17c42c2413384560772094c29b03b9035618682c50e8a17ec38040cd849608da065c54f0e01031e10a81be80bf08fc338405b849a0cd48d3403582920a3c4ff87c0806706c40d982b50c56031c019815d02be016c3e280cb006a17642ee85b51482017c52682f30e66233c29d81b3036e06c44bf8655158a292202fc1b10366016c3e280c70066057c0ae82b512022eb41b5860100bd032e0d881b302ba057c480836b0c021c0c1a4805fa21e1d1201ac03305a606c40d980cb018e00cc0ae81b502be26ec2a181b712fe1d9c15a862b00be227c06686c105de090401a85e30b1e16345268a3f0c8619bc524403591a618ac0d881a7036617bc3998035149903360d981b7036225fc0d380cd0bde11fc2428a3f0c8e2922066c1b10366035202fc0cb018e00cc0ae81b1036a06cc0af89bb056e06dc4bf8767056a069c06686c100be03562c7858d149a192451f405f836606c4063803302be069c065876702ba06dc4bf81b513760adc06686c10a860ad4315805f149a19144558a48819b0bbc1208bf480bf032c063803302ba06c40da81b302be26ec15b8543036e25fc3b382b50c56069c179873317ea234412482410f1a2924360847f0c8e28fa02dc0cb018e00cc0ae81b1036a06cc0af89bb056e150c0db897f0ece0ad431581a70e1616dc18f805b149a163c179873311a2234c3c68bf508fe12141208a3f1492191c360405b80660c7c06385b70e16032c0ae81b1036a)) (q (ReplayFast.packedGroup 6 0x12b62d385ab0959473e66c8e8a8147028c5868c69980a31a2890c7f503fe27b2634c00518d216e27d9c01923d93bde2fe85f5091e16041fd4c05870a3012586c09901462c345cd884321a6232c77b91a722420ef48bb8d749def02640518b0d1736210c424884d21a643943c288cb19b23bc2586cef71e6a0e14002862b239e079c90e91a7245236845868019242a3a8277bcef71f6648a68ab91ab8f0a46aa908c2690bb547b63bd877f24511f0e27c87c3127d46de1718032a34f2fa408e4ec5880e131c1c548018c4a4652154cbb122ad028e04c82a90c4e126c00480050c2a105440084630145200634186190f1f001464585b8832b06543c788e08bdf005c263931a8a77118c31385b910ca185440085f90c0e4a02261c4450c190aa629d80990bde3b142038b7f173644841c5884310920ef426190d30f9e4394879838f116600542758865088a0aa47864ec58bde3cd25b5d2c70d4721848db88668bdf005c26388090bde2dac26380170c323e4c811902502e61a8c9634b6b8bde005c26388090c3200248c390228bdf005c263931b1012126c8ab80eb22b62dac88d92c710ba18648698ec50bde0e4288dc4711d8d2dae00b84c710122daa762c4711d892dae8ab8813002e002430c8b6b081607443c14bc78c323c4a5b5c6250c2a465434190a0961b005c442c4c717f914ee5e380988147200443240998a762c6c051853b01323c34258c4b10022006c90840a38146026488d40a38a7602640518b1a900b15ac1f640a3804e04247868b6b050e00540088e551ba20b5c30c80a321562214764453b8132446c04c853b002e42344028a5f9fce12c45de80191d9114ee04c911b0a7602645868a5f1dd31864855453b81323ba400b80050b7214ec167802118ad14ee00284630c4e0edc29d83fca237001468b85b89dd33ba400b84b100362daa774c017004e2dae402908c96cf46043fc88111995062635881890d5d12c668b8fe7023a374204cd1a701310476697926903d649f40ed81c104960cd496c8190813302640748ee9023a004400a80990c5600141c28dff1aea12c477d81eb239d12c625884b38c323d2a258cf0d050e03a40049187110a3d3473982db0145047604c8f35080e47ac01080271ce62ef477d4099a34e03a404c8f6d023a026400b901f2236101c8f5861900423edc5de8ea4823b02643428b6681330474258809882df12cc30a4099802e03a47c98fa7080e05bc8f791eb1f4a32d430c8fa91ebe15ac16d8bbd1dd607f404c8e848963047452f8b0c84c3101c8f6411d802e18ac0048005070a098488d828b246e055430c84b1239e2ef40f5811d080e47ac0108c1e823b047476044b181d20a8c7ef8ff7233215ac16d84b116d5446e84b840723d600840138ed3177a3fd2130c01700121a1428a8a5f0c2a219422284711d82047488d8260a4eb32d48625255891e4ae2924c167022a099a040d2d9010148a687287f919b1486e19c829ca42348043bd87f52421301600285b908c63012674c01b19d148562388233257634aa8e8c27b0385473e0e081bf0882076c0ec92d90496086419a92ef0415471635986ad058a2c8a8b1cbb11eb9435e86b81dc816f458c09480b70c1a175492b45b98c4e16e25b3c0090c2a005c1c2851514be0ee44328b67088a2f9432f865b1d421b7488d85531f6649a495651a78c4e469a8dbc7f52357204c66c51a78012185425990aea333101c8e74e8f8012461a130cbe50cb63a3c37282d70042098252fc40714bd33f63928cfca2eb18a491a4cfd84d21aca52fc017239e148428a80ea905b3b8c0748f269013159c3e3c40710f102de3069163016e04a22c2c52117c915060118a5e831f1d9c0c742b785ae159c69c84eb10ca111445e924f19f90aa62b382d7117a0594154826482df09bc2658017080e20b48ff8879106a05748cc4107802e132c1378265102220243db8833006221fc8738105020e0e441c9869702de150423e82b6882b005c2638584856f0adc0a4841510a21f1a8b4d0e9220d29ee16b8a7aa2c70a6c290817303b6063409f515b80461e0a8abc017098e2f523f9c2870e75028e1118185220e028c3f9514585ae449614391fca237088c3d0482d802e132c137882d23fd098613f91fc823b0614010877b0f7e1dfc40887f905ae07f43fd821b03ba09fc130811ca223442c31b510f880632e2881cb9321aa47fa878c51517c943b60c282230145435e10d9228a15f118c432446f8a3611bc4324f4f877a4482799c5d101753bae1f6911702cd2aa6554826690f321e41c9411184de044224fc567093d3b963c1849f90ce213424f4edf8ace43c497b4111820a04441314edd8a3634b623688649a2713145fe456190ce47c42b092f694bf1dfc52f4d0b800a161a67ac407071522165f284710a36221265cc02123b9326e5f28471046634ac8688abd00860eda641c1670232099a63cc7cf02cd30de56c8dc8983f006c6af4c1b866a08da604c83321ea2f065e083928b0f0b3c2c34c058c162fa495c4bfd8f062f56433883510552f36082811309412f1e24d8ab6978315842514bbd800a2f941198d2b08e22a4c0604bb180421e0a284c50907710f5628483d48b0f49dc2328586975b17ec301843917192e7e64c81a09737159c86b4b978afe1c8a5c5c4c909452e0e00b84cb23e1) (ReplayFast.packedGroup 6 0x29ec792809d0d463cac57e8cbb1e5929ee2f78373001200148608ef5232a469c53d8f2d10ce20d426284a30ab20ffc2018393002235c2860c5ef0f7e434a7ddc6290c423c9404e8f2a8f7f00248c383728d870dcc31291d71f761314361837300124302091c7bf02be048a860c6170c2a19fc8604fbba40200447dd8adf0d864abc87a8c831f771b0c8a591d70c2e186c7dd52018ac61b0a8a5c6c3255e219c409837300120b5c49f8267050e45247fa46c3a2961b0a3e1c2d70f85452e1b985ef2296480426288012101480616b87c3210530260028c08a3f7186483951d786e6452e0049148a11319f484451278fea439466551258382070c0f4820aa16f0a5c11781dc95bf469c6d24acfa34e37821b9d0b706e62b3c31f8f14959f0dcc56780171e992b3e56f90b719061dfc00f8acf098e449a875c4f509412b7e85b83730c362b7c78150b786e617bc8424c69959e14d21b9c37318d243ac85b80170022469c6b650b78ad242dc78650eb8ad2449400b90eaa24b186c85b8ef0a1d7186c7784c6986e643ac89284c718d144968928011224d451631388aca24f469c6ba5125a24a320a875c3730ad243ac77d8017216f131c97b90b710cd449687a877f075e4b4a886cd370e6943ae30d83728d9300543c146c38bde40521b9c5ef06e63ca2258c6c90d8612c413350d38c323cba67ed0e51182099467e870c86e715a42f78005002e131c97b886110ba434c1b983928cbb19740ee50c790c2219c3e692790f0518fe26380170c7d42de567878286e7100c3fa87cd05ba443487d816503f60dcc392816903fe022472590a38c3e194284fc56920e9326e30c861b1e5d17be24d85ee904717f45c6476b898a1daa3e0c823085208543e092d481cb096407246e788e22f94695823319360edc2a386e707c93b7e10d88a894bf125c1f245ef816e297c2f78463203e3b7c2f74a5f816e3c324c3c0b7013240c2258c9870e1d0e36010877e816f12c41c680b71dd112c6258838d1fcd12c62588017071a297c7384b1b90be320a258d09f0c322c6c1c684b0a13f0e3405b90aa96370e3458d509d89f20a2c3bd91b90f7e4394091815f127d20060048800822b0454515509b9b9e326c7634f39a13a32ec8504d3385b200848fd893e997700249334c69a58e301687a8c828507131c00b83fd0802100c2ac82828f1f1cdc359438d980a186479c80b71a66188c1c6878f1e71301679c8c69180a32ec311838da3560e3265dc099000a32ec2dc438d898e005c0028867106a4bdc250855909d60ffc1dc8403077a0e32602cc051e7134ce04c80051a6616e23c7c0b70f1d0a0e14192f694f7204c3c28a7aa123186484b4e218812388279cd2291e713b7e2228ede917b159c16b88bd229643ba79cc0b71e72423e7a586191df53e5e2bf80329e7348a494d48a391464bda79bc01121d53b960c281669d9b204c9244e718efe320a729c567224d02de55b80b69afb009c8924d0b804e4512641c8110ff229ea585c2db0ad22c2600d92010ef646e4575c7cd21ca320a52cd1ab093d1dae8eb931a8bc313145ea438b88120e2a217c5651dc90f56262882a85cf0b648fe40b78132002400280b7002a005c00882e715d62c2410a80c725aa46343b588ad1f3205cc6b9827d00864af2173c42f0c1a02dc3b580090c2a1a0c33e8015002e00441738463070a13940b682db0ad22aec52c42e78012185433e868301323d546be8e051ea213141ea92d505ce09a43378f3c885f02dc00a801100121dac30a867d085e178400b80151c223d2496a84c5242110be00486150cfa1a0c04c8fad1c2a3eac6c784c525aa0f5413482e70cde3e5a173c00524ca0854217882308520b9c044476b816e005c04c861f1e8d178604c8fa28a0321c428041cb85b243da05bc0b701320024075860d02e611141de85e11ca61854341867d0ed6072c1f38d0b16160b6c87f81071d992c2e87f8e7083973cdc0e58b0a8ed73d1485b826f09961daa729c5e101d6183405b80991d1e394c3118465216643fc7654e53813203ac30684450bc23a3c30f8e529e6f0b6c0e581072121072e5d181cb1099394e8599213211d17860758173077a183422280091e6e1854341867d08c60e14272809902da426c2f082db0ad23ce426392f70bb62184134826f0f9a211c87d8ba325aa394a79cc56905b6484c79c84c514b305545d345e18bc23b7c851826f14b2455a2f0cf3d0bc23d5284dcac3213e4b1c2ed8861108e4a845d1826f2135427e84f85e1218d3cde31380b701d63a3c30685210c3e026430784450cb611c4372827f1e6e3b7c84f90ff1d853cde45e8f36a5433d445d18f36a53b1a0c8a14f4f9e9e178287fc02305b245a20e5c78510260b643c18267039607f23b4c785093d02de04c80091d1e02dc87f860d02e611141de929d1fd23fbc58e82db254222b43b48feaa543188c7ee9213a4262e8a94ec60d08c6111477d8edf1fbd43fe05b8f5e8bc3131487f8afc816f02dc07542e386c618041b582e30bc14a6e15b8f349fcb159c7f2528f84de176a709c4091c254a0e26385ef23af159422291d6a5030b748834261906a21341305279822e059a93bc46510c9028e010818501461dea91bc56918f30b6c586c021030a31e43bd47cb8f96238220ac0150efd028e3df812281332c3404c84150145))) (q (q (ReplayFast.packedGroup 6 0x1bb637687109d8f3b1c2b3856920a53b1e82d856b20953a5e74b8fef0ad63f7274bc5691fc91dbe316876e9c9b16841f885829ac734e47e18fc909923bca69ccd391dfe3be269cc4cb098e3faa692c2c3027133a629485270a8e0eda65dc0b915cb2b9405e48e1900e238212ec25d01c530de34084bc98130cd412881908df3154c37c4bc188da465a082c145001e0412327c50b02ae04e22d4c64f0c960c442d4874497371a0426d84ba8edf15143b7472b8c4a1caa58ac59f0a8a2c262e281f695d70b6c67e48bd917a45f2566c313233528ae20483ec8def1254325429f8dee155c09e813b066e0a7a4d7d307235e1002165c55705961bfa45ec39d06da12f245bd17d07321514692488988460e62050d11f0141074e111854103a607fc0ef81bc8fbf17043ef482189123bda23fc76308fd0fce5f483f28ff70e048ba471b801e33a2228c45107390d563b2835480bf11e402f43498c460d2222bc62708ad00c600b80308247186472640a3824607d405184f70e36004469c8c368e3707d405188b70ac6131c79a4123824600540fa80a30c363f7c70f8b1510c2219c423881317363fc491692d4824707d405188b702463f7a0fac1f50702041c38d80150022002c02882d711111c6e05181f5005213dc3bb87db237245843fc8811104209fc86b41f587021fec051861b00a2387c00a8563098e3bea051c1f50e360adc45e80a3002230da45ec1f506fe028c083871b0016004400a810909360e142c3805115b234ec0c28463215e0edc95c84eb0a8e17d424a8a2b0a4e44646a74889951a352a400c37f21991c6e40081f506fe028c0838889219a44cc7498051030a1c6c7ef4889900207d41bf8107050e002c028804f05ae099c40588bd21da3b02400c1f506fe028c00a8001020e002c70f828705ae099c4059161117a3944857805309d62b346f547c381ae013c5f284710176433c2e8887c8e370b5c2b38eeb071245620fac0a3002e3ca208dc381256d04561118bee8147028c0fa811b056e0452373d21521a21b9c08bc25b2439045608a8117212e302476041178236045c2ecd2150e324872142c67f050904561bf9187022914ee341828586fe450a08bc3850dcd045608a8bb1246e455c79e411582aa126c0b68109022e3b1c08a8edd033d045e08d8155093605b4084846f216e068408a83852136446c01683b72572125490a41158ad20b6c08a8aed022e04648fe411b82360a121b9c5f30afd0c0e18182de850b342c7ef41f58236028c836411d8e6e1c6a08dc2d70ace046c304877915d61dea08dc567023a059c3e6880d10c2099c08d88b2823b045c4d740a3814614ec0fa811d17620e048ab8bd5098a0a143149195004242747a942858042427491b8f56823b0e1424d810702120dcc1c082850bb213e484e81150036047431487c2823b318c08e8d668f87465476a45d98702189c8ca91a716110a161c2849b020e04241b98285093617643e14285820e0e1424d810906e63b5c262862705090dce1c0837300a6119493b86290c460edc2a38ef70a4e17c42e290cd08860fea0fac53b070217bc0468021246e4274845862903ea465444447d38c5246522f7c1070b0e3ae229dc0a30a76189c3e986270bde2ec48ab8bd5098a48dc1c091491ea917be31385ef0fa70e0445645ef820e161c1c08285098a31748a4811d0bdd0a1616b8bd5050a1f4c4098783080649242ac846307f11fee083800a8f43118c1db453b8c4e14ec5e0838103ea131c262880083eb1dec87282d704ce09fc3bc87f50f06219c05191f10946128420185590232330c1fc87fb088a077410d87a103ea01946f34bc18146008400d8c53023a35625cfc7b5020520064568f2c8a77189c05190b70212014c119846b173e0302051c53b1a162f04634880109f20a2c05185fe900331a474c8bb110ce20042638f0098d30b3c6344bc19a163f4a29dcd0b19760e0495b8109093614ec31388ad17821314400886110ce1fd44098bb1239d14ee1c080530a7532ee68582d707024adc31388ad1fb63f5c2b48115098a431c9634c6980a616e208ac569237a04548dc4c09804242725e0cffd246e3a5a2f7c5ef1db12c2e16b880e82470a1c01484f70ef646e40918d7c96133b6c5858d6494f701442dc47f3804e1fca3d6c867106a2f02142c393050a1eb441a480188c6128c250855909d61f061dd92f28f7f492436445ef85b615a45848d628b0f0e04458437380a6161a141c737229d041e14187bf020e17bc1b98017098e202431f901086e70a0c3df810706e63c245bf88011e211efe3e084c70f82005c3df8283020e31a480f47c18f7e041c1b9861700123c3c94e8f128f7f17bc083901485071efc31f82828f7f1efc1414561800a1f02141ca7b0bde041c78383730c520014141856108d6469c74f80191b3d29ee2f781071e0e0dcc31480050506158453d8fb08ac3131c00b83730c5200143c1856094f7008c2358e9e8f7f00241b986292292041c30b8f128d87008c74041078bde1efc00b84c714f6041c404863f20d9041e1b9862514f61efc36183730bde00248a482d71812041c65d86171e7132ee8ca907098131efc2b386a325ed2bf630b8e5c94f71efc263801706e618a460482248f7f1efc30b83730012461c7a547bf86e617bc3df8f2f1f7617bc3df8f2f06e6) (ReplayFast.packedGroup 6 0x330a0bdc1ab035204860e28c1b039228da06cc04d00de06ac0d781a902f604dc0398041147a0edc0bd80d9035606a4037804d035e04dc0398a41148a152c097803f1466037406f82bd06ae0d4c1a385df005a0e8c09081c503b2078c19a87e70fd2459c44b8c031492195c527817d222904860d481ab148a06b413f8c1b146e091c62181210f7a1f340b082d71895091e0d3844b044632bc028844d16124bca06cc04d00e6036209bc97f026e263a0bdc4eb10ca013403781ab035201d451e8a4107420366628804d035e01bc0d481ab12fe00fc06c827f240a331a06cc21b044607646554075809a01ce19b812b0339013603781ad035606a44dd833700ea06740378075035606b40d489bb066e06bc4b988eb0262002c02689bd04aa01c4318404d835a06ac03781a9137601d40d78973009a125c039825d01c6093c4df81f3138a30ec2eb824a80e706ac0d681af00de25cc026804311d606a44dd813100ea002c19b827f00e601440d189c90b9617544e889cb07d2315406c92051999036610d822303b232ba026c1ad035601bc47581a9137604c403a8137139e002c0d78973138e013412c805b137e07cc4e28c3b0bea172c2ea80e313a2272c1da807300a20e844e483e919ed01d60d581ad00de06bc4b981a9137623ac052824706a206ac0d6806f035226ec19b81af12e602ac158406f80de01d406c8337026206842f8818106160c3c1b383fa81b301bc03a8337034e0afc15c830b032205ec06c81a30be206020bdc17b00ea0c2c0d681af1dfe0cdc0d382b90322093477b856c857f0c4c889806f02f20d6c189817b00ea06b40d78305057e238c2b680b100150afe189817b00ea06b405580a5057d0d6e189817b00de01d419b81ad035e0d6c1b48305183615b4318c0e30bea068a1adc06f02f109361268046857f0afc1ad800a8adb25e44bb81f312f50c4e0bd8075066e069c1a88ef682f701d40378337025606842f8817a85630a740f5849880fb02ac24c406f80ea01bc0958337034201d4037812b0be61bc2037c075066e06b40d7806f01ae013c4718047001604c40d085d51122433a037c075066e069c158807b00de037403e856d03220c4c0d185cb0baa2b847ab81ad0c2223cc47d88ed11fa23d4328863307d2343a2b6c07505623bfc037807b01ba0cdc0d6819d02620a4460d82bf1eae0d6e47681f311dd0afe478800a856301d419b81ad034e06bc7dd804712ee0aec02d897903e625ec15892ab0346096c125c5d50cd102be19a889480ef0e1c6714075835e06a403a8077015e0afc1ad80d70172264c10d824b061e18c21adc077015e0afc15e81a902f205ec18785fb122a3ff215fc0af035a06bc0d4897513ae01ec1ad40af80ea07fc057830b233605e42d78be0815f01dc03a81ad035e06a405780d712ea02e415f82bd024e224443a40af815e05ea15fc1af035215b2057c5fb015e0af403b81af0352054c09382bf0adb239400542bf83fe00fc0dd40b5923e002a057c07700ea06b40d781a912ea276c06c8eff13ba07cc4ec8335015e02d40bd85ab0b5e278c15f89de87f7444c14e42bf835206b418989eb0c662bfc46388cf10ee21440bd8403035206b418989eb13c217b42f285df0b4a0fec4f383e90e1231dc2b684c7082502d60d481ad13c206bc4ba81a71f9231240c0819113be0fec4f385ab0b620afc1f486b513d2344203bc075035a06bc0d4804f00ee02d44ba80a713b207cc4ee830502f102d603b81ff00ea013c05a803f0ca605e205ac075009e06bc0d480b5133616bc0bd40b5835206bc03a8077009e05e4182899903e6265405a899d00a62afc0bd89a10b5616944cf8c7b134612741f48d08922f2a24466407780ea013c0d781a900ee264c1adc30f02f101de77581ad0352275c01f81be80eb3fac03b803f00ea0af40d4835b00de03741588917132e0d748cd85fb02a6049c48c81f3122a002a48cc9190015265e15e81a70ca6064248bc07706b603740378feb0c620c2c03b8feb007e01d40dd4631857a069c0d4919b032217ec19a8153122e33b21adc17902f60da42fe80e280ef3fac15e81af035201dc55f817902f626841b4830506260c2c2d585a51332269c4cb899f18f6268c348849d0e12348c1ad8d1c80ef06bc0d48631133601dc2d78075132623947f582bd233a26640f9899500b632140054631835e06a43188eff133118c603a8403010e00147f581a9035e264c0f9899500b60af455f86310ca70c2c0dd4631835206bc4d084031326069c604919b134a16ac2d285b10c62267c25c89a30ca6127468d40759fd60af40d781a9061e3f94472817900ea466c2fd8ffd99da054a7f5c1ad035e06a44ba8feb1fcb0c3c03d8fe50bfa06027f5c1af035206b44ba81a713ae3bfc4ee81f313b20cd412782372552064418591129fcb01ec5bc4fc980fa468a7abc0d71ead3eee02382bb1ded3d5e19b824703393ce61c38ec68933076414e425d89320972676c12700153216093887498f72afc15e817b0bf616940a98127097131be6378ce318f6132c68e4c6f990a31bc2648cec990b13142638c849def0c3c0c882531ded3cbe12992589e1f16ac2714eff860a44d277bc255008d3bae187807502f127a60d681a913d2276a76dc0130eed178e15c85e29db313249474ed784624ac2388d11103f1)) (q (ReplayFast.packedGroup 6 0x6d416f835107b601241a982d715c62e245c38a81135a2e3c5008b390b8211ec2cb80fd06b10d462fc86010afe15640db81b314620b5c1b8836b06ea0d8c13388110fa243d41a38c3121f631f21a3c4a5094613d469a84c91915095609b82e3011e0e7c12a844d05c6046c0d881b505c6095409c829b0bf218042bf8033059a06d40d8813b09d604e413f808f084e186c1a390ee84ab023c1a882550c2e33c2047c08f05c632d41fd8d17020e023c09b8ce087f70fec1c0808f0fa60b8a226c6070bf206c40da922087f7113413f83fa889b06c40da813887f70fec68b81b1036a4ba467c85f90c0215fc2b38bdd00650fee047837f05c60afc3e983fa826f1134171408f98fe180430384e31a2e06c41b58363036a12a41378d07011e03bc07e89e302b20b7c502408f84de180430384e303660dac1b181b5026e2734079808f07e315640d2408f836606c452181b7131a17e43008aad094615fc43382cf0f06023c62e413786d60dc413e86010c0e138c2fc81b7036206cc1ba81b5098e03dc677897313760e748be81c1026e12d44e8857f07e20b3c4e5809518b912d60da81b3036226ec1b5815f0e924cb2254c36b06e209f4300860709c606dc0d881b3036a12a426384c919de341c3f58c1d001e12d44e08983147200bc1ce856d02be1eaa2b6c5f903661804536857f07e245ec8dc44b58bf206dc0d881b30c0206d4078816b13b630e40ad8a310afe27e2254c1b1036629a456a815b02b243da226ccdb0c520c4a171c5f905c5109e0d881b5027204ec14d852119f50d4608d835087f717e43008f9687d3008c3d743cda30e06ba1e5c51522590e960d7862523d20c4a1d1c3e923710e863ca877686b7186c64a43578806436a1a9c2b119cd0d460748312869f1a1c8a143479962159c65943138bf218042bf81e4835f17e43008583035d09660118021191d078e341872a81230e141b5860b0c020d8c03c843b01220fc40d2409181220dac1ba807904321904300860b070a10ec0ff840306e206dc0d8836303c600140838401017609642bd8c1718ae337c61842598ab217e4300858101d209641898c0b18c63114922837886270b9466f8c21181e31e460842e59856309c16b8b0c83c71804305838500f210ec1c0836b06c6002c1fb81a48123024403c836b06ea086432086010c160e1421d8607036e06d402483db05ca041c8e181e285cb0e041b5836300160fdc019926705c9024603c86010c160e1421d84030c0e18041c284e9060a2fa40ff81b10c160d8c1898343077a0e3c8ee882f0f320f6c16780cd068e132c1a78c29188e01ac047809115950d3e1678023184605ac0364347997e008c62e4343836e06d4024431397d20dc40db836b06ea0d8c0da8c6b06264b848ee4313804600ac62082cf18e90c1600b801518490afe1b5836305bd06be96e803280f301e410a81af0e26002c12ac1071a2d06be03c8385042a4bbc12a8713001606bc30a42b198320f0468042598022005c606425586d60d8c1fa8629236d093e11980b8849b156416680328497007c3d442478bf218040f2917f0bf218042bf41e586d60d8c0d241e3816e333a0d7c36b06c612d40d2c2df0065067e40d86ee82fb094c0f8417b84860a343ff81c0826f0f4c0f8413384861bfa097c13303ba0cec0c8412b881221e2090c7b10209037637f8b230a9e12ea06dc54b0aa212ea06cc25901cd02ce0dc86b281530d841af84950dfe1c04052cbb30cf501f6028858280eb0cdc09e819e80e716f4383874f11aa1cc2037c39909c10136026909f20d501362b3856b20f9011602682bd00ea0cdc095829d009a01d4095833700e60af4022803f00f90116026807502560af443a804d00ea04ac19b8073008a07545724045838a013403a812b066e01cc04682bd00de17b41ab83470bbe06ac0d780b1016602944c0849913162a4c4c7804513120e84053c453044e201c42d407580e6013403781ab035e06a44bf8901007e01d4053800b21a2049c19a91e080eb06ac03781a9009a06bc4bf803f146601cc51e89010bda17a41ab8353005a01d435b80d903b2037452080a90016049c15140d987962dd4420407581b2233446d81a9035601bc016804d00e628f40d7897f01ae036c01f8a3300ea292448082bd0bda17a42f2835706a60d3c1a385df02422904054800b024e0d0c521812f079a0e141c38a3f047e1bc452585fb088618ac3218a4d0d1a1cd2097c127057a21043f781e3038a445490d8a4e8243036442b88db00de06ac0d4804d035e25fc01f8073147a02342f685e906a60d1c2ef802d03b2048445a86ef149644542298a4f0da60372090c4a9079604841d09115148a1b6c52740d9835206ac037802d009a06bc4bf803f14661fa406c4121879603761d08a45025e0a8a03ac1ab035228dc1ab835301ba07240f14073809a01bc0d581af035200b4039807512fe28f401f825d1466292406c80dd8fd2225c60140d986ae0d4c0f24073809a03640398337025617540d24073835601bc0d4804d035e25fc01f8a3301ba28f4039802d024206ac0d48a330bda17a41ab835303c61fb440e83a5079501ce06c804d00de17b42f4835706a606ac0d381af035200b409b803f01be03740398a3d14662914097854b0b9a07dc0bd81e30fda20741e5839f08ea14942b78627084e) (q (ReplayFast.packedGroup 6 0x4642fc808f0c0e01642bd8527215d046604f836300b200bc1be85f90c160dd4171875f08c6198c432867b095e335a04fc6270bf2180446440918f9e059202cc02f06fa095434286150c4e00bc1be83cc806700cc0db81b30bca00ba019cc7f002630d2017c059006604642148091059e339c61a8c59002a027c01783bd068500be0178ce7221e00ca04fcce7005e016404882cf18b200840198119085230d400a8779223e0614303860b07ca30640628ceb013d046667380590c02182c019844300a212d2048c0590066339c048860b0c0204643028442820305148ed87b5020104666808059006610a46738305005e00a40198ce70806477467382b10c16181c1ed834280b3180430580330876339c1238091099e10e48a181ae806700cc1d2811906d60d8c1f8802f0066069c6278185011e0dc40d88363198a06d40068c1317d2329c14e828700b22b720dac033034e0b5c2b641a782160e92050c02f00421dec3e781b480cb0e0c1a74033874a01941a38033002e07d2019c02f06d60d8c1d281a70142079416f80330ab2018c0b581f5805e31b40fa8c7c83cb1fec03240a180ca0e9401780a100a60d1c62b81f51899028603283a505f602840858c5681430e94032862907fa118c1d2802f014213dc0858c5281430e94032862907fe156401781e52372006c0508be91829079601491b8834f0e9410081a7011e07942ac82e4840318c41d241b5830a05841268062834f042c61141638ad6438a086c56b1619042e02992b4814300bc01380291959018e010818502c501660db81b300c601644c2407981421de2032c60706e20dac300836305c2093c17182d504fa13a403c810b036606d416b8065190e05ac54389c501ee298a032c2d703660194646816b09962a1a085c1b319de31c413782d702d6298a03cc1af023206bc12786070c0213a41b5837104fa0b54171836305c204340d3805300f2042c61c410d836e06cc6128c8d01160b640ff810c834f06bc1b5836305c200cc2ac80170c62023c1728c22821718cc61f4065802a00bc0198d7d0ab206d415f810d06b62c343b2872904021c3c0d387d1082a05940b3810b00ca280a0d3c02f034e1fe440881fd22f20ca41408b2685ab0dac1b182e10066156401781b70362331466e81af0bd20b7400a8b0d189a014c1678cc9005210543fc82d503f918ce16c84cb04de2cf2127c24f05c50966927917882330964616410d805e00cc2ac81b506f22fec3fc87f70fa243940b39249021a04643bf8a03140e0e242538a048bd306bc662863118550d6e46188c50fa21e14409816503f64924030c0610efd0afe38688c3118a1f447668414849f06bc09bc68107062ee2017c3a5057e023c1278403005e327c8f1808f005e327c09b82bf811e00bc64f82bf0d0219fc17142bf811e0afc613824f192610449388c9c857f093c201825980a24bb2127c08f057e325c313808f04b2309c1278c450bd2337c15f8c97070200bc64f8bf7115a0d6a2f4c08f057e325c1c08259184e081c64e808f005e327c93391c305c50d6e04792eb1941093e04782bf192e06dc0d88053049e023c15f8c97059e0d6a267c0070fc10afe1f383a484b3096402883a484b3023c0db81b300f21794649402f805e1a2c946402f8d16023c30381b1036618041ba8363005e0afc2678c4504b218cc61384e90bd201740628a4317ee024c11b8a5c8bd3023c303860118ce13a42f44633805e0964319808f0c62324a319c08f1926325c2048407184e4b5464e4259811e0afc017868b0c0e182c300825918ce13a4320843925aa10ea12cc2bf011e00bc6498c67002e0e4c41a8259184e18c6028807884b3023c63382bf0d16181c300802f09d217a46498017099e311406282590f05133e15f808f005e1a2c303860b0c0218c402b8c6709d218cc320843b059e133c64a4641836606d45a68a9f01de2852267c08f005e324c15f8631002a18cc1c988350f7220bc3cc8c6702d62e0c98784cf0ca518ce047802f192618c420184090822325c64e80530c464aca318c08f005e324c613804f00f112d604887e0805f023c0178641184d00be047863118ce004c31984c1036e06cc0da90e702d61ed44c189c10ef600bc60787eb096a194e5fb8c8e8c8306cc0db85e48c6718cc15fc08f18ce06c40da8c9104de0afc32080f113b605644f746418366298c04782d7192118ce31882bf03622b540d98a6902b22cf2318c08f18ce09bc64845ed877a45f22f4c1b7036606d44d4898d01de25f22f2ca31074909665fb825886b70d6c64745df8d061b822b6c08f189e2c3464944b5811e00ac0138c9486b3004c1ac44a988060e62226c3a10075109e26391f087f731d40b58c2e86b31dec3e790fa86a700343bf4351801a1e0a03cc1b703661f8403c8084811f023c669434786d60d8c2bd81a4811f0d1c047896f1a010d1e04780e9036206d409d85190c2e34a2189c4210731023e047825585c6046c189408f84aa023c1cf86070bf206c40da8523027e09fc226835106a6041c1a386171a690d1e1a986010c0e138c2fc834704ce102c1668c71006645941ce434786d60d8c40890f507e20d1a1a9c6171a3d0d461b58363034a023c1cf81b50362181c2fc8523027e09fc12a810906d60dc413e86010c0e138c37e839f036e06c40d9860b06c6) (ReplayFast.packedGroup 6 0x1d0e164875d049d12d616486ff03c61adc345838306fa0dfc1648215049e036407183170eba00fc93f8235162e02b40aa83410daa0a6425a8743126e25ac4a1896d12ca01ce17c80728e870e0c1c0861b1d2d01be12d81c30cf6191c2a7837f06fa15dc1c1806e8b570e0c2d5806e8c8b184c68686fa814b029406a81c286d3186c82240d584ae191433d40a5814a0c3416280d50d4e0da438085fb0a9247d43228743037d1d1633b81908e8717cc2fd83830c2618441c0825b03221d54177832d172d14f63b191a488cf119c94243cd8a7a0f32378c8bd1b651a6e23e85930de10da616286a70df5029605291870d35029634d80d5014a19f41b4864503851bce7858f11098a3c1231dc1ab1416288c50a8a0508fa1d8c2de859b063e469223cc7630b7a11f48d243258f960c943a940a5814a0da431d861486d319ec1b48742814b035434d86f3014a11e412b81bc8d37245437f86fb0bf61a6c30a863b0cf60da43128744922b0dbc16282c90cf619140de441588fa0e1c07b84148e8b1d143a3869b19ad14962fa86030a491f5e20c81b08f1f19fc3c7411d8cfe188408e42e387f20b8c432445989b630da22ac455238d046608c8053050211643eb48fd8a1e23ee26c81b0919f1c9c46740f985b615ac1f78849109a1f3c872924902ca099407c878291eb143428f81b081ff1c9487990e50c4a1a0c3aa81e30e3a156416680ff094512b62fe84ac91e711641fe48f180a2108c1ff45b980a216e2214c46d085123be143920491db148485741cb8aca072a475cdc9056e3692472c75d052e3432471c1df0c0123862b390d921ea2c623bec1850ef9233e0c28af290970fb442587d8919308c45df833903b922f60838dd0916f0b6440748b58c2e377a1b1c08b06c6194244bc38118bd225600880171ae9224e4498017002a004469e4893912635bc0068df89127004c0078d4291230a841ae827c90f721ec6d8800f1e3521ee00b80111ae521e67cf8f91013a3e6a43bc60322d521d62e5925690b7060c275814087630ec424e83ee90af145425f88518976219498585c70b3e4b140d848418aaa154430185fb22fa10ea1bac1ad06e90b8618082e0907f171c24381b0904f1734194481d872a2e32082c26315a2041240dc35d06d208da31cc411040e18e2403c35b1d2d17b60e181bf04d2077c08285ed0e351fee34284bd097615bc28281b08c0f11c4303824125751fbe1498297041519e63aa862522324a1433c92228fd70edc43283d10a3a06c23f4c4211ef508361db83b9090e08323f3d2d7038515ce2b9871503621254331458f8172163c06047e1880e384a3e9c6670e52198a3e6c55910f11ef62ac92028f63185c7a547a98f523e5428b90728f53145428c8f848edf219498581b28e9f15ec25e4691867e1a423a4c25b0576064223cc25b014a2c7a229c7550c4a1992113d11511c2089a02fc47900be224c2294731809e068a395c3d3076d1ca619e875e8e270d843af470989b20e72230c463238e136426a846103610dae1b582b08a5b01740778d3c81a714b44d980d28dfb0b240c8468f85fe1a3a168c1ab0b3a49ac16846f18a720e1c4414591835616443c646ef85b2412235fc3871e451a7e34f86bf153e162c55146bf8b1a164c556469f8b2e166c2c88bd08d23175c0d0468d8b4e194e24781b08c83013c5f0830f0109121657f80f70b2a1a448e488cc81a7121406943cd855e0f322f6c4c10bd9082610491828c671a1428884be841345c4104463186020cbc0c8460ba1ca43cc460826509461a44386460788e22af45f24605a5760772300c1d903b607040df85f9866a02022f4c1b10a1e34b22f2c7d7064e06d418945e389aa06c22dcc6270b63108c0fa458f891a03622b6c70f03fa1d2c10d8b168a6f163c0d680f70d220dda298c489036113a63918e9689bb173c33144cf9a4e369225acf171e4e3b8c0518f0688b717342e7866a88a33d6c7b184f51eb910a622d81b0883b186c7c64415893a33948b6407580ea068a1fdc2570ccd0fc63fc87d102c90f3607b814a87673c7c5618f40874b16dc3a8439b85ae0b7481d437b85ba0b5c719404d8c3601321bbc5b3093a14c4583887a86eb14dc41340d38492034a1b8c36906de09f21b6c6bf08150dae003911c86cb014c0288dec811f04ec0a08551011d0d8e2d88acc86b71a0c3128ca2869f17341cc848706510d2625d883f097d0d1e34084db005f00bc25d4343800a02f2017c02f117902060178080815f00bc0574329805e22da182c02f18110ba6017876e85cb00bc4d742e3805e2c52170c02f0bc504be017812e85ab00bc89242cf805e107215fc02f14f50ac601785b8842f00bc10b4281805e137212ac02f24c1082e017820a849f00bc960424d805e0db2123c02f08a10836017839a840300bc64041f7805e0eca0fac02f06f507960178376836f00bc1b241b5805e0ba20d9c02f235d06c601781f6832300bc0c841af898a21e20d3c42107390696106825b037d04660298348814304ec047c2bd02ad01661e9881e80671e0c41b83b0805f0e9434f83a5005e06cc0db8a310066185c0474033805e06cc0db83a514620164019409f88960faa019c033187a3184645816b0141023e047803307f60284629408f86d60d8c0d2802f06fa17e4300809f011e160c91a857e811f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f7a070c2ed01c2205c4668735160a056455740e185da0abc13b827301de097c53c40b58c8e0e5c30f80b50caa0ad49498325027e15f41a580cb01de290c543815f1559032e4f18a0502be287a05ac647016a273431d8a1c816b191c05581ad016a03bc7a540b5956211e418f8a8680ef01cc3c7815480e71a7466b4037848a1a2c12d867b0c8e187c31582c9014a130435983970f1e19f434082cb0dfe2c8c2fd85f3006e01140aa84c1015601dc05a80730196280c0ae8581142d032e05a84c1015601cc0708b9902ba16045ec407381fa01cc07080cb175e2f141c38f2305b63c12065c0fd0356032c5c8810b1e8a0b6c785410b893a16045e440cb88fa042a039c0fd0356032c0398a11144e042e1c38c73110613c478d40cb81fa06ac3b2868f06aa23342c0886b09a60e1c2078a0d06ee283a05ac1ab098202ac05a89f313f627c44fb87650d1e11f41c388cd11a21e3443584f1099902d626080ab01e202d408580cb167e05742c08b5e82172d5459d82b502b22b4a065c0cb0d1e2334435858109a613443b88387093a0ad45e540cb96d22d2415a9293070e04fc3768ee0816b03c40d584c101561d8c05a8b5316922d842de869a816b1d8c3a580f10d1e0d544668d3710d6160426984d1016a032c20785bd06e902d65a8849d169d01de26080ab042e01dc94982010ec616f405a8a6714de29944e08a6308fa0bcc8868374816b1d8c05a81ad01ee0384552869b1535038607b82af15fe0be448b40b58ec6130405589c9138e274c4e2847d070e2bfc3838cf324d501de10b80770d8e080432a82b5076a0c9409f857d079a02d44e889bb02be271205ac11301ee3b8c27a8ee680ef29dc53a89c314fa04b453040378592096c33d84b505920914052825b0cf61304359867d0dfe17cc2fd878f00ee4a4c01b8045861e060201bc0a504b619ec12284c10d6619f41648b2300ee1e3c37f85f30bf61a0416585810c8e0e5c30f862b006e084c0c8804503e23b5c1958412808b0fcc02282a31e423d0c083829e80df084c18240378a7a0f9c08583ff1986038400280491e9601d405a8201006e445446c8d37109e01bc07b8aff13a501be533806f14c902d60d58414808b1304055802d008a02d420ac0fd01e212144fb40b5898202ac10082170b7a02d488a88db024a14b423e8a6701ee272203bc2c9048a029412d867b09821acc33e86ff0be617ec59182cb0d021e3c32383970c3e01dc3af8655056a0d7409f83250afa0cac16486ff0bf617cc2be82cb0826060696a818088270d2c1e680f713a2272479c89c6879b299c5368f3914c90cae1a580fd01e20caa1a5cf211e863c4c0518eee865727cc4fc8f3913e10c962c083f880ef17cc2fd825b0cf6191c26083970b0218ac195802d0a7a0c941e68077082a0d2c27f4077882601dc2db8aff11aa4452209c4ff0a6e2d8c2098b4a89ff28a45098413893a0e1c82c43cd8a7a0c9420983cd145e2d940968bca879b01dc57f88c7119a459c0929115079a13fa209c53d082a2ffa122c25b0cf6013416482450df6335c34186cd0d9e104a29ec58b0b2a164c5ec44ff8b7a289203bc4ff13ee27e44f8849d00ee121227fc1ad0a7a177423e9115168a2cc45a388db093a044c27f453d8ec602d48d285b716bd105620a911511b604942bb81ad079a14f423e8b488aef289c0398a2d1422127403b80b4882b16dc2de8bf286972da45e78bf9035a1052192c32516aa286c29b8be2864b0d2c5a98bd714322dcc19283cc86970d2c5a88a170a6f0f344698afe869716dc382911511b2236c69b81250e662bfc1a58b4f13e62ccc089814888f32a7c5558ab108f22a52296c9c7079a299225ac317049d104e12d867b08264b545bc824f046a2c5c0568155068112164f989f108f227f2209c25b00920cae0f8879f049d085e5358aa1156a273c0968a9684032a9c4ea8a9d14e22b04096c387090901be23e806e81972d8c59f8a6b13ee2d1438380f10d7d02d62de853c815702ac05a85950b2e2a9205ac0ab153e16745e940ab8b2616642cd8aae80e7286423e8a10806f16f42e189e515ae2bec4d08a4515ee00dc296406f870e104a026c25b0cf60b2405283810c260e0c0e18647009a1acc12286fb0e020a343a185fb0be614bc2a486450afe2e1435b86130d660e0c1be862b0d3e02ac0378c6f00e625a44a689711272255c4b688ff0eca11f429b40738012001c3a98073222a14f446c8d37016a2bfc4a5847d12a902d6499847d126901ce18b831f0656080448c406f8012001c4a2894f12c2258c4ae80b508fa1c1423f404d84b619ec0e1864706fa0dfc16480a50a9e15dc06586ff0b5601bc2c4859f0e8601340398299049d01ce16486ff01561b5435b868b0c5608fc09683170f4e0cb40f88049096a085c3b18753222a236446f8d370b22240c488890d00e624122c8c68f12ce252c4aa896b08fa14cc2c847538b6e170c49142179272244c07788fe825b0b2412740ab866e093a026c25b0cf6070c164854f0dfe1d0c03785f107060024309837f0c3e1b94434804d1a3204e4096866b067602ac10b8b78825b0dfc1c080ad08e901361c1806f06fe0b242a786ff0c26096c33d81c30e861b9443480a50b3e078c323837d0aee16ac1c0824f0f4e07c4024812d02aa1d4c0268e968ea7250c48781591245) (ReplayFast.packedGroup 6 0x1d5c0fb449188c60edc85785470c4e15e42b9443b88c60edc15f862718d2123c8aa849115720fec8d3843a892312440e14493a4f62e02248c36b08c60edc3138c6906e2454433386630eb21c54066823707f206fc0f59254819b02040664485a0b218647e1447f9d3a088c7d7447d876e219428e8652842f118c31382170b921f021fdd19307f6086223cc0050322124c16a40d38ff21fc43cd888b00d6034c31b446983ce07a40c8446783ce07a416a827b03210c9e06b86408233014c2108113064e0e74632811909c5117e2b282d909620b642b286730d8a2e82228c7f503f1094e12986fc8247114430d812288a3388c30b8e1a8877206c333441d8ede1b72144c35f0345045614482d70229105e40a92a310c9105670f86191cb90ab616e8b0c833f1a5c18c82ad033d104e3bc8783108e103e41a924287e700fc09c4357810602140ff835687e310341eac16b00262be21e6c00522022224945862d0a9a11a40d843b589ae141425b43b1840e337a1bbc3d10a060ee21bac3d10a110dce60f8e8486ab10cc1cb435390e213f21a5c54714bd0d163b483788667159c5c54331a2be45e2195c0210f061dec39d88670f6a2f3218fc00505610c4e00288651e6601ca187c56f03610c1632781408607001409e4301866e49b217cc29b02810aae16c8727035d0a9615283d323f2209c1db4035855600d217bc01515b5083e345820e85e70ae4448424b8022092a13bc27703850a7e15c829e85db005c45c42df87024512054c55301510b46944841681c70e0407142cb8d0e1d3a157c62517810a862d0883e8223153434640e580020442021c4970086039213bc39d166e428a13ac6e50dbe21a429285d104e715240d8425f881a1594871425b8b8e393212bc2d722110916245866a847f15242a586df027233a2113c2870229085e2e684dc815702ec23980aa841f1bcc26484cb2009071e3aa8ce8835311440d48fd909ee3fb20d4c4f909f63f420cac41d1ec505e6197881b05bd03c628088248157117c0d8404b8cfe188430a878f042e0c2433f87370d5a0b14310838106fe0df41c180ab01e2012c275817904ae083c3258275032a078c37f41958bf6180c21d4179858a19fc0c882e10666047437286ff0bf60dca078c6210e421c742e4857f0bf6301a055c273091e1bda025c21700960cc4181404b8cfe1cdc3c786ad058a085c18486210c561a2c3818215037209dc0bc864b0156095c0c882e10c620c5c199915d01e21db4165823f00961adc084825d011a071c0d4825b032a25c44a6824512ad06562e181950e99071e4b1893b123e24b449385c3038e08ec11341a9835224044838913121214e423e847e83530e0c1bf80fb035205ac12f84c70c36391a12fc38306fa0dfc71b8e391c6a00ac30441a982d60e0c1be8e19098e3872078c0090cfe1cdc356868b0272097c0d4895b121a03c447c4277858a08541c1837d070209d408e8333049d09d62d0857f0bea10ea12dc91f124a247448d82458a720e1c12d41a9924225444b3895b128e25a40d485c30eca1a6a10bc67f0e6e1884141926707020e0c12282750bae085c39087390afd085e122828324ce0e041c18275067e188439b864d0cfe1ab43c782c5042d09d608e85a1227d091633f87370d5a0a0c310864d0922499c1bf838304ea00243c782c504ee091414f871d06721b4c150429f86020cb41828749093109de31087370cfe050409d855704ee1c7433b82e084ef1b4c92e42758a9209d408e86d107c109d62d085c50361091633f87370d5a499c122825f87060dfc294854926321b4408e424584be0912139c55307b50916933838307020a0c12285a10afd091631087370c9a19fc356878f058a091212fc7370cfe1ab43c782c50be61d5c37286fe84b7165426987fd0e59091608e93050666085e1808744840314541da41af8ce209920d6c3d922fa154402441818b8a14ac2fd858282b31e0c41b884d076218f2096c29705260642092c6290af60fe2089c421062615341ce410f904e0ee2085c83321ea0f52080c685097d03be1bc82dd07e1038e0288561001503862038b0081a310240d740cb8bea189c23340bd809e035c65d40b586fe02dc00540ad801e0402052c01f06a501de1de84a880e702ec43e80bc80df0e0c3428cd680bb00141a3404d809a3bb47c084c71f3901360268ee709963dea026c4c9098a3b8201bc03703850116164805c806f013412d867b0592011401b852f00bb034458f4045859232245d9828c806f096c33d8647009a18ac16480a5048a1a2c01b80730d661e3c33e86810dfe2c8c2fd85f30596011403b80ab00ba2d6c5a689f516862d64534876505fe1cd40d6847d11a21e342de85bb16ba19545ab405d84b619ec323861f0c5602d4065805d1446288450589cd143a285450287630e0e16f423e82d080bb096c33d8647015618ac07082ed02162f4c5e18bf1155e2fac23e87630d8e16f407788a116ee056402b805d00de2c144da8b17015a038a085c2ed0e6a231c4669167024a205c0858bed15561c1c0778f4c8217042c558831f0e0e16f43a8410b85da0abc077834504ea13e416d8f4481c302ac5438bab172a2e945d48b8905ee1d8c2de873508fa34dc1ba40cb8156195432b82b525260c942be80cb01c22e545d28ba915d22e74595810f0eca)) (q (ReplayFast.packedGroup 6 0x15641fc848f0ab615a42a38c6917b60e0445681150a4e05542f885cf08b60dac128862b0c8e190c1f2927d103608dc8d183170f8a0e9446c8d370e5a056c0ae815f1499045e23181790c4e011485784eb18d2044408b806180c23a2208bc38508c6189c08b83f9076e42bc247854703ed0ac665c8fac83ef01140bc83e5234e46e401080231ec9045e022849b02f2045c2c085c5215d045e022849b02f2118c31383810be20edc85783bd19d249bc4568fad014640f2088c2dd25a62e84430874b0fea3b7c335406181463aa2022c463008a4bcc02880610222045c00a8e54822f118c313804507f24bcc1db848f215e0144030838502f20e0408b8443250a17c45bd824c822f118c313804507f20edc03090af0a8e045c15883bd0806044463481f70a363e6465c85fe8563118c02283b7215e151c31383f9091e01841c28498822f118c02283b7215e151c31383f9091e05e4476851d03ee0932022c06102220e140bc84630c4e1564158805107ee0edc85785c50a8e16042fe85a3022e0f9432891a703fe011485682dd06f21fe43e891e5082a43ec7a14045822e01140e082690c4e05e41588061022242bc2e285810b460fdc32881ff0bfa0e1423183b70a8e0f948d380510ab231a4476831f002a0d9416e8b0b1d462c347b54045822e189c0bc82b100c2044485785c50b02168c1fb865103fe17f41c28463076e151c1f291a70702335c2cf805118d201140dc86b50d1223b436b866b04360c7c00a82ce86cb40bc7d08d0b1fdd0b3e1678f5d1d223ed4192c02104ad0b3e2a08e831a163a8a08bc2b108c6014431382cf022e06fc22083fa84ab00541038254859f05e41588061022242bc2e285810bfa118c1db8547077a01441c2862718d2199c33181150436205447683e509020b3c17f831f9cb637a47158e0f044e387217fc0150822124a12ac41104a90b3e7cd90b31d963fa4113902884ab22741c742179dd23f9a08ac17908c6189c3338663042e1ca2088c111022a0ac20bac75f046e19aa08ac46307760edc2818325061d044663481790c4e118c12a8111063e30dc8da84b917b64bcc02883f90806140c28781f7076e0ef419281b10b5a0b3c2d78589161e0e7c08a8015071e32e48ee882f106a009c3fa88131daa0b6c133893f04fe34c474c4115a5e6014431383f908060b3c0aa837b02ea39946f98115197238940088ace82eb056c31383f908064bcc02883e702ea0d943938dee82eb32e40c2801714762bcc5738aed05fe05d438285b50faa2bd442a8729089e199c23d825d13310b3e0aa82cf06f638bc6f18e31119e38ca167c015071e32e4754882f106a1fd45d88379040e3a9a12ac11108c646d43138179063e0ac402883bb076e143c28183bd064a0c3c0d883f9186e109420182cf071e20bc4198881044a09521d9c20713d90b3e1c28ac884ab3dd47b78e091ee21c9c31c406180c2095408882cf034e10ea167c463059e0edc192c5f502f2118c313848f092a0ff433386630776145439442cf859e118c8da862702f23e0c18f8c6909720fe461b850f0a062f6c0aa82ad03ee3e040d88f7f0e4e16bc2d6815b95e62a440ad8bb4861f15d418742cf88c615d42b781b10a06219212ac17908c6189c12a83fd07f201442ac90af0b8a0c942cf82cf034e416c71c82dd1e36115487d42cf88c6189c12a83f902f20ff485785c5064a167c2ac8051073a415c82d8e39040e0b740fd87f90fa243ec78d4255a15e0b3c030846304aa3dec06583b684ab0b3c201817908c6189c1db88ed0a3a0afc24780cb20ae416c71c820705ba0952167c06108c618ac21283b310ca142c23e406188c6219403082cf08c21084231841b092207dc28d83b7090a12668d383e48923151c3d0446180c20b3c0bc84630c4e31a41fc8559215e1714192859f034e3ab482d818505ba059c22ac7cf0fa21fdc461856c859f05e42318627076e42bc2a385150a1e07dc1fc856f059e06c20fbc425083606c2088c4630c4e0edc857850f094e04441fc406183ee018421dc46108c60edc85780cb073901860bc84630c4e01841fe83f900a215d42b783b7215e151c28a836b059f12543e9406180c242ba126c4552509018623183b70a1e140c1678515021231a4313846317b6100c0bc831f091e09340888443186e16bc2d68061055b0b7452a406180c2390c21d906480c305541568eb120c638f48048021030a0a2c49f8a3b17f6018440842ad855a10ec6f242ad82aa0ab421dc20704a90ab64678e3e84ab07ec3f8888b250a1ca446b41f782f2118c63482ad087609549798051076e42bc0658ead20b638e40c282dd040e07ec3fc87d102c205ac78d40cb83ee173c06544558e521d7c33383612445089e16c822684ab118c12a843b855a05e4231862718d20ff41fc80510ab210ec756905b1c72061416e8207227110ee231862707f205e485785c5064a167c1ce42ad82f2118c3138c692166415c765928b1cae10ec1fc872b0ab2374c00682ac8877118c313905708aa4a141db90af0b9e07da1d9c7e91f3505e63138381232a05e21b5c1b1088617141fc42af87660abc82b84c920c10abe26388ae82f3118c1db90af0a8e189c634836b09220fe4247843b084a10840d883e5055e116c2e786430e3e469c0bc443b88c60edc313836b09220fe4247843b250a) (ReplayFast.packedGroup 6 0x1114198436ba34e362217ed26903d60b6491d42018a2e03a440f810fa55a17cc2aa8074807704343c18003109a1e4c08791ed206e401c30082a506ee08340ef8da5077a0f3c01d80c51c5a069c0d88ba30a1e44b2087c10d23da0dfc8f584030812101c716903119ae4b5406392d708d23b5c17e410d86fe04341b582010a2a4a7474a810f23323a321b5c10d1d163a6c10085150d0a0c7473d8865088a03e47334201821a17fa0bdc6850a2a05ec2ac84b7258a13643b7840482f71e0c426851521c20fb4222840304020e741b5817b072904369058fb7021a008400c8f5f1b3210fc02c8fc5063a207c8da83bd088a4734201840708123fc470f92d5018e0b0496b827c8adf20443fc856e821b1e0c4268ff717460b6c22291b50219134e432837509a515ce2228ba28adf0b64665456188122012092c4d50249044626a81108a93006c2a442d38d060b4a1fcc42107f10dee28b837a883310641ce4063912a018a2adc4d511f9064e2d6819289c7186c271444f8b3e113a0b7c38302dd107e20f8708847f17cc11f455786be23922a9c56b21c1154604c84128a9f3df46d98b7d1e390cc65d192991092086c8728330821b3d7c749810d1fed11768e98d8085fb3db481b81c785ba043208fc11f1aaa00846bf411f8032006c73e40f58c4a2f94335845b038d03ce00080f505fa1284079811e87b711748e342b18562208c1ed4549828a00e2039ca5f00e515168668e5c8a7b433471645399e4e02dc78d4537a02603a47b34531a30e4032297c783109a10248f98a2a8a5b08b40c84527803a009c6c2451b8c3641b2285c01d1ab9142630d90148a0b41dc82a82a51ba114062a786dc848b18943aa824508a50bee01182fa89ff0e0c8c344fd8c323e9a177c29905dd13ee245847489f3186481a44f58c324172273c56713fd127629a84c1073a100620184e685f70b5c8b442e58f0612720dbc6870af618a400282fb08020b9420f84b7036e45f2278c61b20ed11660da888885cb1a1c20c85a7084215ec22c800505c911662bd845919a209741e6c5cf23ed014e21180530799138e30c908289bb03a465e44d7886a2f82269c4050cb6185225ac37f19ad12c62b290e0895318943aa8ac4893b2134515449985b20b9c92791088543146415040cb8706032a24ac1fb076b49cc3ec41e5976e1a620d9c6850bf617cc2c183b4821f05d428a868506ee0ee49858865080a079408787090365124e2e48404892317f42c14485a1e6476a240c863236511f604c83fa88f70df466b417582ea0942231c407013d017e31b85b500bd10fe28b843e863b145c18e80e910a1051e204814688c304e48e0813c88ab187c5ef420d841a0e62090c12110b9110e0cb80b885431a141c180e916420a6c08086e50c2a172438b925a84a30b8c8f18377054221920bac5150a1e140c26d825102ea06c221fc68101d2214440c43fb8d0a215a1ecc4d707f5057e1ec815e85a71d54169854f0809062e0c5804885cb1a1c221843f09b6135431482e523ed113e25388728877145c07484b884e7171413944258916199220ec5cb0b05106e97f877a80eb01d409d42e98d0a12f41748100881f174c0ae4151a24646ca06dc0db02a1101636e8b250dc90af60ab8151057a0eea1cac4d907290ff6185808a87f71a143fd8575097906ce24481b287f3188c2d443d787320e748d3854d07c50eee0749104874b09bc155411189b20c3c0d883ff0222001425f43978c1e199a1cac68508390dee074808f0baa46d21b5c4d507a20e5a050c0a10281043e3428487096e0e5408743659b92051479a43558b4e178a0c9c1930e8e0c340e1435385ae0b7480d431f86e20c2410c42e389b61a0425b42cf897e12e43408740820b0a1c08242bf86a620e2158c48f07b509762a288fa84a31a048e285ad23c508de84c90930e4e42520fbc1b107c613641aa41a789b246120bcd1f9065105d61e78397090e471a0afc3d7036104960af84d9024a14c41cc40e780e6039c92983610809057e20f87d682b70b74454912f1dc904566e380c51d7d04462e285cd07f1014e02988f281971a0466b40a99642146426087cd02010186426840e808b189c231817900c20edc47688650a3a045424a8045243a1c4c942404588c60184432850b0a3a0edc4768115092a06c4275804502f2189c21282e3034e04440bc804500c223b423188650a1614741db8115092a06c4313842505c6069c27582bf0152056c56340a988c60184432850b0a3a0edc4768115092a06c4313842507f20b8c0d383e50b46156463482bf04ba01140bc838109d619dc24d8cd7234e19440ba80a9019609a40dc80470286057c523922b02b63c520afc4c71145032e35a868880c30afc03040639cd6003c6ab4061808a05e4231862700c2018c85784eb019604460ad905e8197118c85783b70c4e0fe421080ca80c742bc2ac8061008a05e4231862718d213ac0af872b0222390c7918ac7022205ac75980631f05057e022849b02f217142c085fd0bf6118c1db83e502f2011424d85c50b02167c123415d8db24a4a08bc015002234ea030c46302f2189c02290af09d6018408b815b8ad2044208bc0151c2a028c7194061808a118c0bc8627070a42bc1db83bd09d631a408b85590ad20fe42018a3500c20ac423181790c4e011424d90af076e))) (q (q (ReplayFast.packedGroup 6 0x1584856416f80e64a240b78001016e200485384071caa005410391ef13d905be000837f1f86415c16b861920b216143e18e392606461c763407386fe05ec12c831d05f6041c00582a304d205bc1bf8bb30c3e159c81984c500e62c0c3c08e2d08061c9410a8650863b09640bd82fb234e3a9418e903116fe40ca18eccb5093e1e1418e9281206d0c767dc84071ca6131c778416fa34e05ba17dc17b200d0966130817b94b200041458ad9063a0964764837f000202dc00582a304d24a7417d8001215a05ec8d88f991022183486c857285f700047f78e9705b646c440887d121b23b945d184c31eb909660008ec904b2000417d80171e7d09660008fe904b2005c77c42598002096218ec00115b2085a151d2d500a90a2e000905484c300048134259a3320984290916280e70054068400180e6145c5f28000849b477c7104073800243c403940ad82d602b20cec56b05ba4c0a0bac56b05ba43ea073c015033901ce0399035063a01cc073416fa06a039e30c8fb680e701cc27e920b01ce01cc022909102ea01cc905800117ca0dfc23e861f02de0dec16d856b20ba09642a241758c3201ca073c00117ca143c28190cb08e247e41e9855b0362069c0738005005e0e743078431049901ce9058175063a0a8c0aa8f5f05ae011400090cb0df22f94287850305163ffc7f1856b00e647e42b7855b21b20f941ce4073808a3f8c86584711f960964711804f0f8601ca145c2d7008a0a2c49f8fdf16da203445f82d70d72316c7fb4175863a482c1bf868119ae105c0ba800109fa11f6022861906fe0dec84882db0ad6417485e82590132151220bc37f0d02335c0ba8f5f1fea0b5c022893f102243648f38ff71fbe3fc4203880487f7005429743e5880620121cac1ff0bd904ae00a812a83db07b40df431d800211c469585d9241608cc20b8b1684b328ac424884d0f9e43943df419d88124374515415b84ae204435d410fa47a0fc202cd2ab033a0cdc3724001808a0e540ad810f00b200047c9415b8002043c905815b04b2408c1528dcd214a15bc8c08f3a84b3000480f810f24160a94000847f1b92003c79a410f800209640878685063a3e4a087c3fb021d0966905810f0002407c1139098821f00041bf84b7021e3f047f1868519ae11f2087d20b021e000425b90a520a20e7c12c87a907ca3e5212cd023234e373444a802105b23cdc884881104b111f623e8fe0896f00049058fdf096e00047c9851707cb03a41dc930b1a5a469c1f285fb0a9a223225bc001234e407c000904d112a11fe699909887f7000484843cb836e33421cac0011d810dae13f9262836b12dc0da4251801e36ca0d9c551072900ee77980131c310006905803b00021454342815b10ca1114128836b1d6606cc74e436b802e39a40d98e7884a3000428a868504a2219401d815b088a0dac82f81b3200d0dae8d3851510ca11141fd801701320dac7788f1504464a621b5c685036601bc7a842518002056c34285150076074c21d83cb0365080644a8d93001e3bca0adc6850a2a0dfc12884d2800300042bb815b00b20802000c03b02b6016410091a708fe0dac00b8001178d11fe8d38fc5234e0eee00b8efa840308040ad436b800211fc807923325310006111800105ae2fbc13f83bb030648cc3d1415b82b60a941b5815b82b615b42bbd1a70bfd15b60ad856c822f045c6f2800d1aad15b6031803a82b7056c2b691a709fa3d7a2b6c15b248e00ea2aac8951ef912de00780131a7d06d66b4800d1be9056e0da84b7234e3edc0ad8619207d056e2b5822302b5154600880151a8112de0da803b1b4a10fe0078f0c887722546ce800f1e090e6e6d2800d1c590e566ce800d1c4d06d60da837b02f70a1c0bd437b8c3243121bbc3771b7200546a74377801a004472141b5836a0a940da836b86d6069c1068377079e17a21b5c28d00750bf617e8d4d002635ea17ec00d001e380a146c28d1aea004c6a5428d801a003c6ff41b5836a0a348d38ff6851b00ec0e9c89520bd06d60e981b505fa3f2c01d80171e01074e01d81b503a622546db41d38076003c0088f20836b0a2c0bdc18505b615ac554403b851a1a1418e803b03a63a1202cc5171a5a016201dd20b036a00ec146802706fe1a1466b836b02ea05ea0dac03b050e009c0e981b486d7074c74e85511d4d0a3601d81d3105105f60e0817d0385074e90581d3051a1a1418e8f6d05f600ea198c44503650a360e9803b00461e0c426861909fa46d42228ba321890a2630c90bc83a70a340e9828902ea401a144c2890076008c0bd828d03a6071c80742bd83823cbc0e1428d86fe0a24342803b19ae0a340118551038e40ea146c37f05121a1466b803b004615441cd8d7c85130a240e9c03b050e1fcc134803b00461dfc3f2802303a50a2627c803a80b303a428b805906ee01d415e828902ad06d61738ed480774a1c01d4097937210345c08097242d06ce2b58ba305b6212487288c10bcd043e28a930b0772469c087817503660f92087c68506fe185428a83b925ea196c32f86dd051a0762086c4450ad900ee01d810d1d4a043c8d38d5e821f00b4198851701d2207c0da810e866300b476a8373093100ee086803b00322b7c01d801900420cc408641b5a34e46d440f80e90a2e0ddc30081b503d210ec0ab837b00e90cc6567836b236a) (ReplayFast.packedGroup 6 0x18ce24986328e2f003c6a3406180c21e741f84715833a4122346c68d08a90cbe19781ec8e27003c6d641ed8322082c0f641e583ca47fa34cc4cb0d311c4672380131e4d1c262638e528e0f3c940098e448e0b067470645ef8bde41da380d0bf00de431237fc7ab19824902368ccb51b19188e90381be836f003c0068dfc822306dc1a381108443113c1f1412591320882088c687022206dc09282ca8b3f461c8504501803a11c63bf8811151d11be0ff918c87b715945c541138842044a086c77f0ff21e0c46282d90aca0434258417986fe22b433e83db08de137c2968179073a34540c9847117ca1ab429792fb0da21402296c43109be0e72280c669046a14b21eec19307ba1ab2227c5f30a8e160c171422183c61d542cf844f0a02138210ec623084207d2104d1090f56490410e822104d609b410441518812131c0a8864e8dfb00041bf90b124ce42d237cc2d90f551bde31388988de706fc2208b29008d15ee2bd86428ddb000403785ce8d5f1214590925b092717cc2e28492806f00dc12740d58ef61de416c9126806f187c33e875d162e199424580d5006e1aba36ec02b003a36ea36cc4c116d503862b284c501c2182c81846d7880e212a1c4c56505b2099487b881121b2193c1c481d08dab159416c8265101e204440690d90fea22fc32783ef16221c3423b821d10a504ae2b2812a8c63005431881d185b2074416c82e7039a4422318c409002a41f403991eb003a3762305c2d90aca46cc30588670fee204c3188b1086ef393c039837717f91b4e011866700e63ad2363c83321b21b1a367d18720cd1b36000851a8d8f005420487bd14551b1602290148d87131400e81468d7f0dfc34d450b8046142a35dc89700e51ae610581be8d6b186402290508d67016c2264351803a0d4234fc11b2099170e2e191ca8d3b086c2298245157110163aa8683048a19ac43b84750b9a1012221c23508851a6e8c384f88d1f008c00e8d608d1b10d410a80c7231a45340d2c1a503e119de02885b18c5216c2339c805117646c2113c1c50c3618b42f59015044e3e22338c02b004e1b0a333c023003a356a1bac3751dba47e40d845cf8c3647ea1edc3db08de173a32fced505b23a9232dc63520d9088e0e285eb0c5a405411190808cab186430d90868ca70034217464f8aca0fb2325c635213116f68fc85bd258a4be2111c2d90aca182c3fb82228c8b01142f5464385b22bba320d0d921ea0fb431dd1892365097e00e825e8c6307348bc462d8c364212304c0452131097e006825e8b57424402284e2876b159416c83b4884f005c213424d870a09320fbc00103ed031600680c481eb000407a4549801e152205ac00101690ffe01485aa80a7014c1ff45e98002261a1dcc3e700e502de00080b6815303a4054417982f20ee22f3c6bd10ce2e2a1dac3b5220d01665ed80588af7442c3dd422384462c4226cd18709c50fe600086a8879b00048424113873a0e640898c0107f10be607482f88797185c82e412589b215ec1e583cd02490eae86c90f50efe0eac8c543a994ae320a1d1d1871bbd056600f83c102b2092c1d483a28bcb007c6a945e39bc20f0482f45dd88962e8a2ebc7d10ad643ea2e7c375036114e6094829b08c10d8e021836288fb14e40838f1684cf0b6c2b492d308fa099a062c019018911f623e81668b87111458987108b7b10a43f545bb8ace301425145b78812411a226c6831a090316062844c8b6b3a8c0838e9c88b3368c0838d9c87ff0014945842308b20ffa2d7ceb7020e3aaa2d6c04500e516ae010801b1ab116a6000839d0732135424b83e28b47187c23d859d8cca103c33345998ad61f622cac0010b23158483643018602161a2c5c39d09be20722c4c009230e15f22c0d0150afb185c81a45798c2e40e22bbc5670096130472984a30806218489082828abf0ea445543798ad62014201837888d72cbc1f64379800a0b741bc855f02c90c061198d2b08d6189c9488c99060115ce00d814514fd15b6041830b10b1158630b90968ab7185c7d345518b4215f22a6c0d7113d151606b80468a7b0f046e4452f84f61aca242c0e90909145e00c82568a2b13244c8450f8ad628ac88b90fa80f3006403c450380360bd227ec38301d222c207dc5070361024642480fb0121134e2f98156898703ec96342f98a3204a4242887505f112de007849c890b1464080447f890a2aca23ec27f10b501e6006807888bb003c8844457881a004c374443789820e9217acaef001a43a2088c4210c461a1c17a81110bea049220bc2db07b315a487d43d3802643a45c04359803e0d62187c00502321792174c62700a2115c17483d9061d0e366a880211ad10c766ab802108b90bee262838a85db0a14856415b8efe056a172c6e71d590a8e263883a84c3131c1c54259802a0b920b9c0231705028e0108bb1071a000c42687f90f2e025a039c2a5014601cc80f416f8ff222a2051c16f00e6098412c80a30c32425c1128f93106605cc1de82ed1e69098603991a71fbd07460e881cf17dd0966039904c81eb11c407a416f80024234039c2a500e605bc86583bd04b2401c083856706fe039c29e425982de09820bdc00501ae085496a8be1010610dc8d0416f80e605bc5f284eb0d4622ca0b7c07302de0a2c00091a7016e200411290d900020dfc10b929d1caa)) (q (ReplayFast.packedGroup 6 0x79407f837f079103fe35f83b90c320714104822301fe4b5406380d3240d03fe55d83e901fe33d434740ff802e1ebc001877b217621fc07f826f0d31088e1bf82c084130ee482a887b0a1642ac85484cb04e214ec85341e58a66142402b861b09e23ae48228cff1a06008c3d7801705ae0822086c173035e0ee411181e51e3a1ca47a68f3f057e225408641e58772088c0f281d120be3b5486184812159079643d800f03c9088e7869037204e36943909032835f186c0d7901482e700041bb82230ea2019430d90811d7241140b9907e844700040d7c61b0a664114842801703a10416068837d020a1b340d781c9a30e16aa0d7cf3508aa407c8469095046e426413784c905b206ba082c37d00720344082822303920ed41e4d18709650ed61dc837d0c32071406983a3003a003c3bf87f9076a48348dd43b5a30e17fa0e4c1c504460ee434681c91e1a0afe7398f3f1e923d341da8f468393088c15f83b9070a186c1e481e50392192a0f2cddd03ca37821e4c50501c242b215fc3b9044f36941e4902684470df426c861b044613c2082d20b000200e427182270d0a1aba070c00f03a100e6068803901c21b3428d807310020afc166904f1e32412c35a8daf04de13242c281051ef10afe80181072039038601c80d1057e0f6c07082cd14b24152160d18709e90796264860a81c3071416082bf0c36138c278907f210241140708533098a1d3c465801703ca03fc41840e18c3613c4840904501c242121edc1c507b60b0696a80c7042a0dc4160827d0616073c90343db8c360afc000920b0a661d3c83f9081208a18c484242bf809e186c1bb83db25aa031c10a82c104fa0c2c0e780890876100c15f880108b200748f59006857f40647839001057e367a1edc3770c3214241bf83b9100210ec2f485311e0a402c80283db201d00e606881c5007200f610a84d70d1900e61be8039203e1b342d59093211a425479a9187099209bc155909880730e141be861b01a2015c2808039007a01cc271853309e2461c3a786d5210900f628084950c6a186c30c90ab1ba2161401e44958a020e141be861b00ae137464d8f2d1e563c9c8c38f3105b21b542b28269196e125226ec5010c6a186c6de857320f6003c238447386fa186c271853309e236fc8c381c9210900e630d8001034e137401c80d7035a062c2718f891a2a057c47784730eb61f8a01cc0010936186c2998dbf00723e22280c61b06ee140403990148a030df434d86228793072481b43778c361d2217dc0e921990b3605b8800841f461c74341cf809e28220bdc17b2199034e1b7837102f9034606980d1039e01cc28d41cf8dda186480f81cf041e14ec84b420f8dda407c1078f3484c3007429386670b0a3732107c717039e18246e4801d01a9073e30d85cf20e21c1c792906b1b761b7413785e70f56156416682d906b641d2068c0d30a8200041dc861901a214ec17e86bf041e073c1308d7b1e423d4c3618f4284c314ec30c83b906fe18ac17d82610c321b3c2808db685f70ee40008dd720aa0f2437e41cf85fa00041bf8e59039e3534730801d1a25083e00081c502a318d410b40d1877200041cf80d102a2224c10781d106ee180c7aa82fb1e45180e0e882610772000483486031b710dde7028e431cc6353c264801d06ed054606883b90002054432a8f4d1aea3cfc00e86528cab0abc32590ac82a337fc6a58e5f03923952068c3b900020e6c32a874702a23c547888f0501a23c2a0a8c00107720e6c3a381511b4640ac1e490048cab0ee400086239b4a40dc78681c9204d150606985410a66186c724862306d20194204870909e1188e1be85b7a53a138a2a0c61b202a39243168533055f004c0e840d3838a034c0398622839b0f4c0e6873a81a7146c0e280d30772188a0e7d1871c81034e299874d0c361d143a98351087a13942db850901a60abc4a7865481a7004c30d820700be15040698b81039e07343a7873a86a30df426c405f8c3600741a8884d111e017a32ad1870ca9017e00980030f2e103410383d308ae45cc02f83ec8ea7186c7244751800214ca3a7c26f210116de20685b68e9b482c3a2474980024052318c4cb0555083e30d820f03a218c482d420f83a2396a0a8c74702a240f4807820f071505460a883db20151d1e7158e331c621dac71347458e8a01cc3a3861b0c5a074480a474780e6186c29980131c911d160e286228af71c9c2bd46238e660dc418f86228e87003c0098d448e7336fc0068e488e5b22543968dae8e6b18a41c091948e67070c0e0817d06ce48e2396c895001e3c622dfc01d0f5e41120dbc1b70b7e35ca301cec70bcd0fa60e285ff05120fa42594173880e05ca2f5c61b038a41dc2f5906d20fe0fa429940d18aca03420a9c60302a51cae98b815710820e72394c023003a3542392c00d1bf517b612187fe8b7f06dc0098d488ae700ac9284481802e456c2f043db89920f6c2408861039e1fd445445338c363ca21e4c409057f00745c141c9803a1c9201ecf991e7e00e6007801d0c320e140a2918123b61ddc3fc87b50f2a17b40ff81f90392073401e803916fa15cc29984830b7e0afc1e44395a3b61ddc92087b50f2a0e52392c00f0d7a120442684c12412193a090c4c902422aca38bc0130e2d1c862b285e6857b0af4185918f23460e7238fc38319ad) (q (ReplayFast.packedGroup 6 0x3a12025d1a70096225441d41538c3e046c3d3871904564b641278191037e09ec0e6840480971304262804b1da101c6340920b000201c4002815304c2136c8f1917d091e0f8c2fd8243089e08741ee426180e203a49058153000208dc03182611d7a035474f42618002482c00e8e9300e203a40a98449029e09841ef8063046e055406a8eb31cf2359c74486a5028a0b5c500426187be39a473e8d55243e0514754815505ba28020a9c01d234e3a4a038c01d1d260e0c13082710f1249f40f582790016054c038889e84e3000475c868124160d1c130800107be036c7398ea51d5e3a1476a8d5f0d4a051416d81551401098600e8e9305f20fe212fc00d0036035212cc017082508de1ff85e51d0108b61168d5d001a37a2116ca991d4508ae0e081c3042611a2113cbb31fb1088e000920b20e9088626981a2843f05f466b82130fcd046609c814124960b0c08c417d8e323b5c0c8829102f907c600c8a98835f0a440d7417d9dae11a40ed40d382fa034c13e81f10881082600f80191d69074615c8d24822319dc08841bb8f4e0724202822b037607360f486b283771e9c0e4821f0eaa1a0c226820b03760b8461941c98892119c35c4153913e4b440a98b78837b011408941af852a093a0d6c26f002e1cea09aced70c0216f40f484310e7a093c32840f58dce2f94695823301ea181c09a8cbc834b225468941938a5a112430f820d23f20f4438c81b11a5a116c118824f23a206420c5c8a91f7905ee86491f5038505e62b785650c8105ce00a80171bed057e01280211eb504ce07383a704b103be06b804f0ad60b741ab816902ca03bc3e781ff109211aa086c1570eda143437040ab9c163e0c0ce8f7e810f186c7c4405f80a2108c4448043010d00e60f2820b23a207b200ec01d008a00e201ec5690fa243d426181648073007401c82df09c50076055837f003a00f401c8bb30965007601e8f35021a017c01e80ab00e60dfc1e4801d1e3a3d3444a80d4821b02ac039837d021a017c01e83c902660e1402b8039038a12cc7a6817b023904ce0008f3e803b186400e80270e5235a42c28d7a821b02ac039803d1e8e00041bf8dff07923cfc6ba825f1e99038694a8848815700f4299405f9e1a00f602f80ab00e600f439680e106fe072480f904d059a043202fc0ab007232d402f80ab007a01cc01c85ab1b9205e4007810c81c3017c0558073007a1864130871706fe072406a909880bf407c01ec0ab00e600041bf8039038a017c93381730316057c01e92d504d20384099415f86fe062c0b9861901c2057a0c5c03924ce2ecc1bd417380722ecc27c41339ba237841c48db280bf186402f8057026602ac039803902e6062c00e800f23d9062e1bf8ddf074619f43068521066237820b9c61900020dfc01c818b001e07440b99275001e00e40e2828716fa1fcc2758269038205f408e82c90576177a0c5c039038a376c6e88d891bbe0e8c013811d1bc21ebc0bdc2690da905ce65a8fa880bf07140c5805f03161af4426800f003a02ac0bd80010072183422281730962064c4dc8cb5217d064e65a8e5e831702ac039813306fe18640af417b815601cc0bd813280bf105402f828882f70dfc30c815f001e00740e2817b04d21cca0bdc7f31f4607347084173a14e017c72a415f9a960e8c1578de0826702ac039837f0002369400e90270d3640c43d78227200d049619a8790815702ac28d40f18b6603c208ec67d038608240be40ab82e600e409280ab038a057c312873700964b5410a8133246219442d3827b04f213840f685f30eb215fc08e415f82e6186c0558125007205ec0c581e509e2138c83f9045002e131c2f59103088a057a0c5d07720fe16fc6df417b837a02aa0b9c0ab23aa00e20afd0cf0cf208b411a8327032104ce312873725aa031c10a864d04f20692055c1af0c360494055850902e604cc316856f21b243d4278863b0c9d04ce01c81e5038a00f434091e309b6069c201819322fa1ab40af835302661444171855907da21244268cfd0f0a441c75e4173824a00e41108172815706bc092803902f602ac01c812502e605ee11080d7009e07941c18681035a05ec0c591e309b6064c29780b310b108868f184db034e10b4110917c835b03fc2a6418b870603fc06b817b175a0ac40c540ab809e035c89481ad015506661409184815703ac055858b073102ae027842d086606c40cc80aa837b48c401c41258a3606f401c82370cfe088c310873700960494271422384e208dc0de861b087a392420484e320fe081c1114271837a0da211bc1bd035d088e8c385c30d3a24a2104c6f5031107960f786ea837b142430d8e4906a20abc842417388e6146a08cc2c703790416009923e807300e40228533007204141c085b70a1205cc30d80390232005c31690ff0bdd046628481730c3600e408280e3038a39241b4862d0026046487f8644820b00e40228533007204140b9861b07ce16ac83b908120fe046c13784c9055618b20b9c03907ce1bdc2d541058072186c36240ff87060bea01ec03d01a3031c10a8455086a17dc31083628073186430d8039020a0344369851b1e6a0dfc0b9859f00e61cb423880fe82e701cc39681731e1239bc87f8f3c82e701cc39680ff021b3b0487f909881ff000481090031d42120480e40d1820a00e40688173021a) (ReplayFast.packedGroup 6 0xe7417184030ab2031c02e40cf900a2bac42440c787da43642b7405d817a2e6c07484db073a100c00e82e30e0616842c185cb02e2113c2ac825b00ba00044028849109a1f3c3c280cd1eb2062c16e821b1dca030403840bd817a136c000917d23c6031c066c48f234e0f8a063c4db22fa04dc8ea85fb089d02f600e80bba3aa3fda057c3f52385025630b8ff48127461c7fb4085828a2e7c8ed4083803e1bfa040c01d1f6101fe5298fbe80f709940cf826280c7089c7ea4059893e3f7a02bc5670265012e20480e7241e43e2024c00115163f5a023c0191d2501062b1873b01ee26da01fc4c702fd00e600390cc804f045c7ee400780ae00b41be8383234e0074003835f054e07bc89e916f03ca44ac2a2804703fe01ec03f84e51ac60ae416280cd121624b449d88f7129e249c4af81ab0b360c8411d87670a86078402587ed0ec203b43e4877302920bc40139240800f0dfc3088381000e00e40248041051e0cec04a85d5007d01061c191a7003a001c7af80491d260dfc0208529035206144904049807208d406b803900c602341bf80070706469c00e8041035214a402b802d019e24ba020c007008202f402082350071010601c8383234e00740038f5f0c22184c1bf83811d26010411e833d0676049419a86e50a4a21a413984e9030a248a020c0390eba00748d38e93000e3d7c308861306fe0e043358665091611d422d86e5030a016201fc42508e900e600e8383234e0df401c820b03da052c040881b09ca358c496894103e624aa003c01d0706469c1be8007005a0424090804100721ae410581ed029602040e182eb10360c2c37d84e51ac6020c49689411256257c01f831b0472063c47b40418242184405d804103360cec19f80850cd50106090838300120dfc0a98093009200741c191a7024202ec308800906fa184c1bf80af02820fcc09c823f037e0104291807f0be2171427080c7047a19aa063c38306fa184c30883810e4613a44a1895d12a625241c382ac815f0d7430880af0cd5024e02480df024202ec308801d0706469c004837d0c260dfc1c08877259a11d40a0813b0be2171c2e9832d007e0104270872309d2031c4a4894312ba10e4156838712a5012600e8383234e048405d8e930012184c1bf8611070201240a0833506720cb404a8665091611d42e384e91262248c04988e8812b18443354049824202540a6854700910256966801d0706469c749861306fe18441c083e10a46171404a84e9047a116a04ac9591246025447440bb8012035c0cb8063028202ec2a581388243001c09080d70886020610581ed0102070a090c1cf0706184c003838102da078c01c820b03da070c18581210926154404441e38c260dfc308838105321d74372866b0cca116c27d414b8416451c0f6412182da073c00e8383234e0e040a580390241052e309861105321d74372814b0cd505b60e7801d0706469c74986110012184c1c0881b03da0d8419e833b05321b940b6814b1d2e198c4ac8923012a23a406f83f3018e19ea0b6c383070205b20e7c6130c221d540f1823d039e1c8a0f1c75506fe18441c0820f048a19ac1ad81e308ea0c1c22d82ef03d908f68d3881b065d073e0e7820f86fe18441c08755048a19ac2e38474839f15641c191a70c220074309821b10361d540f6871d024a0a6437284eb1a1a1a9c7f381c303fe1294228886082a70ce40a98141029a0f820a9c33f067204e2042c37f000e0e04042414b86fe001c1c0851f010b11d42fe848d090e1e2c04240598c2601641c1837f0c220e0414e8339065a199424584750b8e201c49140cf87060dfc29481a911ce24f411e80cf0642200c3d241219d2e0e0c1be8d6309ca257205dc38300120dfc00380bb0282173429140bd8706184c1bf800701ae02f405c80630d2209d208bc4071fd1020618581ce80c7001c19a83370171009e01080271d25012e159853f02960d343c3403782a63ae401b8ed10096469c130806f1abe04a47398ec91d0a04841378ea4806f02040a9803704f6083c2344037809602040a986a903d200dc0e1404b810207a4118824f0386054c354808103d208c4127861f08d20c3432686570cea09ec328804b04d207540a991a700de045c13880630b5e090c2da427180de17b421886e311ea03aa08bc081046211a413d806f1da2012c1348153234e3a94138824300c6034408b42719d6e3af476c8e6c8487357c00f865f0f55045e04081e90462093c30f8469061a193432b81d504f63434309800b234e08b4037865108063b44134815300aa14e42108116845b1a840ab411780c608dc08b822d0ef613ac4438e730c5e1b8a040c243037e070404081d884c3054c354424382a608c40eb82970d51083e3d386a8822f045c7648a351d5d073692a83b682a70004764804500963b5476081531da6117c7524153808a3b040258ed506fe469c30f88ad1da2054c75788950ed5054e0228ec1234e357c0258ed501a203946f583730ca504d63448375086209dc109824f025a04bc8ae875d04620d02072c37f0b7a10c410f404b82a63a949058ec901ca3abc025822481cb482c30f81530a763b2475282851da20dfc8d3820d01a2180409a83bd03be090c0e6880b0f6637c473b820f0992039476d415382a61aa2121c795039a359473b871b041d07366af8e730d96))))) (q (q (q (ReplayFast.packedGroup 6 0x52e0b5820723b1052604c80190efe1de4112879922e638a2076c62b012204d401580b70106021c07682250c6a36ec383859110be4c340a440ed9e0e38a40769010826b020c043802b01d20014092817d1dae08440e482d5061641b4044856708060fb4424863521e63c1c19990188123021c0158005054a083430091f907a206340f481e7026a2ef40484135977a04d40228e731bd603b47604135810e18040ef820d077a01140a580c50269052e04382a5008a23aa0a4ce9f0c6a3ad2048c479052a024409f851d036212b48c24125800a16c409241379b3e031471441359c5a0adc728412f9d9239540628dd0824f395c6e980c51d9503f66bb8e75018a380207acda71d4e03147174083824e00ac074808701fa0e7c07a8125061e04bc05b8135026e0b6c07481b70ade1a8c30b87d101060bf209bc02b01d2021c07a830f01fa0e7c0928127016e04bc11282db01d21f4409b801f01a904de6e88d7507b2352a09ac36f06ce08648c6412f824e0b74093802b01d2021c07e839f01ea04945a08569061e02dc6d28e2d06b23c32093c02b01d2021c07a830f01fa0e7c09280b71bc23d3472f801f014a185c3fc8127044a40ea093c3b307a6296c81f40f581fa021c01580e9024e04bc8178f15204a469c07a8daa825f049c30b802b01d20b748d38135205a2cd46d1812f025104d616e81270c2e021c01581351b52368409491ad043605ba09ac02b024e185c043801f087e12748848a5b2045049e30b802b01fa021c16b81270ade1a8c92687d103d207ac09a86350106158209ac02b01d20b5c04380fd0c2e049c92681eb1ba200ac074801f01aa003c79f412785ae03a409a90b91e8a04a48d3821b024e376209ac2d70c6a49348528f3d03d604a46e7812f8436049e00f845c81fb469c2c480fd1d1e021c2b080050b62320c57e8617014a377a07ece8f005603a454185890c6a021a07ac01f096d02de0f5927d1a5e1bcc8c9812703ad021e01580e9010e401c0839026810f021c8d38895016e00ac07482d70dfe007c37840b7810e041c05b80eb805603a483b409da61a3ada043c02b010e027407580f501d2415207ac2b7209903ae074800508fa410c82082250d46159c94b82d70fa2436487d81650c9238d40b480fd08061574585409d810e00ac074804508fa089416b924d03d636b4007877f00320c047554087805603a41129055010e0f2c470869f20bd021e074905505ae49340f581e9044a1f4435183cb010704a414d821b010649cc45440838ad24b4c387816709d61d2c0c1822d027d00ae00e8f5f00563db416b808280573e2400e8f5f0056021c7b680b71ef2000415b8f7a810f3db404e805d1f4a0b5c043809d000200ac112879b0fa243640758f851dc62bc41f8880d1c1a482c3fa83791f1d03ae16b801d1ebe020e92681eb248e020c6c44087810e3e8a04ec087005603d4075887900563e4c31a80eb01ea021c0158f691ede02747b940f59d1e03ae075802b1f2503ae7b68f9902f23ea206fc5d50ba22192043c0eb01ea187c00480d1025e04d404380df115a156a06fc0f501a204bc8d38135036a00dc06f8f6d026e08ac1348a98826f04d430081e906ba08c413e81dd0b46070c33a864707ad04d60048cd70c0207a438c8001032604d207ac02b01ea0e7c0758455025e469c695823304fe168c33a824107ae0d0c2018647088a070c13481b5026e098c7b489b10dd104de40890d907d63e4a097c01d00563f7c7ac8f651c0e15bc0bc87d102ea2c72075d20b01d503d600e802b00123d7c66b80531f0a3d9c04386870c6a3e1a043c02b1f0a3d9c22a8f8f1c1a05e42b782d90bae20b2029c2331a56469c07a84550c0d00ae029802b000a08747d1405380a6021c30c8f5e810f0114043819480a700ac3138053008a021c002830105a207d4201855b1b0638341d88e80810f00ac043806f061d04960028423111220841eb412181be08da043c0870056002400291870c4e0b7c02981f5080604847ac8f6f1c120c048d382071cfa337c6d241218056001431381f50806014c0928301234e384409781211f4904be7d58e890762363a090c1211f4504967b28ff31ec2381c090c727040e1dd43214087808a021a015c02b016b00747af402b8056048409280b5008a3dda05ac005020e03dc05a882d002e47b2092c08d000a0064092810701ee02d456c80de824b469c18e41218056048473f8f7708ca21941db8313234e0d2a090c02b000a041c07b80b506023a0207bcf6b00023d9a015c0f700563d7c7be8107168203dc00f8ad91b1103de7be80f70c3647b47af8117a34e225207bcb41020e3df2076c56707e210343cb884307d9039e0228fde80b3011402c40df811a00941ff80191b05033e01280191b5903367da81071f5d031e4498782817b0a0c31092d50ca2463439f827c815f112c74940998e861c92048c35d066e04ba025c0011df202641bf840707ce47ac0398d6b00323a4c8668df70ace012a02ec00109b602f4381805d026e478c20180af003a0d1c8be824701d2151c0aa80cd1fbe3ec47788f5900520b74402856b02c602445d340afa3c604dc02e80bd0d02136c000917d0a8e45f4201801d019a3f7c2b580ce80bb136c171839d015e136c1ce82e30b4202f438181710002113c02e801d019a3f7a02ec0bd09b6) (ReplayFast.packedGroup 6 0x99a083c00505d101d60028074820b00142094103800a1182050c0050141040600282ce81fb001418240f9800a040207ac005059503be0028348811f0014047402f800a00ba06ec00501b903b600290cc81d7001440040e9800a161a072c0050d8100e6002803881af00142b840cd800a2232064c0050279030e00284ba8173001425c40b7800a12f2059c005097d02be002813a813f001409c4083800a0502005c005001501864228ff480af00141fd4007800a001c02b809f00721a0c70f801500c23bea02bc005000e00e47f380571c3d001e0418409080e3fc470f80072539027e0328ff0810713fc7f38e93004a027c42686c90106001c70f40838d06450c7f8862516fe020a056c005112d0266086814e807f005c01f40938c360252011c02302bd024600e8fde811300440ac4087800a32f2042c0052265012e0258efc810722b47f9404982f2024a01ec2df02f23f7a01dc63520e900ae3d381c880131a4c7864005800a126c01e4005803a00f40418087000a00ec004804905ae2a3445a400980920b5c8d38009002e004c6d98d4b00ba3774137880f03fe070c04285a90806108c6e4867324163782004d1a70d6e00ac014800901aa0e8c6f0404985ae00ac014802d001e02441ca80d52416178a01dc03d0106185c01e8083000a021c02491ab118a469c015802901aa225416d803b1e3a3d2c79a805d00de15ac7a487d91e8d01269058f4c80771bdc3d840059df6021c01e8049010600ac0568fdf0132005c009920b05ae00ec02e8ff304de2a3c11291ab101e20343e890d9118a07fc3fa81c3231a07f413e82390616001471280f90ad619cc22388530e1900160028379010a02246cd80d70806027c749403b802e00ac100803b1f9a03e407780ae815b020c04c8013015a16e470f40ad802e294a04cc02b00cf00a48f64049810e00f4024808300ba3fcc137800f005600a454c4049810e00f403380488123003c0158a7322621a4a033c083001e00ac03383c1005606fc0ef86928093003c043802b007a020c0148ca9194a012470c8067038602140df80c303be0e842a44085800a15b2033c1ff14e501260078087005600f40418029015a05ac3bc826904de09ac13680850f32070c0e08049098207fc0ef86810166041403386930d620c442c980c90786094c266831717ea21ba043c03d01063edc56f843f1e1a2b7c0158029007a00040438d2724160e5416e9036810f00ac47186928107000480a800101063bd4000802b05ae08948d5924d118a07ac6b8801b1e6e1dfc78b809900ba3cb490585b91e62115479285991e55020e04180011fa5020e000802b234e0b5c5b38dbe80d30ef434940598372076c2fc81d8807b2adc0154035803a3f9a015c01d005600d404180e91fcd00d601a801d01063eda01ac035003a020c7ef8635003a00f201ac045006900f6041802b01d2033401a91ab00b100d60488087016e186c0838083000a00d401e85b11f8900f601e80690106387a034c2250fa21e6c16b8083000a004c0b590fb14ae05842ac864503062dc420190fd00d207fc06181c3017209a410d80a597ce099201ec0831df500d605b82250fa20b5c92686a30c36041c041802b01d200d47798f03061e15a45b592d31dfa059c26084eb030645f4880818d1bee04fc103836a806b02dc112879b0d46186c0838083005603a401e8fcd061e3fec07284c1094243ac27680350b72389201ac7d10f6e0b5c009820702d62fec052810302c20c8c01a40e5873a440420183d51c4900f611286a305ae00f496983af01a902460438091016f020c30d8fb68123021c30d80831fbe186c083808305ae159c11286350d461f441d58ef3165a128a043c01d010e020c04081071f9e18d47df40878106020408382d7005603a4002801d044a3efc77a879b0fa20c3c7ea80871c36081c20b90fb21fa3f6c2ac840316dd021e083801d1f7e020400285b122021b647ed408381da02dc04880830056021c07e9016810f04940158083016e021c04880e501d603a416b8225249a07ac07a830f1e563aec6e08e4b003246fa092c0ed0056020c04880b701d241e407ec21302f903b601580870106024405b80e501d603a493e80ed006e03f429b87111f6636f207ec0e501da00dc01580e9010e0c3c0df81df24fa020c05b809101d603d409b90111b3e0e6c1de801908020e6207ac635044a36ec38382090efd03b601581c304d249f40438083012202dc07280eb1e56405c75d8dc10e8607c2075c0e901a2049483c90170c6a41ba072c08701ca03ac05ec455042a10d405e40eb805603a404380e5061e02dc04180eb037e07040ff81af04d2075c10d80ed03f22c2c3fc91ad202103b605b8083161614da075c02b03d600141198d2b0262163a072c0b70122020c043802b01d241e480b8635060241ba05bc091010e00ac05b860103ce07a40ef820d077a0a9476b8045177a039423c80f501fa03b407586351d8503b615b8dca81d7003c7d940b7805603a4043860103ce07a40ef820d077a0a940488ed7177a039423c8126812300ac0748087016e18040f381e903be08341de82a501223b5c5de8479025d02de048808301d502460158083012218ac09a8087016e00140768627060207d4201814d0132052474f8e6d1bce052c112414d9b3e35c46a282250e86)) (q (ReplayFast.packedGroup 6 0x26c2be80a7000e469c032805d037a04fc22a83830c3e05f410f8ed706ce1104215843104561cac054919f015602bc64c8355019902ae40a85130652464433540a98606053c07d409b814e1d24054800700ca01740de82a108aa00041c1821f1dae1c64201925f04561ce4134906d013601941e6409b85b215bc06a826521b220341f587f5088a2c4410d809b162e04e401b40a9a34e029e000847b0d0a0182050c00102760182047c00100c3138c0304005837e11040e081af03ae029c058800480cf028404785fb0be60332003c007015602a403386850706034402e91a7005e049c30a84d50aae07dc16a842d06e217b405a40d1a34e015e44a8056816b0e6424b80b50fde0ff409640b58cba1b7a046c1070021019e033808d0fb6320c00340ab80ce185c0038067234e02ac046802901aa482c86240ab80ce185c6ef800f1e9502a600391a7051a02ac0548067011a1f6c3fc920b076615bc85f40ab80ce185c0038067011a00a4055920b09324312055c00700ce18ac046802907064a7424c87008153482c033808d0fb615bc72f4067800e02ac180800100ce02d40038de7234e000405a8739011a008405440b5815a02ae03380ab00023922055d20b0002421400380db01560e0c07680b500ba0b642b7924d21b207a406e84d501a21a142ab812705aa11a410581f7061610b404580430731034605580db016a15bc86c80dd09aa0b64926920b034e0004068860f07ca0e641f185f50a5602cc03e813e81a3037426a838301da0344912800101fe0f941cc40ff87c617d424487d281bb00048be839d080610b41f683e30ab202e62a380b881570004055838301da3aac06d808d00020b5c11287d124163b942b5904881b7000483640ab815602d68d380068157019c003808d00020e0c0558d45016a03b41ff40b5912a000490584991b8902ae44a808d003602a6738800680cf482c03340a7845208bc0c84067879a001c0468001234e097c6df4007803a001c31388990269001e0038001003a3f4a003c61b00223fcc7ef80670706029c52980931b321a140038cd71fee3fc416c856b0dad029e9058ff700223fcc049868500de00bc77d84371fe1019e0468067001e007477d408d814e02341c191a70ab636248c3801f248e03547d440a79ebe186c046c0011f1101fe15084fd05f101c600e801100fe023405380ff00e202a47db801d00023f4c52b8224815300741dd40a7811a01fc00e8173011a024403f801d00220004054801d070609342048bb30829023600886810542032c0be920b06ce09ec06e8189038501fe00e801100ba000403f8fdf20820a841e5407f8d020e0c66b805d003a0044000808d00fe3b5c0e4408d803a017405382d111260232053cfaf1de638647e383f121be0eca046c05d0002023405380ab003e38d4823920b0e2902ae6a18db5241606746dc40a78efe1fe400e89ed05ae056c7e382071c7502360008d9d200240247828e27003e043a040c6171ff1015e1288f1c804722543898f168023017400e80230022015c7ef928921a21cb40ef8f93005202043bf8c832005020629e802906ca1ddc5428dc880af0044011805d0706015c0658d2b2512482c13f80ed1126020405587e1049635fc6b48d8f026e34fa040c68100ba00a4040810520620b9c85f4081855a018c1738e4320ca0bd46dc4063a01e40240ce8e2680af004402e8a53002202d40148023019600743408057020a3fc202bc0290d02015c00e8017112a00e46fb401180460074340805d0002036c0468fbf1eb600446ca80391c360204097800105ae0e0c3fc8811076624fc031401180ba00047df86810706004400d810502bd023606d8023011a007402e80010706032c944920b01da029c7c587051f1d029e84282dd0e72029c00d8d711b5a143c6a240a78ad644243bd87790aa649043e788470472059c40285c1030e11dc05340db8046007400083831fbe3e1411180cb25120b7483780ed1b76140c7224023803a1a040008149004604c47ef8eb51f0a088c905818505ba469c0aa8dbb01b60564792413180461a040a4800102c6032c90591a7024201c48d38001028a0d4c0aa868101b60174000813102c90516340805d00023ddc7c58555020904c6340805d000206144ee81451b5a04c46e041659dc63c5c7988895038d058e011801d00023a4c7ad8ef50002007402e8fbf002e071c9188ff682b305144ee4023803a01740118071004a05647ef82d7234e1cb40ad415982b2482c8d3844b004a017416b8e7103a61df42aa41598896007416b8f5f0efa0582011c681029200740118fdf2416469c0aa8da101b601c47b490251e1205140c2915280471a0402e80010046032c90591a708760484038877913fe211c2b58159201e04c481d4023803a0004011868100ba0e0c7d78ef10262335c7dc4161a4163fda011c0230ce23a4a040c0010101057e66b8fd482b33c542ee8e6882a7000474f407799be01dc062414f8a2603220a6c01f00363e1a0a5c5f50cf505265ed870b016505062b3814123520eb48dc4141875e157a09fc37d001504f600b84c7101104ee28c8b2105a61aba054c0a900c104e615a80be826f0b6c287413580020182002c00503a1046600281188263001412c412f800a1b1a093c0050c65049600286ba81b7001406d410d800a) (q (ReplayFast.packedGroup 6 0x2e00e800300ba002c7db802f000d002e02e8005083e05ec00186f7003a04447fb85b9057a3fcc000815505ba002c393804f15223bd40b58e1a80171bdc005404f8006003400e8e93004a00040918aef0ff2185c8df8f0080170074005403388c6435490c400d803a003400380e900e200be001800100c21a1405040118006023a006c0031f6d002e0018005000202047ea40038706000c076805900fe000c04686850706003414b87ef024e469c01981e700b611a4056800b005e013c2c1801101f2019c05b404f800602b402c8005000218940dd403380b2000c0068293052e1ae2006c05900fe000c046868503b607a40068d0c8023000c02c807d002203e2017c00300b21a142fe817701ae20f2008c05900fe000c046868500fa1f7405b400d80b2197444c40038006003402c807f060200443428127005e13ac055402f800608cc032926921a2016403f830100221a1409390b70342001c0178001099e06cc00689b100c6160c2fe804f088a00ca031c00304660194934805900fe001c0028301001a00bc0318001099e06cc4d88685016e13040bf406380c6400a017c00321a2003402c807f060200443428127046634ac017925b01f2019e36d80ae80cb000c02c807f0602001c0028001202e38a4808800d033a406a006c059000a12a2001c05900fe001c001900700ce016403f8007001a38b2001c00300b201fc00380052061000e036805900ca077c03f8007234e0e6c716800100b201fc09086f7000e000c3bc87970fea211c752820700ee025c6d0406780b201fc00380050002126c07b901702a638a48d386f70736028c8084065800a06fc18f81c080b3482c8d3809f00b205f422080650a0e019c1b383830016055c02a809f00ca144c03380b503aa040a02cced700b20b52032c0650166027c300809b03aa019c76b80830c1e0ad40d180050bea1754942409b8c1e1c64002809a80cf1c6403280050466019c059860f013702a40a580b080cf08cc6958815013e144c86880b100ca183c05b80af04fe000402c81c303fe160405c838301da029a032c09b00ca00141c1800b017e030402a823325121a5403382b50b962efc92d860f018502fe032809b017e03042348600818301b400288c90462183c0ec81dd018603bc19c925b0cd248943a040bf80b20d7416a409b80ca001403686ab00020e0c2e284af017e002c03e8155030216940be821101360c5205fc38300160194253824700020154695827f00b2070c0ff80a7202a02e61a98bfa80cb01942578bba80cb15d43138065043602c2032c5750c4e019405840b58c4e02c600288c914a101968d380b1233e0192058c059038101962ba830124ae2eec25591a700020e0c00580ad0106019400381210366442405383528157030c92d80b281530774002860f072e103c5df4059815234ac8d3809f1dae077402c92d902320884081409b8136027e00380010b01026e03680a91a56482c8d38bbb013600bc09f8ed7262e053c04f87310156001400086a90ac21ec457e86170896009422b90bc8157000439c906d1c92405400280010d524214840856f0af6217c6e0409ba34e02a4695806d01563b5c04d805903460462055c007234e10ec00080a91a5604845dd901f000e0014000857d2062041480040a980da0ae413e8309000a482c8d380a90c1e02ac0df9225233e1672055c0a90c1e469c90580050c02467c5df815d102a172408040a9977601b490591a7057209f418482f306e209fc134800500020e0c0df919f015602cc05b88150a2602bc397867b0cd2111423a80ed014e2eec9058595015215ac1e640af800a489412e866909120d3a055c06d05e62eec8d3920b015600bc6329317094e107405740aba34e01b417982b904fa0c240df919f1776482c13f837104d2001404d9293015619a4248867a815701b404d855907062eec0008445015617f423a80ed014e02a600080a8815701b404d85590706002c5dd920b000201f405380a98b2a405407083ee814f2bf400683ca813717cc28980e480db1a045dd8070809f02fc060804f01b10196000917d073a10641fb80b907c5003630b806d00ca003403f8005217901b6032800d00fe081c208806d0ff20ecc81a406d8f3643f47a5400d80da001c006903680db001c0028f6d005240c4343801505ee041426080f5203d019600e8161001b00342b58132801b005424d82dd001a081c2088aef0ff21fc43cd8833111601ac03690fd071e0e4c31c86370906165c1df872704921344277886c801b00340028065003a3ee403f857880cb0194006807f002a1584000806f86020ea43544065800a00747f8400d800e3db400a80050052226c1039030800b0004002806f00c1001600680050e910036002806500020034003807f07060f342c88ed7043e08ac20182690ce5025604a815a801b0004032800506a62a34002806500020d4c180803701c6026c0538e351b5a033c00686fe814f0014032800106a600dc08b86ff012b00646df40058136029c04a8005000e01fc1e54005814e025408b80a90156007c1c18007000a01fc45a40ab822e1262054c383000e001403280a9003e3782054c783106a019406590c31e9a23746f0400583d649f4005800503fe06bc01b81d714ae086c66a4095803a01bc04a40a78e3e1a142be409b80de) (ReplayFast.packedGroup 6 0x26ac0f581e905360054006801b098e005c001882f106a20c43fa87b921e607f425082d909d603240a1876d013226442ef9088803f008c0148015001a006c26380170d6e002c0e28003003e048401f841b084e1dec7c483c5078e16348798cff1a06187425084f30f19007e01388110016000c695801f04fe45e484240278046003400191811f11008e0148015001a006c26380170016000c6c180231b8609bc1958d590602007c6dd81cb1b89008e01480030036005400582df1b76008c0158d448047000c00684c70016051c0958121003e371200dc0010016000c00d91a71b79006e000801b001a005400b800b029a39c200dc0010006003400a801700164c344d581291d6e07ac10d85171b790056000800d0016000c00a904306fa469c6de9187001e41f424c8019013a053200ac00b0006005401386ef0052008c6d6815b019e006a014d1a70015009e00591a7002a000c0118dad0016007c7d98eaa803f18943aa868321a234ac119930d216e2b14234845304561cfc14f871c802b0df48c3800b234e00340018015004e05e42b7801f1b7646043fa800f1f0a1de49868208804f0054001803a803f05e42b782d91b7607f48c0821b02523e1200ac00b234e000c074801f05b2005492687f703f607f40ff821b0386017c09482690e7204843d5401f801603a48d3800d0006371475e800f16350056872800b234e003400182d904ca09bc00a82df1b85005687990e50f9e002c07491a7001a003c24c810d0241004e02985d8801b004c79a80010016003415b8f3e80270114006c0031e51002e00e8007800e00340098ff7002a0a2c0228fdf00e6117c1008d931f96002c06a4015801a039c0008027003e004c7fb82d9002a005c00692831b2e03ac02386fe804f000400a80131fee00340228fdf250604dc70e401f8b5a003200ac00d002a007c02580e6802b225400a81251bed007e00680e700023be40098ff7001a0dfc22f8f010ed62ecc7f94013801a004c7ef801f004e00a467a8ff100263f7c0068073000e080400f802906fe499c7a78ff28053001c0068029253e3f2a014c00723cd009e0008007001a32d46b1401f8002001c0068fc3003e32d469c401f8002003400980731b2e001c7e18201003e3fb429d8027001647c200fc0011df2003400980731b2e001c7e18cb51fe609bc0188811114a0db2009c045001b00040018ef51fa2001c7df84c7001a2dac7fb400d8002000c0038fbf1fa23bd4006826f1fe61cd47ef813d0aee3f52006c00100060b5c77a8fd1000e3efc26380170cde09947ef8811102618a43db87ad21ce014470d40078002000c0038ff3001a3bd47e8826f0992004c7ef801f0ab2176c5478ff7102218a43db90e711e2386a00fc001000600347e880071fe63bd4264826f0cc1004e0008007000600347f98ef504de3f44264866e801b001c7f9800d04de0a941be80451fbe004c8c38ff7116e11bc069401380020542006c00106fa3be40228fdf02f23fdc8c3908e800f000400180071df23bd402286351fbd001e05d8003000e0184000803d1fa1001e000837d054a001c5d980451fbe1c0c0bc811d1b2e09a4007800b0df1001e00080451fbe05e410b40038006001c00f861b001a3bec31f800f14a61dfc7db80131fe647542b78ff68027186c0068007003e000c77d8fb7001e1dec3da877f10221e0c453861700710036003802d001a0e043138013115a00a402b8041200e001c00f878300062aec31e40418006001c016802900ae004c006801f023612642f18f4d007e417a014c00d0c4e0e0400988ad0006001c00f802d0c2e186c1cf85b902360a34089802901aa1e0c3bf877b1e9a430c45388110f6a00e623f84c904de145403d85430d2d00a600f8f0d1c5a40cc818847f07a6296c7b640138afa003400386171e96003c1cf806e801b000c30b800d00260df40148f4b0c7e0f2a014cd2b04fe000c003802d261a00e431f80288073000c0038f3501123c72014cf7d09ee153a009c007005a0034076828d000e007c3bf88110ef21fd4001814119b2407a006c0030c2e004c7398ed30c7e3abc1be91870019004e0098003000e3cd42b0800f0c7e295c826901f0ade0df48c390988027000c003802d00260df402b80388027000c003861700263d2c78680891e3a05e48c38f4c8027000c003800f0281000e0008007003e3cfc30d8003001e39c481340078002001c00991a71ba1004e0038617002635d46ef8da50092357c9868d2b1b1209fc01484f701e60102024c0130c2e36946ba80250c7e36cc1be83a31bc205e406a8dc90b720a3201cc0390c7e3abc273904c8073050479a4013a34e001e30d8d991df6000c003803901d2387c7ef80130281001e30d8efb000618fc529837d01263a4c01280071c3e004c8c38ff701aa3eda003c61b1df6000c31f8a5306fa024c05680071fbd006e00d8eab261a3dda019c1db03be077410d80791a420312017c6d11b1d00460758046801b00047528ed51d9205e4760400b8032006c74985851ebd001e0248fb6800b011402a40039fce0006000800b0006294c0038003003a3bec0068003003a3a4c7ef800100e23fcc00280331fe1001e37b80108003002c001801d000a00047ea8fbf1dea005c0088fb1000e1214590855909821f1c7ef862709fe470c7fb83a51fe5)))) (q (q (ReplayFast.packedGroup 5 0xc66418da2805f00046ae8ea31bd202b475f91771066320a014c023005622540008dc7003239c480e402780020bfc12a82070822086c336838f105e1e64423806b008a4aec2228b930229008e0228023006e3b3c7398ec51d81008e0158023001a22546b680190f06127c0228f08804700ac44a8045110a006447540218022001c01581db03d2009c00f8007002a004401581dd04360084011402580023b22011cea5112a0dcc12b40218002001c00a80110056008408f80231e1a131c8134023802a00ac44a8783106a219c415803c804300ac010803300510086000802b112a0094011868b004200bc0ee821b0062374c1038028805f077410d883b17aa1fe43c18bb103fa006416c802e804300ac012889503ba086c0109227007600a60148034804300040108019071a131c6c34035912a00d40638bb1003234fa01dc0010066081c6e984c71aed00d60008dff22ae3952014c1dd004608c40e440238002077410d80250056225401a803b007e008c192804c8047077410d8895008200a400c81a5004500a600080471ba635cc6c3820700422e0c01680ad0051011e44a8d130bc2042c5d8838d0f721e1440988a51b1609bc205899103fa080c10286970632063a020c001112a01046c68d7905523752020c00100321e0c5ea90a8807f225408f803d1a2640ca01ec001204d00ee0ee821b1da23a94006826f00730b5c052403583ba086c015889500620dcc91340318002225491381f9004200641c687f90546361a013c01f01fa037c8a081a2804b44dc01284b5003d00960ed803700562254307879f049e11a411592d7061a100c3268031004a0774013801a8063477400183bd00360edc32c81dc80230044003402d80023952015c5ad003d008e0008dd10a2e3b2200ac001000e0054001801b05ca0004011800300360ee443d8db11636401200ac007200e008c15b8014804700ac826804500290046373801e800f001c0059006800f008c00e802d0776007400880071de1004600e84c70c7e006c1dc838b000e364470b80110a69008e0118090805b000401a402b8046400a014c0011ba6101c6e340278cb20732011c045003f000c00dc0152029005e300820d03be01a200ac00b001a005400b800f0006006c822801f16361aa200fc0010016000c83b83010cb5006e0008003002a41dc005800d098e006c35483010b7641b200dc003001a002c00b800f005a0b5c04a40178016000c8d38dbe802b002c001801f135607ac6df8015001a006c263801700460e4c1c8800b003e042435b800319fe340c1e283c7180a0034263800325ee12842c680f08047002c00f81290436) (ReplayFast.packedGroup 3 0x7a402183d1234e1814236842923224614219807509be3c3c045811f03fe082c89d8da5001a3da400b8f08801b0e7c0068017001e03dc2178f74801b000478583451e29001600f80050109001e00f8007002a00440108001004a008c8538019004600040068f0a803300ac0118027006e006413f8029035a00f2014c02b112a008c0138037007a000400c849905da42a2013c0011ba1009600080230056009401382070822337c6e84027800200ac0118027077a00b405683b7088a22540148407172647ac86c80190061009e011802b112a009c0178033008a00a2019c0010056008c44a8027005e101c1c78833245e)) (q (ReplayFast.packedGroup 2 0x63498a917c800b07a43004003800234ac00240018002000c009801a8003000400f800d000a003c30081e7017a48740ea820d00860f4413f8605085246142198f0f011607fc16b8bfa801f18040f380bd243a075410683cf07a218142368199085100360028001003e0834300818d03ce02f490e804503aa) (q (ReplayFast.packedGroup 1 0x7748d3821b04620b54134800500723692002c00103ba086c01c800f077a000c00081dd010e469c00281db001a040c0ef80091ed9003e106801e801b) (ReplayFast.packedGroup 0 0x1c000801d00163eda000c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32028 : (runProg 6 (evenMask 217) (s32028,get4 s32028 0) p32028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h13 h21 h50 h51 h52 h57 h66 h67 h74 h77 h82 h85 h89 h114 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s32028 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3533,(R Z7688 u89 89),(R u1 Z3 1)⟩,⟨(R u21 Z1098 21),Z5002,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1923,Z5870,Z1923,Z1923⟩,⟨(R u112 Z2480 112),(R Z6912 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z293,Z3761,(R (R Z7784 u52 52) u116 116),Z293⟩,⟨Z1363,Z5138,Z1363,Z1363⟩,⟨(R u48 Z2047 48),(R (R (R Z6212 u52 52) u74 74) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2927 113),Z7059,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z480 u9 9),Z4124,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u96 Z1546 96),Z5287,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2214,(R (R Z6578 u52 52) u116 116),Z2214,Z2214⟩,⟨(R Z3104 u116 116),(R Z7225 u74 74),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z723 u74 74),Z4754,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5706,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2344 u77 77),Z6769,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3326,Z7359,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,(R Z7709 u89 89),(R u1 Z99 1)⟩,⟨(R u21 Z1159 21),Z5040,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1956,Z6026,Z1956,Z1956⟩,⟨(R u113 Z2712 113),Z6966,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z323 u5 5),Z3842,Z7815,(R Z323 u5 5)⟩,⟨(R Z1409 u89 89),Z5159,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6286,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2979,(R Z7120 u89 89),Z2979,Z2979⟩⟩,⟨⟨Z537,Z4232,Z537,Z537⟩,⟨(R u32 Z1577 32),Z5463,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2235,Z6648,Z2235,Z2235⟩,⟨Z3156,(R Z7255 u74 74),Z3156,Z3156⟩⟩,⟨⟨(R Z773 u77 77),Z4778,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1770,Z5730,Z1770,Z1770⟩,⟨(R u112 Z2376 112),(R Z6831 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3385,Z7382,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z185,Z3660,Z7733,Z185⟩,⟨(R u32 Z1215 32),Z5065,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1975,(R Z6102 u74 74),Z1975,Z1975⟩,⟨Z2770,Z6999,Z2770,Z2770⟩⟩,⟨⟨(R Z352 u67 67),Z3870,(R (R Z7840 u52 52) u116 116),(R Z352 u67 67)⟩,⟨(R u96 Z1450 96),Z5192,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2136,Z6444,Z2136,Z2136⟩,⟨Z3009,(R (R Z7146 u52 52) u116 116),Z3009,Z3009⟩⟩,⟨⟨(R Z564 u67 67),Z4528,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1624,Z5603,Z1624,Z1624⟩,⟨(R u48 Z2260 48),(R Z6720 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3205,(R Z7273 u74 74),Z3205,Z3205⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4908,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1822,Z5760,Z1822,Z1822⟩,⟨(R u48 Z2410 48),Z6851,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3432,Z7589,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z264,Z3701,Z7760,Z264⟩,⟨(R (R Z1275 u9 9) u17 17),Z5115,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2014,Z6162,Z2014,Z2014⟩,⟨(R u119 Z2833 119),Z7034,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z401,Z3886,Z401,Z401⟩,⟨(R (R Z1514 u85 85) u89 89),Z5257,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R Z2184 u74 74),Z6534,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3049 u115 115),(R Z7178 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z4668,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R u96 Z1645 96),Z5641,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u13 Z2310 13),Z6743,(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3264,Z7327,Z3264,Z3264⟩⟩,⟨⟨(R Z1010 u18 18),Z4929,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R Z1868 u116 116),Z5815,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u48 Z2461 48),(R (R Z6873 u52 52) u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3465,Z7607,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3553,(R Z7692 u89 89),(R u65 Z32 65)⟩,⟨(R Z1121 u18 18),Z5007,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1931,Z5951,Z1931,Z1931⟩,⟨(R u112 Z2484 112),(R Z6921 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3791,Z7795,(R Z298 u66 66)⟩,⟨Z1375,Z5142,Z1375,Z1375⟩,⟨(R u112 Z2061 112),(R Z6224 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2942 u89 89),Z7067,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,⟨(R u96 Z1556 96),Z5303,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2223,Z6601,Z2223,Z2223⟩,⟨Z3115,(R (R Z7240 u74 74) u89 89),Z3115,Z3115⟩⟩,⟨⟨(R u13 Z737 13),Z4758,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨Z1730,Z5710,Z1730,Z1730⟩,⟨Z2348,(R (R Z6773 u52 52) u116 116),Z2348,Z2348⟩,⟨Z3333,(R (R Z7364 u52 52) u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,(R Z7713 u89 89),(R u1 Z103 1)⟩,⟨Z1180,Z5046,Z1180,Z1180⟩,⟨Z1960,Z6050,Z1960,Z1960⟩,⟨(R u113 Z2724 113),(R Z6983 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z330,Z3852,(R (R Z7820 u52 52) u116 116),Z330⟩,⟨(R u32 Z1414 32),Z5167,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2113,Z6411,Z2113,Z2113⟩,⟨Z2988,(R Z7127 u89 89),Z2988,Z2988⟩⟩,⟨⟨Z542,Z4336,Z542,Z542⟩,⟨(R u32 Z1581 32),Z5508,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2239,(R (R Z6666 u52 52) u116 116),Z2239,Z2239⟩,⟨Z3165,(R (R (R Z7259 u52 52) u74 74) u116 116),Z3165,Z3165⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4831,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u51 Z1782 51),Z5736,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2386 112),(R Z6837 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,(R (R Z7387 u52 52) u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3666,Z7740,(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1221 32),Z5069,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1981,Z6120,Z1981,Z1981⟩,⟨Z2780,(R (R Z7003 u52 52) u116 116),Z2780,Z2780⟩⟩,⟨⟨Z365,Z3874,Z365,Z365⟩,⟨(R u96 Z1457 96),Z5224,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2146,(R Z6498 u89 89),Z2146,Z2146⟩,⟨(R u51 Z3019 51),(R (R Z7152 u52 52) u116 116),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z590,Z4572,Z590,Z590⟩,⟨(R u32 Z1631 32),Z5615,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2274 112),Z6724,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3210,(R (R (R Z7280 u52 52) u74 74) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u51 Z943 51),Z4912,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R Z1839 u52 52),Z5781,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2430 112),(R (R Z6857 u52 52) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3437,Z7594,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3708,Z7767,(R Z269 u5 5)⟩,⟨Z1307,Z5120,Z1307,Z1307⟩,⟨Z2018,(R Z6182 u74 74),Z2018,Z2018⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7042 u74 74) u89 89),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R u65 Z447 65),Z4032,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5261,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R Z2188 u74 74),(R (R Z6548 u52 52) u116 116),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3055,(R (R (R Z7182 u52 52) u74 74) u116 116),Z3055,Z3055⟩⟩,⟨⟨Z671,Z4692,Z671,Z671⟩,⟨(R u96 Z1649 96),Z5652,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u13 Z2314 13),(R Z6748 u74 74),(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7345 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u82 Z1017 82),Z4934,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1873,Z5835,Z1873,Z1873⟩,⟨(R u48 Z2467 48),Z6894,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3510,Z7613,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3560,(R Z7697 u89 89),(R u1 Z39 1)⟩,⟨(R u82 Z1138 82),Z5019,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1943,(R Z5986 u89 89),Z1943,Z1943⟩,⟨(R u113 Z2516 113),(R (R Z6926 u52 52) u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z306,Z3823,Z7800,Z306⟩,⟨Z1394,Z5146,Z1394,Z1394⟩,⟨(R u112 Z2070 112),(R Z6250 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2965,Z7100,Z2965,Z2965⟩⟩,⟨⟨Z520,Z4184,Z520,Z520⟩,⟨(R u96 Z1560 96),Z5309,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2227,Z6617,Z2227,Z2227⟩,⟨Z3132,(R (R Z7245 u74 74) u89 89),Z3132,Z3132⟩⟩,⟨⟨Z741,Z4763,Z741,Z741⟩,⟨(R (R Z1736 u33 33) u50 50),Z5715,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2352 48),(R Z6807 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3341,Z7370,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z150,Z3637,(R (R (R Z7718 u52 52) u89 89) u116 116),Z150⟩,⟨(R u119 Z1192 119),Z5053,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1967,Z6074,Z1967,Z1967⟩,⟨Z2750,(R Z6989 u89 89),Z2750,Z2750⟩⟩,⟨⟨Z340,Z3860,Z7825,Z340⟩,⟨(R u32 Z1426 32),Z5177,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2122,Z6418,Z2122,Z2122⟩,⟨(R Z2996 u114 114),Z7132,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z550,Z4404,Z550,Z550⟩,⟨(R u96 Z1601 96),Z5588,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2243 48),Z6680,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3181,(R Z7264 u74 74),Z3181,Z3181⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4856,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1787 u33 33),Z5743,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2390 112),Z6841,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3412,(R Z7579 u89 89),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3675,Z7746,(R u65 Z227 65)⟩,⟨(R u96 Z1236 96),Z5077,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1999,Z6133,Z1999,Z1999⟩,⟨(R Z2785 u114 114),(R (R Z7010 u52 52) u116 116),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z377,Z3878,Z377,Z377⟩,⟨(R u13 Z1476 13),Z5236,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨Z2159,(R (R (R Z6509 u52 52) u89 89) u116 116),Z2159,Z2159⟩,⟨Z3031,(R (R Z7160 u52 52) u116 116),Z3031,Z3031⟩⟩,⟨⟨(R Z613 u74 74),Z4600,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1636 32),Z5620,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2281 112),(R Z6731 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3235 u55 55),(R Z7286 u74 74),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u51 Z956 51),Z4916,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1846,Z5797,Z1846,Z1846⟩,⟨(R u112 Z2434 112),(R (R Z6863 u52 52) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3447,Z7598,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z276,Z3716,Z7773,Z276⟩,⟨(R Z1328 u18 18),Z5126,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u119 Z2022 119),(R Z6194 u74 74),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7046 u74 74),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z472,Z4080,Z472,Z472⟩,⟨(R u32 Z1522 32),Z5265,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2201,Z6562,Z2201,Z2201⟩,⟨(R Z3078 u52 52),(R (R Z7216 u74 74) u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u13 Z679 13),Z4732,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u96 Z1653 96),Z5671,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2327,(R Z6755 u74 74),Z2327,Z2327⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7350 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z1040 u116 116),Z4981,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1899,Z5852,Z1899,Z1899⟩,⟨(R u112 Z2472 112),Z6899,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3517,(R (R Z7618 u52 52) u116 116),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3572,(R Z7702 u89 89),(R u1 Z89 1)⟩,⟨(R Z1145 u85 85),Z5027,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1951,(R (R Z6006 u52 52) u116 116),Z1951,Z1951⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6961,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z317,Z3829,(R (R Z7807 u52 52) u116 116),Z317⟩,⟨Z1405,Z5152,Z1405,Z1405⟩,⟨(R u112 Z2076 112),(R (R Z6270 u52 52) u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7105,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z531,Z4212,Z531,Z531⟩,⟨(R u32 Z1573 32),Z5455,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2231,(R (R Z6632 u52 52) u116 116),Z2231,Z2231⟩,⟨Z3147,(R Z7249 u74 74),Z3147,Z3147⟩⟩,⟨⟨Z768,Z4773,Z768,Z768⟩,⟨(R (R Z1761 u66 66) u114 114),Z5723,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2362 48),(R (R Z6812 u52 52) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3375,(R (R Z7377 u52 52) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z162,Z3652,(R Z7725 u89 89),Z162⟩,⟨(R u32 Z1203 32),Z5060,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1971,Z6090,Z1971,Z1971⟩,⟨(R (R Z2759 u50 50) u53 53),Z6994,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z347 u67 67),Z3864,Z7832,(R Z347 u67 67)⟩,⟨(R u96 Z1440 96),Z5184,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2131,(R (R Z6428 u52 52) u116 116),Z2131,Z2131⟩,⟨(R u51 Z3004 51),(R (R Z7139 u52 52) u116 116),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R Z559 u67 67),Z4468,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1605 96),Z5598,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2253 48),Z6712,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3190,(R Z7269 u74 74),Z3190,Z3190⟩⟩,⟨⟨(R u82 Z920 82),Z4900,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5749,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2405 48),Z6847,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3420,(R Z7583 u89 89),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z260,Z3684,Z7752,Z260⟩,⟨(R u96 Z1244 96),Z5100,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2007,(R (R Z6146 u52 52) u116 116),Z2007,Z2007⟩,⟨(R u119 Z2823 119),Z7020,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z385,Z3882,Z385,Z385⟩,⟨(R u21 Z1484 21),Z5242,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2167,(R Z6524 u89 89),Z2167,Z2167⟩,⟨Z3038,Z7171,Z3038,Z3038⟩⟩,⟨⟨(R u13 Z621 13),Z4632,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u32 Z1640 32),Z5632,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2295,Z6739,Z2295,Z2295⟩,⟨(R u119 Z3252 119),(R Z7321 u89 89),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4923,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1859,Z5809,Z1859,Z1859⟩,⟨(R u48 Z2456 48),Z6868,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3454,Z7603,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z283,Z3756,Z7777,Z283⟩,⟨(R u82 Z1348 82),Z5131,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u48 Z2038 48),(R Z6202 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2876 119),(R Z7052 u74 74),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z476,Z4100,Z476,Z476⟩,⟨(R u32 Z1532 32),Z5272,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2205,Z6570,Z2205,Z2205⟩,⟨(R Z3099 u116 116),(R Z7220 u74 74),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4737,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1657 96),Z5692,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2335,(R Z6761 u74 74),Z2335,Z2335⟩,⟨Z3321,Z7354,Z3321,Z3321⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4986,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1918,Z5862,Z1918,Z1918⟩,⟨(R u112 Z2476 112),(R Z6907 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3524,Z7625,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3536,(R Z7689 u89 89),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u21 Z1099 21),Z5003,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1924,Z5871,Z1924,Z1924⟩,⟨(R u112 Z2481 112),(R Z6915 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z294 u66 66),Z3762,(R (R Z7785 u52 52) u116 116),(R Z294 u66 66)⟩,⟨Z1364,Z5139,Z1364,Z1364⟩,⟨(R u48 Z2048 48),(R Z6216 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2930 113),Z7061,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z481 u9 9),Z4140,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u96 Z1547 96),Z5293,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2217,(R (R Z6579 u52 52) u116 116),Z2217,Z2217⟩,⟨Z3105,(R Z7226 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z724,Z4755,Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5707,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2345 u77 77),Z6770,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3327,Z7361,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R Z7710 u89 89),(R u1 Z100 1)⟩,⟨(R u21 Z1160 21),Z5041,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1957,Z6030,Z1957,Z1957⟩,⟨(R u113 Z2713 113),Z6969,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z326 u5 5),Z3847,Z7816,(R Z326 u5 5)⟩,⟨(R Z1410 u89 89),Z5160,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6290,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2982,(R Z7121 u89 89),Z2982,Z2982⟩⟩,⟨⟨(R Z538 u9 9),Z4236,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1578 32),Z5480,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2236,Z6649,Z2236,Z2236⟩,⟨Z3157,(R Z7256 u74 74),Z3157,Z3157⟩⟩,⟨⟨(R Z774 u77 77),Z4779,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1772,Z5731,Z1772,Z1772⟩,⟨(R u112 Z2377 112),(R Z6832 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3388,(R (R Z7383 u52 52) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z186,Z3661,Z7734,Z186⟩,⟨(R u32 Z1216 32),Z5066,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1976,Z6105,Z1976,Z1976⟩,⟨Z2774,Z7000,Z2774,Z2774⟩⟩,⟨⟨Z353,Z3871,(R (R Z7841 u52 52) u116 116),Z353⟩,⟨(R u96 Z1451 96),Z5203,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2141,Z6446,Z2141,Z2141⟩,⟨(R u51 Z3016 51),Z7147,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z565,Z4536,Z565,Z565⟩,⟨(R u32 Z1628 32),Z5610,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2261 48),Z6721,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3206,(R Z7276 u74 74),Z3206,Z3206⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4909,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1827,Z5772,Z1827,Z1827⟩,⟨(R u48 Z2411 48),Z6853,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3433,Z7590,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z265,Z3703,Z7761,Z265⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5116,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2015 119),Z6166,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7035,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z403,Z3976,Z403,Z403⟩,⟨(R (R Z1515 u77 77) u89 89),Z5258,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R Z2185 u74 74),Z6541,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3050 u115 115),(R Z7179 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z4672,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u96 Z1646 96),Z5642,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u13 Z2311 13),Z6745,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7330,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1014 u52 52),Z4930,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1869 u116 116),Z5816,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u48 Z2462 48),(R Z6890 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3467,Z7610,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3555,(R Z7694 u89 89),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R u82 Z1133 82),Z5014,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1932,Z5958,Z1932,Z1932⟩,⟨(R u112 Z2485 112),Z6922,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3810,Z7796,(R Z299 u66 66)⟩,⟨Z1376,Z5143,Z1376,Z1376⟩,⟨(R u112 Z2064 112),(R Z6226 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2946,(R Z7096 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z517,Z4164,Z517,Z517⟩,⟨(R u96 Z1557 96),Z5304,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2224,(R (R Z6606 u52 52) u116 116),Z2224,Z2224⟩,⟨Z3121,(R (R Z7241 u74 74) u89 89),Z3121,Z3121⟩⟩,⟨⟨(R u13 Z738 13),Z4760,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5712,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2349 48),Z6774,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3335,Z7365,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R Z7715 u89 89),(R u1 Z104 1)⟩,⟨(R u119 Z1181 119),Z5048,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1962,(R Z6058 u89 89),Z1962,Z1962⟩,⟨Z2734,(R Z6985 u89 89),Z2734,Z2734⟩⟩,⟨⟨Z334,Z3854,(R (R Z7821 u52 52) u116 116),Z334⟩,⟨(R u32 Z1419 32),Z5172,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2115,Z6413,Z2115,Z2115⟩,⟨Z2991,Z7128,Z2991,Z2991⟩⟩,⟨⟨Z544,Z4344,Z544,Z544⟩,⟨(R u32 Z1582 32),Z5535,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2240,(R (R Z6668 u52 52) u116 116),Z2240,Z2240⟩,⟨Z3167,(R Z7260 u74 74),Z3167,Z3167⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4848,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1783,Z5737,Z1783,Z1783⟩,⟨(R u112 Z2387 112),(R Z6838 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3395,Z7391,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3668,Z7741,(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1229 96),Z5070,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1990,(R Z6125 u89 89),Z1990,Z1990⟩,⟨(R Z2781 u114 114),Z7004,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z366,Z3875,Z366,Z366⟩,⟨(R u96 Z1458 96),Z5228,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2156,(R Z6500 u89 89),Z2156,Z2156⟩,⟨(R Z3022 u57 57),Z7153,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z591,Z4584,Z591,Z591⟩,⟨(R u32 Z1632 32),Z5616,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2275 112),(R (R Z6725 u52 52) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3211,(R (R (R Z7281 u52 52) u74 74) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z953,Z4913,Z953,Z953⟩,⟨(R Z1843 u52 52),Z5782,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2431 112),Z6858,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3439,Z7595,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3710,Z7769,(R Z270 u5 5)⟩,⟨Z1310,Z5121,Z1310,Z1310⟩,⟨(R u119 Z2019 119),(R Z6184 u74 74),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7043 u74 74),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z4052,(R (R (R Z455 u74 74) u77 77) u89 89),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨Z1519,Z5262,Z1519,Z1519⟩,⟨Z2189,Z6552,Z2189,Z2189⟩,⟨Z3056,(R Z7183 u74 74),Z3056,Z3056⟩⟩,⟨⟨(R u13 Z676 13),Z4704,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1650 96),Z5658,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u13 Z2315 13),(R Z6751 u74 74),(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7346 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u82 Z1018 82),Z4935,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5841,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2468 48),(R (R Z6895 u52 52) u116 116),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3512,Z7615,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3561,(R Z7698 u89 89),(R u1 Z40 1)⟩,⟨(R u82 Z1139 82),Z5020,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1945,Z5990,Z1945,Z1945⟩,⟨(R u113 Z2518 113),Z6927,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z308,Z3826,(R (R Z7803 u52 52) u116 116),Z308⟩,⟨Z1395,Z5147,Z1395,Z1395⟩,⟨(R u112 Z2071 112),Z6254,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7101 u52 52) u116 116),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z522,Z4188,Z522,Z522⟩,⟨(R u96 Z1561 96),Z5362,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2228,Z6626,Z2228,Z2228⟩,⟨Z3133,(R (R Z7246 u74 74) u89 89),Z3133,Z3133⟩⟩,⟨⟨Z743,Z4769,Z743,Z743⟩,⟨(R (R Z1737 u33 33) u50 50),Z5716,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2359 48),Z6808,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3351,(R (R Z7371 u52 52) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z152,Z3639,(R (R (R Z7720 u52 52) u89 89) u116 116),Z152⟩,⟨(R u119 Z1193 119),Z5057,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1968,Z6076,Z1968,Z1968⟩,⟨Z2754,(R Z6991 u89 89),Z2754,Z2754⟩⟩,⟨⟨Z341,Z3861,Z7826,Z341⟩,⟨(R u32 Z1430 32),Z5178,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2125,Z6422,Z2125,Z2125⟩,⟨(R Z2997 u114 114),Z7136,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z551,Z4432,Z551,Z551⟩,⟨(R u96 Z1602 96),Z5589,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2247 48),Z6682,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3182,(R Z7265 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4875,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1796,Z5744,Z1796,Z1796⟩,⟨(R u48 Z2402 48),(R (R Z6842 u52 52) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3413,(R Z7580 u89 89),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3677,Z7747,(R u65 Z233 65)⟩,⟨(R u96 Z1238 96),Z5083,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2002 u55 55),Z6134,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2786 u114 114),Z7013,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z378,Z3879,Z378,Z378⟩,⟨(R u21 (R u13 Z1480 13) 21),Z5238,(R u21 (R u13 Z1480 13) 21),(R u21 (R u13 Z1480 13) 21)⟩,⟨Z2162,(R (R (R Z6510 u52 52) u89 89) u116 116),Z2162,Z2162⟩,⟨Z3032,(R (R Z7161 u52 52) u116 116),Z3032,Z3032⟩⟩,⟨⟨(R Z614 u74 74),Z4604,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1637 32),Z5623,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2285 112),Z6732,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3236 u55 55),(R Z7290 u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z957 u17 17),Z4919,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1848,Z5800,Z1848,Z1848⟩,⟨(R u112 Z2435 112),Z6864,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3449,(R (R Z7599 u52 52) u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z277,Z3719,Z7774,Z277⟩,⟨(R Z1329 u18 18),Z5127,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u119 Z2023 119),(R Z6195 u74 74),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2866 u52 52),(R (R (R Z7047 u52 52) u74 74) u116 116),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z473,Z4088,Z473,Z473⟩,⟨(R u32 Z1523 32),Z5266,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2202,Z6565,Z2202,Z2202⟩,⟨Z3081,(R Z7217 u74 74),Z3081,Z3081⟩⟩,⟨⟨(R u13 Z680 13),Z4733,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u96 Z1654 96),Z5678,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2329,(R Z6757 u74 74),Z2329,Z2329⟩,⟨Z3317,(R Z7351 u89 89),Z3317,Z3317⟩⟩,⟨⟨(R u21 Z1044 21),Z4982,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1901,Z5855,Z1901,Z1901⟩,⟨(R u112 Z2473 112),Z6900,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3519,(R (R Z7620 u52 52) u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3579,(R Z7704 u89 89),(R u1 Z90 1)⟩,⟨Z1148,Z5028,Z1148,Z1148⟩,⟨Z1953,(R (R Z6008 u52 52) u116 116),Z1953,Z1953⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6962,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z319,Z3830,Z7809,Z319⟩,⟨Z1406,Z5155,Z1406,Z1406⟩,⟨Z2083,(R (R Z6272 u52 52) u116 116),Z2083,Z2083⟩,⟨Z2973,Z7106,Z2973,Z2973⟩⟩,⟨⟨Z532,Z4216,Z532,Z532⟩,⟨(R u32 Z1574 32),Z5459,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2232,Z6633,Z2232,Z2232⟩,⟨Z3152,(R Z7250 u74 74),Z3152,Z3152⟩⟩,⟨⟨Z769,Z4775,Z769,Z769⟩,⟨(R (R Z1762 u66 66) u114 114),Z5724,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2363 48),Z6817,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3378,Z7378,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z164,Z3654,(R Z7726 u89 89),Z164⟩,⟨(R u32 Z1206 32),Z5062,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1972,Z6092,Z1972,Z1972⟩,⟨Z2762,(R (R Z6995 u52 52) u116 116),Z2762,Z2762⟩⟩,⟨⟨(R Z348 u67 67),Z3866,(R (R Z7834 u52 52) u116 116),(R Z348 u67 67)⟩,⟨(R u96 Z1444 96),Z5185,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2133,Z6430,Z2133,Z2133⟩,⟨Z3006,Z7140,Z3006,Z3006⟩⟩,⟨⟨(R Z560 u67 67),Z4488,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1606 96),Z5599,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2254 48),Z6713,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3191,(R Z7270 u74 74),Z3191,Z3191⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4904,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5752,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2406 48),Z6848,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3424,(R Z7586 u89 89),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z261,Z3688,Z7753,Z261⟩,⟨(R u96 Z1245 96),Z5104,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2009 119),(R (R Z6148 u52 52) u116 116),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2827 119),Z7021,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z386,Z3883,Z386,Z386⟩,⟨(R u13 Z1485 13),Z5247,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨Z2170,(R Z6528 u89 89),Z2170,Z2170⟩,⟨Z3044,Z7172,Z3044,Z3044⟩⟩,⟨⟨(R u13 Z622 13),Z4652,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1642 32),Z5636,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u13 Z2302 13),Z6740,(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨(R u119 Z3254 119),Z7323,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4924,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1865 u116 116),Z5811,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u48 Z2457 48),(R (R Z6869 u52 52) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3455,Z7604,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z287,Z3758,Z7779,Z287⟩,⟨(R u82 Z1351 82),Z5133,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u48 Z2039 48),(R Z6205 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2892 u116 116),Z7055,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z477,Z4104,Z477,Z477⟩,⟨(R u32 Z1533 32),Z5279,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2209,Z6574,Z2209,Z2209⟩,⟨(R Z3100 u116 116),(R (R (R Z7221 u52 52) u74 74) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4740,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1658 96),Z5697,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2338,(R Z6762 u74 74),Z2338,Z2338⟩,⟨Z3323,Z7355,Z3323,Z3323⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4989,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1919,Z5864,Z1919,Z1919⟩,⟨(R u112 Z2477 112),(R Z6908 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3525,Z7626,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3540,(R Z7690 u89 89),(R u65 Z28 65)⟩,⟨(R u21 Z1104 21),Z5005,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1927,Z5879,Z1927,Z1927⟩,⟨(R u112 Z2482 112),(R Z6916 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z295 u66 66),Z3763,(R (R Z7786 u52 52) u116 116),(R Z295 u66 66)⟩,⟨Z1373,Z5140,Z1373,Z1373⟩,⟨(R u48 Z2050 48),(R Z6221 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2933 113),(R (R Z7062 u52 52) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z483 u9 9),Z4148,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1548 96),Z5296,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2218,(R (R Z6580 u52 52) u116 116),Z2218,Z2218⟩,⟨Z3108,(R (R Z7238 u74 74) u89 89),Z3108,Z3108⟩⟩,⟨⟨(R u13 Z735 13),Z4756,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨Z1712,Z5708,Z1712,Z1712⟩,⟨(R Z2346 u77 77),Z6771,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3328,Z7362,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3617,(R Z7711 u89 89),(R u1 Z101 1)⟩,⟨(R u21 Z1162 21),Z5042,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1958,(R Z6034 u74 74),Z1958,Z1958⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6970,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z328,Z3848,Z7817,Z328⟩,⟨(R Z1412 u89 89),Z5163,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6409,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2984,(R (R (R Z7122 u52 52) u89 89) u116 116),Z2984,Z2984⟩⟩,⟨⟨Z539,Z4248,Z539,Z539⟩,⟨(R u32 Z1579 32),Z5501,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2237,(R (R Z6656 u52 52) u116 116),Z2237,Z2237⟩,⟨Z3158,(R Z7257 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z775,Z4780,Z775,Z775⟩,⟨(R u51 Z1773 51),Z5732,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2378 112),(R (R (R Z6833 u52 52) u89 89) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3392,(R (R Z7385 u52 52) u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z187,Z3663,(R (R Z7735 u52 52) u116 116),Z187⟩,⟨(R u32 Z1218 32),Z5067,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1977,Z6106,Z1977,Z1977⟩,⟨Z2775,Z7001,Z2775,Z2775⟩⟩,⟨⟨Z354,Z3872,(R (R Z7842 u52 52) u116 116),Z354⟩,⟨(R u96 Z1452 96),Z5211,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2144,(R Z6494 u89 89),Z2144,Z2144⟩,⟨(R u51 Z3017 51),Z7150,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z567,Z4564,Z567,Z567⟩,⟨(R u32 Z1629 32),Z5611,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2269 112),Z6722,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3207,(R Z7277 u74 74),Z3207,Z3207⟩⟩,⟨⟨Z936,Z4910,Z936,Z936⟩,⟨Z1831,Z5777,Z1831,Z1831⟩,⟨(R u112 Z2428 112),Z6855,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3434,(R (R Z7591 u52 52) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z267,Z3704,Z7762,Z267⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5117,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2016,Z6168,Z2016,Z2016⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7036,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z404,Z3984,Z404,Z404⟩,⟨(R (R Z1516 u77 77) u85 85),Z5259,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R Z2186 u74 74),Z6543,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3051 u115 115),(R Z7180 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z4676,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u96 Z1647 96),Z5646,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2312,Z6746,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7331,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z4931,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R Z1870 u116 116),Z5830,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u48 Z2464 48),Z6891,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3505,Z7611,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3557,(R Z7695 u89 89),(R u1 Z36 1)⟩,⟨(R u82 Z1134 82),Z5015,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1934,(R Z5962 u74 74),Z1934,Z1934⟩,⟨(R u112 Z2487 112),Z6923,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z300,Z3813,(R (R Z7797 u52 52) u116 116),Z300⟩,⟨Z1381,Z5144,Z1381,Z1381⟩,⟨(R u112 Z2065 112),(R Z6230 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2958,Z7097,Z2958,Z2958⟩⟩,⟨⟨Z518,Z4168,Z518,Z518⟩,⟨(R u96 Z1558 96),Z5305,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2225,(R (R Z6608 u52 52) u116 116),Z2225,Z2225⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R (R Z7242 u52 52) u74 74) u89 89) u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u13 Z739 13),Z4761,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R Z1734 u33 33),Z5713,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2350 48),Z6776,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,Z7368,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3632,(R Z7716 u89 89),Z141⟩,⟨(R u119 Z1184 119),Z5049,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1963,Z6062,Z1963,Z1963⟩,⟨Z2748,(R (R (R Z6986 u52 52) u89 89) u116 116),Z2748,Z2748⟩⟩,⟨⟨Z335,Z3858,(R (R Z7822 u52 52) u116 116),Z335⟩,⟨(R u32 Z1420 32),Z5173,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2119,Z6414,Z2119,Z2119⟩,⟨(R Z2993 u114 114),Z7130,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z545,Z4396,Z545,Z545⟩,⟨(R u96 Z1599 96),Z5537,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2241,(R (R Z6670 u52 52) u116 116),Z2241,Z2241⟩,⟨Z3179,(R Z7262 u74 74),Z3179,Z3179⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4849,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u51 Z1784 51),Z5738,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2388 112),Z6839,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3397,Z7396,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3670,(R (R Z7742 u52 52) u116 116),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1232 96),Z5071,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1992,(R Z6126 u89 89),Z1992,Z1992⟩,⟨(R Z2782 u114 114),Z7007,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z372,Z3876,Z372,Z372⟩,⟨Z1466,Z5230,Z1466,Z1466⟩,⟨Z2157,(R Z6501 u89 89),Z2157,Z2157⟩,⟨Z3026,Z7155,Z3026,Z3026⟩⟩,⟨⟨Z600,Z4588,Z600,Z600⟩,⟨(R u32 Z1633 32),Z5618,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2279 112),Z6729,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3233 u55 55),(R (R (R Z7282 u52 52) u74 74) u116 116),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u51 Z954 51),Z4914,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R Z1844 u52 52),Z5784,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2432 112),Z6861,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3445,Z7596,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3712,(R (R Z7770 u52 52) u116 116),(R Z272 u5 5)⟩,⟨Z1313,Z5122,Z1313,Z1313⟩,⟨(R u119 Z2020 119),(R (R Z6190 u74 74) u89 89),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2840,(R Z7044 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z470,Z4064,Z470,Z470⟩,⟨(R u32 Z1520 32),Z5263,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2191,Z6557,Z2191,Z2191⟩,⟨Z3075,(R Z7185 u74 74),Z3075,Z3075⟩⟩,⟨⟨(R u13 Z677 13),Z4708,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1651 96),Z5660,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2316,(R (R Z6753 u74 74) u89 89),Z2316,Z2316⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7347 u52 52) u89 89) u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u82 Z1027 82),Z4979,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5842,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2469 48),Z6896,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3514,Z7616,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3564,(R (R (R Z7699 u52 52) u89 89) u116 116),(R u1 Z42 1)⟩,⟨(R u82 Z1140 82),Z5022,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1948,Z5994,Z1948,Z1948⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z6931,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨Z309,Z3827,(R (R Z7805 u52 52) u116 116),Z309⟩,⟨Z1403,Z5150,Z1403,Z1403⟩,⟨(R u112 Z2073 112),Z6258,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7102,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z529,Z4196,Z529,Z529⟩,⟨Z1570,Z5368,Z1570,Z1570⟩,⟨Z2229,(R (R Z6629 u52 52) u116 116),Z2229,Z2229⟩,⟨Z3143,(R (R Z7247 u74 74) u89 89),Z3143,Z3143⟩⟩,⟨⟨Z749,Z4770,Z749,Z749⟩,⟨Z1749,Z5718,Z1749,Z1749⟩,⟨(R u48 Z2360 48),Z6809,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3352,Z7375,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z158,Z3641,(R (R (R Z7721 u52 52) u89 89) u116 116),Z158⟩,⟨(R u119 Z1194 119),Z5058,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1969,(R (R Z6078 u52 52) u116 116),Z1969,Z1969⟩,⟨(R (R Z2755 u50 50) u53 53),Z6992,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z342,Z3862,Z7830,Z342⟩,⟨(R u32 Z1431 32),Z5181,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2128,(R (R Z6425 u52 52) u116 116),Z2128,Z2128⟩,⟨(R Z2998 u114 114),Z7137,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z554,Z4436,Z554,Z554⟩,⟨(R u96 Z1603 96),Z5592,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2248 48),Z6702,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3184,(R (R (R Z7266 u52 52) u74 74) u116 116),Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4887,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1812 u115 115),Z5745,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2403 48),Z6843,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3417,(R Z7581 u89 89),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3680,(R (R Z7748 u52 52) u116 116),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1241 96),Z5091,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2004,Z6137,Z2004,Z2004⟩,⟨(R u119 Z2821 119),(R (R Z7016 u52 52) u116 116),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z379,Z3880,Z379,Z379⟩,⟨(R u13 Z1482 13),Z5240,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨Z2164,(R (R (R Z6511 u52 52) u89 89) u116 116),Z2164,Z2164⟩,⟨Z3035,(R (R Z7162 u52 52) u116 116),Z3035,Z3035⟩⟩,⟨⟨Z616,Z4616,Z616,Z616⟩,⟨(R u32 Z1638 32),Z5624,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2286 112),(R Z6737 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u119 Z3248 119),(R Z7291 u74 74),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z967,Z4920,Z967,Z967⟩,⟨Z1853,Z5801,Z1853,Z1853⟩,⟨(R u112 Z2436 112),Z6866,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3451,Z7600,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z281,Z3724,Z7775,Z281⟩,⟨Z1330,Z5128,Z1330,Z1330⟩,⟨Z2025,(R Z6198 u74 74),Z2025,Z2025⟩,⟨(R u119 Z2869 119),(R Z7048 u74 74),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z474,Z4092,Z474,Z474⟩,⟨(R u32 Z1530 32),Z5267,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2203,Z6566,Z2203,Z2203⟩,⟨Z3082,(R Z7218 u74 74),Z3082,Z3082⟩⟩,⟨⟨Z697,Z4734,Z697,Z697⟩,⟨(R u96 Z1655 96),Z5679,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2332,(R (R (R Z6758 u52 52) u74 74) u116 116),Z2332,Z2332⟩,⟨Z3318,(R Z7352 u89 89),Z3318,Z3318⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4984,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1905,Z5859,Z1905,Z1905⟩,⟨(R u112 Z2474 112),(R Z6901 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3521,(R (R Z7621 u52 52) u116 116),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3613,(R Z7705 u89 89),(R u1 Z91 1)⟩,⟨(R u21 Z1149 21),Z5036,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1954,Z6018,Z1954,Z1954⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),Z6964,(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩⟩,⟨⟨Z320,Z3831,Z7810,Z320⟩,⟨(R Z1407 u89 89),Z5156,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2084,Z6274,Z2084,Z2084⟩,⟨Z2975,(R Z7118 u89 89),Z2975,Z2975⟩⟩,⟨⟨(R Z533 u9 9),Z4220,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1575 32),Z5460,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2233,Z6641,Z2233,Z2233⟩,⟨Z3153,(R (R (R Z7251 u52 52) u74 74) u116 116),Z3153,Z3153⟩⟩,⟨⟨(R Z771 u77 77),Z4776,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5725,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2364 48),(R Z6829 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3380,Z7380,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z165,Z3656,(R Z7731 u89 89),Z165⟩,⟨(R u32 Z1209 32),Z5063,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1973,Z6094,Z1973,Z1973⟩,⟨Z2763,Z6996,Z2763,Z2763⟩⟩,⟨⟨(R Z349 u67 67),Z3868,(R (R Z7835 u52 52) u116 116),(R Z349 u67 67)⟩,⟨(R u96 Z1445 96),Z5186,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2134,Z6432,Z2134,Z2134⟩,⟨(R u51 Z3007 51),Z7144,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R Z562 u67 67),Z4492,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1607 96),Z5601,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2255 48),(R Z6714 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3192,(R Z7271 u74 74),Z3192,Z3192⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4906,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1818,Z5757,Z1818,Z1818⟩,⟨(R u48 Z2407 48),Z6849,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3425,(R Z7587 u89 89),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z262,Z3697,(R (R Z7757 u52 52) u116 116),Z262⟩,⟨(R u96 Z1247 96),Z5108,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2010,Z6158,Z2010,Z2010⟩,⟨(R u119 Z2828 119),(R (R Z7025 u52 52) u116 116),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z391,Z3884,Z391,Z391⟩,⟨(R u21 (R u13 Z1486 13) 21),Z5249,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨Z2176,(R Z6530 u89 89),Z2176,Z2176⟩,⟨(R Z3046 u115 115),(R Z7175 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u13 Z628 13),Z4656,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u96 Z1643 96),Z5637,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u13 Z2304 13),Z6741,(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨(R u119 Z3255 119),Z7325,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4926,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1866,Z5813,Z1866,Z1866⟩,⟨(R u48 Z2458 48),(R (R Z6871 u52 52) u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3456,Z7605,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z288,Z3759,Z7781,Z288⟩,⟨(R (R Z1356 u74 74) u89 89),Z5136,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2041 48),(R Z6206 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2921 113),(R Z7057 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z478,Z4116,Z478,Z478⟩,⟨(R u32 Z1534 32),Z5280,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2210,Z6576,Z2210,Z2210⟩,⟨Z3101,(R Z7222 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4744,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5701,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2342,(R Z6763 u74 74),Z2342,Z2342⟩,⟨Z3324,(R (R Z7356 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4990,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1920,Z5865,Z1920,Z1920⟩,⟨(R u112 Z2478 112),(R Z6910 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3528,Z7631,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3543,(R (R (R Z7691 u52 52) u89 89) u116 116),(R u65 Z30 65)⟩,⟨(R u21 Z1105 21),Z5006,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1930,Z5883,Z1930,Z1930⟩,⟨(R u112 Z2483 112),Z6919,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3764,Z7789,(R Z296 u66 66)⟩,⟨Z1374,Z5141,Z1374,Z1374⟩,⟨(R u112 Z2058 112),(R Z6222 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2936 113),Z7066,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z484 u9 9),Z4152,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1549 96),Z5298,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2219,Z6590,Z2219,Z2219⟩,⟨Z3109,(R (R Z7239 u74 74) u89 89),Z3109,Z3109⟩⟩,⟨⟨(R u13 Z736 13),Z4757,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨Z1723,Z5709,Z1723,Z1723⟩,⟨(R Z2347 u77 77),Z6772,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3331,Z7363,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,(R (R (R Z7712 u52 52) u89 89) u116 116),(R u1 Z102 1)⟩,⟨(R Z1173 u55 55),Z5045,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1959,Z6038,Z1959,Z1959⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6982 u89 89),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z329,Z3849,(R (R Z7818 u52 52) u116 116),Z329⟩,⟨Z1413,Z5164,Z1413,Z1413⟩,⟨Z2110,Z6410,Z2110,Z2110⟩,⟨Z2985,(R Z7123 u89 89),Z2985,Z2985⟩⟩,⟨⟨Z541,Z4288,Z541,Z541⟩,⟨(R u32 Z1580 32),Z5505,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2238,(R (R Z6664 u52 52) u116 116),Z2238,Z2238⟩,⟨Z3163,(R Z7258 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z777,Z4782,Z777,Z777⟩,⟨(R u51 Z1775 51),Z5733,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2385 112),(R Z6834 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3393,(R (R Z7386 u52 52) u116 116),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3665,Z7736,(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1219 32),Z5068,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1978,Z6118,Z1978,Z1978⟩,⟨Z2776,Z7002,Z2776,Z2776⟩⟩,⟨⟨Z359,Z3873,Z7847,Z359⟩,⟨(R u96 Z1456 96),Z5217,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2145,(R Z6497 u89 89),Z2145,Z2145⟩,⟨Z3018,Z7151,Z3018,Z3018⟩⟩,⟨⟨Z588,Z4568,Z588,Z588⟩,⟨(R u32 Z1630 32),Z5612,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2273 112),Z6723,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3208,(R (R (R Z7278 u52 52) u74 74) u116 116),Z3208,Z3208⟩⟩,⟨⟨Z941,Z4911,Z941,Z941⟩,⟨Z1833,Z5779,Z1833,Z1833⟩,⟨(R u112 Z2429 112),Z6856,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3436,Z7592,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3706,Z7766,(R Z268 u5 5)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5118,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2017 119),(R Z6170 u74 74),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7040 u74 74),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z405,Z4028,Z405,Z405⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5260,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R Z2187 u74 74),(R (R Z6546 u52 52) u116 116),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3052,(R Z7181 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z4688,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u96 Z1648 96),Z5649,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u13 Z2313 13),Z6747,(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7344 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u82 Z1016 82),Z4932,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1871,Z5831,Z1871,Z1871⟩,⟨(R u48 Z2466 48),Z6892,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3508,(R (R Z7612 u52 52) u116 116),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3559,(R Z7696 u89 89),(R u1 Z37 1)⟩,⟨Z1137,Z5016,Z1137,Z1137⟩,⟨Z1937,Z5966,Z1937,Z1937⟩,⟨(R u113 Z2515 113),Z6925,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z305,Z3817,Z7798,Z305⟩,⟨Z1385,Z5145,Z1385,Z1385⟩,⟨(R u112 Z2067 112),Z6242,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2959,Z7099,Z2959,Z2959⟩⟩,⟨⟨Z519,Z4172,Z519,Z519⟩,⟨(R u96 Z1559 96),Z5306,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2226,Z6609,Z2226,Z2226⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7243 u74 74) u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u13 Z740 13),Z4762,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5714,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2351 48),Z6778,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,Z7369,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z146,Z3635,(R Z7717 u89 89),Z146⟩,⟨Z1191,Z5050,Z1191,Z1191⟩,⟨Z1966,Z6066,Z1966,Z1966⟩,⟨Z2749,(R Z6987 u89 89),Z2749,Z2749⟩⟩,⟨⟨Z336,Z3859,Z7824,Z336⟩,⟨(R u32 Z1425 32),Z5176,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2121,Z6417,Z2121,Z2121⟩,⟨(R Z2994 u114 114),(R (R Z7131 u52 52) u116 116),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z548,Z4400,Z548,Z548⟩,⟨(R u96 Z1600 96),Z5583,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2242,(R (R Z6672 u52 52) u116 116),Z2242,Z2242⟩,⟨Z3180,(R Z7263 u74 74),Z3180,Z3180⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4854,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u51 Z1785 51),Z5741,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2389 112),Z6840,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,(R Z7578 u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3672,Z7745,(R u65 Z221 65)⟩,⟨(R u96 Z1235 96),Z5072,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1998 u55 55),Z6130,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R Z2783 u114 114),Z7008,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z374,Z3877,Z374,Z374⟩,⟨(R u21 (R u13 Z1474 13) 21),Z5235,(R u21 (R u13 Z1474 13) 21),(R u21 (R u13 Z1474 13) 21)⟩,⟨Z2158,(R Z6506 u89 89),Z2158,Z2158⟩,⟨Z3029,(R (R Z7158 u52 52) u116 116),Z3029,Z3029⟩⟩,⟨⟨(R Z612 u74 74),Z4596,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1634 32),Z5619,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2280 112),Z6730,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3234,(R Z7284 u74 74),Z3234,Z3234⟩⟩,⟨⟨(R u51 Z955 51),Z4915,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1845,Z5788,Z1845,Z1845⟩,⟨(R u112 Z2433 112),Z6862,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3446,Z7597,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z275,Z3715,Z7771,Z275⟩,⟨Z1317,Z5125,Z1317,Z1317⟩,⟨Z2021,(R Z6193 u74 74),Z2021,Z2021⟩,⟨(R Z2864 u55 55),(R Z7045 u74 74),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z471,Z4068,Z471,Z471⟩,⟨(R u32 Z1521 32),Z5264,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2192,Z6558,Z2192,Z2192⟩,⟨(R Z3077 u52 52),(R Z7186 u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u13 Z678 13),Z4720,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1652 96),Z5662,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2326,(R Z6754 u74 74),Z2326,Z2326⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7348 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u82 Z1029 82),Z4980,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5849,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2471 48),Z6898,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3515,Z7617,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3566,(R Z7700 u89 89),(R u1 Z44 1)⟩,⟨Z1141,Z5024,Z1141,Z1141⟩,⟨Z1950,Z6002,Z1950,Z1950⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6960 u89 89),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z310,Z3828,(R (R Z7806 u52 52) u116 116),Z310⟩,⟨Z1404,Z5151,Z1404,Z1404⟩,⟨(R u112 Z2074 112),Z6262,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7104,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z530,Z4200,Z530,Z530⟩,⟨Z1572,Z5453,Z1572,Z1572⟩,⟨Z2230,(R (R Z6630 u52 52) u116 116),Z2230,Z2230⟩,⟨Z3145,(R Z7248 u74 74),Z3145,Z3145⟩⟩,⟨⟨Z767,Z4771,Z767,Z767⟩,⟨(R Z1759 u114 114),Z5720,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2361 48),Z6811,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3372,Z7376,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z159,Z3651,(R (R (R Z7722 u52 52) u89 89) u116 116),Z159⟩,⟨(R Z1195 u85 85),Z5059,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1970,(R (R Z6080 u52 52) u116 116),Z1970,Z1970⟩,⟨(R (R Z2757 u50 50) u53 53),Z6993,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z346,Z3863,Z7831,Z346⟩,⟨(R u32 Z1432 32),Z5183,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2130,(R (R Z6427 u52 52) u116 116),Z2130,Z2130⟩,⟨Z2999,Z7138,Z2999,Z2999⟩⟩,⟨⟨Z557,Z4452,Z557,Z557⟩,⟨(R u96 Z1604 96),Z5597,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2249 48),Z6708,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3189,(R Z7267 u74 74),Z3189,Z3189⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4895,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5746,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2404 48),Z6846,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3418,(R (R (R Z7582 u52 52) u89 89) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z247,Z3683,Z7749,Z247⟩,⟨(R u96 Z1242 96),Z5097,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2006 119),Z6142,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2822 119),Z7017,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z380,Z3881,Z380,Z380⟩,⟨(R u21 (R u13 Z1483 13) 21),Z5241,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨Z2165,(R (R (R Z6512 u52 52) u89 89) u116 116),Z2165,Z2165⟩,⟨Z3037,Z7170,Z3037,Z3037⟩⟩,⟨⟨(R Z617 u74 74),Z4620,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1639 32),Z5625,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2287 112),Z6738,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u119 Z3251 119),(R Z7292 u74 74),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4922,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1857,Z5805,Z1857,Z1857⟩,⟨(R u112 Z2437 112),Z6867,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3452,Z7602,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z282,Z3733,(R (R Z7776 u52 52) u116 116),Z282⟩,⟨(R Z1333 u18 18),Z5129,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u48 Z2032 48),(R Z6201 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2870 119),(R Z7051 u74 74),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z475,Z4096,Z475,Z475⟩,⟨(R u32 Z1531 32),Z5271,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2204,Z6569,Z2204,Z2204⟩,⟨Z3094,(R Z7219 u74 74),Z3094,Z3094⟩⟩,⟨⟨Z717,Z4736,Z717,Z717⟩,⟨(R u96 Z1656 96),Z5691,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2333,(R Z6759 u74 74),Z2333,Z2333⟩,⟨Z3319,Z7353,Z3319,Z3319⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4985,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1906,Z5860,Z1906,Z1906⟩,⟨(R u112 Z2475 112),(R Z6904 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3522,(R (R Z7622 u52 52) u116 116),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3614,(R (R (R Z7706 u52 52) u89 89) u116 116),(R u1 Z92 1)⟩,⟨(R u21 Z1151 21),Z5037,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1955,Z6020,Z1955,Z1955⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R Z6965 u52 52) u116 116),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨(R Z322 u5 5),Z3832,Z7811,(R Z322 u5 5)⟩,⟨(R Z1408 u89 89),Z5158,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6282,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2978,(R Z7119 u89 89),Z2978,Z2978⟩⟩,⟨⟨(R Z536 u9 9),Z4228,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1576 32),Z5462,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2234,Z6646,Z2234,Z2234⟩,⟨Z3155,(R Z7252 u74 74),Z3155,Z3155⟩⟩,⟨⟨(R Z772 u77 77),Z4777,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1765,Z5727,Z1765,Z1765⟩,⟨(R u112 Z2375 112),(R Z6830 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3384,Z7381,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z184,Z3658,(R Z7732 u89 89),Z184⟩,⟨(R u32 Z1210 32),Z5064,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1974,Z6098,Z1974,Z1974⟩,⟨Z2769,Z6998,Z2769,Z2769⟩⟩,⟨⟨(R Z351 u67 67),Z3869,(R (R Z7836 u52 52) u116 116),(R Z351 u67 67)⟩,⟨(R u96 Z1446 96),Z5189,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2135,Z6438,Z2135,Z2135⟩,⟨(R u51 Z3008 51),Z7145,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R Z563 u67 67),Z4512,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1608 96),Z5602,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2259 48),Z6715,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3193,(R (R (R Z7272 u52 52) u74 74) u116 116),Z3193,Z3193⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4907,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1820,Z5759,Z1820,Z1820⟩,⟨(R u48 Z2408 48),(R (R Z6850 u52 52) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3427,Z7588,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z263,Z3699,(R (R Z7758 u52 52) u116 116),Z263⟩,⟨Z1255,Z5110,Z1255,Z1255⟩,⟨(R u119 Z2013 119),Z6160,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2829 119),(R (R Z7026 u52 52) u116 116),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z392,Z3885,Z392,Z392⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5253,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2179,(R Z6532 u89 89),Z2179,Z2179⟩,⟨(R Z3047 u115 115),(R (R Z7177 u74 74) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u13 Z634 13),Z4664,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u96 Z1644 96),Z5638,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u13 Z2305 13),(R (R Z6742 u52 52) u116 116),(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3260,(R (R Z7326 u52 52) u116 116),Z3260,Z3260⟩⟩,⟨⟨Z989,Z4928,Z989,Z989⟩,⟨(R Z1867 u116 116),Z5814,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u48 Z2460 48),(R (R Z6872 u52 52) u116 116),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3460,(R (R Z7606 u52 52) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z289,Z3760,(R (R Z7782 u52 52) u116 116),Z289⟩,⟨Z1360,Z5137,Z1360,Z1360⟩,⟨(R u48 Z2045 48),(R (R (R Z6210 u52 52) u74 74) u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2924 113),Z7058,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z479,Z4120,Z479,Z479⟩,⟨(R u32 Z1535 32),Z5284,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2212,(R (R Z6577 u52 52) u116 116),Z2212,Z2212⟩,⟨(R Z3103 u116 116),(R Z7224 u74 74),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z721 u77 77),Z4751,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5704,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2343 u77 77),(R Z6768 u89 89),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3325,Z7357,Z3325,Z3325⟩⟩,⟨⟨Z1095,Z5001,Z1095,Z1095⟩,⟨Z1922,Z5868,Z1922,Z1922⟩,⟨(R u112 Z2479 112),(R (R (R Z6911 u52 52) u74 74) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3531,Z7632,Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32028 ok32028)
