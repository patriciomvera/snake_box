import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s23369 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 6715398554930970476572) (lf 2113546) (lf 2113546)) (node (lf 1071961176731410574) (lf 78072573739022) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 5973385237) (lf 8523833403)) (node (node (lf 7526974222789667537028) (lf 9150404811357684154414) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16711622809) (lf 84672461881366) (lf 16711622809) (lf 16711622809)) (lf 122610245066955) (lf 3211529)) (node (node (lf 100615985488019) (lf 1125991177113255974) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515681) (lf 1098962979259252762) (lf 1515681) (lf 1515681)) (lf 2105561) (lf 3506497)) (node (node (lf 8191210140627843104918) (lf 130851011411976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912724082829) (lf 134156391448686) (lf 114912724082829) (lf 114912724082829)) (lf 16443662547) (lf 3375485))) (node (node (node (lf 1188989886728896521) (lf 9297996768450533867548) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879653521) (lf 1125982378402168852) (lf 11879653521) (lf 11879653521)) (lf 103367511432038939215052822) (lf 114852675792889672658419772)) (node (node (lf 9961593105864873598986) (lf 9371927876426256826426) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8389107765) (lf 909809593067388950) (lf 8389107765) (lf 8389107765)) (lf 6241869853) (lf 3195157)) (node (node (lf 972865490711134344) (lf 1319020) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 179226167328839) (lf 909818389160411174) (lf 179226167328839) (lf 179226167328839)) (lf 1621357445551554600) (lf 3195219)) (node (node (lf 125356406571176) (lf 8559964867118130970636) (lf 125356406571176) (lf 125356406571176)) (node (lf 131405532717255) (lf 115455969345586) (lf 131405532717255) (lf 131405532717255)) (lf 139104933028053) (lf 878304192522305566))) (node (node (node (lf 1812062219) (lf 8043555122140730982430) (lf 1812062219) (lf 1812062219)) (node (lf 30239992635415) (lf 16375513108) (lf 30239992635415) (lf 30239992635415)) (lf 9076798001593970114710) (lf 140204578889967)) (node (node (lf 82209907429036952849055752) (lf 945844441829752844) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228341791) (lf 1098960780235997206) (lf 4228341791) (lf 4228341791)) (lf 6376087583) (lf 3244315)) (node (node (lf 10404369013426501148682) (lf 1098987171535028294) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 119310502125705) (lf 16509747250) (lf 119310502125705) (lf 119310502125705)) (lf 909387) (lf 3490145)) (node (node (lf 57727112241161) (lf 76973062111244) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027448521) (lf 1044950569519480914) (lf 14027448521) (lf 14027448521)) (lf 140204444672215) (lf 8043492064049366286352))) (node (node (node (lf 42333143965709) (lf 9150422816960100646942) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655833) (lf 1098989367538040852) (lf 3825655833) (lf 3825655833)) (lf 16711884953) (lf 3162371)) (node (node (lf 10182981059645553180693) (lf 130852689133588) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 17114325151) (lf 1044919782925025306) (lf 17114325151) (lf 17114325151)) (lf 17114587295) (lf 3506479)) (node (node (lf 121506572230797) (lf 74770146295816) (lf 121506572230797) (lf 121506572230797)) (node (lf 5302214667) (lf 137452510462026) (lf 5302214667) (lf 5302214667)) (lf 139654084813006) (lf 3342709)) (node (node (lf 1417261) (lf 84671925010446) (lf 1417261) (lf 1417261)) (lf 120410819158163) (lf 113643749955258445950812216) (lf 6862900449926877265948)))) (node (node (node (node (lf 1204363) (lf 7822230220953321111580) (lf 1204363) (lf 1204363)) (node (lf 7583703087) (lf 7748542316153569624078) (lf 7583703087) (lf 7583703087)) (lf 120960776315090) (lf 1144052860663513306)) (node (node (lf 17043571204107) (lf 8043618185729653817398) (lf 17043571204107) (lf 17043571204107)) (node (lf 67623924949019) (lf 91269531746326) (lf 67623924949019) (lf 67623924949019)) (lf 120410684874907) (lf 3490059)) (node (node (lf 963857191877664914) (lf 13288128545) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9445588753034933305504) (lf 9076870025646728658970) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1990885) (lf 3195205)) (node (node (lf 270367) (lf 909801896485994504) (lf 270367) (lf 270367)) (node (lf 120960038027404) (lf 137455329034356) (lf 120960038027404) (lf 120960038027404)) (lf 1126035163149394130) (lf 3506557))) (node (node (node (lf 92919001391241) (lf 8043699236229295472668) (lf 92919001391241) (lf 92919001391241)) (node (lf 168228903354419) (lf 1071941381091704852) (lf 168228903354419) (lf 168228903354419)) (lf 135804250415255) (lf 139105067245789)) (node (node (lf 113811198713999) (lf 9298276023513268551766) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107381) (lf 7748542320551616135190) (lf 12685107381) (lf 12685107381)) (lf 8389369885) (lf 3326229)) (node (node (lf 32437673631771) (lf 17248927854) (lf 32437673631771) (lf 32437673631771)) (node (lf 117661167575234) (lf 909818391442309158) (lf 117661167575234) (lf 117661167575234)) (lf 136905372803273) (lf 3342675)) (node (node (lf 1368103) (lf 91268860657676) (lf 1368103) (lf 1368103)) (node (lf 131406606491847) (lf 134148204101682) (lf 131406606491847) (lf 131406606491847)) (lf 139104664461493) (lf 5756068777307456864272))) (node (node (node (lf 9597722763) (lf 7822230222052832739358) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 111055640870932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5973385241) (lf 9445881521099734106334)) (node (node (lf 7674638256168252850312) (lf 945844441963970574) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228243487) (lf 10335174682) (lf 4228243487) (lf 4228243487)) (lf 8523604047) (lf 3359007)) (node (node (lf 8043492070650799079562) (lf 111059332333642) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1044953874766045382) (lf 127556637229126) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 8389501005) (lf 3211625)) (node (node (lf 12416524455) (lf 9076743917160580661260) (lf 12416524455) (lf 12416524455)) (node (lf 16174948557) (lf 1126034055449444460) (lf 16174948557) (lf 16174948557)) (lf 135805995245751) (lf 6862891440528599253016))) (node (node (node (lf 9887797112474236461066) (lf 8043699237328807100446) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3825541145) (lf 115455969345556) (lf 3825541145) (lf 3825541145)) (lf 52232909905947) (lf 3227907)) (node (node (lf 30238650343447) (lf 1157552657650221078) (lf 30238650343447) (lf 30238650343447)) (node (lf 1056831) (lf 1125984577425653786) (lf 1056831) (lf 1056831)) (lf 1056857) (lf 3277107)) (node (node (lf 990895282853224588) (lf 8559982879317617229832) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 120410416439435) (lf 134154512400466) (lf 120410416439435) (lf 120410416439435)) (lf 1974385) (lf 3277175)) (node (node (lf 1433647) (lf 9002758783581515202574) (lf 1433647) (lf 1433647)) (lf 133605361344659) (lf 9445854497302812360920) (lf 7822131141761518780444)))) (node (node (node (node (lf 9463472261) (lf 7379535384781250838556) (lf 9463472261) (lf 9463472261)) (node (lf 7583703057) (lf 9224443971639603740686) (lf 7583703057) (lf 7583703057)) (lf 134155184308437) (lf 1144052310303523002)) (node (node (lf 25840603750411) (lf 8043681238323460374586) (lf 25840603750411) (lf 25840603750411)) (node (lf 1126004373065261210) (lf 111060741341206) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 8191345281055680184474) (lf 3162383)) (node (node (lf 1253401) (lf 13557309514) (lf 1253401) (lf 1253401)) (node (lf 178126521466952) (lf 111061815083046) (lf 178126521466952) (lf 178126521466952)) (lf 1908965) (lf 3162439)) (node (node (lf 1319071) (lf 9224416946743304585224) (lf 1319071) (lf 1319071)) (node (lf 43435743043599) (lf 1126008766681628722) (lf 43435743043599) (lf 43435743043599)) (lf 66528305913909) (lf 3408255))) (node (node (node (lf 900803498022609028) (lf 8855419025868775440412) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 33538661834773) (lf 1098969576328445972) (lf 33538661834773) (lf 33538661834773)) (lf 135804116164759) (lf 1153060609204125884)) (node (node (lf 927828394321764490) (lf 10805641224) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685058221) (lf 9002920917566147346454) (lf 12685058221) (lf 12685058221)) (lf 14832853149) (lf 3277079)) (node (node (lf 50031738724379) (lf 16509747233) (lf 50031738724379) (lf 50031738724379)) (node (lf 7047028807) (lf 9224281855247157641254) (lf 7047028807) (lf 7047028807)) (lf 1117024664621449384) (lf 3539287)) (node (node (lf 161631833538599) (lf 115458116829196) (lf 161631833538599) (lf 161631833538599)) (node (lf 8781650092566125297806) (lf 9003056051943247773766) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2023543) (lf 5829873768000938803216))) (node (node (node (lf 13624270987) (lf 9150404802561591132190) (lf 13624270987) (lf 13624270987)) (node (lf 105015642742935) (lf 134148203626516) (lf 105015642742935) (lf 105015642742935)) (lf 14564384969) (lf 1056895)) (node (node (lf 14161240211) (lf 1125988427059118094) (lf 14161240211) (lf 14161240211)) (node (lf 12819325103) (lf 127553684439066) (lf 12819325103) (lf 12819325103)) (lf 14967070927) (lf 3162407)) (node (node (lf 8043618172539877081226) (lf 1126027460996972648) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8560262142083443769480) (lf 135253218738246) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8523751535) (lf 3408241)) (node (node (lf 101716168335497) (lf 9076897039547911536652) (lf 101716168335497) (lf 101716168335497)) (lf 16174948497) (lf 1117028513516011702) (lf 8043492068447412797464))) (node (node (node (lf 112711552835723) (lf 8043744273325080887326) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416639145) (lf 1108013059601661972) (lf 12416639145) (lf 12416639145)) (lf 50033349713947) (lf 3318163)) (node (node (lf 1252030385236410391) (lf 1125988427595989014) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1564849) (lf 9002920919765170602010) (lf 1564849) (lf 1564849)) (lf 1827033) (lf 3359031)) (node (node (lf 52228882915351) (lf 91268592222216) (lf 52228882915351) (lf 52228882915351)) (node (lf 981896882577490058) (lf 130857453863016) (lf 981896882577490058) (lf 981896882577490058)) (lf 111225898279994892218925104) (lf 3408249)) (node (node (lf 97318524477583) (lf 115458251046926) (lf 97318524477583) (lf 97318524477583)) (lf 8929206032956583854226) (lf 9445854496202495295672) (lf 9150296715071022415900)))) (node (node (node (node (lf 22541666230281) (lf 7896044218846057807900) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686383) (lf 909809593067159572) (lf 16174686383) (lf 16174686383)) (lf 47834326425623) (lf 68727732019293)) (node (node (lf 9961448981879765196810) (lf 8043744288718243676218) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 4094124077) (lf 130851950936086) (lf 4094124077) (lf 4094124077)) (lf 9224371956382669815962) (lf 3457297)) (node (node (lf 84628054252200188107210760) (lf 17248698450) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1630279) (lf 130853024677926) (lf 1630279) (lf 1630279)) (lf 66528037642281) (lf 3293511)) (node (node (lf 12148121769) (lf 76969169551372) (lf 12148121769) (lf 12148121769)) (node (lf 131405666967755) (lf 1071967769371164722) (lf 131405666967755) (lf 131405666967755)) (lf 136905641320629) (lf 3539327))) (node (node (node (lf 1138699) (lf 6862945487022662680606) (lf 1138699) (lf 1138699)) (node (lf 16443220149) (lf 14093533204) (lf 16443220149) (lf 16443220149)) (lf 8191327264458147414166) (lf 115457138711704186634747998)) (node (node (lf 9346855575561) (lf 1125988426656464904) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091053) (lf 8781596017478249103382) (lf 16980091053) (lf 16980091053)) (lf 14832738461) (lf 3424537)) (node (node (lf 50031738707979) (lf 16778535034) (lf 50031738707979) (lf 50031738707979)) (node (lf 7047028745) (lf 15570108466) (lf 7047028745) (lf 7047028745)) (lf 909421) (lf 3375457)) (node (node (lf 12215238823) (lf 134149814779916) (lf 12215238823) (lf 12215238823)) (node (lf 5436448841) (lf 9224416983027188301898) (lf 5436448841) (lf 5436448841)) (lf 1684415537923153974) (lf 6346391609265000529936))) (node (node (node (lf 15944059559947) (lf 7822257243650597011486) (lf 15944059559947) (lf 15944059559947)) (node (lf 1107989974287311014) (lf 1098987168514752532) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 16711885013) (lf 2105599)) (node (node (lf 46732801155093) (lf 1056788) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292319) (lf 135250265948186) (lf 12819292319) (lf 12819292319)) (lf 17114587351) (lf 3326247)) (node (node (lf 51129237069845) (lf 1126035157578367094) (lf 51129237069845) (lf 51129237069845)) (node (lf 5302231115) (lf 13556875338) (lf 5302231115) (lf 5302231115)) (lf 140203907735759) (lf 3539313)) (node (node (lf 12416524425) (lf 945833992576466958) (lf 12416524425) (lf 12416524425)) (lf 185823237144659) (lf 66528440393833) (lf 6346391615862070296604))) (node (node (node (lf 95118293049477) (lf 9371927861033094037534) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416622745) (lf 1099009158747635732) (lf 12416622745) (lf 12416622745)) (lf 121510733439179) (lf 3482023)) (node (node (lf 100615582834835) (lf 1044923634571608090) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548465) (lf 1044919783193903130) (lf 1548465) (lf 1548465)) (lf 1810649) (lf 3375425)) (node (node (lf 86441664369572614550798350) (lf 111059801817096) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5167996941) (lf 15972810860) (lf 5167996941) (lf 5167996941)) (lf 1153054011731607728) (lf 3506553)) (node (node (lf 131403384938639) (lf 134149948997646) (lf 131403384938639) (lf 131403384938639)) (lf 6241820755) (lf 69827377979451) (lf 8043537106642709839900))))) (node (node (node (node (node (lf 1138821) (lf 6862972507520915324956) (lf 1138821) (lf 1138821)) (node (lf 1071961176664227982) (lf 1071934784022134798) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7852433429) (lf 69827243499579)) (node (node (lf 7527046280383705464964) (lf 8043618181331607306286) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1531963) (lf 7453178242589612261398) (lf 1531963) (lf 1531963)) (lf 138003676356819) (lf 3227913)) (node (node (lf 118209782145171) (lf 409633) (lf 118209782145171) (lf 118209782145171)) (node (lf 2105529) (lf 1107970178648211482) (lf 2105529) (lf 2105529)) (lf 1777825) (lf 3522881)) (node (node (lf 8191210140627843104910) (lf 134149546344456) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 121509793849485) (lf 135255903092846) (lf 121509793849485) (lf 121509793849485)) (lf 16846348531) (lf 3391869))) (node (node (node (lf 1188989886728962057) (lf 9371783744745506291740) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16174686377) (lf 10334978068) (lf 16174686377) (lf 16174686377)) (lf 119311441748167) (lf 114852675792889672658288700)) (node (node (lf 96216999387275) (lf 7822338331533634011208) (lf 96216999387275) (lf 96216999387275)) (node (lf 4094009373) (lf 82470620250134) (lf 4094009373) (lf 4094009373)) (lf 8389369941) (lf 3227925)) (node (node (lf 972878685320454294) (lf 2105452) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 118211393167559) (lf 891803992932794406) (lf 118211393167559) (lf 118211393167559)) (lf 1621361843598065704) (lf 3227987)) (node (node (lf 125355869667460) (lf 84671790792716) (lf 125355869667460) (lf 125355869667460)) (node (lf 113813078204559) (lf 1098993765584617522) (lf 113813078204559) (lf 113813078204559)) (lf 139104933028021) (lf 981891931754414110))) (node (node (node (lf 5033287691) (lf 6862972508620426952734) (lf 5033287691) (lf 5033287691)) (node (lf 65424633258023) (lf 16509747220) (lf 65424633258023) (lf 65424633258023)) (lf 5973401685) (lf 140204578824415)) (node (node (lf 79724190736521) (lf 1107974028415385612) (lf 79724190736521) (lf 79724190736521)) (node (lf 8523341883) (lf 9003083047152732979222) (lf 8523341883) (lf 8523341883)) (lf 6376054863) (lf 3277083)) (node (node (lf 120407060603027) (lf 1126008769299300422) (lf 120407060603027) (lf 120407060603027)) (node (lf 128106595147913) (lf 16778215474) (lf 128106595147913) (lf 128106595147913)) (lf 1007691) (lf 3514795)) (node (node (lf 89464347826477860678582280) (lf 1098955282677383180) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 16174948559) (lf 1098993765584830546) (lf 16174948559) (lf 16174948559)) (lf 140204444672183) (lf 8043618164838932889616))) (node (node (node (lf 42334217707533) (lf 9297996769550045495326) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639465) (lf 1107996566926999572) (lf 3825639465) (lf 3825639465)) (lf 1794139) (lf 3187075)) (node (node (lf 1243039680132481045) (lf 10066599958) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 516157) (lf 84669643505690) (lf 516157) (lf 516157)) (lf 778329) (lf 3522863)) (node (node (lf 846764701413228684) (lf 82472499068936) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 6107521035) (lf 127557442535506) (lf 6107521035) (lf 6107521035)) (lf 139654084812974) (lf 3162487)) (node (node (lf 11879686285) (lf 693632415188598798) (lf 11879686285) (lf 11879686285)) (lf 133605361377491) (lf 113643749955258445145505848) (lf 7379409283991684235292)))) (node (node (node (node (lf 1597579) (lf 8043591149838238384156) (lf 1597579) (lf 1597579)) (node (lf 3288702993) (lf 9002920913168100835342) (lf 3288702993) (lf 3288702993)) (lf 1098999269854716114) (lf 1144052860663513274)) (node (node (lf 25840603766799) (lf 9150503894947532996662) (lf 25840603766799) (lf 25840603766799)) (node (lf 11585104751533025091610) (lf 7453232285785140805654) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 138003407855771) (lf 3178765)) (node (node (lf 963870386017198226) (lf 13288874054) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1630403) (lf 9224443978236673507354) (lf 1630403) (lf 1630403)) (lf 1876163) (lf 3260741)) (node (node (lf 270365) (lf 909801898767892488) (lf 270365) (lf 270365)) (node (lf 120960239378572) (lf 137455463252086) (lf 120960239378572) (lf 120960239378572)) (lf 2007157) (lf 3539325))) (node (node (node (lf 110512261177481) (lf 8043708243428550230044) (lf 110512261177481) (lf 110512261177481)) (node (lf 168229171789875) (lf 1098962979258581012) (lf 168229171789875) (lf 168229171789875)) (lf 122609976631495) (lf 139105067245757)) (node (node (lf 113810124955787) (lf 88520216551438) (lf 113810124955787) (lf 113810124955787)) (node (lf 12685107373) (lf 8560199059796312801302) (lf 12685107373) (lf 12685107373)) (lf 14832853205) (lf 3162391)) (node (node (lf 50029859676187) (lf 16375513121) (lf 50029859676187) (lf 50029859676187)) (node (lf 117661570228418) (lf 8781559997477323096102) (lf 117661570228418) (lf 117661570228418)) (lf 136905372803241) (lf 3391829)) (node (node (lf 1324087980348211239) (lf 9395650572) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 122609439662223) (lf 1108016358136594482) (lf 122609439662223) (lf 122609439662223)) (lf 139104664330421) (lf 5829855753602429288464))) (node (node (node (lf 10403029131) (lf 8043591150937750011934) (lf 10403029131) (lf 10403029131)) (node (lf 101717107859607) (lf 115454224252948) (lf 101717107859607) (lf 101717107859607)) (lf 5973286937) (lf 9445881521099733975230)) (node (node (lf 7674638256168252833928) (lf 88520216379406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341871) (lf 108861986488346) (lf 8523341871) (lf 8523341871)) (lf 6375989279) (lf 3440927)) (node (node (lf 8043618172539944263826) (lf 1126010968322555978) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 972891882211819656) (lf 13288439878) (lf 972891882211819656) (lf 972891882211819656)) (lf 68727060930637) (lf 3309929)) (node (node (lf 11342766217) (lf 1044912086612508684) (lf 11342766217) (lf 11342766217)) (node (lf 14027432081) (lf 9076897093423981297774) (lf 14027432081) (lf 14027432081)) (lf 140204310192311) (lf 8043483061248158040088))) (node (node (node (lf 9887797121271134789642) (lf 8043708244528061857822) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 8120639529) (lf 127550597431316) (lf 8120639529) (lf 8120639529)) (lf 52232909840411) (lf 3260675)) (node (node (lf 47830836387863) (lf 88520753250326) (lf 47830836387863) (lf 47830836387863)) (node (lf 96718788214909369626001440) (lf 7748542322750639390746) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 729121) (lf 3309875)) (node (node (lf 1302559) (lf 693629116653715464) (lf 1302559) (lf 1302559)) (node (lf 981897982156300482) (lf 135254024044626) (lf 981897982156300482) (lf 981897982156300482)) (lf 62129856946281) (lf 3309943)) (node (node (lf 61026049777679) (lf 9529868302) (lf 61026049777679) (lf 61026049777679)) (lf 8929206034056162730178) (lf 9445854497302812360888) (lf 7895918118056491204636)))) (node (node (node (node (lf 1122437) (lf 7527109337371195686940) (lf 1122437) (lf 1122437)) (node (lf 11879702701) (lf 693636807732150292) (lf 11879702701) (lf 11879702701)) (lf 1761367) (lf 2072701)) (node (node (lf 43432789794827) (lf 8043699252721969889338) (lf 43432789794827) (lf 43432789794827)) (node (lf 137451571470490) (lf 115458787917846) (lf 137451571470490) (lf 137451571470490)) (lf 9224371956933029675162) (lf 3211535)) (node (node (lf 13745439023113) (lf 17248632906) (lf 13745439023113) (lf 13745439023113)) (node (lf 21743894600) (lf 115459861659686) (lf 21743894600) (lf 21743894600)) (lf 2007269) (lf 3211591)) (node (node (lf 1319069) (lf 78074720927756) (lf 1319069) (lf 1319069)) (node (lf 100949364644900102929465414) (lf 945866977925742642) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 68727329169461) (lf 3441023))) (node (node (node (lf 900812294115631236) (lf 9150566931048665137180) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 64324987412501) (lf 409620) (lf 64324987412501) (lf 64324987412501)) (lf 135804653068487) (lf 2089087)) (node (node (lf 927837190414786698) (lf 891801246032773128) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685058205) (lf 9076707893861119770646) (lf 12685058205) (lf 12685058205)) (lf 14832804045) (lf 3293463)) (node (node (lf 32437673615371) (lf 16509837430) (lf 32437673615371) (lf 32437673615371)) (node (lf 4899528713) (lf 13288128562) (lf 4899528713) (lf 4899528713)) (lf 1080992018976014504) (lf 3391835)) (node (node (lf 100617059377319) (lf 127552744914956) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092566125265038) (lf 1098987168515063878) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 69827109511255) (lf 6862891436130552741904))) (node (node (node (lf 13624369291) (lf 7379535385880762466334) (lf 13624369291) (lf 13624369291)) (node (lf 135802505322663) (lf 137447141163028) (lf 135802505322663) (lf 135802505322663)) (lf 16711885015) (lf 1056893)) (node (node (lf 115459056910483) (lf 88521021014036) (lf 115459056910483) (lf 115459056910483)) (node (lf 12819325087) (lf 10335649818) (lf 12819325087) (lf 12819325087)) (lf 17114587355) (lf 3211559)) (node (node (lf 1286173) (lf 135250735710316) (lf 1286173) (lf 1286173)) (node (lf 1044953874766045320) (lf 137452242026566) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 7584210991) (lf 3457393)) (node (node (lf 128105521160359) (lf 747675606019375118) (lf 128105521160359) (lf 128105521160359)) (lf 1728595) (lf 1144050661371592886) (lf 7822257240352062128152))) (node (node (node (lf 112709673787525) (lf 8855419026968287068190) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416639129) (lf 1126027458379579412) (lf 12416639129) (lf 12416639129)) (lf 67626072694811) (lf 3326211)) (node (node (lf 1252047977422454807) (lf 10335035418) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1564833) (lf 9076707896060143026202) (lf 1564833) (lf 1564833)) (lf 1827025) (lf 3359035)) (node (node (lf 34636696870927) (lf 7453232278088559411208) (lf 34636696870927) (lf 34636696870927)) (node (lf 981897982089117834) (lf 134155988795496) (lf 981897982089117834) (lf 981897982089117834)) (lf 132507192074417) (lf 3424633)) (node (node (lf 131403519221927) (lf 127552879132686) (lf 131403519221927) (lf 131403519221927)) (lf 8929206034056095482002) (lf 2056315) (lf 9297870667660967264284)))) (node (node (node (node (lf 40133852274697) (lf 8043618171436002656284) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686313) (lf 82470620020756) (lf 11879686313) (lf 11879686313)) (lf 65426781003799) (lf 68727732019261)) (node (node (lf 9961593097067841052682) (lf 8855419042361449857082) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4094124061) (lf 134150485868566) (lf 4094124061) (lf 4094124061)) (lf 6241869909) (lf 3490065)) (node (node (lf 84628054252200188107194376) (lf 15570108449) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1468220762757857351) (lf 134151559610406) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 66527500509225) (lf 3342663)) (node (node (lf 15369347241) (lf 1044912086343385100) (lf 15369347241) (lf 15369347241)) (node (lf 131405666967751) (lf 1098989367538040882) (lf 131405666967751) (lf 131405666967751)) (lf 139104664576213) (lf 878288799225069596))) (node (node (node (lf 1006739467) (lf 8043537107742221467678) (lf 1006739467) (lf 1006739467)) (node (lf 134153036562613) (lf 15570108436) (lf 134153036562613) (lf 134153036562613)) (lf 9076798002144061571222) (lf 115457138711704186634747966)) (node (node (lf 44533509398537) (lf 725162012774154252) (lf 44533509398537) (lf 44533509398537)) (node (lf 16980091037) (lf 1044917584170647574) (lf 16980091037) (lf 16980091037)) (lf 6376087639) (lf 3473689)) (node (node (lf 10404224882845128286218) (lf 17249026170) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 128107132035271) (lf 884786) (lf 128107132035271) (lf 128107132035271)) (lf 1007725) (lf 3408225)) (node (node (lf 1384489) (lf 135249326424076) (lf 1384489) (lf 1384489)) (node (lf 5436416017) (lf 1098989367538319434) (lf 5436416017) (lf 5436416017)) (lf 1684412239320891446) (lf 6715326490739862650896))) (node (node (node (lf 42332338626571) (lf 7896044219945569435678) (lf 42332338626571) (lf 42332338626571)) (node (lf 1107989974287310998) (lf 1044946171204288532) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 14564368537) (lf 2105597)) (node (node (lf 46732801187861) (lf 2105364) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325175) (lf 137449289236506) (lf 17114325175) (lf 17114325175)) (lf 14967038111) (lf 3424553)) (node (node (lf 33537051025421) (lf 76974940848136) (lf 33537051025421) (lf 33537051025421)) (node (lf 6107537483) (lf 130855440597066) (lf 6107537483) (lf 6107537483)) (lf 140203907735727) (lf 3178869)) (node (node (lf 15637881001) (lf 1044913185855012878) (lf 15637881001) (lf 15637881001)) (lf 185823505580115) (lf 66528440393817) (lf 6420178592157042720796))) (node (node (node (lf 112711552835717) (lf 8043618178033072422952) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711622837) (lf 1108019656671526932) (lf 16711622837) (lf 16711622837)) (lf 138003542139091) (lf 3514795)) (node (node (lf 118207768879251) (lf 1125988427864424474) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548449) (lf 8781695098869074690074) (lf 1548449) (lf 1548449)) (lf 1810641) (lf 3408193)) (node (node (lf 86441664369572614550765582) (lf 115457848393736) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5436448781) (lf 16375513196) (lf 5436448781) (lf 5436448781)) (lf 1153054011328954544) (lf 3539321)) (node (node (lf 855780697969049742) (lf 135249460641806) (lf 855780697969049742) (lf 855780697969049742)) (lf 7852433491) (lf 8389615675) (lf 6862963500321660567580))))) (node (node (node (node (node (lf 1204357) (lf 8043564128240474112028) (lf 1204357) (lf 1204357)) (node (lf 3288719401) (lf 7748524301755060109326) (lf 3288719401) (lf 3288719401)) (lf 102762974726248130400632852) (lf 8255135803)) (node (node (lf 7527046286980775231620) (lf 8043618184630142189620) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 67624059232283) (lf 693636813235109910) (lf 67624059232283) (lf 67624059232283)) (lf 138003676356811) (lf 3293449)) (node (node (lf 118209782210711) (lf 1318962) (lf 118209782210711) (lf 118209782210711)) (node (lf 1450145) (lf 1125984577426128922) (lf 1450145) (lf 1450145)) (lf 1712289) (lf 3547567)) (node (node (lf 8191210140627843072142) (lf 135249057988616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 120960239378634) (lf 137454926381166) (lf 120960239378634) (lf 120960239378634)) (lf 16577880275) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 7527172387765978988572) (lf 92918464454789) (lf 92918464454789)) (node (lf 16174686353) (lf 84665750994964) (lf 16174686353) (lf 16174686353)) (lf 135804250415303) (lf 114852675792889672121417788)) (node (node (lf 113809185431691) (lf 9298113886230101524552) (lf 113809185431691) (lf 113809185431691)) (node (lf 8389107757) (lf 1071939182068645910) (lf 8389107757) (lf 8389107757)) (lf 6241820701) (lf 3277077)) (node (node (lf 972878685320454280) (lf 15972810785) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 963883583378350274) (lf 9002902911963730853926) (lf 963883583378350274) (lf 963883583378350274)) (lf 136904835899593) (lf 3277139)) (node (node (lf 125356406538372) (lf 8559982881516640485388) (lf 125356406538372) (lf 125356406538372)) (node (lf 131406606491851) (lf 127550597431346) (lf 131406606491851) (lf 131406606491851)) (lf 136905641074869) (lf 954870335466537012))) (node (node (node (lf 5033385995) (lf 8043564129339985739806) (lf 5033385995) (lf 5033385995)) (node (lf 65424633258007) (lf 16778215444) (lf 65424633258007) (lf 65424633258007)) (lf 8120901719) (lf 140204578824383)) (node (node (lf 97316510998665) (lf 9529729038) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228309023) (lf 9224443976037650251798) (lf 4228309023) (lf 4228309023)) (lf 8523604055) (lf 3391773)) (node (node (lf 120407194820755) (lf 1044946175029739594) (lf 120407194820755) (lf 120407194820755)) (node (lf 128107132035209) (lf 111063962566726) (lf 128107132035209) (lf 128107132035209)) (lf 8389533805) (lf 3539297)) (node (node (lf 10920940896786848227336) (lf 1125976880844259340) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 14027448465) (lf 1108000964973789266) (lf 14027448465) (lf 14027448465)) (lf 136905775308983) (lf 7527172381168909221904))) (node (node (node (lf 42334217805837) (lf 9371783745845017919518) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639449) (lf 1126010965704917012) (lf 3825639449) (lf 3825639449)) (lf 51133398278171) (lf 3195139)) (node (node (lf 1243039680132513813) (lf 10805755926) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 516153) (lf 1071941381091901466) (lf 516153) (lf 516153)) (lf 778321) (lf 3162419)) (node (node (lf 990879889489084556) (lf 84671522357256) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 120410416455883) (lf 14093746258) (lf 120410416455883) (lf 120410416455883)) (lf 131957436039342) (lf 3211639)) (node (node (lf 12684992653) (lf 91268994875406) (lf 12684992653) (lf 12684992653)) (lf 120410953375891) (lf 113643749955257345633878072) (lf 7526983236581629083676)))) (node (node (node (node (lf 1597587) (lf 6863008536317934354460) (lf 1597587) (lf 1597587)) (node (lf 7583703085) (lf 9002956941965119864846) (lf 7583703085) (lf 7583703085)) (lf 134154915848402) (lf 1144052860663316666)) (node (node (lf 43432789811215) (lf 9150512902146787754038) (lf 43432789811215) (lf 43432789811215)) (node (lf 104466222637210) (lf 10066739222) (lf 104466222637210) (lf 104466222637210)) (lf 138003407790235) (lf 3244301)) (node (node (lf 963870386419859607) (lf 17248600134) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1663171) (lf 11140481062) (lf 1663171) (lf 1663171)) (lf 16242213058) (lf 3293509)) (node (node (lf 270361) (lf 9002920909869565952008) (lf 270361) (lf 270361)) (node (lf 1695823) (lf 1044943972181000242) (lf 1695823) (lf 1695823)) (lf 68727597867093) (lf 3359103))) (node (node (node (lf 110512261243017) (lf 8043735265026314502172) (lf 110512261243017) (lf 110512261243017)) (node (lf 168229171806259) (lf 11140382740) (lf 168229171806259) (lf 168229171806259)) (lf 135804116164807) (lf 1153060609606975708)) (node (node (lf 113811198828687) (lf 137449759055994) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107357) (lf 909809595349286934) (lf 12685107357) (lf 12685107357)) (lf 14832853197) (lf 3211543)) (node (node (lf 32437539397643) (lf 16375881844) (lf 32437539397643) (lf 32437539397643)) (node (lf 1646665) (lf 9002920926362240368678) (lf 1646665) (lf 1646665)) (lf 132506789159081) (lf 3359063)) (node (node (lf 161631296618535) (lf 108861046964236) (lf 161631296618535) (lf 161631296618535)) (node (lf 131405532684431) (lf 1126030756914511922) (lf 131405532684431) (lf 131405532684431)) (lf 9298276040563618513076) (lf 6715299469142098378768))) (node (node (node (lf 13624254603) (lf 6863008537417445982238) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669479) (lf 127550328553492) (lf 135802102669479) (lf 135802102669479)) (lf 8120901657) (lf 9445881521099197104318)) (node (node (lf 10403111059) (lf 1098966829294845966) (lf 10403111059) (lf 10403111059)) (node (lf 8523341855) (lf 111061009776666) (lf 8523341855) (lf 8523341855)) (lf 8523603999) (lf 3490079)) (node (node (lf 8043618172539944263818) (lf 1044950573076250706) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1044949476249747592) (lf 130855172161606) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 68727060930605) (lf 3342697)) (node (node (lf 15637749927) (lf 8781695091172493295628) (lf 15637749927) (lf 15637749927)) (node (lf 16174948553) (lf 9224480053213180903534) (lf 16174948553) (lf 16174948553)) (lf 1144050661371822294) (lf 6862900447727854010392))) (node (node (node (lf 95117487743115) (lf 8043735266125826129950) (lf 95117487743115) (lf 95117487743115)) (node (lf 8120639513) (lf 1071984262045827092) (lf 8120639513) (lf 8120639513)) (lf 67626341195803) (lf 3285391)) (node (node (lf 47832447000599) (lf 1071945232067444758) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 8560199061995336056858) (lf 1564861) (lf 1564861)) (lf 106390194915959185433296928) (lf 3326259)) (node (node (lf 17044242358287) (lf 8781343808202534502408) (lf 17044242358287) (lf 17044242358287)) (node (lf 8043708269824413548682) (lf 137453047332946) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 111225898279995991998988336) (lf 3342711)) (node (node (lf 11142328850567662002190) (lf 108861181181966) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 8043744303020015894674) (lf 9445854497302812229816) (lf 8043492070646436053020)))) (node (node (node (node (lf 1155205) (lf 7600896313666168111132) (lf 1155205) (lf 1155205)) (node (lf 11879702697) (lf 10066509844) (lf 11879702697) (lf 11879702697)) (lf 52232641470487) (lf 68727732084845)) (node (node (lf 43433863536651) (lf 8043708259921224646714) (lf 43433863536651) (lf 43433863536651)) (node (lf 137451705688218) (lf 127553416003606) (lf 137451705688218) (lf 137451705688218)) (lf 9224371956933029609626) (lf 3244303)) (node (node (lf 31337759301653) (lf 14093533217) (lf 31337759301653) (lf 31337759301653)) (node (lf 21743960136) (lf 127554489745446) (lf 21743960136) (lf 21743960136)) (lf 1908841) (lf 3227975)) (node (node (lf 1319065) (lf 8559928838321111941132) (lf 1319065) (lf 1319065)) (node (lf 100949364644900102929432590) (lf 1044946171204288562) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1675405039931916340) (lf 3473791))) (node (node (node (lf 900812294652502148) (lf 9298140883638609985564) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11363716799950966136852) (lf 13288128532) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 135804116066455) (lf 69827243663423)) (node (node (lf 927837191354318991) (lf 945844441561317384) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16980091061) (lf 9224281846451064619030) (lf 16980091061) (lf 16980091061)) (lf 16980353237) (lf 3326231)) (node (node (lf 50029859659787) (lf 17248993398) (lf 50029859659787) (lf 50029859659787)) (node (lf 57729259986953) (lf 13556596786) (lf 57729259986953) (lf 57729259986953)) (lf 1117020815994978472) (lf 3490139)) (node (node (lf 11678318759) (lf 9396125708) (lf 11678318759) (lf 11678318759)) (node (lf 5436465229) (lf 1044946171472969802) (lf 5436465229) (lf 5436465229)) (lf 66528440148023) (lf 7379400270195359711248))) (node (node (node (lf 909811796654784651) (lf 7527109338470707314718) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 135802505322647) (lf 909835981346619412) (lf 135802505322647) (lf 135802505322647)) (lf 14564384921) (lf 1056889)) (node (node (lf 29139004497941) (lf 270356) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114325179) (lf 130852219371546) (lf 17114325179) (lf 17114325179)) (lf 14967070879) (lf 3260711)) (node (node (lf 15944730714125) (lf 137449758998636) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663051) (lf 115462277578826) (lf 1663051) (lf 1663051)) (lf 69826572574767) (lf 3482023)) (node (node (lf 128104447402121) (lf 9529622542) (lf 128104447402121) (lf 128104447402121)) (lf 50033618231379) (lf 1144050111280234678) (lf 8043618169236979400728))) (node (node (node (lf 95118293082253) (lf 9150566932148176764958) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711622839) (lf 134148204101652) (lf 16711622839) (lf 16711622839)) (lf 67626072629275) (lf 3350935)) (node (node (lf 1252047979033067543) (lf 10805788698) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 2105535) (lf 945840591391571994) (lf 2105535) (lf 2105535)) (lf 2105567) (lf 3506491)) (node (node (lf 52228882915343) (lf 9127215112) (lf 52228882915343) (lf 52228882915343)) (node (lf 1679437) (lf 135255500439656) (lf 1679437) (lf 1679437)) (lf 132507191877809) (lf 3449251)) (node (node (lf 105015105872015) (lf 9530343438) (lf 105015105872015) (lf 105015105872015)) (lf 1744981) (lf 8523849851) (lf 9371657643955939688476)))) (node (node (node (node (lf 1188972293469110281) (lf 8855274910680699322396) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879686289) (lf 1071939182068416532) (lf 11879686289) (lf 11879686289)) (lf 65426780905495) (lf 68727329366109)) (node (node (lf 9961593105863934074890) (lf 9150566947541339553850) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8389107771) (lf 135249997512726) (lf 8389107771) (lf 8389107771)) (lf 6241869901) (lf 3522833)) (node (node (lf 119307280507017) (lf 15570575464) (lf 119307280507017) (lf 119307280507017)) (node (lf 179225630408775) (lf 135251071254566) (lf 179225630408775) (lf 179225630408775)) (lf 1621361844068098120) (lf 3359055)) (node (node (lf 15369412777) (lf 1098955282677137420) (lf 15369412777) (lf 15369412777)) (node (lf 114912858267791) (lf 1107996566926999602) (lf 114912858267791) (lf 114912858267791)) (lf 139104664576181) (lf 878304192388087836))) (node (node (node (lf 1812045835) (lf 6862963501421172195358) (lf 1812045835) (lf 1812045835)) (node (lf 1499191) (lf 884756) (lf 1499191) (lf 1499191)) (lf 9076770979996205891734) (lf 115457138711704186634616894)) (node (node (lf 82209907429036952849072140) (lf 9395511308) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341815) (lf 8781695096670051434518) (lf 4228341815) (lf 4228341815)) (lf 6376087631) (lf 3490073)) (node (node (lf 10404368998033204142090) (lf 945864784204152902) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 114912455614601) (lf 15972810802) (lf 114912455614601) (lf 114912455614601)) (lf 893003) (lf 3440993)) (node (node (lf 26940786663433) (lf 137448349712396) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965201) (lf 1107996566927278154) (lf 7583965201) (lf 7583965201)) (lf 1684415537855774774) (lf 6862900443329807499280))) (node (node (node (lf 42333143932939) (lf 8043618172535514284062) (lf 42333143932939) (lf 42333143932939)) (node (lf 1107986675685179542) (lf 111057922768916) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16711885001) (lf 2105593)) (node (node (lf 1243022086335823893) (lf 10804936724) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12819226783) (lf 891797393312727066) (lf 12819226783) (lf 12819226783)) (lf 17114587343) (lf 3457321)) (node (node (lf 51129237069837) (lf 78074452492296) (lf 51129237069837) (lf 51129237069837)) (node (lf 5167996939) (lf 134153975529546) (lf 5167996939) (lf 5167996939)) (lf 132507191861423) (lf 3277173)) (node (node (lf 15637749897) (lf 1098956382188765198) (lf 15637749897) (lf 15637749897)) (lf 185823505596499) (lf 66528440393785) (lf 6641539521041959993372))) (node (node (node (lf 112711552966797) (lf 8043618180232095678508) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416524441) (lf 1126034055449444372) (lf 12416524441) (lf 12416524441)) (lf 121510733439131) (lf 3547567)) (node (node (lf 100615985504407) (lf 11140382753) (lf 100615985504407) (lf 100615985504407)) (node (lf 2105533) (lf 9076843004048964386842) (lf 2105533) (lf 2105533)) (lf 1810593) (lf 3440961)) (node (node (lf 87421577519247) (lf 127552476479496) (lf 87421577519247) (lf 87421577519247)) (node (lf 6241755149) (lf 16509747308) (lf 6241755149) (lf 6241755149)) (lf 16577896691) (lf 3187075)) (node (node (lf 1071961176731410598) (lf 137448483930126) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 5704933397) (lf 68727731871803) (lf 8043555121041219354652))))) (node (node (node (node (node (lf 1597573) (lf 6862999529118679597084) (lf 1597573) (lf 1597573)) (node (lf 3288719377) (lf 9002902898769591320590) (lf 3288719377) (lf 3288719377)) (lf 134705007206611) (lf 140204578857179)) (node (node (lf 1171471) (lf 8855392017465150701620) (lf 1171471) (lf 1171471)) (node (lf 67624193450011) (lf 8781343815899115896854) (lf 67624193450011) (lf 67624193450011)) (lf 138003407855819) (lf 3326217)) (node (node (lf 819742003801809042) (lf 2105394) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 2105521) (lf 9003083049351756234778) (lf 2105521) (lf 2105521)) (lf 9445732885817342951584) (lf 3178821)) (node (node (lf 1318945) (lf 137448081276936) (lf 1318945) (lf 1318945)) (node (lf 114362968260748) (lf 135256305746036) (lf 114362968260748) (lf 114362968260748)) (lf 16846315731) (lf 3473789))) (node (node (node (lf 110511187370117) (lf 8043681221830785957916) (lf 110511187370117) (lf 110511187370117)) (node (lf 32439284441139) (lf 84669643309076) (lf 32439284441139) (lf 32439284441139)) (lf 119311441649815) (lf 114852675792886373586534460)) (node (node (lf 113810124972175) (lf 9150539935839179931724) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389107741) (lf 891795196839772182) (lf 8389107741) (lf 8389107741)) (lf 6241755165) (lf 3293461)) (node (node (lf 1269787) (lf 15973228654) (lf 1269787) (lf 1269787)) (node (lf 113263121064130) (lf 8560199068592405823526) (lf 113263121064130) (lf 113263121064130)) (lf 136904835899561) (lf 3293523)) (node (node (lf 125356406571140) (lf 693631315676971020) (lf 125356406571140) (lf 125356406571140)) (node (lf 131405532717199) (lf 1099005860212703282) (lf 131405532717199) (lf 131405532717199)) (lf 139104664461525) (lf 981891933633462330))) (node (node (node (lf 9814001127880497659915) (lf 6862999530218191224862) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 65424633159703) (lf 108856349179924) (lf 65424633159703) (lf 65424633159703)) (lf 5973401625) (lf 140204310388927)) (node (node (lf 7674638256168252850316) (lf 10805690382) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8523341879) (lf 91269800181786) (lf 8523341879) (lf 8523341879)) (lf 6376054815) (lf 3490077)) (node (node (lf 6862900449933387776138) (lf 111057922768929) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 128107668906121) (lf 115462009143366) (lf 128107668906121) (lf 128107668906121)) (lf 7584194637) (lf 3178857)) (node (node (lf 11879653543) (lf 9002956940865608237068) (lf 11879653543) (lf 11879653543)) (node (lf 14027432137) (lf 1099005860212736104) (lf 14027432137) (lf 14027432137)) (lf 140204310421719) (lf 5829873772398985314328))) (node (node (node (lf 9887652997286160605194) (lf 8043681222930297585694) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 8120639541) (lf 1044950569250865172) (lf 8120639541) (lf 8120639541)) (lf 67626206978075) (lf 3219847)) (node (node (lf 1237015) (lf 1044923634303172630) (lf 1237015) (lf 1237015)) (node (lf 516145) (lf 1098962979258777626) (lf 516145) (lf 516145)) (lf 761945) (lf 3195187)) (node (node (lf 990895282853224602) (lf 693629112761401352) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 113813212455051) (lf 130855977467986) (lf 113813212455051) (lf 113813212455051)) (lf 139654017433774) (lf 3252619)) (node (node (lf 103365905588364) (lf 7453232281387094294542) (lf 103365905588364) (lf 103365905588364)) (lf 133605092909203) (lf 136905775554793) (lf 7600770212876601507868)))) (node (node (node (node (lf 106662426919044) (lf 8043600157037493141532) (lf 106662426919044) (lf 106662426919044)) (node (lf 3288670225) (lf 1125977980356362254) (lf 3288670225) (lf 3288670225)) (lf 134155184283858) (lf 1135045111048782010)) (node (node (lf 43433863553039) (lf 7896161326730020814902) (lf 43433863553039) (lf 43433863553039)) (node (lf 137451705696443) (lf 108861718052886) (lf 137451705696443) (lf 137451705696443)) (lf 9224371956933029675210) (lf 3326221)) (node (node (lf 963870386419851410) (lf 13556596769) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1728707) (lf 108862791794726) (lf 1728707) (lf 1728707)) (lf 16443580645) (lf 3342661)) (node (node (lf 270353) (lf 8781695088973470040072) (lf 270353) (lf 270353)) (node (lf 61028197556295) (lf 108858899480626) (lf 61028197556295) (lf 61028197556295)) (lf 68727597867061) (lf 3383707))) (node (node (node (lf 756688309946753156) (lf 8043744272225569259548) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1482805) (lf 909818389160312852) (lf 1482805) (lf 1482805)) (lf 118211661586583) (lf 1153060609606779068)) (node (node (lf 783713206245908618) (lf 9127075848) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16980091067) (lf 8781559988681230073878) (lf 16980091067) (lf 16980091067)) (lf 16980353243) (lf 3227927)) (node (node (lf 50029725442059) (lf 17248977012) (lf 50029725442059) (lf 50029725442059)) (node (lf 5973286983) (lf 9076707902657212792870) (lf 5973286983) (lf 5973286983)) (lf 136904835670185) (lf 3424599)) (node (node (lf 161631833489447) (lf 111060070252556) (lf 161631833489447) (lf 161631833489447)) (node (lf 8191291231262545068174) (lf 9002920943954426413126) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9150688575524852891828) (lf 9150269686876188377104))) (node (node (node (lf 10403045515) (lf 8043600158137004769310) (lf 10403045515) (lf 10403045515)) (node (lf 135802102669463) (lf 7248166932) (lf 135802102669463) (lf 135802102669463)) (lf 14564384981) (lf 9445881518900173848766)) (node (node (lf 14161207443) (lf 1107974028549603342) (lf 14161207443) (lf 14161207443)) (node (lf 12819325111) (lf 115459056353306) (lf 12819325111) (lf 12819325111)) (lf 14967070935) (lf 3522847)) (node (node (lf 8043618171440365453450) (lf 115459526328402) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1044953874296258696) (lf 134153707094086) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1957999) (lf 3285391)) (node (node (lf 97318121824393) (lf 9003056020057410568204) (lf 97318121824393) (lf 97318121824393)) (lf 14027399313) (lf 1144050661371822262) (lf 7822131139562495524888))) (node (node (node (lf 95118293049483) (lf 8855392005370522796062) (lf 95118293049483) (lf 95118293049483)) (node (lf 12416639157) (lf 1099005860212703252) (lf 12416639157) (lf 12416639157)) (lf 67626072694859) (lf 3293443)) (node (node (lf 47832447049751) (lf 1098966829831716886) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564857) (lf 909811794372542490) (lf 1564857) (lf 1564857)) (lf 1827037) (lf 3391797)) (node (node (lf 34636696870935) (lf 9224065665972369047560) (lf 34636696870935) (lf 34636696870935)) (node (lf 927853687049044106) (lf 15570141288) (lf 927853687049044106) (lf 927853687049044106)) (lf 111225898279995991730552880) (lf 3375481)) (node (node (lf 91277957943850287122137102) (lf 111060204470286) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 8929188018558074372242) (lf 9445854497302006923448) (lf 8855148809891132719132)))) (node (node (node (node (lf 1122313) (lf 7822257242551085383708) (lf 1122313) (lf 1122313)) (node (lf 11879702673) (lf 82466727706644) (lf 11879702673) (lf 11879702673)) (lf 65426781003847) (lf 68727732084797)) (node (node (lf 43433863667727) (lf 8043735281518988918842) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124085) (lf 10067214358) (lf 4094124085) (lf 4094124085)) (lf 9224362949183415074970) (lf 3440913)) (node (node (lf 84628054252200188107210772) (lf 14094180434) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 21743960140) (lf 11140956198) (lf 21743960140) (lf 21743960140)) (lf 66528037642313) (lf 3260743)) (node (node (lf 1319057) (lf 9395404812) (lf 1319057) (lf 1319057)) (node (lf 114912858300615) (lf 111057922768946) (lf 114912858300615) (lf 114912858300615)) (lf 1675407238955171892) (lf 3506559))) (node (node (node (lf 900812294652559497) (lf 9371927859933582409756) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16443187381) (lf 13556596756) (lf 16443187381) (lf 16443187381)) (lf 9076798002144061571270) (lf 69826975227999)) (node (node (lf 927837191354310794) (lf 1044923633363648520) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12684992669) (lf 945838392368316438) (lf 12684992669) (lf 12684992669)) (lf 14832803997) (lf 3408153)) (node (node (lf 50031738740763) (lf 16778215457) (lf 50031738740763) (lf 50031738740763)) (node (lf 7047159881) (lf 14093533234) (lf 7047159881) (lf 7047159881)) (lf 1117024664621220008) (lf 3318163)) (node (node (lf 12215189671) (lf 130851279847436) (lf 12215189671) (lf 12215189671)) (node (lf 5436465169) (lf 9076843030437243453514) (lf 5436465169) (lf 5436465169)) (lf 1684415537923154006) (lf 8043483056850111528976))) (node (node (node (lf 1155085) (lf 7600896314765679738910) (lf 1155085) (lf 1155085)) (node (lf 135801968320663) (lf 108858899480596) (lf 135801968320663) (lf 135801968320663)) (lf 14564368585) (lf 1056881)) (node (node (lf 46731190542357) (lf 1318932) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292335) (lf 134150754304026) (lf 12819292335) (lf 12819292335)) (lf 14967038159) (lf 3309863)) (node (node (lf 33537051025429) (lf 1126030759531855982) (lf 33537051025429) (lf 33537051025429)) (node (lf 50033081294923) (lf 127556905664586) (lf 50033081294923) (lf 50033081294923)) (lf 7449731119) (lf 3506545)) (node (node (lf 15637815465) (lf 891790796242714638) (lf 15637815465) (lf 15637815465)) (lf 1522266157846528083) (lf 2039929) (lf 6198817663272125448220))) (node (node (node (lf 112710479126669) (lf 9298140884738121613342) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416622761) (lf 137447141638164) (lf 12416622761) (lf 12416622761)) (lf 104576584825608357357895706) (lf 3449251)) (node (node (lf 1252047979033116695) (lf 88521021210650) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1548473) (lf 8781596019677272358938) (lf 1548473) (lf 1548473)) (lf 1826977) (lf 3350935)) (node (node (lf 52231030431771) (lf 108860778528776) (lf 52231030431771) (lf 52231030431771)) (node (lf 7315497035) (lf 137454523727976) (lf 7315497035) (lf 7315497035)) (lf 1153054011731804368) (lf 3473785)) (node (node (lf 131404458746023) (lf 130851414065166) (lf 131404458746023) (lf 131404458746023)) (lf 5973385299) (lf 69827377979483) (lf 6862945485923151052828)))) (node (node (node (node (lf 1188989885655154697) (lf 9150422815860589019164) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 16174686381) (lf 1098960780235292692) (lf 16174686381) (lf 16174686381)) (lf 103367511432038939215151126) (lf 68727329366077)) (node (node (lf 9961593105864873607183) (lf 9298140900131284402234) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 4094074909) (lf 137449020801046) (lf 4094074909) (lf 4094074909)) (lf 8389369947) (lf 3178773)) (node (node (lf 828750302635278472) (lf 884769) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 179226167279687) (lf 137450094542886) (lf 179226167279687) (lf 179226167279687)) (lf 1621361844068098088) (lf 3162451)) (node (node (lf 98967590600836) (lf 82472767504396) (lf 98967590600836) (lf 98967590600836)) (node (lf 122609439695047) (lf 1126010965704917042) (lf 122609439695047) (lf 122609439695047)) (lf 139104933028069) (lf 981891931620196380))) (node (node (node (lf 5033271307) (lf 7527046288075924013086) (lf 5033271307) (lf 5033271307)) (node (lf 34638307680295) (lf 15972810772) (lf 34638307680295) (lf 34638307680295)) (lf 9076798002144061472918) (lf 115457138711704186097745982)) (node (node (lf 82209907429036952849072136) (lf 10805673996) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228341807) (lf 9224416954439885979670) (lf 4228341807) (lf 4228341807)) (lf 8523604059) (lf 3522841)) (node (node (lf 10404369013426366930954) (lf 1044943976006484038) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 128107668906183) (lf 16375513138) (lf 128107668906183) (lf 128107668906183)) (lf 1007727) (lf 3473761)) (node (node (lf 31338833174537) (lf 1044912086343630860) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027448525) (lf 1126010965705195594) (lf 14027448525) (lf 14027448525)) (lf 136905775538391) (lf 7526983229984559317008))) (node (node (node (lf 24740957921293) (lf 8855274911780210950174) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107989974220062870) (lf 1071967769371164692) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 14564270233) (lf 2105585)) (node (node (lf 1243039678521868309) (lf 10805411860) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 17114325167) (lf 909811792090644506) (lf 17114325167) (lf 17114325167)) (lf 14966972575) (lf 3506473)) (node (node (lf 85837127663781805736230924) (lf 9126969352) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 6107553867) (lf 135253487173706) (lf 6107553867) (lf 6107553867)) (lf 140203773255855) (lf 3309941)) (node (node (lf 8560118009301034123400) (lf 82472901722126) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 120410953392339) (lf 66528306077753) (lf 6715326497336932417564))) (node (node (node (lf 6346382602072256233604) (lf 6863008546213539004462) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16711622825) (lf 1126035154961088532) (lf 16711622825) (lf 16711622825)) (lf 138003542139083) (lf 3178761)) (node (node (lf 118209782161559) (lf 945847192018108454) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515697) (lf 9224416956638909235226) (lf 1515697) (lf 1515697)) (lf 1777873) (lf 3473729)) (node (node (lf 8191075032088930599054) (lf 9127690248) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7315496973) (lf 16778215532) (lf 7315496973) (lf 7315496973)) (lf 16846332147) (lf 3219847)) (node (node (lf 1071953480082833550) (lf 909805195020877838) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 64327135158293) (lf 8523833435) (lf 9297933718055750565916))))))
set_option maxRecDepth 524288 in
private def p23369 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x112463344558ca61152382c65d1849179632a85e48bc719542f1415f8316057a31ec6510c7918fe328863e8c73194431c463b8ca218ea2f0c6550bc1188632986208183063c06040bd831e02f22b8c6570ae1046e0c6811a822f063408b4119831a0462311c6530c45189e32986268c4b194c312456d8cae15b2371c7050dc5011e3a180468def1d0c39a46cd8e861b32000c6f700011bb637b86ec8d6b1bdc35a46a98dee1aa2347c6f70d1d1a1e37b86868d671cdc35946a78e6e1a9a342c7370d091cbe3ba872e8e671e1439947458e9e1d72361c74f0d851a963a786a48d1b1d9c346473f8efe1d22340c77f0d011cf63be875a8e771df43a344ed8e8a13b239cc73f09d91c0639e84ec8dff1cec27646898e7213b2175c70105d519ce37f82ea808f1a2402340018ce600020bcc18902f102fe0c780be82f706240bd4c4f8a7e31a203cc07918c90f3e0cb83ce9143063c45047418026313a065c197019503260cb80c8818f065c0634165832605920b1c19302c50dbe186836e830b06440c24181832206022bcc65f0af115de32f857687df0c3c1f743ed861e0fb21f5c30f07d50ca61858328864f0c2c19343f1861e0fc21f9c30f07e50dae186836a86e70c341b94125832a0492090c1950241048e0ca812286db0c341b64371861a0dc2318c65b0c6117c632e85f08c9f196432745ef8cba17ba2f6c65d0bd917ae32e85ea8bd319742f4417f832205fa0c1c1910305193632c864c8c97196432546498cb21922317c65b0c5d18b632d862c81ff065407f46db8eea1b6a381c2eb09da1d0438146f98df20baa643c2eb0e0a1c0a642c17d0161320e1d6832a987703340be8c3a9903150c63fc53b16b131a629c8b7e8407013c63441ff83fe0bc41014c7d820e17240844c478cb6196462348a98cb6196424685830c11164e2c988a88cd301043344c7b8bb216ea63cc48906e531de32d8659090e182263ac5bb18e71c5c3b4c74f0ed131c649a8919082e2432637c0450cd531b65e8870898d703340be810e98d305f405b4695811a023c422466982da028400086690d29319e0c580d704d2046a2cdc59b0b4e1432632c2b702d10d3e26c8436869b0d3427f834e98c70f1c25685068adf195c2b743cf879e031a630c65b04f6168c2f64169832605a262fc21d03cd1156153862481ff03fc139845498a713b4629817a9817063c03084a702bd04ee0008c0b02751a66136844d09da1a6408b445588aa048a623c5830c151b6636c81ae84d709ac0e2469b8e861a6a450c211077a02f243cc04b188d21962be88378a1e1432411c42f02111b1e3a186c68feb15f428646cf8d9e20dc41181370fe91b3e43c88650256228233ec67d0d9d21e6098812910f131562e4850c8e0f013c3834755831a12a406a8c548dbb1d5436e410382060caa62ec0cd18b7012c00746b98eea1ae237ec6fd05d531660c6811b01821e3e35c87750d2d1bc63c786f08d7b1d0c35e4c5780a2003a62ac2a702bd314e36487388d331ae43ba873c8cf319e434c46c98f1e1b22628c5bd0dce1d963bf8764989f072c6254c4d80da003a625c51303491a7633e869c98931bcc3b747538cf21d4a623c0d1001d3116008800e9887004c0074707819a003a331c6630e0e0c4a620c053001d30fe18f83150f072f7c388472b8f0a1e0a202c4050e561dc2386c7370e1930f62c0850c8d7f19f435f4c3b809e0542392c3dd0cd70004392874f0cd51ba60be81488cff1df433f46d98db21ba418f4c39885e0caa3ffc0d10ff7013c00742a58cb213742834299854a0a7414c87fe854b1fec152882086570c2c19541678326059a61bc4ed0c7a1bbc39c4c3583260ab41678308986715fc286414d8426079a0a5c14d0012052a2bdc65f079a15ea618c65f0af51bee37d82ea985f0fb41f7858709291e363c682ea8ee70c2c00747418cfa1d1233bc6770ee51cae3c2872a8cf719ec3a084ec985b13c41d7478d8df21bbe3c7878c8d5b1dfc3564235846a0bac37787850df530ae0a087238e461b063b386c0985313e41a94c2787a6034a612c52f0be1308e2c1850c823f065408f4907920e24141844c21859e0a3260fc53d1479236e46b88db0611307625984108e2b1c5460dc7670d29306632085d48de71e3c379432586160c9260bc65309520bac0af86fb0d8b1e143624c158cae15bc17587530eaa1bfa609c5130a193046005832a8e5b1e3c396471d8f1e1c72607c6d50d631d3c3584c0d80220e2a38cc7370e31302e33486c08ceb19d436c47138db20c84374c6750e35199e333871306411a4e3bf86928da71b4c0d8466d8dd219b4604c66b0001301e32f86590ac130161908c0387ba3006389877f0e412ffe01e8bfd862e2fee38386630cc319840004bf997be1c7a5eec03d17b91a7e3be869e827f00f40aa813e97ef090c20b8bee97eb08ac5f9cbed07b51c9e39b872697e31d3c3924bcf979e24a25f7c3dd045a2fb639387370dd52fae0f581b08da71b4c33386e704592fa60aa80e497cf08a437386670da606ba5f2c24304591a2e3be868a97c71d3c37446698ece19a2024c0c3009202ca5f0c66900012f7e3be870697ab06c4338cbd50da519be338866f00012f760aa806a97b701240074bd986422f5e3898bd58cce1996332800097a71dfc3894bd18efe1b4a5e7c5391245) (q (ReplayFast.packedGroup 6 0x15846c8c567043230c26c7c32706560c2626783089b1b0de41894d1f9a3e188a6c5c4b902d136261ba80688d231a2c3484d87802607640d24d8586720c4a6c0c32b078e36026c1c3270656360622883529aff0dd46b74d7d8026072c6bb4d7b88ba17c26bcc1f903712e361998b8c9aef068c15881a49aeb10d40854389839a06da1c3c38909f60e1a655c013195535ce2e785d508a617c26b8c6870e1d35be19983129adb044c0114d6b8bb2329665285229ad30cc418a4d67890e331a6b2c1d503690c2622883089ac7137c27085669a23100c18a4d01832e065400981cb005d3346668831699bb1ca41ec4cd197f20f6a666c419180932fe1478146994b1c643a54c8d89b605fa63cc0f7064231de35a871a98e3113c631c4d7060530d632085cc980f158c2b38c8d03692f3e24383709277090468d49358b8a335a106c54d041913ae27384e909d617e41618d10925f033c218858507dd1c1613f87049253099c2c785e0841b08342b6474d8382148c3a681ae9247118409149199862244e317890d906e18c2483c4610be122a628881a08b3b1674286465f890e161c1b8800907e1197625684b307e108760428081043a032232dc6930d5a028463c80f68cb309340db42f585ea3402315c2f519a1164e17a8ca48b230bd4315450785ea32fa280c2f519b913d617a8ccc86130bd4631430785ea30d2181c2f50a0d0a5617a830885270a4c176829485fb2fec18a42f585ea197c48642f5922624ec491846305fa0bd432d86590c1a0a340298373071a0a0c6b1857f125e0c0c183890718ee246445489350a0213d418c8417086e164438b83208b23197432d8be317e208ac1ec85910b25248e491893b122631dc48c88a90cbe31c448685391252301c1c68c048cbf197c5e74d63922624ec32d865905fa0bd4304860b091a0a32454c913115224ea6b0c463071a0dca6afc3751abb0e341b74d5b9a8a21da6acc12b1041355e01d866e9aab165c1ed8d538e4e1d7a32fc65f122535460e581b69a9f06ec0d24c37899a0b3461b4893859a18fa434c3fb0ef920a641488690252224a420c0d10916052241ec7d9108204c441e4d4d818600c26a5c1bb0a4532b639f87650a4632b42dd4d49802a21e20d6c1c10359351e2c18d28990b013c6424d45913e04a441a4d43885e0fca04ec693013935060ea81fc9a7f11c41ed4d3d8cee1c02662ccc5062934ee1fd83149277248c29d893a9a73014405b4d3780a612241b84d3590b6213407687cc9a67187c3814d318b0610ea697c013039600d2696c0131a59244e491853d122534b60e581a28e9b19d43a64cf5837633d2623cc01064122a617e82f5188e22a414645b78bb216da63bc58718ed197e32f865907421582695c375062534a6185850c9a4f07ac0d64d25808219ba691c3fb07ad348608081809a3f1cac37f4d1d8e1a0c4a68dc671035d198e343871a8c6b072c0da46278662177a312c7830639177e18e86630e2115c610883bd054e12a40c587890eae1894313856d0ae2177c31a82ea9a3308642bc4d178b0e122c06883f08a3f176428f4d15842e032a644c1e91911344e0e68ceb036e069413788e985ae096a473c8e911ce0c22688c6230e561bea687c23d036d34363468be09a17090c0d746f787ea0fba37ac6f70de9342624580d1198d341e17c82ff04753416122822c9a07100c18b4879861e21e23ffc30f0ffd3406158821306113366308860b095e336267fc5d90a4533f61fd859699f7090c11443c9879230c267cc437021133de10f857899eb08bc0d24cf3848633060d781bb19820692678c61f093e1c0a65dc41b197533be20b831e99db0f0c1934ceb839a06d23c6c78d0c7d33a6209832a99172fec64541db83b608de11b8c4a99cf118c1ed4ce3875a338a672c01517b5338e193857b0ac9338628881dd068614ca66fc3d9065a104c1944cdd8b0e0fc41f784231999336e3088609055e18c266cc2b50c61335e13a85ec99ab0e6c12fc33b064d097612f82ef04b9334e198831299a3161c19d833f199a331c1f8842b080e141a647c1e9191d333e0e081ae999b11ec24185069997183c31882ed0c9d332625a860e998f161c1f94cc5865a0c9a661cbfb0625074e0e9824b036d33061178228997f05240c981610a0d32f61ff83d8906f15fc41b4cbb848e03da347c68f0e1d32e612381b0996f1ab407b46cd8d9a0baa3bfc77f0ed532d623183dc99670cc418f4cb1818600ca657c335063d32b611e81bb036d32ae0e5819e995317642ca4ca78bb208cc2ca4ca58e82072c11c81b5036e0b5c1844ca3863e300660083d89943044c64fc0f50d62302264ec66f0dd608a264dc27104b518ae2bf86110c1e19143158308993308dc0e48c4a992f08a406c83d8992b08cc11447718ee21cac3114c9383e6071c0da4c918b2a1cf43724c8d87863232647c6330acd32361118c3099170ddc1fe8316991308f40dc4c7988260e341954c6983f206d2633c3ff046631961ec8bed045131761c68326985f07a42b48564984b0ff43be4c1786161d9a609c3fb07b11e1633d87968e930a0c3a4475d86161d723bfc72707b11df61ec877597f20c5a3b3c57f18251d7600a8c5c8eb70ddc189474f88e20f723a4c5bd07ba18cc23186108d33063434c4747861e30ba3a1c18b182d1cde0298c788e6b) (ReplayFast.packedGroup 6 0xa14339841f025220bc40780ef11c9107e0c88195021a213c43880ed11c90a160c88195021a13f417d85f30c5e065c0c381930a0a0c1442e87c3113e206c3ea88991112194c25482a701de111c2638261058a23ac30a88ef0bce30c444d8211077a1c0a05dc5f309ee0bcc32585b10c9a13f417d862f0322061c0ca846708e611b414282e90de2194c05d812b0bee34d442d844702331c04397841e8177194c0c88195021a065c0c381930fc21ecc406881901d209841628447083e23ac398872d0c361afc37c868901760462142c1910326185a124c5f509fa0bec2f9862f0322064c12482850c2f04dc09885fd0fe50a162f984f705e6192c2d8864d032e064c3ac82850c2e17dc09587b3077a0edc40e85591029185e174844d04da13f417d85f30c5e1bc4329846d08ce065c0c381930a0a0c142fc867b0a2a1de461885e10c2e1c0c30c812b0f66084440e4619832e06443de821110bd0a1627e82fb0be618bc37882e909ee0bcc326854f0c9616c430c82848eb306440c988610256207a378c1910326356230cc197032617dc09582c90f66200c1de855b103917de0cb81910f7a0ef41db885f0ab2215a174c191032606543e4812b0f990a1617382e505d211b42338191030e064c2828305089a17e433d85150ef21d5c61885e10c2a15b442f812b103909262f984f705e617d4326854f0c9616c427e82fb0c5e065c0c881870a0a0c140ca824918621bc4142885d0f86227c3ea889d1136194c153826d089a08441de85f70d3a1afc643817302de0a1e4508155022d0a160cb8191030e0a141438673025221d443b87c10c3221ca378c197030e064c0ca881b106a20cc3db87cb10620a1414386198ca609b42268211077a321c2fbc77b0eb2178430a856c849317cc27b82f30bea192c2d8864d09fa0bec3178191032614542fb8289050a0a1c30c8249106604a443a42498ce616c40cb818703261954136844d0bc61dbc3bb877b0de21d4c6438d3d0bf2356c09484cb098e05c43db882b105e0924103855f0b9620026adc54f032e06443e0878f040e21cc2ad88449a7b153c0cb81911a7a04a43e0878f076e21cc2ac886a9a7b153c0cb81930f6e1e3c1db88310ab220aa30cc4fd05f617cc317819103261f4441a861912411f4609484a910ed19ce0c88193032a1f4409487ca8bf31954136844d1a7a178a2fbc54f032e06440c38193032a21743e1889f10361f5444e8653095209b422685e30eee1de43a9878f1136156444a84cb076e19ea2fac4fd05f617cc317819103261b3c2fc85f709fa0bec2f9862f0bea227a295c505060a14ac6184603817e19e433945f98322064c30185f91ab517de0c881930bee35666ac88629c03000438d831c9bff00242438bcf07d612cc6fecdc30605358618887090e162f4c5f8831d1ac20f6a6fdc32706560cb42098dba9bf319ac1ed4d9f9bd6367a6fbc6c1027937d622d81249be720dc3254df1820a136c0c04def84f616942f84ded808200026f5c32907820caa6f4c371077e0dca6efcc090d4a2f8c072813104551ba600280030dd1376618a870b17e2230a663c3fb19511cde186873698e30efc2c3865d0b0e331c63883f0997f0c4c1ac831c91870ff41ed48bb80222f6a02ec05d1bb200e4458c50509fa0e146eb47c5800a0202333c6670e4101766f487c506ca0e3465f803908c6375c6ef83a700ba22c4602819703220c1417981950826106420b88bb118602bc086825703f922c6186803d11621c1c47a48b19bd21f141c68cbf08c6301420c88e480bb0c64281850500260d2c458805c9baf065c0c98dd69bd337a46ef80391bba242a6f4c19703261f141b280391bad378e18282f304011f1601c87c51bc5379e32085609bcb0a0c1154de3918e010447a8921091a14ec49c4dd7802a020202ec05d1bad348e1fd8bf91a45378617d82f3051d377e45f803b118d20960c88195019a095c08347c5832e0644058405d832e064c02e87c500b220926eec1970322376e1d180b0997f376c4638cbf122e00e424488f5007a22fc0cb81930322005404083650161376e65f804111ea122448b4cbf9bb600e40c882f303260bec48b884181a2210465f48238322065406788229bb7244402288f49bb322fc01f891091630ccc4584dd7802a22fa6eac6b90df9374e26682cd02f1374615386229b9f143c2f385349b5303a447247b58cda08b202ec1970326016c02e87b491670ce419888b281530f14054427784ee36a26e6c4031b730ce42ec83151b72148a6e5c47307b937261a183268b3314c413d859904751e3e10883bd0add1106136844d02321e3c05f443d888213c421e417b81160b240bd41df84e208540d981de9b8f09b42f04dc588e60f6a6e1c457089e0ca26e0c42b065536fe2ea85cf084a17c20f1c1e303ca0a526dec3fb1b770f645fccbf9062936e6386874a9b6f01441d1836e99db15ec6768c3083e307c431a4db5874e0dba6d9c4530bd136c633f80209b5f10641ec4dad88060c540718dab8d521c3a6d4c26f036d369e12881b89b4b072c009851119d606946968da3836e0b5c13782f49a5f004c6978da184e606da697c02f079e34ba6cfc353065130a61e38c2907153546655826f1aa1367619985de9b37144c3fa40a9842e02a40634d9987f633426cbc60d1b2b18442bf86309b27))) (q (ReplayFast.packedGroup 6 0x22840aa869881af082c0af87a7032a1f540c9881b032e1f0c0c8885d0176140c180818705f613f417280d704d20984132887b1112221429585c311361b3c1de84cd053618c42f687051a8a16c444884a9089630da14dc1950faa064c40d819110ba061c2c585a50b46225c6a284a50892347a105c15f0f4e064442e80bb03260bec28284fd060a195c32988ad113635144868c3081af057c27182e5041606543ea81931036065c3e1819110ba02ec2818301030e0bac37d86fd0d7a1cac36d80d710f6006439a8897053617c428a81c481af057c27182e50416065c3e180bb0a56035c1de889a89c71e9c0c8885d03260b3416286cf0b862222172c19302be206c0c8885d05f613f414f82a7110a18dc6a240d7832a1f540c9881b032e1f0c0c8885d0a06061c17586fb0d7a1cac17288910e0a0a6c44b84a50892035c3818171022d0b9635e869b0896186a14dc58b0b42351425486228417065c3e1820f042221ec295889a82bf02ec0cb8191030e064c339820b02520a6c3d187c102be138c27484e70892111c225844d10da21c4433887505ca131c36785c10bea321c10782111076187443945f58a06064413482651076212c2d287048b83140c18081910f321e2c31e85b10bda162c2d08654898f140c27b830105e61704262c5ef1be617b2172c1910f46064c15e82c3109e170c367415f8322082c09481970f821e8c14d86730176061c0c9815f10760064107826905ca1b3c26288730cae0ef426382bd109e170c43a85190bea030434b86db04d517d6134820f0032055408d86bb0dba09aa263c269041e006417584c70d3617da262c19703221f040c38505060a15e42ac84c910d602d442283b70d2a0afc455860285cb19cc1348197032204a43e0820f00320a6c0c38505060a194416184c7190e0bac0aa87990d36030427283bd0c7e21cc2a7857882bf06441058129032e1f043d186730176061c0c982fb09fa17d40af82e504c209b4132884f10ea212c2958873077a170c36786210b62171443884c50c7a1e5c33d87d10c6f168c31846218322064c09487a30b861b3c0cb87c1077a0a6c2818301030e31842f78cd70fa221dc30685150b16256431187870f121d4c33d86370f1d170e28184f706020bcc2e185ef1be6335a0afc20b0252064405d819302be0afc15e82c3108a213c36781b30ab61884363c30105e60962310c6411271156e18282f303f9132628283050ab615e20afc20b025217d40cb81910f8202ec0c3819305f6141427e830502be081c108884510e615e430e854f0aba156c433886b0d9e365c1dd84c90c5e18fc3e8878482bf082c09485f5032e06443e0829b0ce602ec2818187190e1bf4175878b0d721a6c30d886702be212c31088750e0a162c2d187d10cab188c43b4621841604a40c8815f109619cc0cb87c1030e17d414d86fd0d720bac34d861b10ce187443986c7190e1e2c09682fb09fa188431885ab0c7621b20afc187041604a42fa829b0dfa1ae433980d502be046a31dc0d71816330a310c20b053604a405d819103261f4443b84550c46163c2a6884b033220f230ec505060a14b4618461b80360eec30bc11b0bef055406045f58322195c32a88730a5621d20afc191041604a43d182fb0a0a13f4182815f0cae194c439891910ed057e1058191025219cc0cb87c1025a0004387801b01aa0a6c0c3819305d61b1c60588290622141427e84a502be178e02b838a898f00641078dd50235082e27e82fb0326082c41a862f0c62064c3cf876688db3654317441f924e24742b58920849313dc17988651be5082e0c881930fda0b040cb87b70ce61414309829d049220cc136844d083e18342368515098e082c10382110ffa2014418855b19ed131e226826d0ca6064c180818705f6321c3bd85e50b16163c11d880a88db184c136844d083e18343298193032e1edc27b81870a0a0c141798c31106208441de8c870ef611b42f18c150b62153c327446d8f16184c05d846d0c4217644a984a38b06183a236c193060a141461885451061107e3298193032e1edc0c887ed017613dc0c38505060a0bcc4aa841f0c961b3c266846d0a2a30c441882110ad61e32236c19103261fb42668653032e1edc0c3846d106208441de8c870e061dec30e85e488db06440c987ed099a194c0cb87b7030e141418285790a9e18fc3c987970f3219dc64385e5040e1874402867b0aba0edc415441f8ca6064c0cb87b7017606440c385050b62107c28a85e30ede1dec3778c870416081c10887fd100a20c467b855b0a9e18ec367441f8b6202ec4aa86530326065c3db81870a0a0c1461889511062084428c854d190e1fe43fe877b125206644054249853a194c309819103261fb416081970f6e19cc05d85030602061c2828305049218343678955083e30c42f785f112a220c42d8858b0ad6084431d87910f321cac643862304ca128c40585a51059107e05d89550326065c3db8191083e20c42a5882908ce22e400d8019104e14bc3fc4467832e141427e819508ce14bc606802e88cf065c0ca81dd006d107e0c981970f6e065429585290ff20a1601b801911710926309850309ee0c0417982490c9617b42bf860e849306440c987ed0ce606542e185c1101e04346d440bb89ee06440c982f3032a17cc2fa864b0492170c2e0810d0176) (q (ReplayFast.packedGroup 6 0x1f84250818702b213b435f869d04da065c3de85030a0a045c30c80b50c36214c0af8173802e0d4a0afc6bf0d3a185a0acc0d7011a1d640c8819301161f8425087a105d202ec27b82fb09fa0bcc25d846b08d212f442d8857022e217c0ac815f02e605c431789550c962544378854d0b8e146441e850d033620e20b8c64102e105ce0c883230742214c28b894482e3140c27b82fb09fa10dc21f8587019e183c0ae83f082bf11340c881930fc21e8427b82fb09fa0bcc327864d0b62171c307850d0c6216a42c585a7108e371c42c80d508090566045819101ae12f442b81170976216c3d084f705f613f417980b50c9e19342e388650c62183a05ac515011618640c8885f01ae0ba40468759089a09b40c987e10942065c3de87a10176153c0ab878f0de21d5c3a882a70d361cac0ac84550b1e152c2a6884710aa02d441e41178a0a0c142ac8578811b05bc0c8808b0f42035c0c9811702be023425d84bf10b6131c367416f8322022c3d0819305f6141427e83050cae1944329885f0d9e218c61882490c61057e0c8808b03261f843d080d705d2140c1808449088e112c42c885b10a6131c36780e90c3204bc0af85ef0be237bc2e285a1108e213437882a101aa0994163874282bf03a430c819110be045c0cb87bd060a0bcc28a852f1072006413480c10d2e1a6c36d8757038615bc0d4854f0aaa07f4421412f8322065c3de81930fc2141427e805700c20e2c42a40e98a0a0c1407441178322065c3de8505060a0ef41dd885f10a603a62948c30811b035c0c8819301161f8425081970f7a0ba40c38505060a19ec37f84ed0f121b1434e86bf011a217c618852b0a5220e4429820f04d2186a046c0d70322064c04587e1025e12840cb87bd05d202ec17d850509fa0844046858b0c621bc422a854b0a9a215441e80b5108e178c3aa40b58322065c3de80b500ae030400c8199107102d628284fd071502360c881970f7a064c3f082fb09fa374443186310b42168c42c884704ca0a7c30d863a81170bec27e808b08da02d40cb819301ae04ac3d9808d103a0ef4108819101161b3c328811709820ba405d81870de2183424f895512ae152c2b5881312a203a43ac826d089a1c0c33d861f0ef21792074c19703261ecc23388b900360064408852f0fed02d60cb819301ae04ac3d9808d103a0ef4108819101161b3c328811709820ba405d85030602061c17d84fd0a9e18fc3ca87970ea615bc28a80bf0c5e1bc424f867b089a1d6405a85f0817f0bec27e8d96816b162c3c8872b0f2e061c0c9849f0c4619ec1508449100e169440b408d8322064c04586cf0ca2045c0cb80d702561ecc3ce84c105d202ec2828305032a15e4618854f0a2a055c31f86f10c1a1e4c3cb8799093e255433b808d0eb214ac29482850fed02360cb81930f66061c136844d0bca19ec30f83b7190e2054103855d1005022e08b81970326035c09587b30f3a130405d8503060206440c38505060a023440e8579186213242ac81571006205405a815f0de2081c04583b7119623443298641106e233c2f688cd0eb2176c2ee8d32811b045c0c980d702561e7417480bb0a0613dc180819105e6065404680bf02de1d642e184c7101a043407488f10c8213120b7c54f032e064c09587b31006022c1de82110cae04d426082e9030e11340af867b0d121b843ab86c903de15bc0bd851901d2346a05fc0d70256045c27b82f3017d023608b80d7025613dc179808d017f193c2d880bf0eb2057c06b82e9089a09b40cb819302561ecc1de82110cae045c260818705f613f42fc87030cf614643bc87f70bc2162c31886f105320a840cc8806817f13dc179864f032e064c09587b3077a084432b879d09820ba41808191030e0bec27e8305032a170c263880d021a2064074826111d6111c476856b11ce179c31888ef19e21bc2046c197032604ac3d983bd0cae1e7426082e9030e153c2af8815011a057c05f87590b86131c406881901d2111c62940bf889a02fa0afc1930f3a0bec27e849f0936208440b815d8b3618c205fc19703261ecc1de82110cae140c0c385050cf61a2427687570e3a1a742b78395017e145428b8319002e0d444084117832e064c06b812b0f661e7409a82e90176064417382cd02e605bc16482c50d9e200c40684c90b8620743ac83bd0882006433787f70dae06cc0d5855b1202190436340d78322064c0af885d022e226c06b82cd05921b3c264888281af064c0af881b032221743d38505060a045c44d85791862055c6a282a70952153c0ca87d501ae2274226826d0416065c3e180bb030e057436784cd0c7e1e5c3cc867b190e0edc10388950aba220a0aec505060a15e40cb87c3032221740c384c90ab2220c44a820709960edc381415b899a224a0acc7710bc9055e17d84fd1225045e0ca815f0faa035c44e844d04da082c0c9881b032e1f0c0c8885d030e0bec27e8211077a05d46a2863102b2045c14f82a302ae056c442887d18b200640cc887a82b31e9c0ca87d5032e1f0c0c8885d03260b340b9816f05920b1436784411106222412480170032077c43d411782e20ef4108870305d605640ae869b0d7a22840b6811682e308440b841758422113413682a7053605c60bb817502e20bac34d86bd050d0a6e15384a9077a0844226826d0e0613b40b9816f0d3a) (ReplayFast.packedGroup 6 0x118c135c37506e109a61ba8261865a330a124c3fb07fa277210ac3fb04230f64390871f17a62f7c18b8d5f0641083e0258506841b06342fc420b839634ba103c0190b2107f601d866483df00446a641df80a2376a0e1c0cf1a8506ce2c18c188357160c61a419b895211520ccc2d91be105ee0288ddc82ef34046d241758502241a0b9c453126905c6140892280f312dc03c416f86ea0dba0afc3fb02bb33bc20b8c0082b30ce418a4157893213bc24b414b883a0c7a097c21303f5045e13c823a81d3085416b81b303f5036621a832881af161c28640c1832206540028108817f01341b840bd8bb232b205dc585085a0fca05ac3a706e5023e28284fd061a0e12046c1dd0345022e28785e70a61006e20b8c46803306440c9814b11ea140c18081970322061c0c982fb09fa065405d80d7011604dc09887c70f6200643f7865704220ef400d808f0a9e023436780bf058618bc31f87f30f221e54377849f053a1cac3a986890c4615bc226858b0a2a17c43f8408d811e153c00d819301ae022c09b8197032204c43d880190fde0ef432b879b030e0bec27e80b5011a1e3c3ab80c10cf5023606b808b026e04c405a808f0036064c0cb81910f6200643f783bd0cae04e405d85030602061c17d84fd0a2a02342d886410c5e25543f9849f053a153437f8701107a1cac33b86230b1617c43f8851912521f5c0cc87dc811b14540c981910f3606543e3850306020bec27e85ef0fe209b428b87e3017a0234060c49f09361fcc0ae87e8811b02d42a78193032e06443d883bd0422195c3cd81950f8e061c17d84fd0e021ce435c86790ea6046c060856d17c21a3407487f30c6202342cd87dd01b21fa2074c20d0a9601aa05ec5030a0a05ca047c01b0326035c0458137032e064409887b100321fbc1de82110cae1e6c0ca87c70176140c18082fb09fa023c31887f3093e0a7405e86cf0c1a0b0c4aa89570ad625440748447089611343f587e30fe217b429285bf0a1903a60c8819503261f1c28181870d121c0c377826104da18f43ef87f10b62335a05ec4fd05f618c427b82f30c9e128c32640b5832606443cd81950f8e111c22687eb098e1fc2047c01b0326035c0458137032e064409887b100321fbc1de82110cae1e6c0ca87c70176061c2c5808f0fe6127c14e86230f1219ec2248447089a1fa43f587f10b4a131c3ee86cf04ca13aa047c58b0036064c06b808b026e065c0c881310f6200643f783bd0cae06543e38187011e168c2d587f10fd209b4226849b0e0219dc2f28515083d023e27e82fb0c5e006c0c980d7011604dc0c8813100321fbc6cb819303221f7427e82fb0c5e15fc0cb87b1077a1e6c0ca87c709ee061c179864f0b6214342cd859f0fd21fc424d80d911be17e42b588e08037035c045813703260644098879b032a1f1c27b82fb09fa0bcc25d84bf0fd61b3c00d864f0c9a172c2e387df0a1a183c31885a70b521fa43ee80d9044e237200dc19301ae022c098813703221e6c17d84fd00360a7414b87f30fba18c4046c5a90b39006e04580d7026e04c40c88193097e1b3c25e87e70abe1f6c15f854f032a1f1c3cd84bb0fd6131c3f8826d032e1ec400c87ef077a084409c80bb030e305428b87e3064605c44a18bd70635006606b808b026204dc0c881930a0a0c142bc8019097e12f436785590fcd006606b808b026e04c4047808d0322064c3cd8505060a15e461881570fe60a7424f8653032e1ec40ca87c70176140c18081870cf61e2436f86230b1600643f1801b016a1fc429585ed006e22e4320860c816b162c0c881930a0613f42c684110fd100660c881930a0a0c146188515032e1ec40ca87c701d218743f887d70032083c135408f832206540c987c7089611343f180e90fe10236045819101ae04dc09881930f36141418285791862055c3f9829d0ca6153c0cb87b1032a1f1c05d818709ca0edc1dd87e70fc6045c2ae80e90d9e1f6c3f882c3040e09b43c6408b81ae02ec0cb8191030e064c17d850509fa0c14174808b0f421f843de816f011a1d64136808f09ca0ef41db885f10ae15e408b855d1232153c36788430de20b2c10382a70f19023e06b82e9011a1d64226826d02de06440c9808b0fc212840cb87bd0176061c2828305011e1b3c25f867b09da1e5c34e86bf016a15e42a7863f05ce186c0af88530032187441c40b581ae0ba40468759089a061c0c8819301161f84250816f011e1b3c25f867b0eae1e243cb81970f7a02ec17d84fd10be02f405a854f017e18fc31c862f05c6176431186f0817b15443c740b58322065c04587bd01ae0ba40c987e1011a1d64226816f0942061c04786cf097e217c33d80bb05f613f4236819103261b3c378860d0ae215ac4ab408f81ae0ba40468759089a09b40b781910326022c3f084a1017613dc0c382fb0a0a13f418282f302b219ec3bc8789011e15e4327885f0b6217842c586310de2151422a408f82de035c174808d0eb211340c8819301161f84250818702b213b434e81970f7a05d442b80b50992210c103808f025e02f205ac191011605d442b854f02de035c174808d0eb211340c987e10942061c0ac84ed0d7e1a74344871d0cf61d5c13681970f7a140c282885f0c3202d42b6861b02be214c00b8351063214f41c9417582de035c174808d0eb211340c881930116)))) (q (q (ReplayFast.packedGroup 6 0x25f42d182cb874e0b2a35bc6990c3e144c0048b7b13f214ec29c8b8917021a6e24380b48d33187c34c851100ee2d8c4f8833114722d945b1840304660c5429d870b16da1d1429c8ca916ce2dac1cc83a70b39168e00485a306e5164619887190e1a164230fc69b0c3e034428880090d3a18ec51d869516dd1a765118ad108060cc41c9838d06e6121c326469b8c3e0344288851315ae18ec5b9461f8d32144403b8b630662187c56780cd14722a4c2018233062a1c243878bd30d521bb4254831e8d33144c03b8b688d2f123430746958082100c119867d9bda2ff43b0867b8a92165a33cc48d06e519de1988cc28c9b2b6c29d8ad28c770cc430fc009008237b4661871b06ea357418e460386621c6c3878591863a357c6694467890e0dd430143b7837209c40da43958832002438c8727076e1642050ccb70dcd020e1c680a080ef01dc1fe856b071a0e5404142118e661ada041c0770ad614440418211083f2dbc165c53916e1084628883a713e5020e03b851108ce0334041841f15f614e457c408380ee15ac1c683fd08ce0b2c19980090422105c209841f019a144447c8afd15f225a429d808315fd119e23385111529107e1fe80411bda2ff43948375083e230a233c07706cb0ff415dc009054501de00482bb071a01dc1b2833108ce0fec16544678a2627741d3861e86cb01dc2888a6b13b60e9c29c8a6c8597002418e87171ac22fc42334077801201dc15dc36f06ea021419880c507f63582062c513148101de1e9851305960214198838d063a0314069871717e21c445ef80770c3e0fec233831080ef0cc41c6831d0e2e2fc43888bdf010e144c00482bb08c60d941ed8c051bae01dc1fd8413082e29d453d853b010629f215dc51306e20dd430b8310818b1c445ef8009024e033432683fb062218ec13540858a2228ea041c513000a002432081b3050e093c12a836508fe078c0418085018a0aec0b342cb859619ce19885df89621c5c5f8841900120edc004863908c6177c1b842cb8a26144400482cb14dd199e1fd8a6e8caf0334511463b943614ec31d46558376342a329c46317dd193650f80cd1455186e30d839281431a4c35680a08c7f039c61343bb8e361ca41dd40a18142322407b463d944e033450d463b9426123451046398832300c25846378222038a317ca1d0c4f0334514462595ca033455246239676188629c8b3c8c3f29e429c8a748c3b18946b745df86ea177a30dc38d0abd18661fd855e8b87044c2e1461787f629021e2c72117de1ab40a1c13301ed01f61228c5080ef001400480bf06de01f41e280c9043a0be40a180768c1b095c0db460386e60e34313407d800a0024301808301020adc03e4603800a002405f8143010117e60008ddf0e520f6a2fbc3330beb0fec2a645e3866617861fe854c8bbb0ccc18e45db88062f0a2e1c3331b5917061fd85bf88e201146fc45ab88e201142d4c3ff1bf1047e08f802e8b4700242d145a78a722d922d2c3330725168e06182dd09aa02c22d0cb4b0b3f14e45a6402382260ce40ac8d7100450b7600482dc8b3b19046c88de68b231064190458f953214e454b458d87f60ff452c45798832199c6d7457187f60ff4520456f871a0e4a2b6cbfb02b10b76061804901620b740c0456b87fa157e00482848ab719ac6d7455987fa1556198854d862a1e0c258c419063d01f60b3807d096115161fe82a280ef059c03b84b1896202fa08fc11f0246117c01945378b3e182a21cc4ef09f210e2191cdc903aa06d40db8173064514be38687270a57337c18a4529885e0ca2293ca0b07f62822256c37306de133c25684928a370e7c16344e3800a0d0c01a407f8326065c03f42b385660ac427182f905660ac4064807e8823113c20845199b5e0ccc5fc451793de141e29e89f48853142421444ed97da0f62275c29d0e361c3c65f44e98e360c7a273ca0707f62812272c25303ee06e2271c085079601fa1c0c2cf05290b1e1c082c6899b0e7c6e044c98372326c0da44c783aa06da262c50909890d061a08328898b108c6e183ee897f0dcc6f48c62895308a407680e2894b07dc0dc82db0acd128e27784f1082112863208608893f0fbc24f83f2892f0b740c243238646125c1918537078615742bc449f8956104224cc423067e0ca224bc2190a6d0c1e6e9867d0ef50aee28482bb060e182a236c4af0c5911ae18a851b0b2911a6461833117f1119e1ed8375083d10a632085ce84ff142412b8641036606dc2e784290a4e09fc2f84455867a0c9a226c3330629112e2eb8594889312ac2598370853b01140004249853a0924506429d87f60a72223c3a1065511061968d22883f118c05f440f874210361b98d8f06dd0e66026839907020dba202c67f0e220c7a1dec11100450eee19083b7871a32d41b9415d866205721cac3310727189418a4385866630fa1a8c50b18890c6e2438bcf18e20dca184c4ab06050bae2eb81aa859b0b3411442e986860ca2173c40f09f21032172c35b06ba37e2171c41303650b3611e85d0850f0134284828706e10b2e1fd82a285930a242398bee858f0e0c18142c58926006215fcd530b290a8e20c821085430a242398bf4853f0c241b9429d8806276214cc04d05310a6e4fe853b13e90a662438bcf050f0e0c66d428586de0dcc1ba846319a109e63948dc484db) (q (ReplayFast.packedGroup 6 0x1e4c59a478d833a1e323c9c04319151e464f683a70b3d1e3e3c083fd0abe06743c683a10c411e3603b8b3284db1ca45fe826d118501ae1bf815500d60c5a3c5c6d7035d1e261bf803b17f91e1e15c860a8f0b37b43a947838012066a3c0c19d14651dfe000875286470c8c174477b8082330a0cec53d03391dde0a080ef04591d5e36181408a9707a432d419d80ee00243ab83fb0eee08cc25483750ef6118c1b8877f0d9206745a2852f0dd61d7c1148cfd0b2a331c11e82410c2a175c5978429166106763ab877707a60fec11984a906ea1dec231800906e2162c173851119261e042978ced0dd61d7c1148cfd047a152c0db819d110d1e0603b8b448eff00241b8851116ad1dee1fd8233095215246aa44a9984a0c5c38786a90dda12a23bcc41b048a1dfc63d47778eee28da28dcded13dd10961b9851b06e10d0621283408eef11a43b8c7610edf14e451f47618a2200241d0840f0eaa0c9c179830502f615ec0fd85648eb305b461583da8eaf144c5ae8513018a15ac3ab83a10a722e023abc51300ee2d3a0cdc17b03351d5600483a1081e14146808d828ea71ca4387852a8a5f0ff429740ed81c603b41ec46bb80821aea3a8c31704da0f6a0ccc009190607e46bc83ad033202da3a1c24117d51ce60048735924e066c4fb46df85122d4a2fac13507b9177e5c0850f16e10a7e004829e88d301dc51a429f889237f20cdcdb707460c9c14f832a80ef177c0cd807708d216ac29e874288d3177c2fa84688bbf066c2ef85f5149e144c288807717422e945cb8ba901a20cc420186df15c517d629e87388bbf144c288819b00ee17d45d285df175117d62fa8559174e2e541bb87348beb293419885f514a11b7e02282fc8b572a8c0678ba088d31d441fe819b00ee2e5c55180cd15c611c42d584690dbd16ae0cd80770b562e5a3a8c19b149d1c0e63787028e872a840678b928be309d42f84739833601dc59a4735883221a2157c6410a12184430482af0c620a3461084f905de17c4214472f9bce16742ba857a8e570334569471d9522033456646578cae2852382c0a104591c0e20c874e8d9314e45ad463f824e18fa35cc6c9019a1ae2364c51115551ae62888aec8d331a6406880cf15051a6657580cd1551187e0c5818d01b913ae077814087c30cc4258419b87c2187c36486990d720cc40cd84eb05791bce2898b7a857b1be406882a78a262c020cdc331080608cc18a870f0e161aa4376874501ca08a411585970a860a9c0cd82bd0f021bcc275828a8e032d940678a968dc31b8406880cf15091bf65b280d115a504b6072812d04551b2630f83fd0d321ae419883150e162fc4461835f07251ae61f0851116dd1a762888513178d1a661f0807716b1187e1f08a3c8b232f5c258446d87f634fa1f0c53d07c201dc284851116ae0cc451b840304660c5429d870f0e162d8437687450a7208ac2cb8ca916b60a0c3098b5f0c82182a1f0c0770547144c5ae408587f6100c51c407780ee0a8c06880850b220f84571803d13810f862c88085054601dc0048699007a26642888513137e270c198840307260e341b9836f08f2121c1f0846d0716187c4e246998b220a8c068807700122894288851315c22b9c198840307260e341b9836f08f2121c1f0846d07162ba430fc3c70d3116462888085054601dc30f803d00821a742c889b28d3b021430f803d0a2601dc4dc461f8a220a8c06880090d3a0a8c301c0d10a262b5a042c5130a22021403b80010c061c3c4df8ba5149a1b245d340858546198434f86030a22034435c80850dfa100c1198bfd17d2187a37ec6030de314442898b728d7301dc35c46c986fe340a151c2a300121b24378803d007627c45b28acf0b4e14ec5b38b6d074e19e2378c6f10c07002400086028de31b2437882a30a222f041bf8a670df7100c5fe414b98ea052a37cc51317851bc615186ef8a262da2035c68f00d51b8655b80cd15e91b7e5d2850f17511b760688ac88d930a8c03b89b08d7f0c5c1ba8bce8d7b1904308461987f636ba151c5110545151654680cd15910a8e15186bd0a8a1afc1fe861916711b1e1bf8bfe8d7f1afc52646c5807a000235fc009142e180c0668001007a28922a2c0090a8a0a8c3398a4c8d7b0a8c03b899907fa26fc30cc3310c31186e34f86e48547144415145df866217d2165c0410bf10a8e151851305960cc42ef861b07fa0fec3338a1f06fe0334661803d1455199e1fe83fb14e90b2e28982a30cce157c35e8b6f059627ca35ec03b0d75199e1fe8666854701dc15183310a261a5430d46b7843e30c234ac3fd07f6267230cc56f0ad50a8e03b80090a26273c30c83fb13960a8c4d080cd1336269434a85390d6d1aee0048bfd00020dd43948ce706e11ae628889b28d6f27341d389948d370dfc669463b87f635a2316c03d0cdd187e1bf8af88b871a4c04d45a38dd608aa03bc61f0662145431d8077019e03442e185130632002451989eb167e100c1c9838d16760dcc2d18479090e0f841a68b430c5a1a6630a88a48c3f170c30f463b80ee03442e18ac90c76187e2888b3880ef01dc59b85c38c3e1a6435b85110b86164619880090d36100c11983150e1e1aa407280d100121a742c886eb045604b4000469b93aa28f429d8539148a1a6c51f45c3819e03442888a3b152a2dbc4f982330b86) (ReplayFast.packedGroup 6 0x9dc10981e705ae22c40f145b580121e5448b840e8b5714f45aa45939bda27da1f3c53901a2020c00680090b26035c1f3853b11f6103c58543e7801a020c2c980d70a72002429d850d07ce0fa4194832b06e20cb41d083a306ea1dec50845938106003428685870a7611ae29e8b60854f1614286429f84822f52096cc990b25020e03b8083025a28d2041c077025a0a7c04180cd15950a7e14f812d0f190a7e041829f019e11ac153456b8dca1cf4654446b8ad60ff409680770d761e4214fc53d053d0a9e096878e853f01dc0968b44810704b40418077151d07be1fe856c825b04b4519812d010607bc14f8aa3019a2b8a14fc1ef025a020c2d583fd053e16fc5cb429f825a0ff43c18785140107be0968083001207bc066829f11ee14e4312840f0a7a2b7a14fc29f07fa04b46fd8539054e1e0c1d0878514050a9e29c83fd1bf614f40968b99075a1e144ff429f83de033c096829f0a7a2e4a0f7c12d01062a32096c083025a195c0f783fd01da14bc376875f054e08cc64a859508d6175c11e812d010616d43958511157516d63af812d0106331c54b80cd0bf22c0a235c53d0b6a07bc297875f07fa0a9c11985950bae03b43768c95047a37ec096846b019a17e430986148b6b07bc297875f07fa0a9c119859519fa03b43768c950b6a152461246158a222bf2309c2330a72331c57983a1161117e628484350ba111ae15381ef046614bc3af8cfd0c2a03b43768c9504560a0c1fe8613047a37ec1e9812d0106142406985f90d720e8429c846a8bf308cc67e861507fa16542eb86130a1214e4663846b07422ad42148ab288d72abc34b8ac4854f04b404185f9054e020c29e846a8c072a641d689de8bf314e4379446b88d603342898af10ec22c1a235c51315621d8456142a788d60334153446b8a262b020f7c12d01061b8429c81ef0ec214f434c41ef83de03340678af683df2a1c0688ab8825b04b460f81ee825b07bc041812d03de11ac2fc80cf0df20ff40768dfb1bda1e822fcc46b01062a5a096c53d025a1c02235c53d03df11ac0f78a3c88d707bc23586f3025b0ff4119812c88d707bc041870083df07bc3b881ef08d615ac1d080ed1bda14e439c455f9626033c544446b83de020c3b085391532033c5b341ef946e020c0f780ed07fa37ec6f682bd8d920eb428b41ef9522033c5aa419d850608b2096c5f90a5e03b437586a9025903b61fe8752810701dc076819d0a26020c5a38b4f169603441bb8a351596100c0228bfc8107144c0ce80ed00ee00240418b47169e2d2c5a28a351666100c1198241045214ec3758b530e1a1afa0cec46b147a0af4235855f01062cec28880d116de1bcc0ce8b17080615b44bf81cb036e08f40f7455f88d628f42af846b057a034430141ef81a2100c1198c950dd61a9c386866f01c60c54022803f00860444089832d134e25ac0f789e28c071bcc59d819d046615de1208c9c8abf11ac51e846b00121bcc5ac8b3b124208cc3c1840f048208a44fa8b790abe1b9a235c46b0a7a020a235c53d08d6002446b8a37081e1dba2afcbd10e8511ae289846b04820af406880090abe24b45ae8ad70f06103c4fc8b81008205b40f5865b0cc9157e2018233192a1bac372870d0e7a19ec18b446b966a1d8431044698dce1bac3728bd10e1a1cf423581ae857b03b45b2853d01da2d940768b5501da0a7e3b08794816f09043da408381062c5c04180b716221d84062c539163102de2af80838f82020c05b80c50f262d62062c51101a203b40738087018a28f42018b590eaa1f541c6839f072e05fc2bb86fd12422de40b68669053e154c43740c58a2603b415e846914e902de3c680838f8202dc04180c513de1f2c36440c58a2200243aa85390e69020e0628603080619f436e804102da37b4332870f010519f60628603080608cc3db80410cf91ede068800911ea2b34207853915a9180e2888a37094b1d543b740c5818a180c234c5130a2201040b686650d0212940dd81cb13061edc5b940b780ee2ccc3e08469016e14e403b8b4c816f144c28880d101da039c03b8009169e2b2c5a28403046602dc4f687bd02da30245fe8ddf0d860dd40a08bcf0dbd020e18a832d06520c9c20980828fab1444004832b064e0dbc2068451078e34041a947d18b4e2d9a3e0c7c101da1f3629e8b648f9714443e1cc9303f2338a3e0c0ed16261f04076851116aa2d943aa87948f8303b43c747bd80822b2c0688b468f6f0ce46b647b38f3e2d623d3c04516b11e8e29e86c88a97002420783a100ba0dca252c1b7036a08f42a540b7801207e41d38c0706e6129405b84d303010eae1d5839d060510ce21983ab06551e5629c8b6688030cac6f585090f290cde19b840106291e561cf8dfe8f1f01dc5a3455f80ee2c3a0cec04515a503b63ca878f1bf603b42af819d0f4327d41d6879f8a822de23cec6670efd03b6076855f008600043a983fd183d1e661d4832a81db157c0ce80770a262ecc1fd804314ae2e3c000866f181208cc39486eb0d4a03b4114455f8abe06745ac455f8f321e3c3ca855f074206741e980e70012034c59d8b79147a08cc2548375189e1e6e24683708f33067437947958a26067433347938f0627d23c7c19d0f1b01dc5a5478184822c8a0cec53d0f1e1e041fe878d1bf61b240ce83ad13dd06760ce87810f1e))) (q (ReplayFast.packedGroup 6 0x3dc09b8d0484db091420d82c884370ff400480411bda09b20ccc723027d044e1fe811306dd04b61fe83a31b6e044e1b9837508c60a7202cc19900b2020c006800500121e0c286861301ce18a431783fd0c9e03b406986b50dda129429f86b9048a106c1148c2507b208bc1ba8bf1034e06941b88c0901ea086c246805d0226162458f812d130d1ae60418005163a084c35d898500462dd2252c083000a249c58c8621042612945b8469793fa1d9c4fc462980b2020c00680090c521ddc3aa467184862faa313c67117d5184e0cc87830c260ff4313465b8076267a313c0470e561e144fa461383321e0c006865713aa1ae429f8a450ece2904301c3fb0f0916ae1fe8a36833316ac0cc80590c06193c51b460381ce011c041800d000a00245948735177a084c3bb86130ece262c5da81bb17760fec6dc45ab833201642d5864f183d16ae023800d0e6a2c5c5be85ab16de1d9c2a58b7a853b1dd4461419980b2066427180ed053a1bb4041800d0a1a1c745af824317ca32541448626853b0ff42a0877901da196c14e8603019a1a5c1d689e08ef3010c1728bfc8e571cac54b44e3983e28da0ccc05909c60ff407687791622020c006850d000a084c38e812716be24444bc8ded0c4227bc5ab819902b21ce438585f30e8a329c31347798a8601642718047010600140048b7f162e2df430985ab182e084c0dd8b6f16f637344bf44e3808e307c52e41038482040a174c11301e909de1448dc517da2f9207dc27705d2077407d84e28eef001468947618922006236ec1cd03450b1647286dc80b3020c00680590ec2308c134875e80b300340418761184618bc16280590cb60e843278771963e14fc58c40598c5e0034041876118460b1432d878307420e5c07683fd0106001410986bb00b2039c01184a50edf14fc4c34761810600342868583008e1cd230dc61b04511d7e5b6853f16cd1d5e5aa854316d91ce65b0853f16b51cd66408b7e8e5b0a245bf46f997c2302439286f58d822f8c3bb46e192de14fc4b6452b87f614aa317c047147916ae0418005001216aa2fecded13f911b63968420858b0b140238b64858b11b406c832d008e020c006850d0b0615f416287830bfa199c3178bf91b8918be53b867d141d17f6066863d0c5e2b5c1fe823301da0c54376870b04562fc43a288c30bfa33f231ec0cd15b50b1606680470cce18f416282a10dc2150c1198bba858b2efc1628bc88c7b2bbc582863d08de3762370ca770a862972317c2690a7e18ba236c047152d0b161fd8bf908d90a4617984fd05f60a4416246dd800a188454a46bf84660a82343c22b04520a2454f8241163d17d62fa8cba811301040b68089181119ee5c2857f1701189e5b0857f16b9164e23b86f505150f9e239828902b701040b687571811040e390872917a21bb40d78cf519f5031665d8cb901220002044c6b101ed011e0ad804707ce164c04481030cb60e84062459387ce011c0ad8089020628b22a5c3fb0ef1129654c80231301040e081865b07420e8c07685390b25040e041812707a6129400680050012188467581cd05e60c140bd81b704020e84081854a8113189c32d83a101120312313c0891459008e0118dab02b1022631380ed0cb60e841d18397000a020c10986bb0cf61afc02cc97d0d6a1aa434383fd0106001400481130002038c06f822f02a606940dd8d6d003a0cb402c8329082630940798375011208744ca46bf8d520ff429c89810047020c00280228d7718846f18cea8cf7196c1d085390d2d189e32b80e70106003400284a50c4233ac0e682f3060a0c040bd81b704b608041d08c550655146e54480cd158d056e1f380470a7a056c588871d146e002400280830c26071c0e68ced01da14e45ad86150a35056e29e815b146d084e680821282b714f40ad44a987fa12a20adc3fd010600140048b110c2606ec0e6815a8047044c0118cf501c5056e0e58b57004625e2023c3e707a6020c0d4804702b614e433d86bf00121aec066862711a6103a35fc5390cf6196c1d0869795aa033454c467b8a7219ec34b86b88d770034004862914391ae60048a3f11ae103a34cc53b17091a5e32d83a113ee19f66f680ec8cf700241d1817b081e28fc32dc3fd1bf5056e02381a907ce0f4c041800d0012039c0ad876f0c530e84207832b0a1a0bcc18284f70a0605ec0fd843b0b8e159a2d7c5e70b5d152e1d0840f0656143425684f70a0634c20adc2690a72056c29d864f1759056e13483fd01ce0f4c041800d001214343b380d30b0612341b883750efa106c5d586291795011e023815b0a7a1c720adc3e70a7a056c51b42bd8a7a2cd20adc0ed1bda0ff46fd853d0579011e1f3854b0a7a28dc041800d0a1a14e429d83fd0c9e196c5ce8247083630941ec837f0e421ca43568bd10eca000465d81b10b7a056c04880470f2d196e2c18b9e8c9f020c002824101da19d43768cc08c53090407686ed1929189619c81c102b235c46b644a9846612a22a5c63f07cd09de0ee834304ee138a134c0090742152c193826906dd16b62d785ad0c52102213bc1710a69084e6be8635039634b40db81a504260b5c13b82948c4333ac0e681a51b46068a2dacd4f035d0bd613b82f48b57073430942d585aa193a1f3c3e70b6a0f9c2d54615875a07e42b24613834a068c6bb81b7036a) (q (ReplayFast.packedGroup 6 0xd941cac3fb10ca2e021b2c2891b8a1ca4376822d04822c62162c28908e601043ac41d383a60ff429f8a44857b039c6048be30d0d0a761868c568517010437c41d38a7e074c5b0841316a6091c2fe8752848f0e8c19541d38a7e2d8429f81d284370e8c19341d387b21ca436680230bf9066e68782c8804701440cd401b8036091c011854482bb1aec14e800081a7105c21e81128047034c1fe8023010600340e9821b184606a400d8247010617d40ae82c48437006c123851b03a6034c1fe80230036091c041800d000a0c1c61185f483a7006c123879681a7006c12386568037006c10d80d30579006e14583fd0012008c08981d301a6020c006838d1846006c5a0428b81a628ca10dc0d31675074e20a80d3824e0f4c14583fd01a6086c1b284a90a7a008c3288083001a001461181d316be2d140ae8b5686cb086c1458395095214f41fe8023010600340028b11060e0d92254c21b05160ff42df8b58872b086c32884a90a7a2d1210dc0090516008c2768113010600346118539072a2e0c10d83a713f5074e31081cd03a60bec0d28767047513b60118083001a308c5be839580120a2c089838d072a0ff400d43958ca22d2c004828b0226194410d879086cb308c5af428b8516008c006876685171c041458365082e290451d83fb0662328a1b2c36501060e5221ec38d188d0e560028a2d11ae18821b2c7010516008c041800d000a0c1c1fd876714810d7e1988cef0e2e1c6c5f1832f8cea33ca183c41709d90b0e51f82bb8a7228f2145c023010600346118a4284cf1ca438783fb0ea1091e14583fd0e56106461282e504ce0aec0068083004636bc3908bd307c22e546118b9d07a61944073843d0586162c173877716420974123888e8587003441b8b9a85771cac1b2828b9466099e39584190c7e039c041854d06be099c1fe85590bc215e46d7855b05760cbc39087290f2a1ab43b286ed0e920914633830684cf1cac1af854d0832008c1338a63048a0a2c1fd8a610f6e15fc1f0871717c62fc43b4871c85171534395835f04ce1e0c51780e701061ddc2aa42678a9a1cac20c863f004617cc15d8673072a0fec1fb86eb0ed61e841228d050b7a16ec11482c304ce179414b828a8f430034538883714f51e0e395835f0046020c00287830f420fec3db83e10e2e1c6c5f186750c010d7e20c835f06c20d8c666435f97b20d7c39247b7801a296c41b8a608f4315e42ad8361146d1e0e3958023001a0aec33983fb147620dc52045558e5615e42ad855506c2296a183c2450b7a16ec11480f704ce024c18385e48e932cbc3bb8bb68e57194459980230ca2020c006854d0e022d4420d824518ce30cc5a7471d8e92341231ecb450b6b14f45a541378d6204dc07b40a18832091425283c5027204d40508d04878b10641e283dc8a9b008c041800d184513b627683d90e421ca45e886ed044e33ea14ec3fd06c60d7414e40238e3a008c31e8023153e008c2a68a5307fa19445c884190efa0aec1728b9e8a9b16d439583fd0ab6153419887950af2008c041800505760d845988bb912961882145cc4905151cae0118a448b6b008c3c140df8316037a113c22f044e16d206fc18d01bd0b1600282c5019a23d45688621158d13b620b84ed17c9008e011871d0a761caa162c2c515111e5e3288acb019a2a3a3cac3fd1b5e1ca4376872117a2020c0028601848233022cac1a5034e07240f141f584a607d40dc44a98ca22d2a253c189031a03c2011c0230f0a0ff420a82bb0a862cd220ac6511665008e3c283fd00460aec64040238f0a0ff4328802316a2091420d860107b1008e3c28415094e0ff43288083000a2c3c011821312ed129e041800d0fea16c43288083000a129c106823d161e06dc0e68b48894f2ec459289410c4110561fe86510106003420a87f504822d3c234c23308d2325220ac2410b621944006820d169e21945a4420d87fa08cc63384a9192a105437586e50d4e1c3439e80e501c60c542ca84a707720832062c6b50cea0312300c7210e521d9437685bd0c0234122ffc41b07ba18142ff8c5104591e4e20b83d88f1f175c2e7471d8e3a29141fe80090b7e2d8410d811313fa0e9c6278b848f1b011423887248f0719445a9471d8a7e150c38e8473001228cc59a8b3d1186044c39483a71bda27aa38ec71d051211cc29f853b0f0a230c39486ed1bda08b411e8b791af227d238ec71d0eeb14ec58b471d8e3a11cc1448bf70eea020c006853b0fea2df23bac7750f060fec15082330f0b14ec51e478388e6002452083fd118616fc3948b5d1bda27e43c0c3a702251dd63ba83fb054214fc3bcc233147d1dd629f8b808e3b194438e8a348eab1e0455347238a762d2a38ec6510dfa194436686510012044c1d3821b13d91c063288a348dfb2d4c2a18b448d9b2d4c29f8b4c8ca30f4c32845898b1219ba35dc3fd0e521c3c461835b062d1ae601f89a28ca301640238b3a815302a4019464f88de230a317c543153d184e2b58c9480b3184c07380d3024e0164314c0470df9184e02c80470e0108c611781bb17cd0456120841b07b21c8439486ad17a21d943768001197603d465c81af0b7a33ec68281890582045404882050ca2374c11886cc8beb2a740668ad88b13106c2c4427184e209622c4c6b30e4e17d2252c41b048a302439286b117c6) (ReplayFast.packedGroup 6 0x18e42388a36814303bc13580ef014204d4124803900a2156c1fd830d16ea0b345b9851318450926186801b001e00540778135147609244d9426b86620f8431c87110e36118c5ef826a84db01344d4426b8002334c01c826a84930ff401e855a84630c2c5ed4223809a103a0abc1a70462068a077c2490aaa03bc022853d02ae12945be415781de14f421e8283026a04e42a0858d16f104e629e854316fd04ce1118cec81df04cc077813916be152c60b8b5c826703bc5b0826d067d03be07789ef1bda12a2077c0ef0266055c3648b5882af0c2c3e58c22827304d45ab40ef85a227bc099812705260f4c0ab830b01ce006c21981f503022d8428d8473051204e442e80ef0f690b466f683e7082904ce2c4804505a2149c2c482d1087a0a24099843b182e2e2a168c30b05a216be29e8b1685a3011409a85bf07f614f43798c2305a116362c1812707a61904308860b095e124427983a90b3916262c48b11026a2d5c18582410b1a1d9c5ae458d87f611a451b458996222d8414480b70a761e9a2aac2490c7910f623880450f1a2f8437a8c08855f333c636815884930924157843d1bda03b402084a5148510f600d8023061a10f425289fa85930e2c1b642af84920abc1868b5108360914164876716a50abe1248b4f055e04d45a442af8a962d42124c2af0a9a09246f680ed0c2e1d4a124c01b061a008c21e82490a9b0c346cd424980460f4c124877e8a8b0e841934537963214e458b4527894a2c7226dc3fd0c49074e0e989f6878b27f429f89f685a3090405b857712761994144822f03762f445bb81a5199e004c4c342cd93e60f9c5bb42af859a04d4093851316962d3c39183fb16a6168436382af135a118c1cc83db0b3a1ca46f68790859b0c343918c2316a50af62bb893b045e06ec0e081a5048f004c4bb4219804614241d086411bce159c10c81fb05de0b5c1688dbf0a6e10a20e9c53913e9066e02089e4826f0f3467b413583a60284381813716be04dc0e980a1026a26142f18a42826b04d40cd84ed026e074c0508419098e08f41648b8a833704dc0e980a103362e1c2fb8984826f074c3818135026e05dc4bc85e3146d066e0bb8134826f04d40e9830d0a2205dc0e68c230336219409b419b883217dc0cd898682870e341b5413988e61c9209bc98306662e242398638826b04dc0e9813501422c7209bc1d30e0604d458881d3026a04dc4b885e3145904de0e98143026e04d401e89a900822794186801b117504de186857d0a1e156c1fa85af045e308c15e41358832090409b83c5027204d43824137848210646048725026e02da0a1c1d308320b340a183fb0c3217dc2ad87210e52136c4b841438a4e2c6c20c824700a2050a293c7030832149c1fd86190bee156c390872909b625ca293c703131a178c5304143883209041dd86b50dda050c00042cd83a61c0c20c82cd16ba0fec30c855b0e421ca458884db8d5a1bb41208142859b0c3426d85450a4e0b3400886948a8b106400d83fb0c32156c390872900821ab43768143048226a445d89e48287050c11642cd8036149c1fe82cc8a4f136c20c855b0efa2c6c4dc8375048202fc23183c489b700f42b8855a859b106414e8a31048f090404489f883bf144431041d3848e106c166830b03a6039c00d83d309b6077c252878d0a3700e401e800f002a26ba26dc41b048a0224185801b094a10f601c803d001e00544c94247859a0c2c0e98247087a20dc19f443d848e074c07382cd00360f4c27681df0a3627ea123c2cd03a610f40e9824708772e1c2e08b5e867f2e2c2a18b5e848f074c07382cd00360f4c4fd81df848e0a7402883a3064e0cec19f843b09de133c26d836d03be01cc1c5451b9bda0f9c0768a7e887b37b43a980ed07f629ea166c2cd087a106c3c68b4489db0c3441b443d859a106c12280890036129401e89ad13da005414e42cd83a62d42099c41b0b1212943758d05026604e4356872107b904ce65d81330949074e276843d0b06074c2f3850f008a0b32276c1d30b82139e29e8b7a887b074c21e830b0a86170443285bf07fa29f2166c5bf07ea16bc117866f059a1e3221ec1d306aa1bf2166c4130dd60b320e9c1d3087a14446a344a981da28da220c1dd00260692003c0070c4110f60e98b450a220a2a1cac7290e1e1d42145c30d1845074e14581d3072a2d8220ac0ed14c90e56186886516a60e541fd8b88872b0f4c0938395058a17f439442c587420f6c1ec846308260a866088372851714440e9828b054215f469486fc85430a8420a83650512371416287290dda08b411e8d7913dd105614483d3082a0fec5968241059208b420986eb190634942934415851211cc6e282c50e521bb41168241165a279c1d68c83064e104c22042a1975e0fec150823314a90a2e18687f505160e8420a8d29064e0cac2e485c7036e14b42b0441587a6049c1ca841507f610f41208b1a887b0e8467482c8882b0a246e282a1058a1ca4376822d048227a411989d285170a2423983d3082a0734634843d0516139a21ec2a1058a281c11989d6882b0a2420a80e70e521bb4116853b0ea910562c68dc4872b01441d184ad048d0d961fe83fb14c1074e0e98b8503a60d945ad830d072a0a246e287290dda08b411e838886cb0a2423983651656090411686eb0e4e230c52f4365861a))))) (q (q (q (ReplayFast.packedGroup 6 0xc40dd832d0db1110600084e8887b0a2c200434b927a005c281850506960ccc36c85130376070429a894c88770de437d443380161432203c407122110962ec874c8803033c20044078a7a2482128c2fb060a0944203804b03cd094617d830504a1106e17d830503cd105627b82fb09fa0bcc147848f00310fde27b82fb09fa0bcc1fb44078322064c17d82f31081094620381e7001213dc27e804b04a1101e17d83051162079a200c4f705f613f417980cd07ed0fe60cb819300121f12128c49104a101ee27b84fd092a01ea1fbc28d0ec10f761998cc287a3160c250435785f60bcc146418786ea330a047c197032a00c203dcde1003101c6038807b030e023c00782b78036245a0c3c071011e01ec0078083030e1432138c8b3116e0ccc49f42518a0613dc0c882fb0a0a0bcc00c820f0519061e17d82f301a20fa40b2c28d0031058e387870b0dda1d1411585fb0b2d0416288844082030cc461f40fd98ee0c7a046c511011903e622784b506050386025804d0929037e16c810b02fd03761868c40818f0d5c24e86ff0e6611da037c04d001d019e1e880c6805300a448a806707fa2352033c0dd11c606340c5818900de019c066810101f21f3c0b287c680eb355c3c54067831a062c11e890300ce08bc11480e111a9019e0148915020a058c481806f0a2622f415b89310316063c3a081a711fa078418389090616003c01c88d501be019c34686a280df240c0b1810501ba238c0c3806f049609440e5851303c6068a037c029122a0adc4988163020a0374471818b031e062411e88fd00ea03e407e8513060e2424185800f02ae01b403787b080eb0adc49888fd005224540b1810501ba238c0c6818b031208f41388513060e055c484807500da0c2c3e38101001d09c60c6818f03121eac01782d904e10ade0b1810501ba238c11e8257120623f446a851301be1a843538bd10dd633020b1c01111aa22f406f86a50e160c5c1bf891e820b24ac0148915020a0ffc46a4105925608f448188d5031a062c64a823301c31bac35380e081bb00a448a823d11aa129c355869f00d70ff406f4029847a240c1ee80dd0052238c46a823312561d040098c4b11fa06ec25386b10daa06ba014c0dd07ba240c187818b031e033c46a82331256004c289800f034e00e40f0802910f222f468680668053037448188d500260c3c067800f00720f74119892b0a26361c0d38c4b031a062c0c7818911e601ac08287b100521f1a082c2b700de058a035c1e10b02033c0c382d9020a078c1f7891f117a0fd403540dd847a037448143dd920608f411780dd91aa06340c5861b01b90e0634f80de8583101c13142bd84de0e0214bc3ff0d7d09ee0fb8da682cb12dc0b242659bfa0eca108c449042108961e1855d1a31031e11280c684c716041f8424788ba17a2108c44f097d0836255844f099e0c0a102c4d10605071613d8534837f0cc465f41358076189a08ac1eb16790316288850c8143031413580c5014204540008135057a2b2c289805304ce2d3a09ac135018a045414f81e9127606ec2bb822f0a2a0e840df8565033e087c67641358b42031408a893b038219bc36b82410142006c0e28981026a259429f8051074604b41248a44838b0c34009800f00a60fdc0dec53915a5045601c80c500360c3408a800f048e136c51a41158072006c1868115001d04d666781b112ba07ac4c04115818a0904050830d0026005409a83fd08d2045209ac95f026a05e619c8ccf1b6e1b5c1ba8d1c822b0ff408a8625130a366c4c14135826a265a08dc3a3049103161aa80c502f210642c885770ab602dc49d872506660ff41318605023505e620c8241014200e41dd86b50cea1bb425380f501ee06bc0d88229045a09941608205012206f42bc8ca309960ccc0bc81c50db61b2a0dec3fd07f60904114822d052e06bc37886010026257c46c81bc820700e414240c581420314081820d01420314081830d042105be6f484b90715040e1d0816f0de20e840df83f90836040c1ee846304c30dcc1b5803906ea098419343f9874202841fc42c5874e0a120b7c3fb058a1c7c3948bdf00020c5c01c816e87f30c3428683f900a6044c52087f514850fe656c857d15ad0316050830d018a0844106c3f90482083451a4211969208441fcc11514690316011824107f20fec062840117d607ac36b829f0e1a1c9c01c875088030284200811513a91006120820d13a903161fc83fb13ee100420d80c519b91006120820d147d0fe612080a106aa0c3420a842517d607ac36b86d50da61acc3938be3045214fc29c82970d3a0fe420d8b7d061a14342be843316e50fe620083f907b110ce186886505162e22212c53f0d2d10561208b7113ee2e042ef88650a1a2e0c33d80c50e5217fa0dfc003081e0e841b9805d037d100607b83dd058213042c9411587fa04521fbc05315a90f9e00a859487c310046b3433f809a1092192c5090b310bfe18680d68533161c14c420b85fe082a003c511000d0b4629e879e859b014c3cd424980a619e211ac011196106fe1b9836f08c60dd412441bd837e06f411a42498e4a330c209832d064908465a88865169d046e60486b100021ca412080ef0e4a327c1ec80f707f20fdc26084770422046a09ac03b13a903be07780a10492028407781350e062d5a124c3310ab2) (q (ReplayFast.packedGroup 6 0x12ac6e1812a851b0aa4146446b88ba17b2003c511000e1432234c04d03c5116e36b86eb0c0110f633583d885f308cc2b58cfa82a30bb417c81fa829305440a482ad1b1510de1bf8d6e8867090c66743c98c82379c6c985750791109623f860702560f342b0441b8672103220ac149030a053a207c04f0a2d103612184248817012c4d7440988261bdc18a407980f2053a203c3750599100638c870d063a357c18943f78a1212241fb83f287f310bc05a43f78a121224029821107e102d628480b507e50fae24383f085c300f4604418185c206021f3c0cd01b90f96320856287c313fc22983290765080617682f904010f5626883b085bf0b7c32543c185e2192a1dac045007a26ba1d5c43303290e6e228812a86af00fc5fe418389aa060a169c3d5097604620c2c2d303090606270818086971ba4383434985ae002a19fcde9085e06541d1839f07da1124132407d80fa341218dc289130d0c2619c8b8c860b0e6c09540df81be060a042c0850ae22da2181c3030cce176a181c66714d1031e25e83b5018d0c061bc8b5880db01b401740638212043c22d806285f701dc28642f58362303c07b41d18dce1c8464b41cf839e074409242f38b061af2163c30b0022006428881dd01f6313415ec34300650ade640846b0e690a961e083cd1bcd0a561cc847f02550a460e08db88017002c17a40f9801603e2108c00b04210a3e00584be841b002c106428d80160af2132c00b04c9001e005800684e7002c1f341df8016077a138c00b0819094600583aa8447002c1f0420580160cfa0f1c00b0635067600582c6832f002c11141958016103a0c9c00b03c50646005862a82f7002c2804165801613d20a3c00b054904ae0058302824b002c14a40b580160cac2688deb07de131418440b18ed61d2c2ec80b10aa2147c28e81bb065a06dc194823d082631ea058c5d90ed61d2c2db85b9082608f419481b7065a352a057c051016902360088c5a80e3002c2558409085a37ac102832a80cb05f4635810900c709cc092405f8cde1bac682405d9ace121c004837280af161c1f540378f461eca005c4070016141427e806307150066009808c8017002c17d830500ca015c01b801902da079c02f40198032101c16688f4806f006420382cd11ea101c01b8051118d00de032803d0032101c0cb8191060a0bcc0ca8bcf06de0e3402e88c902f604a449e80010e360c741968333066222d44a680371a8202ba02ec40700ba002c0388419121501c6203837108c6019401e872480cb22fc2038063809a01c202fc0b1032e06440c980630fca017c3df4063832e06440c9806500c61ec2094c0511b6902c60cb8191032620fc3ec80610f7101fe1998e0080f705b46fb8be08033006415b8414803304a400c807f1272150c488405d82f6231a00cc2fb05e60a3c482807b00320174231800b032e064449c88f50512056c463805102f6242c058866f071a2f8437586c1045a13ac5ec412987f222fc17d82f3051e241400c83e501a2002c180819103260bec18282f3032a24e446d88f5051205543e487e101d62062086c3311c01041e686806880ff06440c9805300fe0522038c01500e1002e00588e481c300ec1bf8cc2818319fc330408f87fa36ea040c4630e49002e005890480ff1224246841480e3065c0c9807f00e20202018c13f0d822f82005c00b1046242c28285030016208c07083490182023c138810d00ba033c0c8819500620422060c00b021a0304209882301c20174009827108810386005810d01c203041f1830f01890386086800b019e0c3c27b8301032213f4179819502520424083843104b2003c070841b0a221b72094c00b021a121c203410d85f60bcc00c828d0322064c00580cf0292014c20340d5861e1432018c4130881002e48b803101aa002c06680770255002e0188191032a041c09482910212172c11e841318fa002c27e810d00ba336a094c191032a041c11e81090826051c01c810d8e4a19bc23186eb033a0062018c0d506320adc094400b81aa0c6408680cd0252043406684150a2606440ca810d019a041c08485c5082608f441280d50632002c47f8031069622d2005c191032a03340838109082608f40a3800b1845043614880d506320434094851302570a4414583f6821b04342768400821b140c06a80770afe0c6427b83010322065409584370bde04342d6823d045e08a4375870d003625344a78cd30d360dd41fc88c0825701dc21e40d5922e006c06a41298a0613dc0c8819519f1035648580d5122e06440ca81070212104c11e812911ae0ff409583d9045e1c7c3948bdf0dda08b4141801902ca0da46624165800613dc27e849104a2144c0d34129847a051c1ab8128828f06440c9814702920a0c329412b832206540838109047a104c63240d591ae245c0c8819501aa03340838109047a104c1fe83d90e521bb4116828302530064231805d0e49036e01c866e81ab23d427e85030816245c0c882fb05e60654095816501aa036c3e78129051a1f4a0b2c4fd0a06102c17d82f307fa11a4231816488d3064c41683db00ba19aa095c2fb060208ec27e850308160ff40c8819310122124095812917e91056148819103260bec1798415051e014c0a3429189ee0a42018c191032a041c084823d04ae104c21a88ff127a004c0cb8195005e) (ReplayFast.packedGroup 6 0x25c0498bd4812319d40008091036107462848cda81eb074407a42cb87fe0b2a0bfcc8d02fe137c195427d84fa368215fc3ff036610a420985d7057e32f21adc1c11a4d0cfe23c812a85bb2c4c3e58b6513e20b7417dc7cd16a90b762a28197032a014c19689b1159e0dfc3bd421983522d94288853d0a7214ec5aa8b6704322db216cc5730a610b5616c8d2085a7268c4d582891379062e221818a8593033c19f407b808201ea0c6c58b03190ab622e83e0819b0ffc17c4065819a019214fc05308150a56242829480ef142c03b428180a6103a129c58707d5003600682fa8427004c10940fb8a2203ea11cc3ad064d08d606883f68463033c1fc401d803a22ba024c0491211083626b84d90ac106661e18566831f19046b9418d8806029a0c5c49b05a506261d38248830311b4344417189b20b520a9c2390249051e129824d024904ee00882308243121c1b5410f80a20652083c70d0e4e14aa079c58507e503c623981991b8903961bc8d9881830c2c02c800e815b119c5e740ab88c20a042f740a794960fec528409f8662344204dc36b041a0caa035c053090213cc27782c880bb1dbc4c0402b80a2078a014c0e502a637940a7402786621024659401d803a012448483290052007403589150056033c02489090216009c195801d005201ac48a802b019e043c187818f03120e34007803901561012015c049121200a400e818d031e0624471805d11fa0ca419581b7037200ac01687ab09be02b424b405d80ba2314481801d009224240c6818f0312090407886af0d62306c36a8743124a111c195890f071a010c04d405d8092242400e832b0092242400e8c83124a0e8c2a0890e803b0124484806b122a10bc4718413031a062400e88af00ba03cc358809f01a212fa04fc049121201ac48a842b084623cc01e8041008a22f4462890f033a36da02ec049121201ac48a842f0276238a00ec049121201ac48a842f11c6104c1ef8049121201ac48a842f11c6005c2158423082606340c5818f031203cc35786ab183619fc00f801d065a06ec02e80c1013e231412883a3073a243c01f8045117a23cc068847d02c2048410780a70f51027e0248909031e062401d8043013e22f448781e9032e06d449281eb11f903060248327121101760248c5d1211012606088f300920174457833300d624542548361071a1302060c18d00920174457818f0666007c33f8711007a011445e890f028e0e342ee405d809200e4035891500ba0e34060800501a2033c15688f3117a010402288c5121e0b742408372818301741c6804900d6245408388f3098201ac48a830f007e010c060410780d62454187803d0082030645e88bb11890176009805d009200e40358915061e003a02ec05d11fa00a4024806b122a06340c78189000a034406782ad11e6238c48188bd008209044628c790186104c20e87ad0f7624c40b881810ba5017601484c712360cc418e87110d3e2f7c46a861f1a2208bc3a0892a8093012402e84951189017606088af00ba0cc448d832d020e22f40ee823480bb19945e9831d00930304457802900ba243c08388bd00d624541c68391071e23144928d79009223f40f4835b019e238c14f890286b701ac48a830f1175017608388bd031a063c0c48381124a0174471836d115e0ccc00f86831836051c1c683a7013623120a3c18d031e0ccc00f86810e1201346bf836e80bb0d6c1c08925020e22f41cc804d00d62454187818d03120f7c604841d0d6224c40788585047a0bec2e885d500ba0fbc22c8449028d0d6e209835b07be238a1adc41306da0d6c457413b88260f7a02ec06b122a1cdc02e813b11e503060c6818f066603021c0c539123d0db60358915020e22f4067804d061e3112083c18b031e06241d488c5020e104c1c088f3181219845ec86c30d160e3409e806908c60dd41bc890f00a20db21efc18d031212f21c0c38107ea0f7a1c0c06b122a034468b89370996098c49588d508060e02083c06b122a0f7c1fa810711e6034468b83ed099624da083c3df07ea240c0c5818f09a2041c48744cb80d624542448543121d0f7e1c088d48753136c24a838d07520fd4265890f00d624540c5818f07be13541b544db8996243c26d88f3092a0e34035891500ba04ee49b813b120512560c781890929136e1d483f50996136c48744e184220fca26dc06b122a062c0c78d3709ab0dd4034868f062d0ea6265890f00d6245426a80d109120fb42098737071a0ea226ac8f31206134603589150316063c09d8661126e1a2c6c4865e8997062c0c7818906f20e44034869101350306060801e89831cdc487413b83160624144813a880b1254462438187021982156c06b122a0c3c01c803d001e03444794169869630ec15681688753063c0c4809b0e2a0c8203bc077001d0c161d4830486b706340c78333080a007a035c8d507fa01ac352870b062e302401c837500d61a7c38f83fd07b60d6c2318371121d12fe009830b001e00e460444bd8cca1ab4079410786f2041a255cd7703cd12a60c6818f003e198c2ee44a792f214f44bf43498a1206dc0d281b50692068a16dc1f7180e0b6c0dc414b8bb21074122814a894b0cc467740d58b0e0352250c4ff1859127601d80b9092b170c3324031807a00c2248c16b0826043a247c3f308ef0fbc1958deb09a2))) (q (ReplayFast.packedGroup 6 0xf2c4da43d58a7a2dba1d8c2450111012e68b804b0821015e1958deb07620f542518056884f161418582170a190c0e2a18b4284df1614611830301060fba07dc1df002a0e240e681b505ae096c17b826f029a22a2033c0fb0616004c033800e884b14f454b409b8016026a1ebc03f087505d61eb81748607160c18142c9859230e2038c58500e10ab627882ac881f011435c4093861e024a1f2c083098905862c08161091e0cee211833a873708cc64e43618512017a1aeca33167e10ec4d542c1858214fc55f8991194229ca160cabd131e3284536416181a211f4160404b80960344277816108fa105207ac71717a61ac407a410b886224bc08583f50c6d05a624581691a2d0d2e1728b34831b01645a34137808e2d62045cdcf026e022a053c0a7031a0ff45d1433b88560cea0b4c34b096e05a2188c36106ba3672128cb33027626aa0c8c311032209420b8c60902e2183a179c3650efd0bbe2bf839a838700ec4d741998b0619043c382f2830714f459d40638b0e070c217848307de037c0318df505de060a08ec587038610bc241811d093d02ee320819907c901c605d842d068201c41f742f38c82160c179860b095e18c21dcc23d092106061dc818086af0de41fe83568817020c04d41959b621982015c195005502fe11e80be88132b740058ae487070fec5fe428f850a0ccc2b740bf809a0c3461181b30852114c14a80bf07060a3a202cd5f1c010ffe199840085d70bac291406f8022006c0374399873216721fcc539136d0fde1218c9c879304a41d383c881a70ff406943eb89b2336a1c2cd6704a6104c1fa838482430e341ba812087c30fd4363411d884e047406f43df807a01044c943518082189a0c3c2430269026e1298d670b0e121c04d412f968e002c5b3409b825e02ec0c384b50c1e026c304434381060d42191c58707990896000871b0cc22f7c0df41d583aa359419183431b92143c1128532826708e430a813318d10ea602183dc867704ac19d8250849f19bc2d14175886a03640ba81ab049e0ea21ebc43501b214940d5436387f60b92128c25106510b961728bfd06c633421e7c53d15a50f3621781c3019e11da1e5c37917f90f061ff82330c250ef608581bb07790b1e01c8000857b105c19a8d6b195d02961218c9d0cde08bc36b86551895019e00981dd1b920b1c67082bd014a019a1d5c5530a41057e199815e8743100c17c41ad82b231b40d6425184a20c9a1cdc50f1a510db61858047001d0cfe20983f502010c4623d82c0860b04ac1828454860719040d5845905610b7e267839a85bb1c8c5a9425188460942108c713035d037e06f810881e716141f8821101e50ace59d872d15a50ac62e685f10ba9088600181de81970a24115407393de07ac588402584420f2c0398025019509861308b32854b341c150c2b103cd09a63758c9484c31b7c5654205802a01ba097c4ef09e613c426784d7040a04ba0c3ccdb02e2332a04dc09b030d065e234819581060bfa0c3c42d02e1043e0898a2c8103257401d895a8017043c1d0800b0136111c1e984ad064e0cb401c8081030e0daa087c05303290206209808081370e84130800b032a014c04d8447099e124c27d83a1064e01341508197021e04cc10c85111b260f0467641338a5a04ca10cc1a31aee0aca087c19700160654029809b088e133c24984fb07420c9c02682a1021e0c3410c850d0b8e159c6c9852d03be0db40d141978136111c1d0830d0ac2065c2e3850d0433086416e420d96ca14ec5b641fb835a30bc1dd419780160e842b28561041a0b7a04dc197032a0e8460883270846026c04a41978742098204dc4f300160e841e383cd06de15942b08c11085a0b7a04ac481067d002e1868767001609a40cb809504a6021408783a10492111c193845119aa04bc23f836b06ea104c19683110efa026c387412f82560e2c267836a80170e84193844708a209a40058253183a0482005c3a1064e002c3978447082604bc193832d054a07ec042877c854b2dac189870b17e230946098a7a83f70c4c38486ef16c605463b2873f0bb216dc28e86330ad21582097c3a1064e111c2288413065a065c1ba836b08c6121423f812b079a0a942b08633025e26cc4da81fb138e05444e441fb83f6348c4e841fb82a226e2097c37f025d05462db85d90ec61cec2a3851c825f0c0c18a87090e161d945f883d717862f042db8bc480170e841d5812f00160daa097c3a1064e111c22884850849002e1d08327032e043c1e38c2900161adc159821302a1002e00582a1034d002e1d583a1064e0a840878d070af615942b086450c0e002c0fd836b0346072c6c0400b801604ba1e1c9f10142277a04dc09b13e10eee0e08520813737b456740958742335404a809a8543000c0ca420d8742083426982a0856705340f3821f0ac909ce041800500120494159827284eb071c0e4851302a609ca0b9c17304ea11ac194406180c20b4a1d4c5251af502d604180b482a305442b243218106142c621421781060c820bac0831aea05d42fc40a3800600d401780a3042e0f3a1cec543135d0e3e02980d103c50e0620b83ba86db05440a64321885a02d217ac043072201fa0d8c01100dd025e0298394812b12cc1c540938a2630f2037c30d00dd024604882f501ee31e4358809518110246048871b0642) (q (ReplayFast.packedGroup 6 0x91c06a8083075a320c209832d00160c2c672838701d631ec2ec8763111a222c39d83590a3a151c5ac40eb96ba14f437940e78016037e2d78b108193025405ec183166902de04a803680e700d40998073167a01cc54c809500e602dc0648b5b17062e0412280bd007e35244db40c9812a2d6c56a8b831702011412280bd8ef2327205bc0b7012a01cc5c180ab16b62b5402280bd06c22e1205ec0350322011c5bc40b7806a008c03980350f862d6c29e8b78816b14fc5a140ab81a2058401a4073812a01ca04dc425152102560118034811310c45af40738a9e00da038c0130c6a072c051800e80bf0cb419e831507ea05ea01ac05f006a002c4fb805f0a7e026c01a405f80e6017c03880ab006a0224005807a8113122402982c880e7017c03880730b0a0f3401a800b012901ce0388073006a002c5a1853f167901ce01a8071001601cc5c1853f171501ce0448035019e0814038804100e6002c05a8453006a002c3b840b5824e0a241698b1f030e2e12044c071024e0a4c01a800b00e6017c12e8a8d03fe2a2454e8a99153e090c0f5828910fd01ce02f8035011202ac21780cf00e502ae0558a8080e708c41b382231bd630e429482131a6e01ca044c07100be00d40058089019e0252044c12700e2017c01a800b0112025654c853f153d02262178231044637ac61c8529042601ce0ef8353073e037a02fc42701ce02ac0398ad900e2017c0398b41008200d4005866f0dae2c7405b8743179901ce01a800b00e2039c055807300f72b6c29f8ad480e7017c07380ab00e200d400580410cde1b5c0398b0d022a32e2039c24502e20d4458f40618026037202fc0e70156017c56c805f00c2011c5be406181ce01b401a8071015603ec10280610652367c1958457071a0fb4231807a80c3039c07d806d015600d403882050826018202fc0e7015601c401a800b00da133432480fb07a6017c03983291b3e0cac6f5832d09f20ab41c6862901ce01b40bf829302da10ec6f686690e1e07a40dc83b704b60bb40b3808900f6118c36785b310c204c43f84089800a0024695821c80e7017c04183d3012a18a202fc0e700da00d403880ab01f60c6410280730652367c195832d08ae0e341f6846300f602c405a805f05a60384159407b82da056c03d82d3093a055418d896080e700d410284130112025403940b595c614e4204407381ce02ac0588035001601c403680fb012601cc56440b18076268a039c24501ce2b5c00080730581025620980e700da00d407d843b071a0c9c6c183c71a520f8c1b540898846104c01a820501ce01b400580710156133407d85090a2601840588397012a04ac1f8844900722b5c56480e7048a022416083390dc102c6005832704e20cb401c8ad7011228944b38ae1080615b2044c0e7048a199405e82c080c301040b6843b1bda02245f0838d0e1e08f460d86c1064e360c0dc832d078e07a4189836b0132118c0ad8061027902ae01a800b01a2014c10b4071806a305c17f803500160f4c2054035806a1152031ca3704662d72025c28908a500d615b80350a22035201ac04b006a018c2c283cd1521018e0318458806b018c01a804b16be10b42c280ab172a2e5c023807107de29244c483f50c4902ae09b82410b0a10b4038845080c70adc01a804b182e0c8c0318aa115622aac1d08a1880c7012c01b8c1701aa020c2c3803500c602d41f2841308560c1427d847b02f603e4304860f0c660a0c03e8b3480c72d5c59a8b5d083625e202bc003014900d601a804b084e2d7a01ac0350096015c588806300962a4421780cf046230e41948deb0f32084c1c6835309f2115c22f874702121d740b58979093a26ba031c5b10126012c073806d166a324c025806308260cac6cf83291bd60e3422e845f01922d5c5ae897916c217640b88acd1a9226bc05c849d01d61eba031c3b1159a35245ab824500c501ce3b68c7a80c72d744d78c7b0eca07f202bc04b01aa020c1918587091e104c59a8a910762111a01ac03500961ce201ac46b006a10bc0678d09023a018a01ac46b0096015c01a8a8a80af012c02b8aaf0a722ab201ac46b0b62012c5958b2704ba2c8459682450bb200d468481ff00e636cc440403580962c9c59685d90b622b34020816d006a25cc2b68403145d00d6009817f10a202ac12385eb03b200d202bc04b00ae104c0588447959a345c6a483f5088d02c602083b10cde2e645ca80b1173501b6009806c88d7161c2898d2888cf084c5884367819e0cac11183670ee5026e005809b13f90d4656d83511709097e1cb825e88b3012c5af4455809627ba229c66d17c911461f783f512f20abc5ab4217891234dc39b8de9073e085a132c53f13f9088e0028003085e37ac2948c39073e0b2424480df0129085e20a84b904ca04ac21183ec82e301041b040b780820a2405b409b890e161c1e9830b1a52085c041822304a605c42cd809a888f26bc3c48b5888770224644866884fb19d4338406d80da10ea0abc24302ad01b610981cb0c6a0d0c0db82d704b6354413e806c8877072c105863511d206da21ac93b037606941178576886314f45be44298a82150c5c24139807e010c4c940df88be037a025c13900960c2c10b80d6809704e42838183182e035429e80b506462a5c209804300962df41228089079d012e68b804b07ea) (ReplayFast.packedGroup 6 0x6c5c483fb053a26f44fe878916fd08e60008026839f073c59941678826059a115cb3904562d02118c0f90016107a073c0e70c4507d65ab81f5135d08b617d800b0fa108ae2888c22832314444f98b6f13660644378422393be0104540421d8cb6277a10bc1930345083e5ba898513f60d6c5c142038cc230245ef8bf10a5607fe5c3867b030e27e20d9c583035d03a6074818e82070fec198863b07261c3c1c681030001063e2c1818e835f0cc432081af047a06cc2e784130bae329465941af835e1b6436884130e760baa0fac2250cee0dfc5ac41f180362a4a0f5cb4f13da2d2c0c889ac83b319042c180bb0ace12841d784d7056107564da853d135d073e4f68b51135a090c0e741998c82160c66c8199034d01b6036838083a32d7c5ae8b5507f60c1a0e7c03b00e9070e1c681bb043106f669f8dc516c106e61da840f159904e609c81c313dd067659a800b1679059e187826e816302c40b340c1806a0302075c05301d502c602080b08217033c08541958d8a009a0c8c3fb0f11060e19a840c821b0e44086409184861074048404b8082012a0bfcded004d05ee199898482eb2a7c29d8a9682e32df429c8b82808b01144bc416f80761bea0a7c6410b0e053c1f840278e1e1c6c013416d84660b2a0b5c04d052a0dc41b983a5033905a60208ace82cf0f7c4f04165968614ec59d4161971614ec5be408f882e058429d8333011e28f20b0c4170666023c522415b937a14ec4da4151937a14fc4db414f87a212d40e8414986661cdc69b838d06ea18720a3c03b0245051606a8b4282832fec69d413f9bda1c3a09ec475027d016e3618be300b504ee2c084e104c5016e5f8813a80430ce4342870d0042016c6c2413b851211cc6e5822d0772050209bc03b01720652098c48d059a014c0b7814e825700ec4d8412985162d12061c035169e02b45b9402581860092059cc4f0165049e1fc89b482470ccc20283dc823b25fc29c898081fb2dec29c867a81f706f456a40c383f235e405783a71a7205146b182d4804b009414e40118186004401740f781fa0ba2059c69916f1009602883a703f204a40598025036903d66f6827880bf017c10140f3851218b42d140f1861e033c62b40eb81a2122407940e5883a0ec204ac03b012901ae24483f107e6113c21f84d700d5036618781688153014c166848d0291027612b83bd0c19026612482cd071a0dd46ce409581720274332408d848212c420c80f480fb359c19f825280e70ff41c98315071a1c3c163811280e306b43a583aa80bf34546424059866a110202ac16b013101162a18986805b00b459a802d00e6150c5a18c1706c62cfa016c02d008a00d402c80130616003c01c803516aa19845ef8c0917e20c2c2958b5d014a366c5af404580aa00b45668045009f00d402c404580260c2c046800f009e2c444d789ef012a0cb40708b58805b017c01685430089017e01a8757005b00d402c802d0616004c007805f00fa14f4140830b006a0164009800f011a00e417283fb0de626d403a82430ece14342c18b8680bf01541e7402d8b5e084c03e80a90b5e0d04041802d01b204ec0f881f500be0bdc185812300e103660418055061614f41e7808d027226d41bc83830de502a603e853d162e14f4041805506160f3c04689b506f2075401a86f30b1621a42098329048e1bcc1fd858b05ce2df45b783870bb2229a04ac095064d00b606c860d04ae00b46ba4095802618d40e580a880ab015404a8b3480eb01d467a8c9c816f0ff414480f081570ff45f44095816e039404a8055015603dc5ae80eb1a8e28dc14b8b6081ef0c2c60b8b610fea2d7c2d5827681df324411540eb812a01545af8243078228da072c0b700aa119a05bc055012a0a8c1fd87531bda00dc28b823919060cb42098dbc8157019c5ab409580aa00d45aa405580aa0254055847100360c2c18c83030ece09440728b3e815701cc04ac055006a01f4168823919060cb4209874f0e3e2f7c02c853d027636344da405580aa060a036c6ed065d015603e805505a203bc185853d1b360adc1858c2302ea2a5a02ac07d00aa16bc29e82b7182e2df40338b6f09ce033460f4055839606dc03e805504960934036405588e218d40e581b705ae08f410985130642049c01a8055032632ac1178229010a2fca03ec0350f9901ce01a8b36808b05745224035806a0114039807d085e320c04a873880fb00d40228073085e320c214407386460116213804480bf051c0e781b6808f2d7c01f89ba808b011402f8047012a0c0c59a4047812a00d41858b351676011c6728191135600fc1ae404580fa2a7403e807300be00d405b8c83067610ac2098239065a335404a849904822d7c5be804706ee1d6c6618709008a00fc3568ad9137603dc23e816b041d01f604a809b00e602dc02f8095056e00d4641833b082633541d684990b0e03540b2808300fa05ec1418cc880e701cc58e80731512017c03980951622144406a8b1f01d62b1c0558d49163626a41eb8a2c81d701141b040c9982e0ada02fc05f0191039e00580bc80fb090403e8c8f0da502263178a9080bf01cc05b825d00be002c15b405f806a320c2098239065a0eb406a8083182e039c0448a9b153a2a5420d815112c61c2402f4089801603ec075808881f7002c07cc3d516ad03ae12080350472)))) (q (q (ReplayFast.packedGroup 6 0x2d8a032c0830a161fea019c331050900be002801303ba35dc08280190352035402b802103b620dc18682a1005e317c0a6821905e2087c16c84610066047c1c682590ac60cb41a28643069e0c741d78c6b0e3606e4000405d866201ca02dc1b90ffe04e2010c02100af006415281048043004c0ee80190bce35dc16c81e6800b0014289851100ae00844ad897512be260c4bf897d08060be429e8789130a25e44ae83c90239008601080e70042015c0028511061228cc4d58b33017a0174025c073166d008600285110a26012c01a8085004226d429c89b700160752010c035063208b411881c1067215b40ac82af035a04dc010870b0482090c11f874b17e20eec29183db07b208242a98445097610840f686e30e61012e02b80050a22144c284804b135a265c4dc89b308060a440e08127035e26ea025c00500ae14441a685130106016c199806506fe330c01c807103c6012a038c333198600e4173808511460e1c147808c80cb144428486f3147a2dbc2018183038216940d68b7d035e155c5bc405b96962d245a781c10672106c2da813716a22d142cf83c913d9015e0b28057028e0ada02bc0050a22015c0ad80830a120b7415b82350c9a065412b40578a26020c15b808505ba0834040805a800b015c4ba807900ae00144bb803512f6257c4ad84a700160a2c4c0898500be090c09a895c80bf01440964057800a01e402b8a3313562ccc01a8b3707fa017c1aa819d00ca2ce40e0833903de01fc0384065801600d459b802305de27ac59f803b022a025437d85a9071a019202fc03500be2cda02bc079000a046401a80ed00160a2c02b8997136226dc4dd83fd00461d4c13e899280af0a2c01a80f70252015c01c803b01120aec090408980160ff40898395074619d44f98433041d015e33786d702de07bc02b8b7501122dca0b7ca3b0866290a02bc00107fa07bc1ca805716e904a601a8b6b02762d8c121817881ef0a2c01a85f3004634a41778129027605bc01d80f713f60226121808882df002c101413b825e2dac0c389f082530a2c00585f3004634a417781fe81db00d40768997136205744d740ed9a8e04a409d803f008e28dc12183fd055e2d5c07686ed19f60bbc031413b825204ec27183fd03de0f2c5ab413b800200d4177813a825300d41164119935a28d42da8b45061a04645a8824302522d1c1fe82af1692022441b8b4e811308cc64a8c9d01121baa094c243061a26b41c78acb007a18b41fb86d70466333c5a78837169104662da812880f3001403c89ad137a0e74005815080f301e40028119006a1bf208cc079000a0464000872902de1d5c076804882df2d1c51a8b530c9e2d1208cc03f016b31fc5b04079800a02d401a8b33146a046433786d70dd609c45a8824307ee342c5f28c95045e06ec1418261169e06940d080d100a6122403c8262823300d401d803d13da2b2c24480af0d9902d61aa8119016a067208cc119012f000404b8147801602ca09dc0850ea5025e5a38a3516a602dc1fe80971595046601d80390232153c29f82650d9a1d7c0968a44823304bc09081190226002c1d183c4824328d40058a3e82332d1c4f687810d99022601d808901ef28d401189d481131c3401d8089062e0c4c1fe832d168e086c4f8408986fe2d2c2978b6480ff07040104045815a00240ca4005800a0354022405d871e2b2401e807f02420f72025c03f027206e451b80d91a1202245484005800a0ada024ca450a8628da002c045000a26f44d5895b0292268c16982711376012c5f289930dd601441ff4005808a00144ba895f00ba09c44c2804901a2014c2448d37015e04ec1ba895d02de260a024c9650c5a0c6c1374005808a05940248009000a0344067812307fe00f422d8a8080930ccc18c804907a603dc000866f00fe0f7422081230e1e1b5c375837b06fa104c2618003062a116c67983f5088604641f78585126503de0a4803d0c990226120841301ed0116022801b0112051c022801b0119051e022801b041902265aa89b112f600fc1998088811b26c44bd809906662b3c01e808880bf28cc4d5835716690116022805f136225ec1998089062200f45aa8099159d0226661837f16c9017e022805f146625d41fe833300e60d2a02fc05f12be0ff41728979061a308c4c2841701a600e421e405f866602241fe8073011a328c172839305fa104c548838d0272017c0dc4089932e051c51184e30142022450a4147807a330c1bf8a3c8113014c054817d028d0196231837506d50116106816500ca016c0dc804500020f7403f872906b206f451b405b81420a044cb8a23148a2854170803d00b5019614983fd0102011419985190b4a328c17e8089071a104c09c805f80ca13fc02f408180a609dc04042938f0a2912142c3fd05f90a060398333130e0a044ad41bd87fa230c0de8acd08de2b6a079c9b116da2cdc0798ace850302dc4b24279932e288c0798a4484ef0a141c683a70b4a0172040c147010225ec4f8812b024502061fe8080828f265c4af814713a902061ca828500020e342d28080848f0cc412341a3814205d2017c1a31aee317c0174271861e0a9a137c6eb17c9097618785850189095e5b7853b16ed06760ce8b3284a3261c29d897e849b2e2429d8b7a848b0914059853b00162dec5b781031695091e199897c848b) (q (ReplayFast.packedGroup 6 0x2702021c0110a26150c0a28b36805f00f46868bdc805308cc00d8403062e366438784630d521bb40144011808600bc00e8011009f013c102402f8022010c0178031802a01341b68b3a805f2cfc0088035166e010c002801300360a7403089eb0c062b22008c011008628cc51a801d009a00bc51c8085003606c4147895e805f28f40cb853b148900460218057003a00c400885a10fa2006c03981b106660472008c0310086015c00e802f009a121c0f18299179e37a41b980cf09ba0dd41c683b300c62d3c6ce89830022030a031c083003a005420183170b1e1c3422d40318086015c00e802f032e00c45b4805b80360812018c04300ae007401781970a9e01341198031025e099c3768cfb192a02fc5a84031808600740cb8085009a00c41a18043032e02140b5830d184601bc00a8b6b05f2055c5b181e5020a07741a381c5047500c600e804d061a00c42c180c50732091c2b740318062034c0bd8072806325ec5b583ff048609a2017c0b300ae010c00e802f05ba0834039801b066606c4128402f849a015c021801d002a08cc16e802f00620974008816105360fdc048804102ea0f9c32640318806013412b82f902c20d0c138402f80ae100c021801d04660b74026805b04ba05841218c950dd61b94386873d062e00c42a4802e80b7100c119824704ae100468883930dae1d2c0b1838d03f6261a02bcb33167e010c1868063166e015c02680d302ca040c11540579666018c59b805b00862cfc08180571671018e021806302ca161c006846880c7010c18689ab02ca161c1c78ac9008a031459c405b80862cfc0028975009a2cec201853b0b4a2d0c1c6836f06e60dd423184871b322cda021c04316ba28dc2018b3500c602d40388b55006e016c2888b57019a2d7c15f823d0452319437284130e7a112c0d5405b80862cd40318a3700e22d5401b82e716ba100c05a805b002a01d40e88b5f0c7a33ec08386ea80eb308c0cc85830c821e941418d0701de0a343c7407180862cd45ae8a37080602d401a8b45006e01c42888b5705f204040b38b5e80e3010c06a80b480bf0c3c02f404380860214033c2e505f5010e01a807100ce144431e851701f2010c086407180b60194033c0d5056d0046032801503ba04146bb811700210196285808319c9017e0678ce480b7007405e4053930a2df421b89ba809304bc5b18a3916d22b3c4f8813f013d011e00a82168067153c005812112ee2d241fe82ae806325fc2268b4a805f100c2cb4027802607742558018803b001400e8083004e00d401680230016018411682c303a619f407d4027803a144428980830a1200140098027053a00bc11a80b1006200cc24382531ace104c2088bd90cba050a019c2570c9a05fc14d4031946a26b45a78b4b13da100c3c4402f8026020c14e8513010a00bc018803300021c3c02380491361011e2898085008e012618a83310321011e56786c716c900ce0f58b4680630a741f38081049202a409884df030900be01783e700f1009e00e8511010614240028013004e016c31e823901f1009e0138065027200cc31e40278c7a06e4019401d804e0014016800b006a0c2c009801d132e26c44db804f07fa0a740078061132600e44d1862701ea090c4de8d47137500760138005005a002c01a80670632005c00e8013008e0a2c018802f00920b0c02f83fd086a0004394870f07b60f6425d805300ea090c5ba893315b22ff418a833708ca0602029c9fb13e6090c1e080a513f101260c6829d027500c601a801307ce046c01880790869011e0138005005a002c01a830b0632004c038800f0072025a018c035002601841f381f0804f009c0238005009201fc06a830d002600c4058829d00a602bc1f4850c80a701ec01e81508063005c00e8013086a0004337871b0e1e1b5c3758cf300a609c45c58b7515b2290c4dd893305120cc46698cb300620bf41bd818a80a7041412e822f00a501fe0028013005e19bc36b86eb19e601fc1868013005e3024352808905162dac5ba805d148502260828c23045e2dac56c8a43015626ea03fc013005e19bc36b86eb19e60004394830d00fe08bc082820d048a1fd40b0407f98121a94127827901e60b4c1fe83db17d2181456d4049804e011c0028013135a2b2c01e8435151e01245a380f104e2073a024cacb135a28d41868013003602dc14e8b531846073a017c0b1053a006c4d8803d159d009e0028013008e06e421a809b008e001431e802f061e004c06781b90cde1b5c3758cf30002009c06b807e805f011c0dc863d00021ca40198049005e00da024c757037a0122010c1dd00320084045407f837219bc36b80130dd633cc60486c300fe08bc113810515a228ec4d98b77027a2d5a03fcc090d4a19bc3758c9d04f208f4085805395b2032c5c54047800a004c02383e700a60e3c07587ff05ba05d414d809102c1014e00983e700a602041668249091a0efc1c584ef097201fc03c84150cde116c0f8407f87ce0a740c4807f03e102060d1820c80ff02843e84079843a0f0c050812a80e3006c3af4047808e04e415b80370c7a0004017871b0e1e03e40df81f4804f0894013858516bd011e00280130ffe0adc01b84e30c7a0bec017803307fa0c1c07c8047066206cc0e18392806700040388a3716ae00cc5aa40718e1e1c6c0df8a3b02ba) (ReplayFast.packedGroup 6 0x2c7200ac01313ca066c070826d024500360078009019e0e140094009801e0c3400a8587090e0024006841e80130024007400d81aa00343b3814f003100560078013061a1d9c00a8a9516c617dc5b94015802a00842c784190fa1008600a8013066a003c1868767000a00845448a9b1526009404c802d84460502010c413001e0c343b380050026106420e8b1316d600942c1864113e20ac427c84ff0132336c6c9816906d2048a00ac013066a003c1868767000a32bc5e9801500422c4c59b8a9316d200940a589f116d607f4145864113620a1c026848d02d2048a010c00f002632bc38b8bf1061a1d9c0108c1315350086135800e802b003c2c7826b0fa1003e00a8037001e145c63481cd01f2008415b8037002a003c28b81f918d20734603864116be18cc00981330c7a35e411e8335005a0bec20b8cef18e616f2016c2b7006e0054007851703f231a40e68c070c82010c2648021026618f42c3805f01b2033c0ea81951599008601b8015001e145c099863d18d214f401089b5007e073411280f8804314f401b8015001e145c099863d18d206ec0fc82b70026010c0e680650066301c07c80d516f6190417d82bd16f9005600280de801f0adc010802d017a003c31e8c17135e005414f8acd008a2d7200ac01501810116007863d017a00d4116816d09c5010e0fb8ceb05b5003e18c8087004200b401b82b7135e003c2c1800709ca00cc0ec81f30086072407440438b06001c27280330cb219042c18015031e064c0cf828d19b100ce00a8513193209d4023400f804200b44d780bd006e004c5af8033039a2d5c0078a9100622d7416d8274801f004c0168087004226bc01981cd16ae0cd40e381c903762d7c00a8037002e09ec13a827316ba0af467f82fb0e960c3c06d800e80672d7c00a80bd006e004c0ef81b705b62d5c11e80330496064c023819f00ee08bc01c8c9c80672a4412d803119322d72018c335029500b6009802d05ea18f2010c013004214f4180802d075218f2016c53d056e00d41168c1706c62dea010c2b70076008431e8035045a305c179402180760004009833300422b3415b85f30e361ca438785dd063e10dc1898315082625244a384431a12031c17d88c309c50086009803b1bda1c3c010802d0c7a0f7421b8300805b0adc01a822d182e0d943a940218a7a004c01d86610d1602e4180806902aa307a009c005004200b401880b3001600cc00981cb02ee084c0db8083064208f40d880dd0072056c0b2825700860acc3da40438a760dfc33b8b5280670944018c02d008600c44bf897b01aa161c243838f032e020c1f8896507c2256a018c3d3005a00cc005804312ee0c340108767010a00c46d7879312c6261413f828a806300b418680310ece0f4c04280430e3e1ca45ef895d1bda0c5c2038964808700b41868021006200cc3b3800b0a9e004c0e58177042618d46498349036e0b6c0418321047a081406e80390416028c092811101fe359c0218cab05720aac3078463010a37e40244043845e0aa415a860f08c619b41148b37014e0f6c38f869f17be038c18a8a4706622932019c021006200b4186811d0026072c1a4803306421432019c623039600e40268635036e08040a6823d195608bc64e4031805a0084012811d00a20c84109402d804200c429e84a7005a18f405e80130396084c3798077036e00e411e839b183d00c601084a7005a18f400981cb04260a8c03b81b7007208f405e839b09c50026056800900f9008629b897101be002c587802113ca00c4041801b0abe2c4c0688271161a2b1c0728b1c806300c4589800b161e00844f2830d006606c44d44033962e14ec58f80e10f120cc41fd8b15106e2c6a018cb170a762c7c1c7825308d22b1c1fa86c71351008605783a700422c4c243802f8eea2c7a010c051021d007620b8c03094900662438587006a0fcc129844f087e13bc1f5401187f60144162400580220014021804f008600140188011803200440218005009a00541868513003a0084013802f00da1c8c41b8b52805f20dc106402790ca20dc0b0401d906e059200cc01d003208c45a440198022010c002801d167200645ba804d002a144c036809316c500760218005003a013c073401d8022010c18687670042007400c80110086001400a851301660584106824300360d7c0d880328043024c008401d808600140268a3302ca2ccc19880ad00950066021854d0021001600e8a33003a039c0108043061a0044289850d000a004c00c81dd020a009c10f8d7706490086599804300422cdc02e8b38804301140088043000a00640f085130042004c2c0805713562cec0178ac880af0f9c068806a808b010c0b2838f002216045998b39135601145644043808628dc60f804380860324008404380c22d14031806700ae018402180150022144c5aa8b5f07fa0c1a031c063006d019e0308b3480c701845a280110a26010c2be801500ce076c03185e705e2191c2e785cd047a0b3c12a82d708260adc06a82070176159c21c82df071a373c0dd821080cf004428980430afa018400a8b57056e03540d78b5503760ff42ac8237008e0404548825505c5018e00a81db0a26064c02381a703ae054a030c0570a7a2d941fe806680af004415b851301a9010e00e8042805f0dfc0174043966a0074021853d06ae))) (q (q (ReplayFast.packedGroup 4 0x17cc00f84ed0036000c07e80068037161c0034003801e02cc00d85a10fa2001c2c18171082e077c001821480370bbc12f8389039a33ac00385111a32160c0b985308013003c18680130012003400e841f0b4200d411680230ece074c19c801b040a049c01d80e10f39007e0028536803b003c004800d061a004c0058b4b0ece2d3c00c800b169e0014587802513da2d242a78339028204bc0cb80e1135900660058005161e00944f6854f00720104565838f059a2d1c1ba8b3300520482006c00f0166002c16e40098012095c0068015800a00ba006c01502ea00341068093049a004c00c81610062059200cc00f04e203ac2c280830c9a08140ca815a802b0034106800f0166009414d8013066a033c102815b007602e40fe8059026e1a0434984130376007c0da811103d20154084400d80260cd400780b3004a016c0ad829b007616440ba8059026e105c0dd860d02c100260078005001a002420f8b1516de2d8c01289f3002a016c4d94015802600ec000870f086d002600680090026003c1868335002a026400b85a70fa200943b38048802f003c00d8205002e003c058802501f600f409340178036004c00b84410002199420984170e1e1a0404e8052802b003c0028b170a722c640068b1300260cd404c8ac7002a02bc1e48463003a) (ReplayFast.packedGroup 3 0x66c0a0400d80260ccc000800f000e00140cb8b1701c226a2003c01500030024001800f0026009400380010b0e003414d81490c9a010411081228003003c00180250a9e004c00e8001025e2d944f88099066605a409180e1009a26c2000c003001e009400e801b0016005c5a589ed07f61e244d6804d04ce006400040178026007400d800f0006009404c83330bee005c016401d8036004c006820d003a057c0b0401d8026003400481cd0c1a17dc0ba401b8012003c001830d0026006c006820d049a023c013401b804a001c005830d002620dc2c18b69169e27e45c3841701320ccc220804115ad000e004800f0166)) (q (ReplayFast.packedGroup 1 0x3c186800d000e001441b802b16360044589400d802a00340094015800200144f2401380020024007801500260ccc1868005106e026458d8ac71626) (ReplayFast.packedGroup 0 0x78003001600040038005161d001e00080090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23369 : (runProg 6 (evenMask 217) (s23369,get4 s23369 0) p23369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h53 h57 h67 h74 h82 h85 h89 h98 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s23369 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z5103,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R Z1198 u85 85),(R (R Z7123 u89 89) u118 118),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u34 Z2151 34),(R u53 Z3120 53)⟩,⟨⟨Z295,Z5529,Z295,Z295⟩,⟨(R u96 Z1458 96),(R (R Z7295 u21 21) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2332,Z3352⟩,⟨⟨Z550,Z6446,Z550,Z550⟩,⟨(R u96 Z1653 96),(R Z7480 u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2482 112),Z3618⟩,⟨⟨Z773,(R (R Z6825 u21 21) u85 85),Z773,Z773⟩,⟨Z1954,(R (R Z7682 u21 21) u85 85),Z1954,Z1954⟩,(R u113 Z2927 113),Z3873⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5146,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1244 96),(R Z7187 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2214,Z3180⟩,⟨⟨(R Z326 u3 3),Z5746,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1532 32),(R Z7345 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2352 48),Z3413⟩,⟨⟨(R Z613 u74 74),(R (R (R Z6474 u21 21) u85 85) u118 118),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7580 u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R (R Z2651 u50 50) u51 51),Z3699⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z6926,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z2015,(R (R Z7713 u89 89) u118 118),Z2015,Z2015⟩,Z2984,Z4212⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5217,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1374,(R (R (R Z7235 u21 21) u74 74) u85 85),Z1374,Z1374⟩,Z2241,Z3248⟩,⟨⟨Z379,Z6074,Z379,Z379⟩,⟨(R u32 Z1575 32),(R Z7389 u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2405 48),Z3445⟩,⟨⟨(R Z644 u9 9),Z6590,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1853,(R (R (R Z7641 u21 21) u85 85) u89 89),Z1853,Z1853⟩,(R u53 (R u49 Z2693 49) 53),Z3762⟩,⟨⟨Z999,(R (R Z6987 u89 89) u118 118),Z999,Z999⟩,⟨(R u112 Z2061 112),(R Z7818 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3031,Z4779⟩⟩,⟨⟨⟨Z262,Z5265,Z262,Z262⟩,⟨(R u32 Z1419 32),(R Z7269 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2287 112),Z3317⟩,⟨⟨(R Z482 u9 9),(R Z6218 u74 74),(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u96 Z1608 96),(R Z7438 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2437 112),Z3542⟩,⟨⟨Z706,(R (R Z6753 u74 74) u89 89),Z706,Z706⟩,⟨(R u53 Z1887 53),(R (R Z7666 u21 21) u85 85),(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R (R Z2834 u115 115) u117 117),Z3849⟩,⟨⟨Z1095,(R (R Z7070 u21 21) u85 85),Z1095,Z1095⟩,Z2116,Z3075,Z5062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5120,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1210 32),Z7145,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R (R Z2184 u74 74) u98 98),(R Z3152 u117 117)⟩,⟨⟨Z302,Z5658,Z302,Z302⟩,⟨Z1485,(R (R Z7320 u21 21) u85 85),Z1485,Z1485⟩,Z2339,Z3368⟩,⟨⟨(R Z560 u67 67),(R (R Z6457 u21 21) u85 85),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1658 96),Z7484,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2508 113),Z3633⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6831 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1975 u98 98) u118 118),(R (R Z7686 u21 21) u85 85),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,(R Z2942 u89 89),Z3878⟩⟩,⟨⟨⟨Z184,Z5160,Z184,Z184⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7198 u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2225,Z3190⟩,⟨⟨Z336,Z5860,Z336,Z336⟩,⟨(R u96 Z1546 96),Z7370,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2364 48),Z3420⟩,⟨⟨Z621,(R (R Z6480 u21 21) u85 85),Z621,Z621⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7607 u118 118),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z2671,Z3706⟩,⟨⟨Z936,(R (R Z6959 u21 21) u85 85),Z936,Z936⟩,⟨Z2020,(R (R Z7724 u89 89) u118 118),Z2020,Z2020⟩,Z2990,Z4733⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5240,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1383,(R (R Z7240 u74 74) u89 89),Z1383,Z1383⟩,(R u48 Z2255 48),Z3258⟩,⟨⟨Z404,Z6142,Z404,Z404⟩,⟨(R u32 Z1580 32),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2409 48),Z3460⟩,⟨⟨Z666,(R Z6611 u118 118),Z666,Z666⟩,⟨(R Z1865 u98 98),(R (R Z7654 u21 21) u85 85),(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u53 Z2742 53),Z3794⟩,⟨⟨(R u82 Z1017 82),Z7020,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u112 Z2070 112),(R Z7847 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3041,Z4910⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5280,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1430 32),(R (R Z7273 u74 74) u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2308,Z3321⟩,⟨⟨Z518,Z6272,Z518,Z518⟩,⟨(R u32 Z1631 32),(R Z7443 u89 89),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u48 Z2466 48),Z3559⟩,⟨⟨(R Z723 u74 74),Z6787,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1912,(R (R Z7670 u21 21) u85 85),Z1912,Z1912⟩,Z2840,Z3855⟩,⟨⟨Z1148,Z7104,Z1148,Z1148⟩,Z2128,Z3099,Z5066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5138,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1221 32),Z7169,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R (R Z2188 u74 74) u98 98),(R Z3157 u117 117)⟩,⟨⟨Z314,Z5712,Z314,Z314⟩,⟨(R Z1515 u89 89),(R (R Z7335 u21 21) u85 85),(R Z1515 u89 89),(R Z1515 u89 89)⟩,Z2343,Z3382⟩,⟨⟨Z565,(R (R Z6462 u21 21) u85 85),Z565,Z565⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),(R (R Z7570 u21 21) u85 85),(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,(R u113 (R u82 Z2552 82) 113),Z3642⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6873,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1990,(R Z7704 u89 89),Z1990,Z1990⟩,Z2962,Z3882⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5183,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1313,(R Z7224 u74 74),Z1313,Z1313⟩,Z2231,(R Z3210 u118 118)⟩,⟨⟨(R Z348 u67 67),(R (R Z5982 u21 21) u85 85),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1556 96),Z7374,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2378 112),Z3427⟩,⟨⟨Z628,(R (R Z6485 u21 21) u85 85),Z628,Z628⟩,⟨(R u34 Z1821 34),Z7611,(R u34 Z1821 34),(R u34 Z1821 34)⟩,(R Z2676 u115 115),Z3724⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6975 u21 21) u85 85),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2027,Z7784,Z2027,Z2027⟩,Z2999,Z4751⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5255,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1403,(R (R Z7245 u74 74) u89 89),Z1403,Z1403⟩,(R u112 Z2273 112),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u65 Z450 65),Z6166,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1600 96),(R (R Z7428 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2429 112),Z3498⟩,⟨⟨Z670,Z6670,Z670,Z670⟩,⟨Z1869,(R (R Z7658 u21 21) u85 85),Z1869,Z1869⟩,(R u53 Z2789 53),Z3827⟩,⟨⟨Z1023,Z7034,Z1023,Z1023⟩,(R u112 Z2076 112),(R Z3049 u115 115),Z4932⟩⟩,⟨⟨⟨Z283,Z5298,Z283,Z283⟩,⟨(R u96 Z1444 96),(R Z7281 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2313,Z3326⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z6290,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1645 96),Z7465,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2473 112),Z3572⟩,⟨⟨Z737,(R (R Z6806 u21 21) u85 85),Z737,Z737⟩,⟨(R Z1922 u117 117),(R (R Z7674 u21 21) u85 85),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z2866,Z3859⟩,⟨⟨Z1180,(R (R Z7111 u21 21) u85 85),Z1180,Z1180⟩,Z2134,Z3104,Z5070⟩⟩⟩,⟨⟨⟨⟨Z158,Z5142,Z158,Z158⟩,⟨(R u96 Z1236 96),(R Z7180 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2204,Z3166⟩,⟨⟨(R Z321 u3 3),Z5738,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1521 32),(R (R Z7339 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2347,Z3395⟩,⟨⟨Z590,(R (R Z6468 u21 21) u85 85),Z590,Z590⟩,⟨Z1765,(R (R Z7574 u21 21) u85 85),Z1765,Z1765⟩,Z2646,Z3649⟩,⟨⟨(R u82 Z920 82),(R (R Z6906 u74 74) u89 89),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z2006,(R Z7708 u89 89),Z2006,Z2006⟩,Z2976,Z3886⟩⟩,⟨⟨⟨Z194,Z5197,Z194,Z194⟩,⟨(R u82 Z1351 82),(R (R (R Z7231 u21 21) u74 74) u85 85),(R u82 Z1351 82),(R u82 Z1351 82)⟩,Z2237,Z3232⟩,⟨⟨Z354,Z6026,Z354,Z354⟩,⟨(R u96 Z1560 96),Z7379,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2389 112),Z3434⟩,⟨⟨Z638,(R (R Z6490 u21 21) u85 85),Z638,Z638⟩,⟨(R u34 Z1834 34),(R (R (R Z7637 u21 21) u85 85) u89 89),(R u34 Z1834 34),(R u34 Z1834 34)⟩,(R u53 (R u49 Z2682 49) 53),Z3758⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z6979 u21 21) u85 85),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2041 48),Z7807,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R Z3021 u51 51) u57 57),Z4769⟩⟩,⟨⟨⟨Z249,Z5261,Z249,Z249⟩,⟨(R Z1408 u89 89),(R Z7262 u74 74),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u112 Z2280 112),(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z475,(R (R (R Z6187 u21 21) u74 74) u85 85),Z475,Z475⟩,⟨(R u96 Z1604 96),(R (R Z7432 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2433 112),Z3506⟩,⟨⟨Z678,Z6710,Z678,Z678⟩,⟨(R u53 Z1874 53),(R (R (R Z7662 u21 21) u85 85) u118 118),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2821,Z3832⟩,⟨⟨(R u82 Z1029 82),(R Z7046 u74 74),(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3054,Z5058⟩⟩,⟨⟨⟨Z290,Z5306,Z290,Z290⟩,⟨(R u96 Z1451 96),(R Z7287 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2326,Z3335⟩,⟨⟨Z541,Z6326,Z541,Z541⟩,⟨(R u96 Z1649 96),(R Z7474 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2477 112),Z3614⟩,⟨⟨Z748,(R (R Z6821 u21 21) u85 85),Z748,Z748⟩,⟨(R u34 Z1931 34),(R (R (R Z7678 u21 21) u85 85) u118 118),(R u34 Z1931 34),(R u34 Z1931 34)⟩,(R Z2890 u118 118),Z3863⟩,⟨⟨Z1193,(R (R Z7115 u21 21) u85 85),Z1193,Z1193⟩,(R u34 Z2141 34),Z3109,Z5083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5104,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1200 u85 85),(R Z7124 u89 89),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u34 Z2156 34),Z3121⟩,⟨⟨Z296,Z5537,Z296,Z296⟩,⟨Z1466,Z7299,Z1466,Z1466⟩,Z2333,Z3353⟩,⟨⟨Z554,(R (R (R Z6449 u21 21) u85 85) u89 89),Z554,Z554⟩,⟨(R u96 Z1654 96),(R Z7481 u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2483 112),Z3619⟩,⟨⟨Z774,(R (R Z6826 u21 21) u85 85),Z774,Z774⟩,⟨Z1959,(R (R Z7683 u21 21) u85 85),Z1959,Z1959⟩,(R u113 Z2930 113),Z3874⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5147,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1245 96),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2217,Z3181⟩,⟨⟨Z329,Z5754,Z329,Z329⟩,⟨(R u32 Z1533 32),(R (R Z7348 u89 89) u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2360 48),Z3415⟩,⟨⟨(R Z614 u74 74),(R (R (R Z6476 u21 21) u85 85) u118 118),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1796,(R Z7600 u118 118),Z1796,Z1796⟩,(R (R Z2652 u50 50) u51 51),Z3701⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R (R Z6934 u21 21) u85 85),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z2016,(R Z7715 u89 89),Z2016,Z2016⟩,Z2985,Z4236⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5224,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1375,(R (R (R Z7236 u21 21) u74 74) u85 85),Z1375,Z1375⟩,(R u48 Z2243 48),Z3251⟩,⟨⟨Z380,Z6094,Z380,Z380⟩,⟨(R u32 Z1576 32),Z7392,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2406 48),Z3446⟩,⟨⟨Z651,Z6598,Z651,Z651⟩,⟨Z1854,(R (R (R Z7642 u21 21) u85 85) u89 89),Z1854,Z1854⟩,(R u53 (R u49 Z2698 49) 53),Z3763⟩,⟨⟨Z1014,(R Z6989 u89 89),Z1014,Z1014⟩,⟨(R u112 Z2064 112),(R Z7824 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3032,Z4854⟩⟩,⟨⟨⟨Z263,Z5266,Z263,Z263⟩,⟨(R u32 Z1424 32),(R Z7270 u74 74),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2295,Z3318⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z6245 u21 21) u85 85),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1627 32),(R (R Z7439 u89 89) u118 118),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u48 Z2457 48),Z3543⟩,⟨⟨(R Z718 u74 74),(R (R Z6767 u21 21) u85 85),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u53 Z1891 53),(R (R Z7667 u21 21) u85 85),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R (R Z2835 u115 115) u117 117),Z3850⟩,⟨⟨(R u82 Z1133 82),(R Z7077 u118 118),(R u82 Z1133 82),(R u82 Z1133 82)⟩,Z2121,Z3077,Z5063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5122,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1215 32),Z7149,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R Z2185 u74 74),(R Z3153 u117 117)⟩,⟨⟨Z308,Z5677,Z308,Z308⟩,⟨(R Z1490 u21 21),Z7324,(R Z1490 u21 21),(R Z1490 u21 21)⟩,Z2340,Z3372⟩,⟨⟨(R Z562 u67 67),(R (R Z6458 u21 21) u85 85),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7485,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2509 113),Z3637⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6858 u118 118),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R Z7687 u21 21) u85 85),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,Z2946,Z3879⟩⟩,⟨⟨⟨Z186,Z5167,Z186,Z186⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7199 u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2226,Z3191⟩,⟨⟨Z341,Z5883,Z341,Z341⟩,⟨(R u96 Z1547 96),Z7371,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2375 112),Z3422⟩,⟨⟨Z622,(R (R Z6481 u21 21) u85 85),Z622,Z622⟩,⟨(R (R Z1817 u67 67) u115 115),Z7608,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z2672,Z3708⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R (R Z6971 u21 21) u85 85) u89 89),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2021,(R Z7728 u89 89),Z2021,Z2021⟩,Z2991,Z4734⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5242,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1394,(R (R Z7241 u74 74) u89 89),Z1394,Z1394⟩,(R u48 Z2260 48),Z3260⟩,⟨⟨Z405,(R Z6150 u118 118),Z405,Z405⟩,⟨(R u32 Z1581 32),(R (R Z7425 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2410 48),Z3463⟩,⟨⟨Z667,Z6626,Z667,Z667⟩,⟨(R Z1866 u98 98),(R (R (R Z7655 u21 21) u85 85) u118 118),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2748,Z3799⟩,⟨⟨(R u82 Z1018 82),(R Z7022 u118 118),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u112 Z2071 112),Z7849,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3044,Z4916⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5287,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1431 32),(R (R Z7278 u74 74) u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2310,Z3323⟩,⟨⟨Z519,(R Z6274 u118 118),Z519,Z519⟩,⟨(R u32 Z1642 32),Z7461,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 Z2467 48),Z3560⟩,⟨⟨Z724,(R Z6788 u118 118),Z724,Z724⟩,⟨(R Z1918 u117 117),(R (R Z7671 u21 21) u85 85),(R Z1918 u117 117),(R Z1918 u117 117)⟩,Z2841,Z3856⟩,⟨⟨Z1167,(R (R (R Z7107 u21 21) u85 85) u89 89),Z1167,Z1167⟩,Z2130,Z3100,Z5067⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5139,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u96 Z1229 96),(R Z7173 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2189,Z3158⟩,⟨⟨Z315,Z5720,Z315,Z315⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7336 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,Z2344,Z3384⟩,⟨⟨Z567,(R (R Z6464 u21 21) u85 85),Z567,Z567⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R Z7571 u21 21) u85 85),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,(R u113 (R u82 Z2557 82) 113),Z3644⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6889 u21 21) u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1998,(R Z7705 u89 89),Z1998,Z1998⟩,Z2965,Z3883⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5184,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1317,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z1317,Z1317⟩,Z2232,Z3211⟩,⟨⟨(R Z349 u67 67),Z5994,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1557 96),Z7375,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2385 112),Z3428⟩,⟨⟨Z632,(R (R Z6487 u21 21) u85 85),Z632,Z632⟩,⟨(R u34 Z1822 34),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u34 Z1822 34),(R u34 Z1822 34)⟩,(R Z2677 u115 115),Z3735⟩,⟨⟨Z967,(R (R Z6976 u21 21) u85 85),Z967,Z967⟩,⟨Z2028,(R Z7788 u118 118),Z2028,Z2028⟩,Z3005,Z4757⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5258,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1404,(R (R Z7247 u74 74) u89 89),Z1404,Z1404⟩,(R u112 Z2274 112),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z6174 u74 74),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1601 96),(R (R (R Z7429 u21 21) u85 85) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2430 112),Z3500⟩,⟨⟨Z671,(R Z6682 u118 118),Z671,Z671⟩,⟨(R Z1870 u98 98),(R (R Z7659 u21 21) u85 85),(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u53 Z2791 53),Z3829⟩,⟨⟨Z1024,(R Z7040 u74 74),Z1024,Z1024⟩,Z2083,(R Z3050 u115 115),Z5005⟩⟩,⟨⟨⟨Z286,Z5303,Z286,Z286⟩,⟨(R u96 Z1445 96),(R Z7282 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2314,Z3327⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z6301 u21 21) u85 85),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1646 96),Z7466,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2474 112),Z3589⟩,⟨⟨Z738,Z6810,Z738,Z738⟩,⟨(R Z1923 u117 117),(R (R Z7675 u21 21) u85 85),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z2873,Z3860⟩,⟨⟨Z1181,(R (R Z7112 u21 21) u85 85),Z1181,Z1181⟩,Z2135,Z3105,Z5071⟩⟩⟩,⟨⟨⟨⟨Z159,Z5143,Z159,Z159⟩,⟨(R u96 Z1238 96),(R (R Z7183 u74 74) u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2205,Z3167⟩,⟨⟨(R Z322 u3 3),Z5743,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1522 32),(R (R Z7340 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2349 48),Z3397⟩,⟨⟨Z591,(R (R Z6469 u21 21) u85 85),Z591,Z591⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z7575 u21 21) u85 85),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2648,Z3651⟩,⟨⟨(R u82 Z922 82),(R Z6911 u74 74),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z2009,(R Z7709 u89 89),Z2009,Z2009⟩,Z2978,Z4124⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5203,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R (R Z7232 u21 21) u74 74) u85 85),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2238,Z3233⟩,⟨⟨Z372,Z6038,Z372,Z372⟩,⟨(R u96 Z1561 96),(R Z7383 u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2402 48),Z3436⟩,⟨⟨(R Z639 u9 9),(R (R Z6492 u21 21) u85 85),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1850,(R (R (R (R Z7638 u21 21) u85 85) u89 89) u118 118),Z1850,Z1850⟩,(R u53 (R u49 Z2686 49) 53),Z3759⟩,⟨⟨Z989,(R (R Z6980 u21 21) u85 85),Z989,Z989⟩,⟨(R u48 Z2048 48),(R Z7809 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3023 u51 51) u57 57),Z4772⟩⟩,⟨⟨⟨Z251,Z5262,Z251,Z251⟩,⟨(R Z1409 u89 89),(R Z7266 u74 74),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u112 Z2281 112),(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z478,(R (R (R Z6188 u21 21) u74 74) u85 85),Z478,Z478⟩,⟨(R u96 Z1605 96),(R (R Z7433 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2434 112),Z3510⟩,⟨⟨Z679,(R (R Z6719 u21 21) u85 85),Z679,Z679⟩,⟨(R u53 Z1879 53),(R (R Z7663 u21 21) u85 85),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2822,Z3842⟩,⟨⟨(R u82 Z1030 82),(R Z7047 u74 74),(R u82 Z1030 82),(R u82 Z1030 82)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3055,Z5059⟩⟩,⟨⟨⟨Z292,Z5368,Z292,Z292⟩,⟨(R u96 Z1452 96),(R Z7290 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2327,Z3337⟩,⟨⟨Z542,Z6346,Z542,Z542⟩,⟨(R u96 Z1650 96),Z7475,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2478 112),Z3615⟩,⟨⟨Z749,(R (R Z6822 u21 21) u85 85),Z749,Z749⟩,⟨(R u34 Z1937 34),(R (R (R Z7679 u21 21) u85 85) u118 118),(R u34 Z1937 34),(R u34 Z1937 34)⟩,(R Z2892 u118 118),Z3864⟩,⟨⟨(R Z1195 u85 85),(R (R Z7116 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u34 Z2144 34),(R u53 Z3114 53),Z5091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5110,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1206 32),Z7138,(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2159,(R u53 Z3125 53)⟩,⟨⟨Z298,Z5603,Z298,Z298⟩,⟨Z1476,(R Z7302 u118 118),Z1476,Z1476⟩,Z2335,Z3357⟩,⟨⟨Z557,(R (R (R Z6450 u21 21) u85 85) u89 89),Z557,Z557⟩,⟨(R u96 Z1655 96),(R Z7482 u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2485 112),Z3620⟩,⟨⟨Z775,(R (R Z6827 u21 21) u85 85),Z775,Z775⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z7684 u21 21) u85 85),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,(R u113 Z2933 113),Z3875⟩⟩,⟨⟨⟨Z179,Z5148,Z179,Z179⟩,⟨(R u96 Z1247 96),(R (R Z7191 u74 74) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2223,Z3182⟩,⟨⟨Z330,Z5772,Z330,Z330⟩,⟨(R u32 Z1534 32),(R Z7349 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2361 48),Z3417⟩,⟨⟨(R Z617 u74 74),(R (R Z6477 u21 21) u85 85),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R Z1812 u115 115),Z7602,(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z2668,Z3703⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z6940,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z2017,(R (R Z7718 u89 89) u118 118),Z2017,Z2017⟩,Z2988,Z4444⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5230,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1376,(R (R (R Z7237 u21 21) u74 74) u85 85),Z1376,Z1376⟩,(R u48 Z2248 48),Z3252⟩,⟨⟨Z391,(R (R Z6121 u21 21) u85 85),Z391,Z391⟩,⟨(R u32 Z1578 32),Z7394,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2407 48),Z3452⟩,⟨⟨Z657,Z6606,Z657,Z657⟩,⟨Z1863,(R (R Z7652 u21 21) u85 85),Z1863,Z1863⟩,(R u53 Z2736 53),Z3764⟩,⟨⟨(R Z1015 u18 18),(R Z6991 u89 89),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u112 Z2065 112),(R Z7825 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3035,Z4859⟩⟩,⟨⟨⟨Z267,Z5267,Z267,Z267⟩,⟨(R u32 Z1425 32),(R Z7271 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2302,Z3319⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z6246 u21 21) u85 85),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1628 32),(R Z7440 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u48 Z2458 48),Z3553⟩,⟨⟨(R Z719 u74 74),(R (R Z6781 u21 21) u85 85),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1899,(R (R (R Z7668 u21 21) u85 85) u118 118),Z1899,Z1899⟩,(R (R Z2836 u115 115) u117 117),Z3852⟩,⟨⟨(R u82 Z1138 82),(R (R Z7095 u21 21) u85 85),(R u82 Z1138 82),(R u82 Z1138 82)⟩,Z2122,Z3078,Z5064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5127,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1216 32),Z7155,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R (R Z2186 u74 74) u98 98),(R Z3155 u117 117)⟩,⟨⟨Z309,Z5684,Z309,Z309⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R (R Z7332 u21 21) u85 85) u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z2341,Z3375⟩,⟨⟨(R Z563 u67 67),(R (R Z6460 u21 21) u85 85),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z3639⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6860,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1977,(R Z7699 u89 89),Z1977,Z1977⟩,Z2958,Z3880⟩⟩,⟨⟨⟨Z187,Z5173,Z187,Z187⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z7215 u21 21) u74 74) u85 85),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2229,(R Z3205 u118 118)⟩,⟨⟨Z346,Z5951,Z346,Z346⟩,⟨(R u96 Z1548 96),(R Z7372 u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2376 112),Z3424⟩,⟨⟨Z626,(R (R Z6482 u21 21) u85 85),Z626,Z626⟩,⟨Z1818,Z7609,Z1818,Z1818⟩,Z2673,Z3716⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z6973 u21 21) u85 85),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2022,(R Z7729 u89 89),Z2022,Z2022⟩,Z2994,Z4739⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5247,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1395,(R (R Z7242 u74 74) u89 89),Z1395,Z1395⟩,(R u48 Z2261 48),Z3261⟩,⟨⟨(R u65 Z443 65),Z6158,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1582 32),(R (R Z7426 u21 21) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2411 48),Z3465⟩,⟨⟨Z668,Z6630,Z668,Z668⟩,⟨(R Z1867 u98 98),(R (R Z7656 u21 21) u85 85),(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z2749,Z3800⟩,⟨⟨(R u82 Z1019 82),Z7023,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u112 Z2073 112),Z7851,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3046 u115 115),Z4926⟩⟩,⟨⟨⟨Z276,Z5293,Z276,Z276⟩,⟨(R u32 Z1432 32),(R Z7279 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2311,Z3324⟩,⟨⟨Z522,Z6278,Z522,Z522⟩,⟨(R u96 Z1643 96),Z7462,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2471 48),Z3561⟩,⟨⟨Z735,Z6789,Z735,Z735⟩,⟨Z1919,(R (R Z7672 u21 21) u85 85),Z1919,Z1919⟩,Z2864,Z3857⟩,⟨⟨(R Z1172 u21 21),(R (R Z7109 u21 21) u85 85),(R Z1172 u21 21),(R Z1172 u21 21)⟩,Z2131,Z3101,Z5068⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5140,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u96 Z1232 96),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2202,Z3163⟩,⟨⟨Z316,Z5727,Z316,Z316⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7337 u21 21) u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,Z2345,Z3385⟩,⟨⟨Z568,(R (R Z6465 u21 21) u85 85),Z568,Z568⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R Z7572 u21 21) u85 85),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,Z2628,Z3645⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6895,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2002,(R Z7706 u89 89),Z2002,Z2002⟩,(R (R Z2970 u50 50) u57 57),Z3884⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5185,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1333 u18 18),(R (R (R Z7229 u21 21) u74 74) u85 85),(R Z1333 u18 18),(R Z1333 u18 18)⟩,Z2235,Z3226⟩,⟨⟨(R Z351 u67 67),Z6002,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1558 96),Z7376,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2386 112),Z3430⟩,⟨⟨Z633,(R (R Z6488 u21 21) u85 85),Z633,Z633⟩,⟨Z1828,(R (R (R Z7635 u21 21) u85 85) u89 89),Z1828,Z1828⟩,(R Z2678 u115 115),Z3739⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z6977 u21 21) u85 85) u118 118),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2032 48),(R Z7803 u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3009,Z4758⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5259,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1405,(R Z7257 u74 74),Z1405,Z1405⟩,(R u112 Z2275 112),(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z471,(R (R (R Z6185 u21 21) u74 74) u85 85),Z471,Z471⟩,⟨(R u96 Z1602 96),(R (R Z7430 u21 21) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2431 112),Z3503⟩,⟨⟨Z676,(R Z6686 u118 118),Z676,Z676⟩,⟨Z1871,(R (R Z7660 u21 21) u85 85),Z1871,Z1871⟩,Z2796,Z3830⟩,⟨⟨Z1025,(R (R (R Z7041 u21 21) u74 74) u85 85),Z1025,Z1025⟩,Z2084,(R Z3051 u115 115),Z5007⟩⟩,⟨⟨⟨Z287,Z5304,Z287,Z287⟩,⟨(R u96 Z1446 96),(R (R Z7284 u74 74) u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2315,Z3328⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z6302 u21 21) u85 85),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1647 96),(R Z7469 u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2475 112),Z3595⟩,⟨⟨Z739,(R (R (R Z6818 u21 21) u85 85) u89 89),Z739,Z739⟩,⟨Z1924,(R (R Z7676 u21 21) u85 85),Z1924,Z1924⟩,Z2876,Z3861⟩,⟨⟨Z1191,(R (R (R Z7113 u21 21) u85 85) u118 118),Z1191,Z1191⟩,Z2136,(R u53 Z3107 53),Z5072⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5144,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),(R Z7184 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2209,Z3175⟩,⟨⟨(R Z323 u3 3),Z5744,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1523 32),(R (R Z7341 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2350 48),Z3399⟩,⟨⟨Z600,(R (R Z6470 u21 21) u85 85),Z600,Z600⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7576 u21 21) u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R (R Z2649 u50 50) u51 51),Z3680⟩,⟨⟨(R u82 Z924 82),(R Z6914 u74 74),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z2010,(R Z7710 u89 89),Z2010,Z2010⟩,Z2979,Z4148⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5211,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1360,(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),Z1360,Z1360⟩,Z2239,Z3234⟩,⟨⟨Z377,(R (R Z6053 u21 21) u85 85),Z377,Z377⟩,⟨(R u32 Z1573 32),Z7384,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2403 48),Z3437⟩,⟨⟨(R Z640 u9 9),Z6574,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1851,(R (R (R Z7639 u21 21) u85 85) u89 89),Z1851,Z1851⟩,(R u53 (R u49 Z2687 49) 53),Z3760⟩,⟨⟨Z995,(R (R Z6981 u21 21) u85 85),Z995,Z995⟩,⟨(R u48 Z2050 48),(R Z7810 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3025 u51 51) u57 57),Z4773⟩⟩,⟨⟨⟨Z256,Z5263,Z256,Z256⟩,⟨(R Z1410 u89 89),(R (R Z7267 u74 74) u118 118),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u112 Z2285 112),(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R (R Z6190 u74 74) u89 89),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1606 96),(R Z7435 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2435 112),Z3512⟩,⟨⟨Z680,(R (R Z6736 u21 21) u85 85),Z680,Z680⟩,⟨(R u53 Z1881 53),(R (R Z7664 u21 21) u85 85),(R u53 Z1881 53),(R u53 Z1881 53)⟩,Z2823,Z3847⟩,⟨⟨(R u82 Z1031 82),(R Z7050 u74 74),(R u82 Z1031 82),(R u82 Z1031 82)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3056,Z5060⟩⟩,⟨⟨⟨Z293,Z5459,Z293,Z293⟩,⟨(R u96 Z1456 96),(R Z7291 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2328,Z3339⟩,⟨⟨Z544,(R (R Z6401 u21 21) u85 85),Z544,Z544⟩,⟨(R u96 Z1651 96),Z7477,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2480 112),Z3616⟩,⟨⟨Z761,(R (R Z6823 u21 21) u85 85),Z761,Z761⟩,⟨(R u34 Z1942 34),(R (R (R Z7680 u21 21) u85 85) u118 118),(R u34 Z1942 34),(R u34 Z1942 34)⟩,(R u113 Z2921 113),Z3866⟩,⟨⟨(R Z1196 u85 85),(R (R Z7117 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u34 Z2145 34),Z3115,Z5097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5116,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1209 32),Z7142,(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2168,Z3143⟩,⟨⟨Z300,Z5634,Z300,Z300⟩,⟨Z1482,Z7303,Z1482,Z1482⟩,Z2338,Z3359⟩,⟨⟨(R Z559 u67 67),(R (R (R Z6452 u21 21) u85 85) u89 89),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1656 96),Z7483,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2487 112),Z3632⟩,⟨⟨Z777,(R (R Z6828 u21 21) u85 85),Z777,Z777⟩,⟨(R (R Z1973 u98 98) u118 118),(R (R Z7685 u21 21) u85 85),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,(R u113 Z2936 113),Z3877⟩⟩,⟨⟨⟨Z182,Z5152,Z182,Z182⟩,⟨Z1255,(R (R Z7197 u74 74) u118 118),Z1255,Z1255⟩,Z2224,Z3184⟩,⟨⟨Z335,Z5799,Z335,Z335⟩,⟨(R u32 Z1535 32),(R Z7365 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2363 48),Z3418⟩,⟨⟨Z618,(R (R Z6478 u21 21) u85 85),Z618,Z618⟩,⟨(R (R Z1814 u67 67) u115 115),Z7606,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z2669,Z3704⟩,⟨⟨(R u82 (R Z934 u81 81) 82),(R Z6941 u118 118),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z2019,(R Z7720 u89 89),Z2019,Z2019⟩,Z2989,Z4536⟩⟩,⟨⟨⟨(R Z218 u21 21),Z5236,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨Z1380,(R (R Z7239 u74 74) u89 89),Z1380,Z1380⟩,(R u48 Z2249 48),Z3255⟩,⟨⟨Z403,(R (R Z6122 u21 21) u85 85),Z403,Z403⟩,⟨(R u32 Z1579 32),(R (R Z7411 u21 21) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2408 48),Z3456⟩,⟨⟨Z665,(R Z6609 u118 118),Z665,Z665⟩,⟨Z1864,(R (R Z7653 u21 21) u85 85),Z1864,Z1864⟩,(R u53 Z2737 53),Z3793⟩,⟨⟨(R u82 Z1016 82),Z7019,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u112 Z2067 112),(R Z7834 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3037,Z4904⟩⟩,⟨⟨⟨(R Z268 u2 2),Z5272,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1426 32),(R Z7272 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2305,Z3320⟩,⟨⟨Z512,Z6270,Z512,Z512⟩,⟨(R u32 Z1629 32),(R Z7441 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u48 Z2461 48),Z3555⟩,⟨⟨(R Z720 u74 74),(R Z6782 u89 89),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1901,(R (R Z7669 u21 21) u85 85),Z1901,Z1901⟩,(R (R Z2839 u115 115) u117 117),Z3854⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z7099,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,Z2125,Z3080,Z5065⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z5133,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u32 Z1218 32),(R Z7166 u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R (R Z2187 u74 74) u98 98),(R Z3156 u117 117)⟩,⟨⟨Z310,Z5687,Z310,Z310⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7334 u21 21) u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2342,Z3380⟩,⟨⟨(R Z564 u67 67),(R (R Z6461 u21 21) u85 85),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7569 u21 21) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2550 113),Z3641⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6870,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1989,(R (R Z7700 u89 89) u118 118),Z1989,Z1989⟩,Z2959,Z3881⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5178,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1307,(R Z7219 u74 74),Z1307,Z1307⟩,Z2230,(R Z3208 u118 118)⟩,⟨⟨(R Z347 u67 67),(R (R Z5981 u21 21) u85 85),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1549 96),Z7373,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2377 112),Z3425⟩,⟨⟨Z627,(R (R Z6484 u21 21) u85 85),Z627,Z627⟩,⟨(R u34 Z1820 34),Z7610,(R u34 Z1820 34),(R u34 Z1820 34)⟩,Z2674,Z3719⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6974 u21 21) u85 85),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2025,Z7773,Z2025,Z2025⟩,Z2996,Z4748⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5253,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1396,(R (R (R Z7243 u74 74) u89 89) u118 118),Z1396,Z1396⟩,(R u112 Z2269 112),Z3262⟩,⟨⟨(R u65 Z447 65),Z6162,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1599 96),(R (R Z7427 u21 21) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2428 112),Z3467⟩,⟨⟨Z669,(R Z6634 u118 118),Z669,Z669⟩,⟨(R Z1868 u98 98),(R (R Z7657 u21 21) u85 85),(R Z1868 u98 98),(R Z1868 u98 98)⟩,Z2787,Z3823⟩,⟨⟨Z1021,Z7024,Z1021,Z1021⟩,(R u112 Z2074 112),(R Z3047 u115 115),Z4930⟩⟩,⟨⟨⟨Z281,Z5294,Z281,Z281⟩,⟨(R u96 Z1440 96),(R Z7280 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2312,Z3325⟩,⟨⟨Z531,Z6282,Z531,Z531⟩,⟨(R u96 Z1644 96),(R Z7463 u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2472 112),Z3564⟩,⟨⟨Z736,Z6792,Z736,Z736⟩,⟨(R Z1920 u117 117),(R (R (R Z7673 u21 21) u85 85) u118 118),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2865,Z3858⟩,⟨⟨Z1173,(R (R Z7110 u21 21) u85 85),Z1173,Z1173⟩,Z2133,Z3103,Z5069⟩⟩⟩,⟨⟨⟨⟨Z141,Z5141,Z141,Z141⟩,⟨(R u96 Z1235 96),(R (R Z7177 u74 74) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2203,Z3165⟩,⟨⟨Z320,Z5733,Z320,Z320⟩,⟨(R u32 Z1520 32),(R (R (R Z7338 u21 21) u85 85) u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2346,Z3394⟩,⟨⟨Z588,(R (R Z6466 u21 21) u85 85),Z588,Z588⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R (R Z7573 u21 21) u85 85) u118 118),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,Z2645,Z3647⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2004,(R (R Z7707 u89 89) u118 118),Z2004,Z2004⟩,(R (R Z2971 u50 50) u57 57),Z3885⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5186,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u82 Z1348 82),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u82 Z1348 82),(R u82 Z1348 82)⟩,Z2236,Z3228⟩,⟨⟨(R Z352 u67 67),Z6006,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1559 96),(R Z7378 u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2387 112),Z3433⟩,⟨⟨Z634,(R (R Z6489 u21 21) u85 85),Z634,Z634⟩,⟨(R u34 Z1832 34),(R (R (R Z7636 u21 21) u85 85) u89 89),(R u34 Z1832 34),(R u34 Z1832 34)⟩,(R Z2679 u115 115),Z3756⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z6978 u21 21) u85 85),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2039 48),Z7806,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3020 u51 51) u57 57),Z4763⟩⟩,⟨⟨⟨Z247,Z5260,Z247,Z247⟩,⟨Z1406,(R (R Z7260 u74 74) u118 118),Z1406,Z1406⟩,(R u112 Z2279 112),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z472,(R (R (R Z6186 u21 21) u74 74) u85 85),Z472,Z472⟩,⟨(R u96 Z1603 96),(R (R Z7431 u21 21) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2432 112),Z3505⟩,⟨⟨Z677,Z6698,Z677,Z677⟩,⟨Z1873,(R (R Z7661 u21 21) u85 85),Z1873,Z1873⟩,(R u53 Z2803 53),Z3831⟩,⟨⟨(R u82 Z1028 82),(R Z7044 u74 74),(R u82 Z1028 82),(R u82 Z1028 82)⟩,(R (R Z2105 u9 9) u33 33),Z3052,Z5057⟩⟩,⟨⟨⟨Z288,Z5305,Z288,Z288⟩,⟨(R u96 Z1450 96),(R (R Z7286 u74 74) u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2319,Z3333⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6306 u89 89),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1648 96),Z7470,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2476 112),Z3613⟩,⟨⟨Z740,(R (R Z6820 u21 21) u85 85),Z740,Z740⟩,⟨(R u34 Z1930 34),(R (R Z7677 u21 21) u85 85),(R u34 Z1930 34),(R u34 Z1930 34)⟩,(R Z2887 u118 118),Z3862⟩,⟨⟨Z1192,(R (R Z7114 u21 21) u85 85),Z1192,Z1192⟩,(R u34 Z2138 34),Z3108,Z5077⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5145,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1242 96),(R Z7185 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2212,Z3176⟩,⟨⟨(R Z325 u3 3),Z5745,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R u32 Z1531 32),(R (R Z7342 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2351 48),Z3412⟩,⟨⟨(R Z612 u74 74),(R (R (R Z6473 u21 21) u85 85) u118 118),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7577 u21 21) u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R (R Z2650 u50 50) u51 51),Z3697⟩,⟨⟨(R u82 (R Z930 u81 81) 82),(R (R Z6920 u21 21) u85 85),(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z2014,(R Z7711 u89 89),Z2014,Z2014⟩,Z2983,Z4172⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5213,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1371,(R (R (R Z7234 u21 21) u74 74) u85 85),Z1371,Z1371⟩,Z2240,Z3235⟩,⟨⟨Z378,(R (R Z6054 u21 21) u85 85),Z378,Z378⟩,⟨(R u32 Z1574 32),Z7387,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2404 48),Z3439⟩,⟨⟨(R Z643 u9 9),Z6578,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1852,(R (R (R Z7640 u21 21) u85 85) u89 89),Z1852,Z1852⟩,(R u53 (R u49 Z2692 49) 53),Z3761⟩,⟨⟨Z997,(R Z6986 u89 89),Z997,Z997⟩,⟨(R u112 Z2058 112),(R Z7811 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3028,Z4775⟩⟩,⟨⟨⟨Z261,Z5264,Z261,Z261⟩,⟨(R Z1412 u89 89),(R Z7268 u74 74),(R Z1412 u89 89),(R Z1412 u89 89)⟩,(R u112 Z2286 112),(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R (R Z6214 u74 74) u118 118),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1607 96),(R Z7436 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2436 112),Z3514⟩,⟨⟨Z697,(R (R (R Z6752 u21 21) u74 74) u85 85),Z697,Z697⟩,⟨(R u53 Z1885 53),(R (R Z7665 u21 21) u85 85),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2833,Z3848⟩,⟨⟨Z1040,(R (R Z7056 u21 21) u85 85),Z1040,Z1040⟩,Z2110,Z3067,Z5061⟩⟩,⟨⟨⟨Z294,Z5521,Z294,Z294⟩,⟨(R u96 Z1457 96),(R Z7292 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2329,Z3351⟩,⟨⟨Z548,Z6422,Z548,Z548⟩,⟨(R u96 Z1652 96),Z7478,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2481 112),Z3617⟩,⟨⟨Z772,(R (R (R Z6824 u21 21) u85 85) u118 118),Z772,Z772⟩,⟨(R u34 Z1943 34),(R (R (R Z7681 u21 21) u85 85) u118 118),(R u34 Z1943 34),(R u34 Z1943 34)⟩,(R u113 Z2924 113),Z3868⟩,⟨⟨(R Z1197 u85 85),(R Z7120 u89 89),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2146,(R u53 Z3119 53),Z5100⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23369 ok23369)
