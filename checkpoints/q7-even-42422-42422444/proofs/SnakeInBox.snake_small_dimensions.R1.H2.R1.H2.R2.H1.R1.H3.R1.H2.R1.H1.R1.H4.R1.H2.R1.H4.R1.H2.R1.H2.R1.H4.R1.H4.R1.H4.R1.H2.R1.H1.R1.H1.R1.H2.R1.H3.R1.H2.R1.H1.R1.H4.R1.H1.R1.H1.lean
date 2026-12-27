import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s39979 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3391773) (lf 90170288537626) (lf 286731)) (node (lf 1324087980348203042) (lf 9297870667660967264284) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1056825) (lf 9372026966613175435342) (lf 1056825) (lf 1056825)) (node (lf 1827033) (lf 1098953083653898248) (lf 1827033) (lf 1827033))) (node (node (lf 112711552868493) (lf 3162439) (lf 9003056033251550101540) (lf 112711552868493)) (node (lf 12684992653) (lf 7896026205547059920926) (lf 12684992653) (lf 12684992653)) (node (lf 8560262142083443769480) (lf 891801246301208588) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 138554573095116) (lf 9002650696090946486284) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 12147957907) (lf 3187075) (lf 9003083073541012045894) (lf 12147957907)) (node (lf 1089973376620322962) (lf 9150539916047970631720) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 133605361361107) (lf 1157516374034399258) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461525) (lf 134149814779916) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 51129237069837) (lf 6715326490739862650896) (lf 51129237069837) (lf 51129237069837)) (node (lf 11584834534455804051482) (lf 9371783759039157452854) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 121510733439131) (lf 945864784204152902) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153061709118423230) (lf 134149948997646) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 13355835527) (lf 3260711) (lf 9224173762259030786074) (lf 13355835527)) (node (lf 31338833174565) (lf 7379535384781250838556) (lf 31338833174565) (lf 31338833174565)) (node (lf 2105505) (lf 9372081016405773746266) (lf 2105505) (lf 2105505)) (node (lf 1990885) (lf 7748371176069194350600) (lf 1990885) (lf 1990885))) (node (node (lf 25840603750411) (lf 3162451) (lf 9002902911963730853926) (lf 25840603750411)) (node (lf 11879702671) (lf 9150485867354883948574) (lf 11879702671) (lf 11879702671)) (node (lf 14027432077) (lf 141296773808142) (lf 14027432077) (lf 14027432077)) (node (lf 13503584177088541343790) (lf 6567734521552385032204) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 954862087250788484) (lf 702640709056036880) (lf 134155988795496) (lf 954862087250788484)) (node (lf 134702322573477) (lf 9297969755648862617644) (lf 134702322573477) (lf 134702322573477)) (node (lf 14832804051) (lf 10335821850) (lf 14832804051) (lf 14832804051)) (node (lf 1153058410180968632) (lf 6567734522651896659982) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 52228882915343) (lf 7527091316375616405520) (lf 52228882915343) (lf 52228882915343)) (node (lf 4094124085) (lf 9372026953419035902006) (lf 4094124085) (lf 4094124085)) (node (lf 6241869853) (lf 17248698450) (lf 6241869853) (lf 6241869853)) (node (lf 3227907) (lf 945846087204503574) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110511187370119) (lf 3506479) (lf 9003083049351756234778) (lf 110511187370119)) (node (lf 101716168335497) (lf 9298140883638609985564) (lf 101716168335497) (lf 101716168335497)) (node (lf 127007486189767) (lf 88519813021704) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 8781451894593591590920) (lf 1908841) (lf 1908841))) (node (node (lf 783713206245908614) (lf 3514795) (lf 9224471006431507546150) (lf 783713206245908614)) (node (lf 3288702993) (lf 9372080983420424912926) (lf 3288702993) (lf 3288702993)) (node (lf 14966972559) (lf 10805690382) (lf 14966972559) (lf 14966972559)) (node (lf 1974385) (lf 9224110704167666089996) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028833030774792) (lf 1144001175226703902) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 101717107957927) (lf 8043618181331607306286) (lf 101717107957927) (lf 101717107957927)) (node (lf 118761685926086) (lf 11007172644) (lf 118761685926086) (lf 118761685926086)) (node (lf 13946306041455445753914) (lf 9224110705267177717774) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 270365) (lf 7895909108658213191704) (lf 270365) (lf 270365)) (node (lf 16980091061) (lf 8855419042361449857082) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 17249026170) (lf 16980353181) (lf 16980353181)) (node (lf 3326217) (lf 1071954575231434774) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1812045835) (lf 3391803) (lf 8560090981101837107236) (lf 1812045835)) (node (lf 12483674284) (lf 6862963501421172195358) (lf 12483674284) (lf 12483674284)) (node (lf 7047028807) (lf 1157559253780561928) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579048063176) (lf 9003056017858387312648) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 82209907429036952849072140) (lf 3375473) (lf 9224416969833048768562) (lf 82209907429036952849072140)) (node (lf 32439284441139) (lf 9371765736944066543656) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948559) (lf 141302814277654) (lf 16174948559) (lf 16174948559)) (node (lf 1126034063570387122) (lf 8560181039900245147660) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 10404368998033204142090) (lf 1080977167783411747) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 3825541145) (lf 9150666020136072118318) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 11141390374) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084797) (lf 8560181040999756775438) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 99517413531813) (lf 8043744270026546003992) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325103) (lf 9371909869724328706120) (lf 12819325103) (lf 12819325103)) (node (lf 14967038159) (lf 6051171642093026263048) (lf 14967038159) (lf 14967038159)) (node (lf 3211543) (lf 1099005860212703254) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 7748380193164053757978) (lf 1204359)) (node (lf 127005875314855) (lf 8043537106642709839900) (lf 127005875314855) (lf 127005875314855)) (node (lf 1564849) (lf 9150666041026793046100) (lf 1564849) (lf 1564849)) (node (lf 1810649) (lf 6125012661583527231496) (lf 1810649) (lf 1810649))) (node (node (lf 112711552966797) (lf 3293511) (lf 130852890460196) (lf 112711552966797)) (node (lf 103915460010125) (lf 7379535385880762466334) (lf 103915460010125) (lf 103915460010125)) (node (lf 1687756) (lf 1071945231396356108) (lf 1687756) (lf 1687756)) (node (lf 138553767592108) (lf 738667307118805004) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 12147990681) (lf 3342715) (lf 137452242026566) (lf 12147990681)) (node (lf 64324987412517) (lf 9298122875837170237480) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970954121427) (lf 945844442769276954) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9298276040563618382004) (lf 738668406630432782) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10478164998020239958028) (lf 7895918111459421437968) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107355) (lf 7896134305132256542774) (lf 12685107355) (lf 12685107355)) (node (lf 122610245066907) (lf 1157559257941311558) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056895) (lf 747682203089190934) (lf 1056895) (lf 1056895)))) (node (node (node (lf 22541666230281) (lf 3424553) (lf 9002902905366661087258) (lf 22541666230281)) (node (lf 57727112241161) (lf 8855274910680699322396) (lf 57727112241161) (lf 57727112241161)) (node (lf 178126521466952) (lf 9372081032898448162936) (lf 178126521466952) (lf 178126521466952)) (node (lf 16443580645) (lf 9224110701968642834440) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961448981879765196810) (lf 3293523) (lf 8781596026274342125606) (lf 9961448981879765196810)) (node (lf 11745419407) (lf 8043708244528061857822) (lf 11745419407) (lf 11745419407)) (node (lf 61029271330831) (lf 1157515273717448718) (lf 61029271330831) (lf 61029271330831)) (node (lf 140203907735759) (lf 8781343810401557757964) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 47830836387863) (lf 837748699420712976) (lf 137455329034356) (lf 47830836387863)) (node (lf 16443187381) (lf 9150539918246993887276) (lf 16443187381) (lf 16443187381)) (node (lf 1098999269854716114) (lf 747687708901818404) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2056315) (lf 8781343811501069385742) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550798358) (lf 9371765723749927010320) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4094074925) (lf 8043681238323460374586) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 1157559260223012968) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 11006148630) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110511187370117) (lf 3309875) (lf 9224470999834437779482) (lf 110511187370117)) (node (lf 128104984289445) (lf 9372062967922403770396) (lf 128104984289445) (lf 128104984289445)) (node (lf 127008023109831) (lf 747686057956655112) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500509225) (lf 7748524298456525225992) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927837191354310790) (lf 3228003) (lf 8781541989675883348018) (lf 927837191354310790)) (node (lf 7583703057) (lf 7895990182247599030312) (lf 7583703057) (lf 7583703057)) (node (lf 5436465229) (lf 1125977980826238990) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279995991730552880) (lf 8560036924712169029644) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 119309428007049) (lf 981880382318559267) (lf 119309428007049) (lf 119309428007049)) (node (lf 104465954169010) (lf 9150485876150976970798) (lf 104465954169010) (lf 104465954169010)) (node (lf 5973401685) (lf 801732003941990438) (lf 5973401685) (lf 5973401685)) (node (lf 139105067229371) (lf 8781397854696597929998) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1319069) (lf 7895918115857467949080) (lf 1319069) (lf 1319069)) (node (lf 1564735) (lf 9150666026733141884986) (lf 1564735) (lf 1564735)) (node (lf 8523604059) (lf 6051162634893771505672) (lf 8523604059) (lf 8523604059)) (node (lf 3244301) (lf 945864778902454294) (lf 3244301) (lf 3244301)))) (node (node (node (lf 15944059559947) (lf 3408193) (lf 9224173767756588924964) (lf 15944059559947)) (node (lf 1523886) (lf 7600842271570151194654) (lf 1523886) (lf 1523886)) (node (lf 5973286921) (lf 1157562552315494408) (lf 5973286921) (lf 5973286921)) (node (lf 9150666052579047833768) (lf 130851011411976) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 6493974569610265067656) (lf 3482023) (lf 134152364916786) (lf 6493974569610265067656)) (node (lf 1378133375436873762) (lf 9150422822457658785832) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027432081) (lf 134149076582422) (lf 14027432081) (lf 14027432081)) (node (lf 66528305913909) (lf 9224263826554996965388) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120407194837147) (lf 1117012562409111587) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639145) (lf 8043618184630142189620) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 891810593559330866) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025499227422780) (lf 8560235084195285319694) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 125906229469349) (lf 6198817663272125448220) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292319) (lf 9372062992111659581512) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 7748272096877392019464) (lf 17114587295) (lf 17114587295)) (node (lf 3375385) (lf 15972810774) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 11074084997) (lf 3195173) (lf 91269800181786) (lf 11074084997)) (node (lf 127005875298439) (lf 6862972507520915324956) (lf 127005875298439) (lf 127005875298439)) (node (lf 1548465) (lf 9371927891819419615318) (lf 1548465) (lf 1548465)) (node (lf 1777873) (lf 8559982879317617229832) (lf 1777873) (lf 1777873))) (node (node (lf 918828892453732493) (lf 3539273) (lf 7748434242956652068902) (lf 918828892453732493)) (node (lf 34637770711055) (lf 7896044219945569435678) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448781) (lf 1157559254048997388) (lf 5436448781) (lf 5436448781)) (node (lf 62129856929839) (lf 945832893064855564) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14295670937) (lf 3441021) (lf 9003083080138081812562) (lf 14295670937)) (node (lf 11363716799950966136868) (lf 9150666016837537234984) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1089990970954113170) (lf 1157552657918656538) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2039929) (lf 945833992576483342) (lf 2039929) (lf 2039929))) (node (node (lf 12684861581) (lf 9371702673355143708688) (lf 12684861581) (lf 12684861581)) (node (lf 12819325083) (lf 8043744286519220420662) (lf 12819325083) (lf 12819325083)) (node (lf 16846119123) (lf 1157562556476244038) (lf 16846119123) (lf 16846119123)) (node (lf 2105599) (lf 1044919782924828694) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1188972293469110281) (lf 3440941) (lf 8781596019677272358938) (lf 1188972293469110281)) (node (lf 89464347790445215167578120) (lf 8043681221830785957916) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1630279) (lf 141303619682337) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 8560036922513145774088) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365063) (lf 3391835) (lf 8781695105466144456742) (lf 87420906365063)) (node (lf 16040452239) (lf 8043744273325080887326) (lf 16040452239) (lf 16040452239)) (node (lf 100949364644900102929432590) (lf 891801246435426318) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773452463) (lf 6125057699778824273932) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1252047977422454807) (lf 963849490866135056) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 9002857885867424759972) (lf 9372080991117006307372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641470535) (lf 945846092506480676) (lf 52232641470535) (lf 52232641470535)) (node (lf 68727732002907) (lf 6125057700878335901710) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 122606218076303) (lf 7896134284241535614992) (lf 122606218076303) (lf 122606218076303)) (node (lf 8389107757) (lf 7896134307331279798330) (lf 8389107757) (lf 8389107757)) (node (lf 14832853197) (lf 15972966510) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 945847186716147734) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110512261177481) (lf 3424565) (lf 7748380198661611896868) (lf 110512261177481)) (node (lf 128105521160329) (lf 6862945487022662680606) (lf 128105521160329) (lf 128105521160329)) (node (lf 1035945575865450695) (lf 891787501667663880) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 136905372803303) (lf 108860778528776) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 44531361898509) (lf 3178857) (lf 8560235103986494619698) (lf 44531361898509)) (node (lf 16174686383) (lf 9297942731852075089960) (lf 16174686383) (lf 16174686383)) (node (lf 5436448841) (lf 90168610816022) (lf 5436448841) (lf 5436448841)) (node (lf 16175145137) (lf 9224119711366920847372) (lf 16175145137) (lf 16175145137))) (node (node (lf 32437673631771) (lf 963870381587218467) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515577) (lf 9150512897748741242926) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 945847192018108454) (lf 5973385241) (lf 5973385241)) (node (lf 138005018534075) (lf 7305712371992677990414) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 319523) (lf 7895963151853741735960) (lf 319523) (lf 319523)) (node (lf 8523341883) (lf 8855365006862502707272) (lf 8523341883) (lf 8523341883)) (node (lf 6376054815) (lf 7748263089678137262088) (lf 6376054815) (lf 6376054815)) (node (lf 3244303) (lf 13288128534) (lf 3244303) (lf 3244303)))) (node (node (node (lf 42333143965709) (lf 3522881) (lf 9002902910864219226148) (lf 42333143965709)) (node (lf 1351112876781576228) (lf 9150368773764572102686) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 128107668906183) (lf 88520081457164) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175112365) (lf 639588114377064460) (lf 16175112365) (lf 16175112365))) (node (node (lf 7674638256168252833928) (lf 3277173) (lf 8781596043866528170054) (lf 7674638256168252833928)) (node (lf 133602810945683) (lf 8043681228427855724584) (lf 133602810945683) (lf 133602810945683)) (node (lf 1728595) (lf 1056790) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 115458116829196) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 120409073901723) (lf 5829855753602429288464) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622745) (lf 9150512901047276126260) (lf 12416622745) (lf 12416622745)) (node (lf 51133398278171) (lf 1157552659529269298) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980549821) (lf 9224317870850037137422) (lf 16980549821) (lf 16980549821))) (node (node (lf 1026915284316102788) (lf 6862900449926877265948) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 17114325151) (lf 9372081008709192351820) (lf 17114325151) (lf 17114325151)) (node (lf 761945) (lf 78074452492296) (lf 761945) (lf 761945)) (node (lf 3490073) (lf 16778215446) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 9597689991) (lf 3326245) (lf 8560090975604278968346) (lf 9597689991)) (node (lf 1035927981128999046) (lf 9150395794262824747036) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1515681) (lf 9372081014206750490710) (lf 1515681) (lf 1515681)) (node (lf 1712289) (lf 9224065665972369047560) (lf 1712289) (lf 1712289))) (node (node (lf 43431850270731) (lf 3539277) (lf 97867675353126) (lf 43431850270731)) (node (lf 11142328850567662002214) (lf 9297996769550045495326) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14027432077) (lf 17248124940) (lf 14027432077) (lf 14027432077)) (node (lf 69826438324303) (lf 9395421196) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14295670917) (lf 3359103) (lf 137453047332946) (lf 14295670917)) (node (lf 103915996995749) (lf 9372062974519473537064) (lf 103915996995749) (lf 103915996995749)) (node (lf 7852433491) (lf 1098962980131733530) (lf 7852433491) (lf 7852433491)) (node (lf 136905641238745) (lf 9529638926) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 17044242358287) (lf 9297942718657935556624) (lf 17044242358287) (lf 17044242358287)) (node (lf 138001260109979) (lf 9371909859828724056118) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029675162) (lf 1157555960211685458) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162371) (lf 1125984577425457174) (lf 3162371) (lf 3162371)))) (node (node (node (lf 84122371432583) (lf 3359023) (lf 8781695098869074690074) (lf 84122371432583)) (node (lf 92919941079177) (lf 8043735265026314502172) (lf 92919941079177) (lf 92919941079177)) (node (lf 179225630408775) (lf 1157502079175065608) (lf 179225630408775) (lf 179225630408775)) (node (lf 16040911047) (lf 9224119709167897591816) (lf 16040911047) (lf 16040911047))) (node (node (lf 113811198713999) (lf 3408225) (lf 9003083055948826001446) (lf 113811198713999)) (node (lf 3288719401) (lf 9371927861033094037534) (lf 3288719401) (lf 3288719401)) (node (lf 14966972615) (lf 1157555955648282638) (lf 14966972615) (lf 14966972615)) (node (lf 1144046262788341934) (lf 8560027917512914272268) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 31337759301641) (lf 783713199668355102) (lf 31337759301641) (lf 31337759301641)) (node (lf 30239992635415) (lf 7896026214343152943150) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631495) (lf 1071946882073083940) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243630651) (lf 8560027918612425900046) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 8191210140627843104910) (lf 9372080975723843518480) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12685107357) (lf 9298113878533520130106) (lf 12685107357) (lf 12685107357)) (node (lf 16980353237) (lf 17248977012) (lf 16980353237) (lf 16980353237)) (node (lf 3383707) (lf 1125991174495322134) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7379454317793297612932) (lf 3424567) (lf 91270471270436) (lf 7379454317793297612932)) (node (lf 8560118005452542083208) (lf 8043537107742221467678) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035945575865442438) (lf 1044923633363648520) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136905372803273) (lf 9002956938666584981512) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 26939175837705) (lf 3359083) (lf 9224317890641246437426) (lf 26939175837705)) (node (lf 11879653521) (lf 7600878305864728363048) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 108862456250390) (lf 5436416017) (lf 5436416017)) (node (lf 16443662515) (lf 9002812825677532119052) (lf 16443662515) (lf 16443662515))) (node (node (lf 32437673615371) (lf 981894675969933347) (lf 32437673615371) (lf 32437673615371)) (node (lf 8120639543) (lf 9298113871936450363438) (lf 8120639543) (lf 8120639543)) (node (lf 14564384981) (lf 1071947981584711718) (lf 14564384981) (lf 14564384981)) (node (lf 1135045111048782010) (lf 9002812826777043746830) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10773132750418941878306) (lf 8855256894083166552088) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 4228243487) (lf 8043744296414825070664) (lf 4228243487) (lf 4228243487)) (node (lf 14967070935) (lf 76974940848136) (lf 14967070935) (lf 14967070935)) (node (lf 3440913) (lf 1098993765584617494) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9887797121271134814221) (lf 3227973) (lf 8781596025174830497828) (lf 9887797121271134814221)) (node (lf 1450157) (lf 8043591150937750011934) (lf 1450157) (lf 1450157)) (node (lf 1044953874766045382) (lf 1157515273583230988) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16980418765) (lf 7305550241306580729868) (lf 16980418765) (lf 16980418765))) (node (node (lf 12013756563) (lf 3449251) (lf 8781695123058330501190) (lf 12013756563)) (node (lf 837769598330101906) (lf 9371846801737359360040) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 185823505580115) (lf 738678859909857306) (lf 185823505580115) (lf 185823505580115)) (node (lf 134706483601589) (lf 9224416948942327840780) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 981886983818403986) (lf 6862891436130552741904) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622809) (lf 9372062981116543303732) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694811) (lf 11946696754) (lf 67626072694811) (lf 67626072694811)) (node (lf 14093889002893577273406) (lf 9224416950041839468558) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 30239724216359) (lf 7895918118056491204636) (lf 30239724216359) (lf 30239724216359)) (node (lf 1056831) (lf 8855401038958056620110) (lf 1056831) (lf 1056831)) (node (lf 1056849) (lf 801715503818260488) (lf 1056849) (lf 1056849)) (node (lf 3277083) (lf 7748371185964799000602) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 17314365450) (lf 3440925) (lf 9224110711864247484442) (lf 17314365450)) (node (lf 100617059377319) (lf 9371657643955939688476) (lf 100617059377319) (lf 100617059377319)) (node (lf 96718788214909369626001440) (lf 9298276019115222040654) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827025) (lf 9126985736) (lf 1827025) (lf 1827025))) (node (node (lf 95118293049477) (lf 3211591) (lf 127554355527716) (lf 95118293049477)) (node (lf 1548461) (lf 8043600158137004769310) (lf 1548461) (lf 1548461)) (node (lf 1044953874766045320) (lf 945844441829752844) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 138554573095084) (lf 78074720927756) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 14295441555) (lf 3219847) (lf 130855172161606) (lf 14295441555)) (node (lf 1482805) (lf 9298113868637915480104) (lf 1482805) (lf 1482805)) (node (lf 133605361377491) (lf 801729254693158938) (lf 133605361377491) (lf 133605361377491)) (node (lf 134705544077493) (lf 9224470992137856385036) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10478020867438799962124) (lf 6862900443329807499280) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11585104751533025091634) (lf 8855337975369133785142) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16846135515) (lf 1044943976006484038) (lf 16846135515) (lf 16846135515)) (node (lf 9445881521099197104318) (lf 9224470993237368012814) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 7748524308352129875994) (lf 13356032135)) (node (lf 22542605918217) (lf 7527109337371195686940) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445588753034933305504) (lf 9298276037806919712880) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1990887) (lf 8560027915313891016712) (lf 1990887) (lf 1990887))) (node (node (lf 43432789794827) (lf 3195219) (lf 108862791794726) (lf 43432789794827)) (node (lf 16040468655) (lf 9371846796239801221150) (lf 16040468655) (lf 16040468655)) (node (lf 14832738445) (lf 725164211931660302) (lf 14832738445) (lf 14832738445)) (node (lf 13503584176538449985582) (lf 7305604284502109274124) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 954862087519223940) (lf 711647908310794256) (lf 134156391448686) (lf 954862087519223940)) (node (lf 16443154611) (lf 8043618180232095678508) (lf 16443154611) (lf 16443154611)) (node (lf 16443416787) (lf 17248239642) (lf 16443416787) (lf 16443416787)) (node (lf 1153058410180837560) (lf 7305604285601620901902) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 52231030431771) (lf 7896026197850478526480) (lf 52231030431771) (lf 52231030431771)) (node (lf 4094124077) (lf 9298276005921082507318) (lf 4094124077) (lf 4094124077)) (node (lf 6241820749) (lf 1126015366369067090) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 1044925280483049494) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110512261111943) (lf 3162419) (lf 130852219371546) (lf 110512261111943)) (node (lf 128105521160359) (lf 9371927859933582409756) (lf 128105521160359) (lf 128105521160359)) (node (lf 113812943986823) (lf 141296371154952) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642313) (lf 9002812823478508863496) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927828394321764486) (lf 3539297) (lf 137450094542886) (lf 927828394321764486)) (node (lf 7583703085) (lf 7379481348182792060968) (lf 7583703085) (lf 7583703085)) (node (lf 16040714383) (lf 9530515470) (lf 16040714383) (lf 16040714383)) (node (lf 62129856913489) (lf 6567788564747913576460) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12416393353) (lf 981877083783626787) (lf 12416393353) (lf 12416393353)) (node (lf 105015642841255) (lf 7600959373956556062766) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060287959238) (lf 17248321572) (lf 122060287959238) (lf 122060287959238)) (node (lf 13946297033705294348346) (lf 7305658328797149446158) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 270361) (lf 8043483061248158040088) (lf 270361) (lf 270361)) (node (lf 12684992669) (lf 9150566947541339553850) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 5239505895649074839560) (lf 1826911) (lf 1826911)) (node (lf 3358987) (lf 1098976173398310934) (lf 3358987) (lf 3358987)))) (node (node (node (lf 1812062219) (lf 3506491) (lf 8781451909986754379812) (lf 1812062219)) (node (lf 12483674284) (lf 8043555122140730982430) (lf 12483674284) (lf 12483674284)) (node (lf 4899528713) (lf 10805641224) (lf 4899528713) (lf 4899528713)) (node (lf 9150666052579048063144) (lf 127552476479496) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 82209907429036952849072136) (lf 3408241) (lf 9003083062545895768114) (lf 82209907429036952849072136)) (node (lf 11289668611578937106466) (lf 7379535391378320605224) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 14027448465) (lf 141303216979990) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 8781541968785162420236) (lf 2007157) (lf 2007157))) (node (node (lf 10404369013426366930954) (lf 1144027563506122787) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8120639529) (lf 9372062977818008420398) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 17248337958) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025499227619420) (lf 9002902898769591320590) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 95119098552453) (lf 9372026936926361485336) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819325087) (lf 8855419050058031251528) (lf 12819325087) (lf 12819325087)) (node (lf 17114587351) (lf 6124958618387998687240) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 15570108438) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 9798992004) (lf 3359007) (lf 8560036932408750424090) (lf 9798992004)) (node (lf 127004935774343) (lf 6862963500321660567580) (lf 127004935774343) (lf 127004935774343)) (node (lf 1564833) (lf 9372026969911710318676) (lf 1564833) (lf 1564833)) (node (lf 1810641) (lf 6567734519353361776648) (lf 1810641) (lf 1810641))) (node (node (lf 774704907479523460) (lf 3342663) (lf 134151425392676) (lf 774704907479523460)) (node (lf 11611185293) (lf 7527109338470707314718) (lf 11611185293) (lf 11611185293)) (node (lf 1786060) (lf 1157555955514064908) (lf 1786060) (lf 1786060)) (node (lf 1957999) (lf 747674506507763724) (lf 1957999) (lf 1957999))) (node (node (lf 14295474329) (lf 3375485) (lf 8781695129655400267858) (lf 14295474329)) (node (lf 11363464596172608782372) (lf 9371909852132142661672) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 981902380739747986) (lf 1157540563290570778) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9150688575524852891828) (lf 747675606019391502) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10537361549) (lf 8043492064049366286352) (lf 10537361549) (lf 10537361549)) (node (lf 16845873339) (lf 8855364996966898057270) (lf 16845873339) (lf 16845873339)) (node (lf 16846151899) (lf 13288874054) (lf 16846151899) (lf 16846151899)) (node (lf 1056893) (lf 801725399422943254) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40133852274697) (lf 3457321) (lf 108861986488346) (lf 40133852274697)) (node (lf 57727112224777) (lf 9150422815860589019164) (lf 57727112224777) (lf 57727112224777)) (node (lf 21743894600) (lf 88520082333708) (lf 21743894600) (lf 21743894600)) (node (lf 15638241445) (lf 6567788562548890320904) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961593097067841052682) (lf 3342675) (lf 9002956955159259398182) (lf 9961593097067841052682)) (node (lf 16040452263) (lf 8855364983772758523934) (lf 16040452263) (lf 16040452263)) (node (lf 12322848423588720590862) (lf 747686058359308302) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 140203907735727) (lf 9002704739286475030540) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47832447000599) (lf 900799095143424016) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058213) (lf 9298113870836938735660) (lf 12685058213) (lf 12685058213)) (node (lf 1761367) (lf 801730904430362660) (lf 1761367) (lf 1761367)) (node (lf 69827377979499) (lf 9002704740385986658318) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 86441664369572614550798350) (lf 8043618164838932889616) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4094074909) (lf 8855337977568157040698) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 17248878696) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 1125990074983677974) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110512261111941) (lf 3326259) (lf 137449289236506) (lf 110512261111941)) (node (lf 101716168319113) (lf 9372080982320913285148) (lf 101716168319113) (lf 101716168319113)) (node (lf 118211393151111) (lf 1157516372826439688) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621361844068098088) (lf 8560181037701221892104) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1187857) (lf 3260771) (lf 9002902918560800620594) (lf 1187857)) (node (lf 11879702701) (lf 8043564134837543878696) (lf 11879702701) (lf 11879702701)) (node (lf 5436465225) (lf 1157562552718147598) (lf 5436465225) (lf 5436465225)) (node (lf 13577380161131920359472) (lf 8781397853597086302220) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 972878685320454280) (lf 1080959575597105187) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 101167352135846) (lf 9371846805035894243374) (lf 101167352135846) (lf 101167352135846)) (node (lf 8120901719) (lf 1157522971909570598) (lf 8120901719) (lf 8120901719)) (node (lf 139105067032763) (lf 9002758783581515202574) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1319065) (lf 8043492068447412797464) (lf 1319065) (lf 1319065)) (node (lf 4228341815) (lf 9372026955618059157562) (lf 4228341815) (lf 4228341815)) (node (lf 6376087583) (lf 6124949611188743929864) (lf 6376087583) (lf 6376087583)) (node (lf 3293453) (lf 1044943972181000214) (lf 3293453) (lf 3293453)))) (node (node (node (lf 42333143932939) (lf 3440961) (lf 7748524313849688014884) (lf 42333143932939)) (node (lf 1417261) (lf 7895990176750040891422) (lf 1417261) (lf 1417261)) (node (lf 7047028745) (lf 725157614727577612) (lf 7047028745) (lf 7047028745)) (node (lf 9150666052578913616040) (lf 134149546344456) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7674566190327676371080) (lf 3506545) (lf 9224471013028577312818) (lf 7674566190327676371080)) (node (lf 102816619602099) (lf 9371783751342576058408) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948553) (lf 141303619682326) (lf 16174948553) (lf 16174948553)) (node (lf 68727329169461) (lf 8560235083095773691916) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 102814874558611) (lf 1135026961187029027) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416639129) (lf 9371846808334429126708) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 945853789087875122) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025498824769596) (lf 8781596013080202592270) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 125906229502117) (lf 6346391615862070296604) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 9372081006510169096264) (lf 17114325175) (lf 17114325175)) (node (lf 778333) (lf 8559928836122088685576) (lf 778333) (lf 778333)) (node (lf 3408153) (lf 1126030756914511894) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1155205) (lf 3227941) (lf 9224119719063502241818) (lf 1155205)) (node (lf 819750800968704134) (lf 8043564128240474112028) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1548449) (lf 9150666042126304673878) (lf 1548449) (lf 1548449)) (node (lf 2105561) (lf 8781343808202534502408) (lf 2105561) (lf 2105561))) (node (node (lf 918828892453707908) (lf 3391821) (lf 8560090982201348735014) (lf 918828892453707908)) (node (lf 61027123585063) (lf 8043618172535514284062) (lf 61027123585063) (lf 61027123585063)) (node (lf 6241755149) (lf 9395511308) (lf 6241755149) (lf 6241755149)) (node (lf 69826572574799) (lf 1044912086343401484) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12147990661) (lf 3473789) (lf 130855977467986) (lf 12147990661)) (node (lf 101716973740197) (lf 9298239969427482083368) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 1157555956453589018) (lf 1744981) (lf 1744981)) (node (lf 13872528070710125068344) (lf 1044913185855029262) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14832345229) (lf 7895990169053459496976) (lf 14832345229) (lf 14832345229)) (node (lf 16845889723) (lf 8855401025763917086774) (lf 16845889723) (lf 16845889723)) (node (lf 14698569883) (lf 1044950573076250706) (lf 14698569883) (lf 14698569883)) (node (lf 2105597) (lf 1071941381091704854) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1188989885655154697) (lf 3457325) (lf 9002956948562189631514) (lf 1188989885655154697)) (node (lf 89464347826477860678582280) (lf 9371846795140289593372) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 47834058006599) (lf 134151224172660) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 8781397851398063046664) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387271) (lf 3539291) (lf 9003056034351061729318) (lf 96216999387271)) (node (lf 131403384938639) (lf 8855419026968287068190) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448519) (lf 945844441963970574) (lf 14027448519) (lf 14027448519)) (node (lf 131407143362735) (lf 6567779557548658819084) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1252047979033067543) (lf 981863889644052496) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1499191) (lf 7600869301964008489006) (lf 1499191) (lf 1499191)) (node (lf 52232641470487) (lf 1157540563961659428) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727732002875) (lf 6567779558648170446862) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 855771900802187406) (lf 8043744265628499492880) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8389107741) (lf 8043708259921224646714) (lf 8389107741) (lf 8389107741)) (node (lf 16980353243) (lf 17248927854) (lf 16980353243) (lf 16980353243)) (node (lf 3482023) (lf 1071947978161569814) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110512261243017) (lf 3506485) (lf 8560036937906308562980) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 7379454321087469649950) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 963883583378350214) (lf 1157533965012746248) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 136904835915945) (lf 9224263824355973709832) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 26939175854089) (lf 3211625) (lf 8781596032871411892274) (lf 26939175854089)) (node (lf 11879686313) (lf 9371729708147047514152) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 91270269943830) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464106941382832) (lf 7305712370893166362636) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 50029859676187) (lf 981884780365135907) (lf 50029859676187) (lf 50029859676187)) (node (lf 3825655861) (lf 9298086850338686091310) (lf 3825655861) (lf 3825655861)) (node (lf 8120901705) (lf 1157540564095877158) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663513306) (lf 7748434229762512535566) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 417827) (lf 7379517368183718068248) (lf 417827) (lf 417827)) (node (lf 4228309039) (lf 9150512912042392404040) (lf 4228309039) (lf 4228309039)) (node (lf 8523604047) (lf 8559919828922833928200) (lf 8523604047) (lf 8523604047)) (node (lf 3293455) (lf 1126008766681628694) (lf 3293455) (lf 3293455)))) (node (node (node (lf 42334217707533) (lf 3547567) (lf 108862657576996) (lf 42334217707533)) (node (lf 1351112876781576204) (lf 9297942726354516951070) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 119310502125705) (lf 725164211797442572) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980517069) (lf 6051171644292049518604) (lf 16980517069) (lf 16980517069))) (node (node (lf 1269907) (lf 3252619) (lf 9002956972751445442630) (lf 1269907)) (node (lf 102816619585683) (lf 8855337967672552390696) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033618231379) (lf 2105366) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641320629) (lf 8781695091172493295628) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 837756402579759250) (lf 7895891089861657165840) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622837) (lf 9298086853637220974644) (lf 16711622837) (lf 16711622837)) (node (lf 67626206978075) (lf 1157555958064201778) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445872513900345000124) (lf 8781695092272004923406) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1026919682362613892) (lf 7526983236581629083676) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 516157) (lf 9150539936938691559502) (lf 516157) (lf 516157)) (node (lf 761937) (lf 9224011622776840503304) (lf 761937) (lf 761937)) (node (lf 3522841) (lf 6125057707475405668378) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 11208302727) (lf 3162407) (lf 8781451904489196240922) (lf 11208302727)) (node (lf 1035927981531652230) (lf 6863008536317934354460) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 2105529) (lf 9150666044325327929434) (lf 2105529) (lf 2105529)) (node (lf 9445732885817342951584) (lf 6125057697579801018376) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 25840603766799) (lf 3359055) (lf 9224173768856100552742) (lf 25840603766799)) (node (lf 91277957943850287122137102) (lf 9371783745845017919518) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1810637) (lf 1125988426924900364) (lf 1810637) (lf 1810637)) (node (lf 69826438324271) (lf 1125976880844029964) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 810733705035399300) (lf 3383707) (lf 9003083092232709718120) (lf 810733705035399300)) (node (lf 12685058227) (lf 9372080988917983051816) (lf 12685058227) (lf 12685058227)) (node (lf 12544308438262711230546) (lf 1157559254988521498) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905641238713) (lf 1125977980355657742) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 34636696870935) (lf 9371729694952907980816) (lf 34636696870935) (lf 34636696870935)) (node (lf 16845856923) (lf 9298140897932261146678) (lf 16845856923) (lf 16845856923)) (node (lf 6241869909) (lf 1098993766457311314) (lf 6241869909) (lf 6241869909)) (node (lf 3187075) (lf 747687700647411734) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92918464454791) (lf 3408175) (lf 9003056027753991962650) (lf 92918464454791)) (node (lf 128104447402149) (lf 8043744272225569259548) (lf 128104447402149) (lf 128104447402149)) (node (lf 179226167279687) (lf 725157614459142152) (lf 179226167279687) (lf 179226167279687)) (node (lf 16040911015) (lf 7305712368694143107080) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911367) (lf 3440993) (lf 130853024677926) (lf 96217938911367)) (node (lf 3288719377) (lf 9298239963929923944478) (lf 3288719377) (lf 3288719377)) (node (lf 16040714439) (lf 1098966829294845966) (lf 16040714439) (lf 16040714439)) (node (lf 1080995317645164718) (lf 8781388846397831544844) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10330573015638421454856) (lf 927828389891694622) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 93694038668630720082395158) (lf 8043600166933097791534) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 999917878962176198) (lf 1157555957124677668) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 69827243499579) (lf 8781388847497343172622) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 999903581619609742) (lf 5829873772398985314328) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 16980091067) (lf 8043744288718243676218) (lf 16980091067) (lf 16980091067)) (node (lf 14832803997) (lf 1126034058066739316) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 891810587452260374) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7379454317793767399558) (lf 3473719) (lf 9224119724561060380708) (lf 7379454317793767399558)) (node (lf 8560118009301034123400) (lf 8855193846986918133790) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1646665) (lf 1157552656710696968) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 115457848393736) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 44531361882121) (lf 3211631) (lf 8781695112063214223410) (lf 44531361882121)) (node (lf 16174686377) (lf 7896026211044618059816) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 115459526115350) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 97865930522636) (lf 16846315731) (lf 16846315731))) (node (node (lf 50029859659787) (lf 981896874993221667) (lf 50029859659787) (lf 50029859659787)) (node (lf 3825639465) (lf 8855401021365870575662) (lf 3825639465) (lf 3825639465)) (node (lf 14564384969) (lf 1157555957258895398) (lf 14564384969) (lf 14564384969)) (node (lf 1144052310303523002) (lf 97866064740366) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1315075283132653602) (lf 9371765728147973521432) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 8523341871) (lf 8855401035659521736776) (lf 8523341871) (lf 8523341871)) (node (lf 14967070927) (lf 9224002615577585745928) (lf 14967070927) (lf 14967070927)) (node (lf 3457297) (lf 14093533206) (lf 3457297) (lf 3457297)))) (node (node (node (lf 95117487743109) (lf 3260741) (lf 115459727441956) (lf 95117487743109)) (node (lf 12684992677) (lf 9150395795362336374814) (lf 12684992677) (lf 12684992677)) (node (lf 972891882211819656) (lf 747686058225090572) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16980418733) (lf 7748272099076415275020) (lf 16980418733) (lf 16980418733))) (node (node (lf 14161240211) (lf 3473785) (lf 9003056051943247773766) (lf 14161240211)) (node (lf 1089973376620331187) (lf 8855364989270316662824) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 185823505596499) (lf 738675009941438490) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028053) (lf 9003083041655174840332) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 981886983952621714) (lf 8043483056850111528976) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1531963) (lf 9372080995515052818484) (lf 1531963) (lf 1531963)) (node (lf 12765570287955625000986) (lf 11946434610) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 115457138711704186097745982) (lf 9003083042754686468110) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10846928735012546469922) (lf 8043492070646436053020) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 499769) (lf 9298122896727891165262) (lf 499769) (lf 499769)) (node (lf 663585) (lf 891787497707847688) (lf 663585) (lf 663585)) (node (lf 3293467) (lf 8560027925209495666714) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 1106053) (lf 3473693) (lf 6567788572444494970906) (lf 1106053)) (node (lf 96218610196615) (lf 6862945485923151052828) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564861) (lf 9372062995410194464846) (lf 1564861) (lf 1564861)) (node (lf 2105567) (lf 1125974681820774408) (lf 2105567) (lf 2105567))) (node (node (lf 112710479093893) (lf 3227975) (lf 9224416962136467374116) (lf 112710479093893)) (node (lf 1417357) (lf 8855256897381701435422) (lf 1417357) (lf 1417357)) (node (lf 14698537165) (lf 1157540562351046668) (lf 14698537165) (lf 14698537165)) (node (lf 131956697825452) (lf 9224011624975863758860) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 14295670931) (lf 3244411) (lf 134153707094086) (lf 14295670931)) (node (lf 31339638579237) (lf 8855401018067335692328) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410953375891) (lf 1157522971104264218) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298276040563618513108) (lf 137448349712396) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10478164982626875817996) (lf 7379409277394614468624) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11585104751533025091610) (lf 9150485880549023481910) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832853147) (lf 1157552660871446598) (lf 14832853147) (lf 14832853147)) (node (lf 1153061708313116862) (lf 137448483930126) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 891803995215036551) (lf 3326247) (lf 8560181047596826542106) (lf 891803995215036551)) (node (lf 57727112241189) (lf 7600896313666168111132) (lf 57727112241189) (lf 57727112241189)) (node (lf 5704884297) (lf 9372063014101892137072) (lf 5704884297) (lf 5704884297)) (node (lf 16242229476) (lf 8781388844198808289288) (lf 16242229476) (lf 16242229476))) (node (node (lf 43433863536651) (lf 3227987) (lf 9224263840848648126502) (lf 43433863536651)) (node (lf 131403519221927) (lf 8043699237328807100446) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695823) (lf 693632416597884942) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 7748326142271943819276) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954862087519273092) (lf 783705503086960656) (lf 9224471046013926146158) (lf 954862087519273092)) (node (lf 12416622757) (lf 7896107278036934131756) (lf 12416622757) (lf 12416622757)) (node (lf 16443449557) (lf 1125988427864424474) (lf 16443449557) (lf 16443449557)) (node (lf 1153058409375531192) (lf 7748326143371455447054) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 34636696838159) (lf 8043600150440423374864) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094124061) (lf 9372062982216054931510) (lf 4094124061) (lf 4094124061)) (node (lf 8389369941) (lf 1157562557281550418) (lf 8389369941) (lf 8389369941)) (node (lf 3285391) (lf 1071946878649925654) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92918464454789) (lf 3195187) (lf 9224443978236673507354) (lf 92918464454789)) (node (lf 128104447402121) (lf 9298239962830412316700) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023060679) (lf 725164211529007112) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642281) (lf 97865662087176) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 927837190414786694) (lf 3162467) (lf 7748524321546269409330) (lf 927837190414786694)) (node (lf 3288670225) (lf 7600842277067709333544) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125265038) (lf 17248141326) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856913457) (lf 7305658327697637818380) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14563877001) (lf 981879282806915107) (lf 14563877001) (lf 14563877001)) (node (lf 855785096552530086) (lf 7896107279136445759534) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122060220809414) (lf 1125990077601628196) (lf 122060220809414) (lf 122060220809414)) (node (lf 13946306040904549089338) (lf 7748380186566983991310) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 270353) (lf 6715326495137909162008) (lf 270353) (lf 270353)) (node (lf 16980091053) (lf 9298140900131284402234) (lf 16980091053) (lf 16980091053)) (node (lf 6376087639) (lf 630578716099051528) (lf 6376087639) (lf 6376087639)) (node (lf 3178765) (lf 11945787414) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1197971795471335435) (lf 3350935) (lf 9002812838871671652388) (lf 1197971795471335435)) (node (lf 1425580) (lf 6862972508620426952734) (lf 1425580) (lf 1425580)) (node (lf 57729259986953) (lf 17248092168) (lf 57729259986953) (lf 57729259986953)) (node (lf 8855486620552901755048) (lf 9224416946743304585224) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 82209907429036952849055752) (lf 3441009) (lf 130853829984306) (lf 82209907429036952849055752)) (node (lf 1378131176279400482) (lf 8043618178033072422952) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027432137) (lf 134148203487254) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867093) (lf 9002902897670079692812) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10404369013426501148682) (lf 981902372551442467) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8120639513) (lf 9372080992216517935150) (lf 8120639513) (lf 8120639513)) (node (lf 14564368537) (lf 1125991177113255974) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025499227619388) (lf 108861181181966) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 125905692598437) (lf 9372062965723380514840) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325179) (lf 9298239987019668127816) (lf 17114325179) (lf 17114325179)) (node (lf 17114587343) (lf 6567680476157833232392) (lf 17114587343) (lf 17114587343)) (node (lf 3293463) (lf 1126027458379579414) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 9463472261) (lf 3490079) (lf 8781397861293667696666) (lf 9463472261)) (node (lf 100617059360903) (lf 8043555121041219354652) (lf 100617059360903) (lf 100617059360903)) (node (lf 2105535) (lf 9372081013107238862932) (lf 2105535) (lf 2105535)) (node (lf 2105565) (lf 7305604282303086018568) (lf 2105565) (lf 2105565))) (node (node (lf 918820095555379332) (lf 3424585) (lf 137449960325156) (lf 918820095555379332)) (node (lf 1433647) (lf 7600896314765679738910) (lf 1433647) (lf 1433647)) (node (lf 1786062) (lf 1098955282677243916) (lf 1786062) (lf 1786062)) (node (lf 69826572574827) (lf 801717702841516044) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12147957893) (lf 3391869) (lf 9003056058540317540434) (lf 12147957893)) (node (lf 11363716799950966136882) (lf 8855419032465845207080) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1089988771796639890) (lf 1044923634571608090) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298262528114529304756) (lf 801718802353143822) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12684861595) (lf 6715371526736136437776) (lf 12684861595) (lf 12684861595)) (node (lf 12819325107) (lf 9298086854736732602422) (lf 12819325107) (lf 12819325107)) (node (lf 14967070875) (lf 17248600134) (lf 14967070875) (lf 14967070875)) (node (lf 1056889) (lf 891797393312530454) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40134926016521) (lf 3375405) (lf 9224263834251578359834) (lf 40134926016521)) (node (lf 89462576903014139050622984) (lf 9297996768450533867548) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 21743960136) (lf 88521021857818) (lf 21743960136) (lf 21743960136)) (node (lf 2007269) (lf 7305658325498614562824) (lf 2007269) (lf 2007269))) (node (node (lf 9961593105863934074890) (lf 3391829) (lf 115459861659686) (lf 9961593105863934074890)) (node (lf 12819226767) (lf 9371873817837565493278) (lf 12819226767) (lf 12819226767)) (node (lf 12322920481182758518798) (lf 801729253887852558) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507191861423) (lf 84671790792716) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 47832447049751) (lf 918813493921341456) (lf 47832447049751) (lf 47832447049751)) (node (lf 16443220149) (lf 9372026947921477763116) (lf 16443220149) (lf 16443220149)) (node (lf 48934106587207) (lf 1157522971775352868) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827377979483) (lf 84671925010446) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 86441664369572614550765582) (lf 9150485859658302554128) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8389107765) (lf 9150485882748046737466) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 1157562558757945448) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 801731996492808214) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92919001391241) (lf 3375413) (lf 6567788577942053109796) (lf 92919001391241)) (node (lf 128105521160357) (lf 6420223629252828135454) (lf 128105521160357) (lf 128105521160357)) (node (lf 127007486173319) (lf 801729253485199368) (lf 127007486173319) (lf 127007486173319)) (node (lf 1621357445551554600) (lf 8781541966586139164680) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 9346855575561) (lf 3309923) (lf 108863597101106) (lf 9346855575561)) (node (lf 11879702697) (lf 8855220874082240544808) (lf 11879702697) (lf 11879702697)) (node (lf 7583965263) (lf 88521021014038) (lf 7583965263) (lf 7583965263)) (node (lf 16175194345) (lf 9002758782482003574796) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269787) (lf 1144009971319816227) (lf 1269787) (lf 1269787)) (node (lf 104465954168998) (lf 7896134300734210031662) (lf 104465954168998) (lf 104465954168998)) (node (lf 5973401625) (lf 891803996489564198) (lf 5973401625) (lf 5973401625)) (node (lf 140204578857179) (lf 91268994875406) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1319057) (lf 6715371531134182948888) (lf 1319057) (lf 1319057)) (node (lf 4228341807) (lf 9372062984415078187066) (lf 4228341807) (lf 4228341807)) (node (lf 6376054863) (lf 6567671468958578475016) (lf 6376054863) (lf 6376054863)) (node (lf 3162383) (lf 1071965570347876374) (lf 3162383) (lf 3162383)))) (node (node (node (lf 42334217674763) (lf 3473729) (lf 8560181053094384680996) (lf 42334217674763)) (node (lf 26941055082509) (lf 8043564129339985739806) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485877768) (lf 1157503178955145228) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8255299691) (lf 9224470989938833129480) (lf 8255299691) (lf 8255299691))) (node (node (lf 7674638256168252850316) (lf 3539313) (lf 137450899849266) (lf 7674638256168252850316)) (node (lf 133602945179827) (lf 7600959370658021179432) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027399313) (lf 270358) (lf 14027399313) (lf 14027399313)) (node (lf 1675405039931916340) (lf 8781596011980690964492) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 120407060603027) (lf 1144034160575987747) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622839) (lf 9371864822732938641460) (lf 16711622839) (lf 16711622839)) (node (lf 9150562459341049888920) (lf 1157540564901183538) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16980599029) (lf 9002956941965119864846) (lf 16980599029) (lf 16980599029))) (node (node (lf 810742502202318980) (lf 6420178592157042720796) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12819226783) (lf 9372026965513663807564) (lf 12819226783) (lf 12819226783)) (node (lf 778321) (lf 8781289765007005958152) (lf 778321) (lf 778321)) (node (lf 3424537) (lf 16375513110) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 11074117765) (lf 3260709) (lf 7305712378589747757082) (lf 11074117765)) (node (lf 1035927981531660455) (lf 6862999529118679597084) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 2105533) (lf 9372026971011221946454) (lf 2105533) (lf 2105533)) (node (lf 1777825) (lf 9002704737087451774984) (lf 1777825) (lf 1777825))) (node (node (lf 1171471) (lf 3457357) (lf 8781451911086266007590) (lf 1171471)) (node (lf 61026049777679) (lf 8855274911780210950174) (lf 61026049777679) (lf 61026049777679)) (node (lf 1495245659191222284) (lf 10805673996) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 69826572574767) (lf 1071933684510277644) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295474309) (lf 3506557) (lf 134154512400466) (lf 14295474309)) (node (lf 12416622771) (lf 9372026945722454507560) (lf 12416622771) (lf 12416622771)) (node (lf 5973385299) (lf 1098962979258638362) (lf 5973385299) (lf 5973385299)) (node (lf 13872528070709319761976) (lf 1071934784021905422) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 8117414157133615939724) (lf 8855220860888101011472) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12550824091) (lf 9150548930943806783542) (lf 12550824091) (lf 12550824091)) (node (lf 138003407855771) (lf 1157552661676752978) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105593) (lf 1098962979258581014) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1188989886728896521) (lf 3506477) (lf 115459056353306) (lf 1188989886728896521)) (node (lf 89464347826477860678565896) (lf 8043699236229295472668) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1468220762757857351) (lf 137449759055994) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638257863) (lf 9002758780282980319240) (lf 15638257863) (lf 15638257863))) (node (node (lf 113809185431687) (lf 3318163) (lf 127554489745446) (lf 113809185431687)) (node (lf 8781505959783715618958) (lf 9150566932148176764958) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730831) (lf 1044923633766301710) (lf 16040730831) (lf 16040730831)) (node (lf 140203773255855) (lf 7305649320498383061004) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1252047979033116695) (lf 981868287690563608) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 31339772796967) (lf 7822230230848925761582) (lf 31339772796967) (lf 31339772796967)) (node (lf 47834326425623) (lf 1044925284308811812) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727731871803) (lf 7305649321597894688782) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 999887088878043278) (lf 9372026932528314974224) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12685107381) (lf 8043735281518988918842) (lf 12685107381) (lf 12685107381)) (node (lf 14832853149) (lf 1157562559160598638) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 1098969576328445974) (lf 3514795) (lf 3514795)))) (node (node (node (lf 6198790635083801870468) (lf 3359031) (lf 8781397866791225835556) (lf 6198790635083801870468)) (node (lf 8560118009301034123428) (lf 7527028273677414498334) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1035941177416278150) (lf 945844441561317384) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 128108608430249) (lf 8560235080896750436360) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44531361898505) (lf 3309929) (lf 9002956961756329164850) (lf 44531361898505)) (node (lf 11879686289) (lf 7822230227550390878248) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 141298384551958) (lf 5436448785) (lf 5436448785)) (node (lf 16846332147) (lf 7748434228663000907788) (lf 16846332147) (lf 16846332147))) (node (node (lf 50029725442059) (lf 1144014369366392867) (lf 50029725442059) (lf 50029725442059)) (node (lf 3825655849) (lf 9371873826633658515502) (lf 3825655849) (lf 3825655849)) (node (lf 5973286937) (lf 1044926383820439590) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663513274) (lf 8560090969007209201678) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1351717) (lf 7527091320773662916632) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 8855392028460266979400) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 8781280757807751200776) (lf 6375989279) (lf 6375989279)) (node (lf 3375377) (lf 1044950569250865174) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9887797112474236461066) (lf 3178821) (lf 9224263839749136498724) (lf 9887797112474236461066)) (node (lf 11879686309) (lf 9371729702649489375262) (lf 11879686309) (lf 11879686309)) (node (lf 128106595147913) (lf 1157509776025010188) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980517037) (lf 6124958620587021942796) (lf 16980517037) (lf 16980517037))) (node (node (lf 1466515) (lf 3408249) (lf 115462009143366) (lf 1466515)) (node (lf 133603213631667) (lf 9150485872852442087464) (lf 133603213631667) (lf 133603213631667)) (node (lf 1522266157846528083) (lf 137449758998550) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664576213) (lf 9003056020057410568204) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 981871590655615122) (lf 5829873768000938803216) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416524441) (lf 9150548929844295155764) (lf 12416524441) (lf 12416524441)) (node (lf 52232909905947) (lf 1098976176418750514) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827243663455) (lf 9003056021156922195982) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1026919682631049348) (lf 7600770212876601507868) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 516153) (lf 9298113889528636407886) (lf 516153) (lf 516153)) (node (lf 729169) (lf 693629111150755848) (lf 729169) (lf 729169)) (node (lf 3195163) (lf 6567779565245240213530) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 13355786375) (lf 3211559) (lf 9002812833374113513498) (lf 13355786375)) (node (lf 1384489) (lf 8043600157037493141532) (lf 1384489) (lf 1384489)) (node (lf 1450145) (lf 9372026973210245202010) (lf 1450145) (lf 1450145)) (node (lf 23757406242) (lf 6567779555349635563528) (lf 23757406242) (lf 23757406242))) (node (node (lf 43432789811215) (lf 3440975) (lf 7748524314949199642662) (lf 43432789811215)) (node (lf 11142328850567594819598) (lf 7600959365160463040542) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832738445) (lf 78067540344846) (lf 14832738445) (lf 14832738445)) (node (lf 69826438094895) (lf 6051225687487578062860) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 954848893111255172) (lf 3539327) (lf 130857453863016) (lf 954848893111255172)) (node (lf 134702859460787) (lf 7822230229749414133804) (lf 134702859460787) (lf 134702859460787)) (node (lf 134704738771155) (lf 10335035418) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905641107641) (lf 6051225688587089690638) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 52228882915351) (lf 9150395787665754980368) (lf 52228882915351) (lf 52228882915351)) (node (lf 9224227824150620029082) (lf 9150666024534118629430) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869901) (lf 1157559258746617938) (lf 6241869901) (lf 6241869901)) (node (lf 3195139) (lf 801730896981164054) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110510650499207) (lf 3440943) (lf 127553684439066) (lf 110510650499207)) (node (lf 97318121824393) (lf 8855419025868775440412) (lf 97318121824393) (lf 97318121824393)) (node (lf 179226167328839) (lf 639585922534457352) (lf 179226167328839) (lf 179226167328839)) (node (lf 15503777959) (lf 7748434226463977652232) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124955783) (lf 3473761) (lf 9224443984833743274022) (lf 113810124955783)) (node (lf 7583703087) (lf 9372026940224896368670) (lf 7583703087) (lf 7583703087)) (node (lf 13893165199) (lf 1157559254183215118) (lf 13893165199) (lf 13893165199)) (node (lf 1144046262788145326) (lf 9002749775282748817420) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 10330573028833030774806) (lf 981871586225446942) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 11437260579666835947558) (lf 9297978763947629002798) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 999917878962176198) (lf 1098968479837356068) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 67627146502203) (lf 9002749776382260445198) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1318945) (lf 6715317487938654404632) (lf 1318945) (lf 1318945)) (node (lf 12685058221) (lf 9298122885732774887482) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 1157562559563251828) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 945853783786012694) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7379454317793767399556) (lf 3522871) (lf 7305712384087305895972) (lf 7379454317793767399556)) (node (lf 8560118009301034107016) (lf 9297915704756752678942) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436416071) (lf 1157555955245629448) (lf 5436416071) (lf 5436416071)) (node (lf 132506789159081) (lf 9224317867551502254088) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 44533509398537) (lf 3244399) (lf 9003056040948131495986) (lf 44533509398537)) (node (lf 16174686353) (lf 8855256902879259574312) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 141301337702422) (lf 14027448525) (lf 14027448525)) (node (lf 16846315699) (lf 9224173754562449391628) (lf 16846315699) (lf 16846315699))) (node (node (lf 50031738740763) (lf 1144026463994478627) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825639449) (lf 9150548926545760272430) (lf 3825639449) (lf 3825639449)) (node (lf 16711885015) (lf 1098969579348983846) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 9224173755661961019406) (lf 2072701) (lf 2072701))) (node (node (lf 1315079681179164706) (lf 8043618169236979400728) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 8523341855) (lf 9150548940839411433544) (lf 8523341855) (lf 8523341855)) (node (lf 17114587355) (lf 639585915353808904) (lf 17114587355) (lf 17114587355)) (node (lf 3490065) (lf 1126015363751493654) (lf 3490065) (lf 3490065)))) (node (node (node (lf 95118293082253) (lf 3293509) (lf 9224317882944665042980) (lf 95118293082253)) (node (lf 11611185293) (lf 9297969747952281223198) (lf 11611185293) (lf 11611185293)) (node (lf 1044949476249747592) (lf 801729253753634828) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15369609389) (lf 8559928838321111941132) (lf 15369609389) (lf 15369609389))) (node (node (lf 14161436819) (lf 3506553) (lf 127556637229126) (lf 14161436819)) (node (lf 1089971177462849682) (lf 9150512894450206359592) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 120410953392339) (lf 1157515274522755098) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028021) (lf 130851279847436) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1286173) (lf 6198817656675055681552) (lf 1286173) (lf 1286173)) (node (lf 67624193450011) (lf 8043618185729653817398) (lf 67624193450011) (lf 67624193450011)) (node (lf 12765696389844770185242) (lf 17248436274) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 14093889002892771967038) (lf 130851414065166) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 1324083581899038754) (lf 8855148809891132719132) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 499761) (lf 9371909873022863589454) (lf 499761) (lf 499761)) (node (lf 106390194915959185433296928) (lf 945830694041600008) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326235) (lf 8781388854094412939290) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 1204357) (lf 3490077) (lf 7305658335394219212826) (lf 1204357)) (node (lf 127005338443943) (lf 7379454319987958022172) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564857) (lf 9372081009808703979598) (lf 1564857) (lf 1564857)) (node (lf 1826977) (lf 6051225685288554807304) (lf 1826977) (lf 1826977))) (node (node (lf 112711552835717) (lf 3260743) (lf 9003083054849314373668) (lf 112711552835717)) (node (lf 97318390243469) (lf 9371765731446508404766) (lf 97318390243469) (lf 97318390243469)) (node (lf 14631420108) (lf 1044923633632083980) (lf 14631420108) (lf 14631420108)) (node (lf 138554572898476) (lf 693631310174011404) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 10537345157) (lf 3277179) (lf 9224471024023693590598) (lf 10537345157)) (node (lf 33538661834789) (lf 9150548923247225389096) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605092909203) (lf 891801247240732698) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298276040563618513076) (lf 693632409685639182) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10478164998020239958042) (lf 7526983229984559317008) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685107379) (lf 9371846809433940754486) (lf 12685107379) (lf 12685107379)) (node (lf 14967070931) (lf 1071965573770756166) (lf 14967070931) (lf 14967070931)) (node (lf 2105473) (lf 738675003700232214) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122313) (lf 3375401) (lf 8781541976481743814682) (lf 1122313)) (node (lf 31338833174537) (lf 8043618171436002656284) (lf 31338833174537) (lf 31338833174537)) (node (lf 178126521466952) (lf 9372081028500401651824) (lf 178126521466952) (lf 178126521466952)) (node (lf 1908965) (lf 90169080578056) (lf 1908965) (lf 1908965))) (node (node (lf 43433863667727) (lf 3277139) (lf 8560235097389424853030) (lf 43433863667727)) (node (lf 12819226791) (lf 7896134291938117009438) (lf 12819226791) (lf 12819226791)) (node (lf 61028197523471) (lf 738678859104550926) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058031) (lf 8559982881516640485388) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 30238650343447) (lf 810727101253836816) (lf 137454926381166) (lf 30238650343447)) (node (lf 134702591025317) (lf 9150485875051465343020) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482325) (lf 1157562553523453978) (lf 16443482325) (lf 16443482325)) (node (lf 9445854496202495295672) (lf 8559982882616152113166) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 52228882882575) (lf 8855256889685120040976) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389107771) (lf 9372080996614564446262) (lf 8389107771) (lf 8389107771)) (node (lf 6241820701) (lf 1157555961688080488) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 1098968476816801814) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110510650499205) (lf 3277107) (lf 134150754304026) (lf 110510650499205)) (node (lf 97318121808009) (lf 9372026939125384740892) (lf 97318121808009) (lf 97318121808009)) (node (lf 118210990497927) (lf 738678858701897736) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129453998121) (lf 9224173752363426136072) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 927837191354318991) (lf 3195235) (lf 8560181060790966075442) (lf 927837191354318991)) (node (lf 7583703081) (lf 7822203205952626606120) (lf 7583703081) (lf 7583703081)) (node (lf 1712209) (lf 1125988427059118094) (lf 1712209) (lf 1712209)) (node (lf 13577380161132323012656) (lf 7748380185467472363532) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14564139161) (lf 927837185984806947) (lf 14564139161) (lf 14564139161)) (node (lf 855785096552530086) (lf 8855337970971087274030) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1777753) (lf 1157562554194542628) (lf 1777753) (lf 1777753)) (node (lf 140204713140467) (lf 8560036925811680657422) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1319071) (lf 6862900447727854010392) (lf 1319071) (lf 1319071)) (node (lf 16980091037) (lf 9371927876426256826426) (lf 16980091037) (lf 16980091037)) (node (lf 6376087631) (lf 5682227753418909384712) (lf 6376087631) (lf 6376087631)) (node (lf 3195149) (lf 1125997771565187094) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155085) (lf 3375425) (lf 97867541135396) (lf 1155085)) (node (lf 1523884) (lf 7379481342685233922078) (lf 1523884) (lf 1523884)) (node (lf 5436416009) (lf 1125988426656464904) (lf 5436416009) (lf 5436416009)) (node (lf 9150634525732254580904) (lf 9003083039456151584776) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 79724190736521) (lf 3457393) (lf 9224443991430813040690) (lf 79724190736521)) (node (lf 1378133375302656034) (lf 8855274917277769089064) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 16174948557) (lf 134151224066070) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867061) (lf 108861046964236) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 102815008792731) (lf 1080983764853276707) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639157) (lf 9371765743541136310324) (lf 12416639157) (lf 12416639157)) (node (lf 16711885001) (lf 1157562554328760358) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658288700) (lf 9224263827654508593166) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99517145063557) (lf 9372080980121890029592) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292335) (lf 9372026963314640552008) (lf 12819292335) (lf 12819292335)) (node (lf 14966972575) (lf 7305550239107557474312) (lf 14966972575) (lf 14966972575)) (node (lf 3326231) (lf 1099009158747635734) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1122437) (lf 3178789) (lf 9002758790178584969242) (lf 1122437)) (node (lf 127005875364007) (lf 9297933718055750565916) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548473) (lf 9298140915524447191126) (lf 1548473) (lf 1548473)) (node (lf 1810593) (lf 7748326140072920563720) (lf 1810593) (lf 1810593))) (node (node (lf 918828891648401540) (lf 3457353) (lf 7305712385186817523750) (lf 918828891648401540)) (node (lf 61026184060967) (lf 7822257243650597011486) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 1098966829160628236) (lf 1679437) (lf 1679437)) (node (lf 62129856929871) (lf 891789696731103244) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14295441541) (lf 3416479) (lf 127557442535506) (lf 14295441541)) (node (lf 11363716797751741530148) (lf 9150566937645734903848) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1089990970819895442) (lf 1044919784603189274) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9298276040562678857908) (lf 891790796242731022) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14832345243) (lf 7379454313390888255504) (lf 14832345243) (lf 14832345243)) (node (lf 138001528610995) (lf 9371900852629469298742) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003676356763) (lf 1126008769299300422) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056881) (lf 945840589646282774) (lf 1056881) (lf 1056881)))) (node (node (node (lf 40134926082057) (lf 3391789) (lf 8560235090792355086362) (lf 40134926082057)) (node (lf 89464347826477860678582308) (lf 9371783744745506291740) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 21743960140) (lf 141302814277665) (lf 21743960140) (lf 21743960140)) (node (lf 1876133) (lf 7748380183268449107976) (lf 1876133) (lf 1876133))) (node (node (lf 9961593105864873598986) (lf 3359067) (lf 9224317884044176670758) (lf 9961593105864873598986)) (node (lf 16040583343) (lf 8043735266125826129950) (lf 16040583343) (lf 16040583343)) (node (lf 12322920488879407095822) (lf 1157522970298957838) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 140203773452495) (lf 9224065668171392303116) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1252030385236410391) (lf 927820693310300176) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16443154597) (lf 9298276000423524368428) (lf 16443154597) (lf 16443154597)) (node (lf 48934106587159) (lf 891802896977936420) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827377979451) (lf 9224065669270903930894) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 105014032031887) (lf 9371846788543219826704) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094009373) (lf 8043699252721969889338) (lf 4094009373) (lf 4094009373)) (node (lf 14832853205) (lf 1157559260625666158) (lf 14832853205) (lf 14832853205)) (node (lf 3416479) (lf 891803990382395414) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110511187435657) (lf 3391797) (lf 7305658340891777351716) (lf 110511187435657)) (node (lf 128104447385737) (lf 6715371534432717832222) (lf 128104447385737) (lf 128104447385737)) (node (lf 127008023044231) (lf 891801246032773128) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621361843598065704) (lf 9002902895471056437256) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 26939175854093) (lf 3342691) (lf 9224263847445717893170) (lf 26939175854093)) (node (lf 11879702673) (lf 9150368779262130241576) (lf 11879702673) (lf 11879702673)) (node (lf 5436465169) (lf 90170758299670) (lf 5436465169) (lf 5436465169)) (node (lf 16175145169) (lf 91268860657676) (lf 16175145169) (lf 16175145169))) (node (node (lf 17044376608779) (lf 981883680853491747) (lf 17044376608779) (lf 17044376608779)) (node (lf 104465887019174) (lf 8855364992568851546158) (lf 104465887019174) (lf 104465887019174)) (node (lf 8120901717) (lf 1157533967026012198) (lf 8120901717) (lf 8120901717)) (node (lf 140204578660539) (lf 9224119712466432475150) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 303139) (lf 7379454317788934766616) (lf 303139) (lf 303139)) (node (lf 4228341791) (lf 9372080998813587701818) (lf 4228341791) (lf 4228341791)) (node (lf 8523604055) (lf 7305541231908302716936) (lf 8523604055) (lf 8523604055)) (node (lf 3211535) (lf 1098987168514752534) (lf 3211535) (lf 3211535)))) (node (node (node (lf 24740957921293) (lf 3506497) (lf 8781541981979301953572) (lf 24740957921293)) (node (lf 11068316686594672459788) (lf 8855220868584682405918) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 128107132035271) (lf 76968028717068) (lf 128107132035271) (lf 128107132035271)) (node (lf 199019792810091) (lf 137448081276936) (lf 199019792810091) (lf 199019792810091))) (node (node (lf 7674638256168252850312) (lf 3178869) (lf 8560235114981610897478) (lf 7674638256168252850312)) (node (lf 133603213615283) (lf 7896107275837910876200) (lf 133603213615283) (lf 133603213615283)) (node (lf 16174948497) (lf 1318934) (lf 16174948497) (lf 16174948497)) (node (lf 1675407238955171892) (lf 9002956940865608237068) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 120409073885339) (lf 1144046255204073507) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622761) (lf 7822347327737772490804) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 1044932980890206258) (lf 1794139) (lf 1794139)) (node (lf 16980549853) (lf 115458251046926) (lf 16980549853) (lf 16980549853))) (node (node (lf 1026919682631073957) (lf 6715326497336932417564) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 17114325167) (lf 9372062994310682837068) (lf 17114325167) (lf 17114325167)) (node (lf 1056863) (lf 9002650693891923230728) (lf 1056863) (lf 1056863)) (node (lf 3473689) (lf 1126034055449444374) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1351813) (lf 3309861) (lf 7748434236359582302234) (lf 1351813)) (node (lf 1035923583082487942) (lf 8043591149838238384156) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1515697) (lf 9372062999808240975958) (lf 1515697) (lf 1515697)) (node (lf 2105553) (lf 84671522357256) (lf 2105553) (lf 2105553))) (node (node (lf 17043571204107) (lf 3490125) (lf 9002812839971183280166) (lf 17043571204107)) (node (lf 11142112670088899641358) (lf 9150422816960100646942) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1712333) (lf 9396297740) (lf 1712333) (lf 1712333)) (node (lf 62129856700463) (lf 1098955282677153804) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295670941) (lf 3539325) (lf 9224471030620763357266) (lf 14295670941)) (node (lf 134702591025331) (lf 9298275998224501112872) (lf 134702591025331) (lf 134702591025331)) (node (lf 6241820755) (lf 1098966830100152346) (lf 6241820755) (lf 6241820755)) (node (lf 113643749955257345633878072) (lf 1098956382188781582) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1302559) (lf 9150368766067990708240) (lf 1302559) (lf 1302559)) (node (lf 16845856947) (lf 9298122883533751631926) (lf 16845856947) (lf 16845856947)) (node (lf 16846119067) (lf 1071972170840522834) (lf 16846119067) (lf 16846119067)) (node (lf 2105585) (lf 10334978070) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1188989886728962057) (lf 3522861) (lf 9224317877447106904090) (lf 1188989886728962057)) (node (lf 101716168335525) (lf 8043708243428550230044) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468220762757857351) (lf 725156514947497992) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638257831) (lf 91268592222216) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938927759) (lf 3375457) (lf 9224416963235979001894) (lf 96217938927759)) (node (lf 1450033) (lf 9298140884738121613342) (lf 1450033) (lf 1450033)) (node (lf 14027448463) (lf 1157552657113350158) (lf 14027448463) (lf 14027448463)) (node (lf 1144046262788341966) (lf 7748371178268217606156) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1253401) (lf 981870486713819164) (lf 1253401) (lf 1253401)) (node (lf 34638307680295) (lf 7600878309163263246382) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748167) (lf 1157552658589745188) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243630683) (lf 7748371179367729233934) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 999903581619609754) (lf 9372062961325334003728) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12685107373) (lf 9150539925943575281722) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 16375881844) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 11140382742) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379382255801213173892) (lf 3408183) (lf 9002758795676143108132) (lf 7379382255801213173892)) (node (lf 8560081976655523119240) (lf 7600815249972386922526) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1035945575462789254) (lf 1157540562082611208) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108474212521) (lf 8781596009781667708936) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44533509398543) (lf 3342697) (lf 115460666966066) (lf 44533509398543)) (node (lf 16174686381) (lf 7379517376979811090472) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 97867339808790) (lf 7583965257) (lf 7583965257)) (node (lf 16443662547) (lf 8560090967907697573900) (lf 16443662547) (lf 16443662547))) (node (node (lf 50031738724379) (lf 981886979388424227) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825655833) (lf 9150539919346505515054) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 1157552658723962918) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663316666) (lf 8781451897892126474254) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 29140078370853) (lf 7896026202248525037592) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341879) (lf 9371900862525073948744) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 9002641686692668473352) (lf 8523603999) (lf 8523603999)) (node (lf 3408145) (lf 1071972167417741334) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9887797121270329483274) (lf 3195205) (lf 8560235096289913225252) (lf 9887797121270329483274)) (node (lf 11879686285) (lf 6862999530218191224862) (lf 11879686285) (lf 11879686285)) (node (lf 128107668906121) (lf 738678858970333196) (lf 128107668906121) (lf 128107668906121)) (node (lf 16174915757) (lf 6567680478356856487948) (lf 16174915757) (lf 16174915757))) (node (node (lf 1728659) (lf 3424633) (lf 9224317901636362715206) (lf 1728659)) (node (lf 133603213598867) (lf 9298059825442386935848) (lf 133603213598867) (lf 133603213598867)) (node (lf 185823237144659) (lf 141304022384662) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664576181) (lf 127552744914956) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 981886983952629915) (lf 6715317483540607893520) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622825) (lf 9372026952319524274228) (lf 16711622825) (lf 16711622825)) (node (lf 67626341195803) (lf 1157559256599134258) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827243663423) (lf 127552879132686) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1368103) (lf 7822131141761518780444) (lf 1368103) (lf 1368103)) (node (lf 516145) (lf 8043744299713359953998) (lf 516145) (lf 516145)) (node (lf 1056857) (lf 738665108095549448) (lf 1056857) (lf 1056857)) (node (lf 3244315) (lf 7305649328194964455450) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 11208351879) (lf 3227943) (lf 97866870046746) (lf 11208351879)) (node (lf 26940786663461) (lf 9371765730346996776988) (lf 26940786663461) (lf 26940786663461)) (node (lf 2105521) (lf 9372063002007264231514) (lf 2105521) (lf 2105521)) (node (lf 1892581) (lf 7305649318299359805448) (lf 1892581) (lf 1892581))) (node (node (lf 43433863553039) (lf 3457359) (lf 8781541983078813581350) (lf 43433863553039)) (node (lf 11879702695) (lf 8043681222930297585694) (lf 11879702695) (lf 11879702695)) (node (lf 1679501) (lf 88520215674894) (lf 1679501) (lf 1679501)) (node (lf 13503521126143666798638) (lf 6125012663782550487052) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 954862087519273106) (lf 684626310546522128) (lf 9224444021117626990696) (lf 954862087519273106)) (node (lf 12148170917) (lf 9150395803058917769260) (lf 12148170917) (lf 12148170917)) (node (lf 14564368595) (lf 10805788698) (lf 14564368595) (lf 14564368595)) (node (lf 1153058410180968664) (lf 6125012664882062114830) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 34636696870927) (lf 7379517363785671557136) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548349) (lf 9298239977124063477814) (lf 1548349) (lf 1548349)) (node (lf 8389369947) (lf 14094180434) (lf 8389369947) (lf 8389369947)) (node (lf 3219847) (lf 891802890870751254) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92919001325703) (lf 3457327) (lf 9224416956638909235226) (lf 92919001325703)) (node (lf 128104984289447) (lf 9150566931048665137180) (lf 128104984289447) (lf 128104984289447)) (node (lf 118211393167559) (lf 1157503178686709768) (lf 118211393167559) (lf 118211393167559)) (node (lf 1071984270166769830) (lf 8560090965708674318344) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 113811198828687) (lf 3490145) (lf 134151559610406) (lf 113811198828687)) (node (lf 3288703017) (lf 9372062969021915398174) (lf 3288703017) (lf 3288703017)) (node (lf 16040845519) (lf 9529729038) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712428351662) (lf 90169349013516) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 84628054252200188107210760) (lf 1080950779503992862) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11437260579666835849238) (lf 9371765740242601426990) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 122060287959250) (lf 1157559255659610148) (lf 122060287959250) (lf 122060287959250)) (node (lf 13946306041455445884986) (lf 90169483231246) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 270367) (lf 6862891440528599253016) (lf 270367) (lf 270367)) (node (lf 12685058205) (lf 9371909862027747311674) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 16778535034) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 1044932977064558614) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006739467) (lf 3359035) (lf 7748434241857140441124) (lf 1006739467)) (node (lf 12550791341) (lf 9371702681051725103134) (lf 12550791341) (lf 12550791341)) (node (lf 5973286983) (lf 1098966828892192776) (lf 5973286983) (lf 5973286983)) (node (lf 136904835670185) (lf 8781695088973470040072) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82209907356971112272592904) (lf 3285391) (lf 127555295051826) (lf 82209907356971112272592904)) (node (lf 1466419) (lf 9150404808059149271080) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 127554154201110) (lf 14027448521) (lf 14027448521)) (node (lf 16309182643) (lf 7748524300655548481548) (lf 16309182643) (lf 16309182643))) (node (node (lf 10404224882845128286218) (lf 981897974504865827) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8120639541) (lf 9371909855430677545006) (lf 8120639541) (lf 8120639541)) (node (lf 14564384921) (lf 1157559255793827878) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084829) (lf 7748524301755060109326) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1315079681447600162) (lf 9371846792941266337816) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 12819325111) (lf 9298122893429356281928) (lf 12819325111) (lf 12819325111)) (node (lf 14967070879) (lf 5682236760618164142088) (lf 14967070879) (lf 14967070879)) (node (lf 3522833) (lf 1071984262045827094) (lf 3522833) (lf 3522833)))) (node (node (node (lf 112710479126669) (lf 3342661) (lf 8781695104366632828964) (lf 112710479126669)) (node (lf 1417381) (lf 6863008537417445982238) (lf 1417381) (lf 1417381)) (node (lf 1044953874296258696) (lf 1157522970164740108) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16980222125) (lf 8781289767206029213708) (lf 16980222125) (lf 16980222125))) (node (node (lf 10537345171) (lf 3539321) (lf 9224416980828165046342) (lf 10537345171)) (node (lf 1089973376486105234) (lf 8855392010868080934952) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 133605092925651) (lf 747686059164614682) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641074869) (lf 9224443970540092112908) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 33537051025421) (lf 6420178585559972954128) (lf 33537051025421) (lf 33537051025421)) (node (lf 67623924949019) (lf 9297996782744185028662) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832853203) (lf 1157562555134066738) (lf 14832853203) (lf 14832853203)) (node (lf 1153061709118554302) (lf 9224443971639603740686) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1324087979945549858) (lf 9150296715071022415900) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 466993) (lf 9150666037728258162766) (lf 466993) (lf 466993)) (node (lf 1827037) (lf 1071931485487022088) (lf 1827037) (lf 1827037)) (node (lf 3375389) (lf 9002749782979330211866) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p39979 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24043dd5253822a05d2928c7930f221d4c2ca82e495ab2b5421d524f867245ca926c7910bca186a925c65b0e4d492616981e104a5283e92483a70746283a924ca0b076228b2923c78d0a9617142fe524589ca11ea8ecd1d90311488630287912441490e2068605037149061dc923f8786099a91ec5fd0efa246445b523b83920ee41ef8422a4730f9c91bc203069948d612f808aa4670814129523190d2100a917c0f302e548b6916809f013a299a916ca9d01362d0a915c25304ba18dc10d522983c20972913c5af02394896221800aa44703cc08d52218d72131290fc7b7118547e63d888f6a3b317f4400890f11712c9e8fc8182905f243c4174b25964a2c9c3c691d8a43b07242df80890329486e48788ac917f1ed445f85fca43320d444bc8c1112d485e1a984030efa219c48cc91b12311f8648187e0a41f100c907830aa42b243c427521384b6008c24052118806483e427890f10d148362b38724a4170f7c1f091f3804647ca904c165114a1fde47987f698f30a9c134465f8cbe1c9a63bcc7918ee108a903c3df04d135166a28d47084548160e591e70c26108a428c8f910a1480e36a8624a40307841de8330a3ff18dc31251fd8c4e18928fdc3bd05a6108a0d9c1c7036547e640384030f6a21ba8fbc023001547d6192823703e547ce31e821aa3e318ec31251ef8aca479a8f6c31f023547ae36e8624a3d3072c2b4814aa3cf072c0a551e5838e0f8c0d951e384fe09928f0c27f04cd221605791dd1109477e31c8624a3a30ecc8e851dd91e61f428edc4a509194766299852f0bf9475e18f82fca3ab03dc005485f9236217a8e9c39704d11df63c4877ca3a31e2c2d68403031221a48e7c90f1001473620188e711d221b2482c8f31209472e142808aa39309f404551c78c6218928e2c91b1135470e5dc81fca383231c30e51bf90421f8e46f87e2a37b183430280fd01f21662573c6170842107c04080ec8e631e4c3c887310e661ce439e8c2095c71e5c3ca8ae915c6190c57347318f261e448de8bc70e622f3a8dec7370e562f12172c7930f22466417251afa35e10e28ddc8b511111e863d08002a373006406151b7a2c2206a8dad1530fed304e3cb8795182546ce07a800a8f5b1eb443f47a980061e9e3d487a6a3571eb441251a3904a10f456ac7ad11151e7e3cf888308791fd60cc8165015e1fd43e7c9030f9d0b9656a8d7d05ca1e4c3c886210eaa0dec3cb861f0d720a348b3917295ab0b943cb87930f222b548d1517383a245cc1004ad585ca1e5c3c9879123562b528d8c1d10f2e1e54330866308b6087421c81fd235f222445a8822a357129417287970f2a15bc2c884bb1b1a36848d5879f110610e422d84611b5646b63198660a3571e543c988a309f2144c28c8db90daa1c128d4c7970f2a191c3248b9c9827191c3248c12a34f1b6c8d2c5910ea5468e35b86bd0c4646143aa51a1887a467e27d8c7f9106240c4514ad58eae1d4c31191850d710b960e887970f261e4417287570ea6188436a86db0dba2b546bb8d6d1a0a14643408683091e0a1463f8061233b10bc8c9c8750f361e663cc8002960709f40fa4ad586f61e5c3c9868322ee09ac6dc81d11a8645748b181d10612077a172c7930f22164417291930c421d541cb8ad496031eb440c4ad58c5a35b40fb87950f26184c306841f083610542948d770a3218bc3138d2d066235c412a822515aa2c0c3738b00a327464c17285910ade1e5c3c986250daa1b746b68d770a3213e4450879b10ea1a048cdc48f085d466636e9197872e1d528c9c7930f22188c3aa8397232546568a388a0a3270b946be51778f2e1e4c8bb513f800644fc0ef4b8b8d3a1a545c551918c46187c3ca8793232213e428987051b7145e60e89178a323188c30f81d10f2a1e4c45487a910920ba4173833906061c1c675518f8c86369a8c6c6e70dca0b9c8bdd17b09f1462e45a88a89197232c30e51898c3a13e4465c8cb230f237c453518584be1a0a8c1c01703e945de13f868285cb16448bb86d50ea20b946d051818f2e1e4c8bfc4850d010b961728db89747116c22a42e5a2ce07dc16f840d08360d1c0e8856f05ca1e944108269051a0802172c7950f26211c45382e5174613e25dcc61d103a240c4634bb78f2a1e4c5db86e7177145de3c987910eaa0dec8bb517d89f60ba48bdc8a9116a21228bcc295040145de16f81f703a21e5c3c8841b081a0d148b3917705d221143cf881d040236cc34d8691174145de0e89156a2eb08940ff51578c3a455c1744ba38dd21bac5d15173903a1e7c42282e8a2e3005c091516f8c3e1e5c3ca86170c2618d423d866aa2db005c005516b83a20b8c1009169a26a21128b3c33919e54596465861ca2c7210c8b0c901101d457e8ae91570c39457618482e68f8b24043e2515b8f2e1e4c34051598f2a1e4c2918704a2af232c8aac8df108d454e47987a0a2a300f4077514f81ce0064062514d8f2a1e4c1908706a297008400551499a7e08946d44b118f2e1e543c88b1916221a545675147920221d28a2c0fd0601450e1918706a283000c89fc80f12021e6289ec019001544ee30e843d2273231c89bc90311052326464861c96671e543c98b3316a21b9c5a9513592062072899c7970f220aac35c513183a20802897c52b09e944b60e982e4a257107c20d820304a9) (ReplayFast.packedGroup 6 0x49fe19c8234a4fb0aa410b4047808a011c33547df8f6e1f7a93cc02918b5484e082800aa2b3188c3834d378c2e184c20f841b0086484a5f7c631065e460a5f6c6170842107c02880f096db1d541cd82e4967f18ac3cb87950c6e08ec331495d918a18720f5d27316da0c0c3c987970d0e09ac3c8895d0f2a2fbc5f88bed03d61b9493c915b0c4e2cfc32191591a852cfe59f8d36a4f31e4c3cb827f0d0d07ae5b687930f2e1a1c3c8895d0f2a2fbc5f6927903d61a025b6c7930f2e1a1c3c8895d0f2a2fbc5f88bed16da49cc373827f24f149ee079800aa4f31e4c3cb868704d634fc8ad86271b52190c3229275885620640ed52738f2e1e4c3168680a4d3200448787eaa3ab1ecc473466b8cd6187c334470f98a6118462d47098e1e18843844ba5883e106c12a825b002244f25d0c7970f2a07ac0f0866a973304040054b8f8f2e1e543c986290e0a188c3304b878206002a5b3c0e513531f643d887ed028117ee8a38880846b08d431391d51b5508d63c88795174a184c30282350bf6152c29f8b988bf708d43c987910f2a2e945d386130c1a17ec37186e50a522e3a2fdd1d50f221e545d2879717421e4c5d387870c2e108420f85fb143e07042d683b3088a1dac1ff836306ca243448a8ae113b61ebc3da88e3100e1b2c0c484d709b6019c5c389a900a603c22fdc7970f261a0434191d50f221e545d28ba10f0e17ec38b88f511ee23f43d787b10f6a243447287f116ce276c0e18141004e486c4d4925f8592136c3654b678f261e445d38787021604245c78b670b4a25561d6876a8bf70d941af89db02122d9a222c3b30b5a1c5c3b588f5051f243c48642358f221e545d2828f15c20d8c27887970f261a0434191d5174e1e1c6d78b8f12aa497c22287170dce2d9c11a85fb243626a4014811113b5486e30b8421083e486a2fdc7970f2a316c8b78662846b1e443cb8ba1058e1e545d2836323aa1e1c0138235105220ac3d887b311ca1fbc36585fb09ae136c0a08b871352013c4ed44458f0e1e4c3c88ba70f2a2e948ea84f1051e2b841b18daf12aa2e3c3cb8ba1058e185c30985f50a96154c3658b99170e239427f87b10c4a20a42228235004e11ea92fc7910f2e2e841638795174a0d8c3c986810d0647543c386170842107c47b88fb0f621ecc472882b0d9608d426d80271352486e04080f09b5f1b942a785a50e2e146c90d88f492ab0a3c3cb87930d02123c341826b23aa1e444aa8795174a2e9c5c78daf0a4636a43738b3f967e10ba6d7c7910f2a2e9424789550f262e9c3cb86630c6e18cc335862308b6497c18186e70e0e357c6d792511b7a499e3369268a4bf1e444aa9159884e2cfe43f8b0103bd0a3e1478a878dae456240cc8170f5b22d443e428f8f221e545d2925f170e154c3cb8ba109ae08743c98681091e1a0c13591d512aa2e9c20d828f16ce48040f086df01fa18941808db90dca2e3c08889db150e34dc0ec88190f5a10ba543c7930f221e545d2836503861e5c34191d517421e1c20d86372492009c0a087ed0f62239436582bd24cd0a3e3c88795174a2e1c2a987971742135c3c986810d0647545d38787083e103437383ad06be36a438b86610c6e18cc47a88f71abe36bc3d787b1121a23943b586cb0b5a0a3c1648a1f167e26a404482b501662a1a92fc7970f261a0c3c88795174a2e9c20d927324ea195431286df24022d9c37387970f261a0c20f841b22ee0a145438c910086497c00f8252a4eb1e443cb87930d0649cc8ea8795174a2e9c20d8da90dce2d9c90080fd24e949ce30b86130dae189432a927308f149c68bb825ca3ab49c43c8879717421e545d28643170e191457086410c2e184c24180430096475293ac7970f26107c20d868303c20974021926ca4e349c43c8879717421e545d28643170e191457086410c2e184c2418043009646ca938d2710f221e5c5d08795174a190c5c3864515c219043c98ba70f0e185c309860d0836105493a862f0a52120c1988b8f004e014c5b386e50a9e16944ed83ad06be30c43b58917028249de3db87f2a4eb49c43c8879717421e545d2864515c21e4c20d86830d0248043c88795174a1e5c5d08643170e191457086410c2e184c30685290906012c0298125024202245c052738f2a1e4c20f841b0c4a1c1c31e81e104a949c63c88795174a1e5c5d08643170e191457086170c82184c241805313b601444d480270f221e545d2855706ca0714371878724df05043f887b511fa1c4a936c04b001549ae1978706a4d310ac930c61d10ea496e48088c4950f2a1c92d8d890f22185c309800b001e318423d8463170d496e07b926097031834210841517012a1e3c8860d0842105492d8a87143e2e060798194950f1e443028421081a49a45c080f31a3605440db8a86a4d31e443028421081a03cc68d80f524ba33ac0db8d5f150e18f40cc821b055232f292dd25b0015499e12f8b3ea4b732442108617083e003c078925f097a0314154925aa4cb061c931c8070f6a24543b5526199d636743c886130c0a362429e85351731497e65e87910c2e108420f8c6101de03344d4525d882a1034172839ca4b7005c6af8791083e106c69f800f18c2094c1118ae0a4a31b6c92843998dba0e6407c8300a29b1b648a6525989f6229e00188a711be1e8a92bc39902e5495631c84588f77)) (q (ReplayFast.packedGroup 6 0x118c5f392bb22da2c9457c825d16f3189c9444b258f2e1e5410e86450cd636a221ac0df021a1b9421a85130c2e184c0078b2508f22de46d48d8908c24aec0054b8f83c21a0a3d9cd771abe106c20687b319d52de600787950f26107c20d862d0e12450c382832f136e188c5bc8255171e015c57382a9250e086a5c7c00f17312de60078b9900b12c9620d840d0c4e4a046dc9143157f0d1c8b3823493cb1ed40e187f10281037e08686e50a26037c4f286271b721e5c3ca87930e0a2e3c31180430cc5279600d86170c26106c206847913ca22b46d48ce11aae18b48a187b31ae1279600d8009000a107c20d840d007e0954090832f063e33ac6af8d770f670d1493f40df81be043437287970f22185c30986050842107c20d840d08f603bc3d9813b136e31846d48cbd08d622b44d7825b0416081491081bb245926de3cb87930c5a1a0a3d9c617083e108406f80ef0c26043421a8513083619f48f387b2915b1e5c3c888ad0c864a8a456c7970f224a7c5f347b38c26185c23d8009000a1e5c3ca81210f6619ac5d092888f67184c30b847b0f22277c387928b252226bc28d8af88e1f107c20d92288a37191493c40df8012001408686e5086a144c3cb87950f22185c3098421083e106c20a840d012a006400f847b240a047409080df01e2146c924928b0cd64a444d78af90c8a316c01489de8a37184c30b847b0f2e1e4c3c8841f083604ec341825b0c5a18bc9458c611abe34fc948822315f1037e20f840d082a106c90286130c2e11ec3c88067011201fc09d89df04b64a2c94889af09b6037a09dc7970f262de206fc1c50a9e1b943cb879106ca04ec06f80e100560b245f3413b838a16943ca87870c2618143eb87d90fb61ebc3d887b3115a24343f688bd0a361dac0a0813d09e20ec4015853d1649043621a85a50a261e543c892bf021a27942a8813b000a002408e8121093e1c3c3ca87910f0e185c3068421083e10540ca814d19ba4a34076848d180a26dc0b4816f157e2f342ea809d079e17f40d592b9116d4a363c887950f2e30943c386170c0a10842068485183e17444db82c9098a1a2c36388e70f6622f42fe85cb03762afa66ec0090f2e1e4c20d8019003e4a345d2924916f3189c34145d18c2e108420f85d08e1f1e443ca8797184a185c210841f099a136c60289b7093e174605a80ec82774afc21a85a50e1e009c00787910f2a27942a88797184a1814210840d001603cc07b92b7027606dc60b84cd157e04a46028cdd090a13cc60f413b8f2a1e443c386050842103407992b7036e305c55f81290ba204ec524c5fd11671fb447c88ba8e1f1e443ca89e50f2e144c3c986170c26108420f847b251a2fa445980f1136e00ac3878627171e1a0c9448c6117424af2459c49f0869043695f87950f2210d42d292c314920ecc96086eb16f2040408688b300154b1e3d987da9167107c20d8415081a48143c8879525962afc52492c7180a12140ba88b2a597184c3028421083610348f392c9803206ea459c7950f224b1455f92c9180a121460f81530b96061c28c88090af61edc45952c9883e106c20a840d240a4b1e3c887950f2e309401c8019008200fc4db8be9163219ac04e8647196d4b163028421081a06da960c7950f224b0c52483b3257e169428987930f0e18343028415081a1dac48a87b5100e061c0a692c50202043400592c10c5a450c38286d50dae0e742cc8bcd02ae307a962c7950f261e4430b86130e1236249628123001e11ec630846317d14b166c487950f2203dc95b8d9d19d614d460b52c38f2a1e4407f8107021604245bc86eb00164b066c486170c264b04020847aa5831e5c3ca879117d2118c2308c611b5200fc33552bf8f2a1e440e081c314922794085810918624af63758b78a573246c40552b78c26181407b853c886b4ae43c987970d0e09ac93981eb0f22185c309841f0836456c317862708f24adc3728d891a7e36a421281cf0c8a076c57c880f04aa09743cd801b001e220421a52bb9b121e44309860501ee367429e8ceb0a6a2f8221ac4890016129407b84351b3a14d467552b983d61e5c3c886170c2610945f384790c4e456a95bc7950f22185c309842508f22fa295ac14124d20622959c37f22ad34b60e781d31a594ac63d18002a55f003c00552ad883610341a2528f8e1e11ac947526b8c26185c23d87970f2a1e4c314866b0cc24a24311926aa5571c1c38292138232484a8a1c7950f26450a954c00b01e61662953c0f113694a96086800aa547192458a52a1a2da097294fc64515f1042e3ca87930216042438449df8c2e184c24187970f2a1e444f189e52522277a94ec02d18b54a6e3c987910f2a30a43cb8c270c2e184c2418beb0c8600ac62d52998f261e443ca8c290f2e309c30b861308f645649488beaa52f0024002832f0c62046c01f81f2a52b0d3417e5293883e106c20a840d00364812948c6430e1e4a3e2318d84a51b1e5c3ca86130c2e11ec335879117d2279458c802f0e1d4a2e3cb87950cd61e4461289e3162a2f9c324802f18b5459e6be91671ac5456631487970f2a1e4c5c78661022e4562944c7970f2a185c309841f0836094c23d86370cc14a1e20d840d06914a161ce8268909f1b9c1d6830d0e2e213c48788f4a50710bc40c81dca5031e5c3ca8637048a198a8a1c6d92285) (q (ReplayFast.packedGroup 6 0x1ebc3da87eb1172201c2fe8b25092207ac2428c01099e132c4da8be701e22fb40278027162a278c1b181408ba31e443cb840d0c0a33cc21081b7157a06740cd85d118161e443ca8797184a153c3c98c27076616b40e0807d0f0e185c210841f08361054206800f01e2481465089b513c61ebc1b287eb10d222e40a0840301ba17f22e8c7910f2e10343028421036e2af4309810f13c604a460a82e389fa14fa119c7910f2e10343028cf3084206dc55e819900fa107c20d841505c608cc0f584890ba226d40388c6d0032007c9028c3904a633ac4f142338f2e1e44242823318010b8e679819902fa184c20d87b105c6479c3db929719790b8e3cb879112de33cc0a7819900061e8c3d28847001200140a8817d13c6046c0938303063e0b8c65747b18f2e1e4420f841b082a103400c8021003e48142a5ca3313c508ce3c88797081a18146798421036e2af40a88bcb029e06740cc807d0c2e107c20d84151aee242c48689110f721ebc3d8889b1172152c00c801f01e2481412989b513c62c54119928a8a971e4c3c88797184e16b40e0807d12de1e5461287870c2e108420f80ed136a133c00185fd09561eac2a5855315a935de3c88797081a181421081b7157a33cc3c987910f2e309c1d985ad0f2a30943c3841b082a10d43b58b770dc60cc417587b7046a049c4f14d71817a490a69fc62f22ed33ae0148b1499431e443cb890d0f26309c1d985ad0f2a30943c386e50ed503fe0e0818880fb03fc009807d236520ae474882a9863004c13e81f096cf070c95a40ff8f221e5c5b38abd01fe278c20d840d19e6049c1a4823497af100c09f886b171f23e43f64b6b802649ea5b3c07d0026002c07992c49697004c0054b2d90d6100a551c7970f2218e435c48f78f2e1e543c8841f083618cc330862b24661ae2427c7970f22107c20682050d6e0ad2223c009000a1e5c3c887950c0a108420f841b081a008401181bb04b6094c55e86350c56111c3308c15244a04a4600809d194108ce16280290f221e543cb8c2506ca155c0e186170c261fb4414813f022e1204320823303ee28ca08bc009000a1e5c3c88605084210349128021180230fc0dd809d157901f63c887950f2e309407f89e306ca155c0338793184e106c20a811707fa0ecc1d683b1148e2ddc596818b243a01f40f589b509aa26bc013802b00522f9c58a8d372492078432b80232511045e3c887950f2e309407f89e306ca155c0338793184e1e1c210884f0be616b42d285a9148e302c0f5818b022e022403f8b77165a26d437382c110ba490c55e88f70e2e19044d7802b00522f9c69b8b14935f070c5b347d98fda23e43ec48f7838623dc47e87b10f6a1f6443587f101c2100c0d2813c90bb1e4c3c88797184e1e54612811716ee1b9c4f186130042006400f924515462f9c8ac802b18c1213e3c887950f2e309407f89e306ca155c3c389af0042006400f8aa30c82213c38b86e314662172427c7910f2a1e5c61280ff13c60d942ab81c300ce1e4c61387870c261814210841b081a23d447e87af0f6a20043f88b25027a291c0c581b7157a04a40938c15046a14f41a284f105be36bc4278af99816045c5bb4aa38c2e184c20f841b04b612049454a338f2e1e443098605083610342a1834d13bf30540958234935f1e443cb8605081a10840dd8abd0f2a309407f89e306ca155c0e18793184e277c60a8129027a21743f586e30f5e26ba4efc7910f2e1814206842103762af407f89e30c26150c223c7970f22185c210841f089600742238c0101de2f9c4da802b013a30fa42ec7910f2a1e5c61280ff13c60d942ab81c300ce1e4c6138ceb027a1b9437387eb18162ddc3d7811710022c9452347b78f261e443cb8c270f2a309437286e7181604445bb433f91fe0cfc3db885c90ab246c42a40ff883e106c20a840d240a003403387970f221e4c6138795184a03fc005803f00824b2c01c8019162a19ac4568abd136a0d8c6178ce1196e0b140d2819923a234440c58a4681ff10843c987910f2e309c3ca8c250f0e1834302840d01e603dc081810101fe06dc6058b770e12291c55e85a50dca0eb46188b251a36201c0a987b5183a24542cc87290ecd26be3c3890d0ed51c3e6c48ceb0f2e1e4430986051b3a14f409dc535182904361b2926e81bf23043f840b18f2e1e5430b861308f602c4313866b027609fc94440b18c26185c23d810d01be1e5c3ca87910c1a108420f928f17ce2fa45eb852901ee2e3c6178da90dce2dac08b8111023228cc4ef83650e1e2be4163851b135e03c4077806723a2002c05880b315460f645a5470fa51e184c30b847b0f221e545f4810d171e36a43738b6b0f2e1e4c20f841b04ba1c3c66ec62f0d052e3e306810d0c261e4406f861708f64a3c5eb852901ee1e545f487970f26107c20d88ad04ba096c00b862f171e1a04341921b0e1e0a2c4d78b6b0dce32440668b9919792e3e31787950f222fa445687970f262e3c6304c058c8e4a725c7c6e7171e2daa5d0c5ad0bf92e6600f800a964b0ecc0c4495581ee143221ac6e712a904363ca87910c2e184c23d926b251e2fa4935862d083e106c93886130c2e11ec9358b9881bf1e543c986170c26144c08686e501be10d423d8b250e1249ac4db870f173322b46d54b258c26185c23d87970f22107c20d8c611b12) (ReplayFast.packedGroup 6 0x22bc461857b248e13c460c844b0a79060e03e84db059207143c98791030602742ea815101c22f3c3ea891b113612bc34b825f16c91f6e03e87910f2649cc04089b909b60b240448a4b00ce05345b580f30fb64b2c56081750306121460347db81e649cc03e87910f2602044dc84db0592022400980670f2a30a44f39223023a1c0e1b285570e061be44d78027005200ac94d8b1b17d61ee632a86248f6f06ec5604183838a02742ea80e10faa1f6c48d88e9101620140d583f303051ed603e87930f22185c309841f083609742408b1b180a2faa3d9c7930f22184c302841b081a14fc1a48c19046a04b4679479b8b5a498c59242e38f261e441718c18822703cc8b6410b821649cc079800b0226003c3cd47b19182201a3d7cd7d22fa36823cdc79b091a164c2a586170c261e9622c84530c6a120a3cdc6050842103425e8485037605d2387c7970f2a18d4331454f9832279c171c12b19e5042e20a840d02160b8c1ce86d90466187c8a144478f2e1e4c30f868285c71b543ca87930c5a4aaa119c62d0c49042e3068415084206543c882e30466111c31086230db2099c1359273091e4b1406d8d0503a609fc08540db81b6290c517815d1405042e3cb87951a4e33f40858d110cc6198410e845b24e9042e398807d0f2a1e4c3c8861d118a1e6c40781db043a19140858c290e6a307a06dc0db1536054c5e3444785c608cc20f840d04d218b4312863d0c7204ec15a42e38f261e4436a8754846718b43068605150e16620f5c63d056904ee25e848c822f1e4c3c88756821b4734365410b80fa1e543c88bcd0c8a2baa06dc15702a22ae2058c6390d6d01f63c887950f2e309406d8a47046601f408589e3038602c401387870aae043203ec0b10466183403e841508421e443cb80db148e06545c08605081a045c00c801b003a1ecc38781bb072a164c0bd411780fa1e443cb80db148e02c40078b81001502c6119807d016204ec64840b18f221e5c06d8a4700fa044c0858b810162002c3c8879713c6185c20f842100fa03c44da8447162a4a2c014811681631e5c3c887930162309a089c7950f26044c08a870882771e443cb8617083e108403e80f1136a08cc306841501b6291c0ca861318c2033465e81eb13c600ac5f3813b000a11ec25e848d02d2030a09dc7910f2e185c20f842100fa03c44da823318c2036c52381eb13c600a458a813b1702106c005801f10ba1ecc129831f024107ae309841b23cd04ee3c887970c2e107c210807d01e226d41198613083649cc630813b162a00a48f389e2827701f43c8879724e608cc6488793184e04ec5f381eb016108ce3c8879701b6291c3c98c270f2a309437286e715f107ae3c887970c2e107c210807d01e226d406d8a471702318401580cd13c632f4083914a8277185c30984830cae456a08cc1c10275036e06d80f3023104ee0a09269030d04663c887950f2e309409d8c0b0a9e1e4c61386e50232036c0a683b30b5a07040be8787001e061c005811d100200fc02087af162a22b447a83630e2d04ee06d87970f2208cc60e8593029a1e4c61383b30b5a07043c386130c1a14a437192648233036c07987970f22036c0f58c0b083e103420a841b19e648141198c1d0b261e5408c86210c460b8c945813b0cc24a82171c7970f22036c0a681eb181604643ca8c25083e103420a841b19e648144f183650aae08cc60e85930b2e1e4c61383b30b5a07043c386130c0a061c40087af11ea0b8c32087170dc61b9c5bb86e10a7e0bb44ef42e38c2e184c24141eb8f221e543cb8c25083e103420a841b240a278c1b285570c2e108403e80f1136a1e4c61381c10f0e184c3728ca10f5e1fac47a81410e2e00ac320848317cd04663c88797083e103420a841b19e648144f18617084201f407889b501b608cc60e85930c26181408c800b027607ac0148b15088e14f41718c1502522af20f5c7910f2e185c20f842100fa03c44da86131872045c038924503d504ee3c88797083e103420a841b240a278c30b842100fa03c44da86130c0a2f9c945802b088e315c29e813b18a5046628987910f2e107c2068415083648144f18617084201f407889b501b608cc60e859302322f9c0158c3918ae01c43d1c4f90ba322843cd8875085d152e30986050a7d04663ca87930c2e184c30684830a5204643148706846715bc11942e38c0a103421081bb0f2e1e449658021003e152a119c0db02fa1e5c3c88793184e1814210840d091a03cc0ba81bb017a12f4005800f0161036e03e87970f221814210840d036e2af41198c1d02a6172c63a82e313c61e443ca8797184a0d942ab8793184e0ecc2d681c100fa1e1c30b8421083e061c40087af0fd622e40a085fd004e036c95342e38f221e5c2068605084206dc55e81530f26309c1d985ad03821e1c2e842338f261e443cb8c27076616b40e0878704660b8c4f185d18f6e4992171c2330f221e5c206860519e610840db8abd0f26309c3ca8c250c2604a40938c15046a17441718c0a8ba31e543c9841b081a144c3728d1b0e120c8c1a442338f461744119800a8f471e443cb840d0c0a33cc21081b7157a05445e5819d0c26105407a839d0e5216443d18c0b0206278c094853f18291e8e3c987910f2e309c1d985ad038201f43ca8c250f0e185c210841f0dca153c3b3890d122a)))) (q (q (ReplayFast.packedGroup 6 0x26e420d86130296279c94d847b007a0084302840d03062cfc00b834d00162e9c17180f70a7d060e0108617083e1084078841b04a60aa425e80c482231e443c98617083e108405b80f113724a6c320807d0f0e239492f40b78f261e442108605081a004c05b8b6b0fa902de009803d0f261e443cb87950842185c3098605083e106c010801f08f6052c5f589e7251e19ac129862b04fa07d418f85430a9d014e0e283650aae26a4071404f855209a201eccc5041a1084309841b007a013c23a814b00a501fe313870e80a71e4c3c889e70f221e4c30b841f0842083401e804f08ea03bc4dc8605083610340dd8ac1013602745b28c07087e306409482e318862e9c014834d04062c6a027c03d1a7e08343c987910f2a30a403e84210c0a107c20d840d009e191458d825d00a2014c4dc89e703762b0404d809d16ca301c895843f0305013e01e87930f221084309841b00fe279c027814a80ff1e4c3c887951852155c03f404f807a08343c9879108421814206800f009e26e40dd8ce11582066404e8d11180e03cc912407f8222009c03f80b6822334fc3c987910f2a30a403e84210c2e107c20d80ef04ba146a05bc7930f221e546148365185e01f43c38c5b028213343f888c111d61b2a01ec20d08621e4c3c88795185201f45f584d70c86154c2bd846d111e23a43f7854b185e00f44f38365028100f63c88793007a2dec03e879518522fac321857b0a9630bc26b8553041a10c4236888d11f222ec3c384210c0a10340888109037633846068a4b1582069c2d385fc807b15ec03e87930f221e546148beb0c86152c62d800f185e02dc6d484d70aa60834218846d111e23a43f7803d06be1ba40a08c0d170e279a2a5c20d0c6a00f422b854b01ee319401e92ae8af71e4c3c88beb0842185c309841f0836009c07789b90056052c4f344438dbe1892106c7910f26185c20f8421041a03bc4dc87970f2a184c23d857b17d64a3c59f862b235a110a2bdc6130c2e11ec3cb87950f6a2de4335453d90e6224203fc0270f261e443ca8c2900fa108430b841f0bea17cc26d84d313722fc40768051009e020403f80671636279c5988a4b06c60ebc5b344cd80fa1e4c3c882c705922c6c02889b88887185c302841f081a1332106c7930f221814206842103762b0401e800f001603dc07a87b2807b1e4c3c88795185201f43c384210c2e1814206820d17d6135c3218553088600740dd8ac1007a32dc670857b13ce00e401f89b916360b2404e8363180e1314345853d0d9115ee3c987910c2618142bd403d8f261e44302840d0886006c00e807d0f2a30a41068beb0c86135c3cb87870c2e107c01e866b137200fc16489e70fb61b2434584cd898a0ad426647db8f261e443ca8c2906ca154c03e86430f0e14f647388e911f61c52221c07d0f261e443ca8c29041a2fac32184210c2e184c302841f0836103407789b90a7a008c0a581bb13ce2b040158c3f18b6026c22182b516c914f629e87910f26185c20f842101de26e410687970f2a1814206866b088613142668205056913363c98791180e01f45b28697099914f63c88793041a4a3c5f544438f2e1e5447b866a841b083422187ff041a1f6c345844300fa1e443c9853d1372136c16481c50f2a30a43c384210c2618142068027008601040dd8b1b13ce2b0432283630aae1b2447388e90fde15ec09f47ff8c2e184c23d44cd8f261e44603879716ca1af404f8cb8841b1e4c3c88c07099a083429e89b90f2e10843098605083610340a581bb13ce2b0404e8c3f197200a435e8b1b1a6e195442744cd841a01f426687910f2614f44dc82c9038a1e546148787084218142068027008606ec58d8ac10c8a027436480e311d61f7646087dc8a7b108430b841f22a108363c9879100fa184c302841f081a1a2c34b8b65056a4a4c106802313ce14f45d347db8c2e181422184c4807b1e5c3ca84210c2e107c077803d007619aa3dbc2c909b6038237cc4210c2e107c078801901d915ee09485431831153e3c987910df114f62a182e28a3726e428d8b1a821f03e4005410b873a099a05bc9b70f2a1e4c3c884210c0a10343169143016e042c38286d7021e1e4c3c886130c0a106c206853b0f660d245608ba72596153a085c0b70c5a450c3c987910f2a148c08587070c4a04444f3857b0f261e4430986050a7a1be694381828af71e4c3c88023255a113c0c1c2e3174d042e29180b70c5a450c3c9879108421814206810b021f00843d987b682171be429180b70c5a450c3c987910af6002400284210c0a1034965811b25924a6205bc62d22861e4c3c884210c0a103405b85230f662b043ff87930f2a1e440c1862d24e6450c05b92ab0216043c00789e724361f6c4dc40b78306042c3ca862d0f261c1436b84150e121b548a192730f22103440089e70f661f6c56089b915ce486c05b800f04d2002c403c0f30739200608092a48fb7181436b87930f22108420687b315821f6c3ffc00b01e606da3edc00f24d64a6a0c1c7930f221084302840d00261f6c0c187d5801603dc07a8703836e15ee3d98ac0830749cc03e87910f2602044dc84db05920224525801300ce1e5461480090306279c08e87030235060e03e84db038a1e4c3c887951852184c30292cb1582060c6038485184216842e58153030a1ffc404891b10e6) (q (ReplayFast.packedGroup 6 0x1d4c37c8754808f22a4206841b0692011c4ca82a904ca201c00f800b0c6e107c20d821303c62bee007825c932b22a4023863b0c46187c3cb87950f26332c6578cb90cda074c3418d3f04d632a4407830306121c1c65e48079152011c20a840d0552201c13448a9998a011c30f82a904d20e544ca918111512bbe5218bdd0c8a2bba454c0470c0a18f445480fd0c46184c55fc5430a21203e0ef861d24b6203a55dc1cf250522a602386230c1a181445491bd0b320e54134820f060122a666280470c0a108420682a9003e09941348395091603d400581b70182003c90d40478c461e4c3c880470eaa1d4c1cb839b05ca01742c888478ade22a46a9405d9a96074c1bd8aba808f011c02e8847198926a6206841b068e459c47bc8f71b55211e206841b068e18e43cb8793097a211c6e08db31ac635f48b38aab0e5e2e7c3498b8c908f103420d8abe80bb011c423805d083610344d48cc49593003c2414aad86061c1a4d4c9a9069a188c30f87970f2646141804847808e331409d80f70012001c30686052551202e423880b0f2608d4423872f1735011e55680469153188c30f87950f26212445a88a909f2144c38285191abd2aee8b382e8955b1e4431187930eaa0e6c1728d62808f2b240238cc4948b15bc27d46f98c3e1e5c3c986810d060a14242825f01921be4063485d915a1a5442e8b0a93c722b447b869513c62c2c6a985791a0121763cb87930d2a1cb442e8abb148a054c68849e1a34644c246ec7930f222fec5fe872d17ed223e3c9879117c22f643968bde911b1e4c3c8888f10162efc3968bbc829723cc46e404781ea011a02ec3951119011e023861f0f2e1e4c8c2888c808f36340238269072a2ab431f86050c1a1664309853b1b8212342108613083610346d98d231b4219b42bc8afb003201741a68a4719e6052c5588b91024e278257dcd6303a22cfc57d4aad8f2e1e445564047808e2cc457ec25f088d2b0689a8876808f188c07e8afd0a222b0431f8b430c3e002c023915a9687188c07e8265158218fc20d840d00320d3417e924922dd011e2428046967f002c20f841b001a0054129916e808f09943cb879509120314023921a911f1e4c3c8888f17752cc607e888c964b074c8ab4b1b8cda187258cc1d122752c3669f825496171e5c3ca8be3183619245864a038f2e1e545014b0984021e9e00187a710452c1e3228bac95ab19b40e992b295931e4c3098605083610341a38ac91b1a2b5429d9167148e2e5c206841b068e08d46d98dc11ac635f46d08b07046a07443cb87950f260a3434a8269173e2e741bd89df8e5a277a56ac6130c0a2b2c56a4b078e5e45ca56acad5160b0a348b38ade95fb1814309854295f7326457cc06115d7187400187a711992b7e6e08d631afa348c1bf917295ab10343098605082a2b36134839d159703ec2a189e695933314560c7970f220ac4556c4c30d792aae3cb8aaa915f1e5c3c888af16992aae8b98b8b04692a1e146917294871e5c5214995803e1084302840d1329292e45687970f2a21743978ae3179219245d5485d8f2e1e543c9885c93c71e5c3c981f90d2a2c4c3968b0c9167278c456872d11b622ca523cda10a6a33ca521cb0518262f6a4f1c9e311b7368467985351b1922b63ca879100fa22b446d864717d1278e3cb89e31b1a368427d88a31206220c21e843b0d26304c58249b58f2e1e544da4a338c8a191c5a44a2f8f261e445698ad10e5a2b2a501cb61159a19245a349e78c46164c28849e38f2a1e4403e8c170c8a2c2a4efd18d232126e6230842a936b2d74564864516b526a62108605081a12f40108995836e0322486c43d11f7000c44189030f391cce39987390079232e46584fa91ef1e5c3ca88f723522e0c3228b8491ef1e5c3ca8add15be190c56b48f5977207fa472cafb15fa190c57648db8f2a1e444568b18918b1e5c3ca8b51169e190c5a148b38f262c246098bde915f2ff434a8bf89137240c46d48918c862c1a447cc0f0e5e3042446c623083610344004875919e1872434c011001521766118b130c922f92427c6170c2611e2423c793046a2df43968b7e90171cec39a803c901303e4400c34d06011ffe3498995013a29ba3f9c1d123851fc604e809f14d91fb63cb8791155a2aac34a8a688fb7187489c84388fa30664057800322a61f4202ec4211ae1016e02e800500b514f60e08361028111b60a0846d0a7a1fca380c02b058201bc4d746f58dea1c0431247d585aa03b23dac5dd0f091ece0a181208e1f00fc0a5447f89de0b74077447d88fa184423f44e589ca16c430d47038f260dcc37e87228beb03f4288457b87661da2092d2b90fd1047e0928007023d153e2ad85e109be186a2a6c417080e152e31e86390569146e2a68129027906260e280710b560622266c1c1075e01bc0c4435f83821e2c5d042e38f161694375876a841b000c8da815e83071b5c07b81118a46143a05bc3650aae17f4459813c807b00f405b80190f261e442108605081a003c00580f701ea03cc38140b78f221e4c30b841f084202dc07889b9038a1e5461486130836052c4f383650aae044447c87ed03062fac015814083071e443c984210836184c0a589e7022223e43f68617083e02dc07889b90f2a30a42ab8365038a060c58d80290281060e3c887930c2e107c21080b701e2) (ReplayFast.packedGroup 6 0x99c0f0921d0235079e02180510c26181420a840d0d66277c566404380ba0144311841f083603f402186370416082400582fd03ce2bea021c05101fa017420f841b008618d412a825b003a21a2021c20f0c0a185c0238095098a103420f82b508421054521826504d20e54921864300861224573921d008e0254206841f056a264c0e8805d043a07f44128865119e1e5c3c987910c7e190432a835f013a266c4cc87ff1b6a1cac30e435f8f2a191c3cb87930f221e1c4bf8a7514de29cc53389ed09b60b242e987ff0aa60d7c36491d51179191e538809d132d010e3218047012a083c206841f056a09943028617098a017410e87970f222d545a7894700862a9c6b1868d2385010e0238095041e103420f82b500a203f402e861f0836095412d914d03c2078c599800b1b52010c4624643808e083c223cd63052a36ca220c6130c0a2afa107c05101fa0174311841f08361034319863b04aa0d348eb4113822a002a02ec05d0c7a181430b8047012a18ec2628637022636ac6c68db3094e083a089c63d0c6e213a02ec051008e025420f8415081a017415a86b30c66111c6ab81131a961f6c4ef8a031ace0e746808a4b06fe2b8c3238a328227011c04a840d083e017415a8633088e355c35980510f2a1e4c2108a430226359c456820f0912280c9218afd04ce292c57384410c8e190c3f64441949622b43ca87930881111e0238095081a107c02e82b50d660a34223805124a2459c5018ade888f01449288047012a103420f805d056a37043198dab03a21acc14686230f2a1e4c21080fd022622b410784891406490c223826b04be2b9c18082ff14960ccc1818201103a240c40888070883110451986450e5e2bda403c64715011fb64488ae88fb7011c04a840d083e017408982b48d7b03dc0284441954202744d6420f8f2e239410786490c8a2f42107c7970f2a2ffc3238bd2822718e4319884e80bb014402380950f2e1e543c8842104ca083c31c86351ac636ac6d9829513661104089848914062b9c92187ff00b9083e6b1826900a2241c0289251008e074435e82690f2e1e541ca820f0fda19ac5538d8d1b82116c253866d0fb51fb63028617008e025426284212486213c4d98da7100e34443f6819919c11af66b18269008e0a5455386bd13612a9e3198db28d7b18fc107c7970f22184c30286bd0a86083a540c1d9148f34fc6a1420f80a203f4311861f041d280e2c9848c93cf1054206839d13bf014431187930f2246924dac0510c461054206851113ce16441ce49b180a2241e3098605159649720efc1cf03bd211e46f8906841f460428841138f2e1e545628b510c8a2d3a02ec07d16c61914569405180a2103431e805d041e011c04a841f0c720ad4134837b0226358c6be916722e5044e14a8d6280bb0174023809500a218f4206841f0c720ad4134860d0c0a290c523405d808e0254028863d081a107c31c82b504d2099431a86230f261e4420d8415088211344d8825503c6002c07a8113073a49743a9884700b926c6023809500a218f4206841f0c720ad431a820f1ac60a544d98daa915f19b443a48a98b2e0b92107c0510c7236ca028c6130c0a22a429d8047012a188c3c987910842083c3aa839b2486236c3028617008e025431d84c5091218dc30f87970f26461402848079b0a129c6d34051808e0254132805115ce22bc553809b1361083e46d88a9041e09a410386130c0a14ec31b884f100d083e46d861f0f2e1e4c8c2820e900f1be46d5420f841e1054206839d0c261814454853b0c2e011c04a863b098a18dc132880709121234573817100a222be04f80a71311201e4578db2841f18144548617008e025431d84c50c46290c4da8269041e201a4daca430c0a22a430b8047012a18ec262860d148d26ce3ca8a0291cb1e5c3ca88e49153011c04a840d083e22a415a86050c2e13144d987950f261e44134837b136a36346d98d631b82129c0e8829516aa2d445a98d7d13be36824dac047012a103420f88a9056a26d41344a338f2a2c1c57148a9915226cc206841b068e184c302853b008e025421091670376236c02380950842185c20f8b3915021acc5c4809d134603b45198a6b850a099a519cafd167122a631988a8936b26cc1cd925d1ac522a646d8047012a1814210840d037626cc8b3828d04ca106c1a386130a761e5c3ca8617083e26545c98b9501da09f412a88a91b55264e6a784a71ab5014604a87970f2a1e442108617083e2d345ad8b5f16ba29ac349809d1b4e264c4da864301de01445a24a03940628cc5678643158526ce02380950c2e1834302841f081a290c4d984c5056a2c3e1348a47872a166424649b39b1a291c4d94aef961e190c57849b38c26181429d89b31486188c3068605083610341a68aef0d6612348de859916170e5418048dd8f261e44306860517fa2fec46e872f0b320e545d84aef99e6011c04a8605084210340dd826914d60e540cc8d229367290c6e08da10c26181429d8047012a1084306828d04ca09a41ca85992486348c245857915ce2ac404d89b28df31e5437c8aee9487188c3c98791232d26564d1809b150122a63228ada91231cbc58b4807860246f424646f98f2a290c6098890808f011c66242e983a60ba2023c7910c461e4c023875507361814210840d036e1e443118793008e))) (q (ReplayFast.packedGroup 6 0x71c0da41b9838e06e23c1c7910f051e063c887808eff1e443bf47738f261dca23fc1cd08fd20a6551804a90170f0c90e47d1880621ac223c8f91051110620185fd243e21c2210c18b02f1082e4338402840f100c439887083cb07448ba405d80c61f42025c04b03ca010c02e86db23f901760f284411b1a012c10386170c0a107c20a840d00ba082c26282b514064a12105c40d00ba012c20a820b0b260e7458282688417012c245805d03ca010c3cb87950c261054206820b073a03ec31386610cc6491400c926c84170174206841b068e459c4058dc080bb012c0f282070086108430b8605083e103407e86df0c4a18ac105805d072a003c00581b70032131415a8db3198a348c6798447094e066453447d3923620e23d7c019255d012e3d7804a85cb44dc408404b80960144206841b068e184c302853b040e1e5c46d9167046a25445c982e51152358a172c0510f261e443ab837b07360b946ad8d4b0d1a455a025c04b1b191ebe22081e48ba7136c2fe88bd11d2239c92f404b83ca012c220c0430f2e1e5430b86130c4e1984940847a8097081c02581e51b6633142538d63052a174a179c60d161d012e0f280430842185c20f804b0552007c323804f0fa6099410b82f3109e091400580c100f603c2025cdc10096103420d83470c26181429d879322ce236c11a8951172e1cbc39687ae809718140f280430f2e1e54306841b081a11042468599237a0e54133820b069a198433182f92492006402592a8888312946e084410cda236c58c8d62909f1084302840d109d21a61bd826b04cd07960f28d8c909f0e540db48258552007c064481d872a09a2403c61d103a231a400c1d322f91af629a8800840312340b880c883cb1e4c3c88201234e07946e04201840e08046d988070d7a12342b78da111b6468240ec903110619a6230843a840319a410046bd8cd2181430b8207098a08063e982008cd31af40f2c2070c2e181420a840d0e5219a4220820103ca20741ce82690552131441241e58882080433482070086185c30286df01fa18940f284c5140620964278dab100e18142068421037233146918cf30332118454e41e580860aa400f8269042e0e540f2481d840e185c3028a030fa613120f2c4210c0a107c20d840d0552007c132800b03ca06dc404c25d008a0302334c8db0cd211041008605040e185c3e984c5091a15bc6d08cc51003129c8d047d38086106c20683490c8d19a646d80430882080433486250c26181429d8729040e185c4008269055213143e94807894e3312400c729040e185c3068605072a1664246848b098a0aa433e82648fdb021c00546698882080430986050a761ca410386170cd209a415484c511b61ca43e9ccc5094e2372334c2070086185c3068605072a0bd42cc848d098a191e154801f043508061008d628883081c6d9420f8c5a010c31242018f261e441078621088208045b68d908403110410092511b81154e2a982e48403081c3e986690c26181429d81f7081a106c1a3879722ce236c32382008fb70e6c13446698fa611041078621040e1e4c3c88db50cd21d523e9c4410d7b01446e0444188823632321c2b504c911063218207088209a414686bd0cda36ca220c64324ba19a407d85930881190e32180fd041e18840e886130c0a150c28685131b56081c6d9866d0f0f187446686f9916a21f4230842c8883083c31084408c87083c31081f70836103432186130c0a14ec394820f0c1a166424684a5109e36ac46d843d111e222c8d581f703a2107c20d8c130df207f412a828d03ca0992398c33305f9110e3cb879322fe1cc2107c20f088603ec0fb82070086185c30286250dbe280c2628ba5109e26a2221c44324ba081c1728269051a36cc35e86c98cda370235ec1f703a218744638903103a459c8984443841e010c2214643872a2022107c2070c861af4134828d1b1a08060e881f722ce080441188b51112103420d83470c26181429d879511b62e543cb8b93046a083c21d8693231d1af635e80511b8218140fb864304d2081c206841f056a03e45d286130a7636cc42788b31b551af60288dc10c860144302860d0b32184c29d88db1119190e321866983ee081c6c68db3081a106c1a3837b0cd235f48b38aaa8cd307dc206841b068e184c302853b0f2e12948b388db041e191e11a86951725190e6c687970f261a0c302860d00a20e542cc80430c4a0bd417b820703ee1e5c30b825f0c86240c441848d094a488421c8ba508b636cc6d58dc113c626ca321c051118e370410381d1163636ca213c461084d081e02191331ac61e4402187970d6e1ae414684a5040e36342e9c0430c4e46c2103c2071b19154e3c98791073622a43ab420780861e443cb86b7094a36ac103835f88c210e2107d16711b62782105c41b081a1884400420783a2010c3c887970d720a3444488b5104607f41128a4683cf22d43e9405d80861e5c3ca86170c26107c20d825308f619a2028c7930f224662023c57909f5010e021841b0c7a017420f86351619010e3028617008e02540f3863b098a0174103805104d2280c02189e683cf011c04a81e70c0a185c2628051140610340218047012a107c0f382b513ce09a20f3c05103ce280c31981e7083e017420d825504b6004402184210c26181420a86bd0016150c3878489136a) (q (ReplayFast.packedGroup 6 0x154c36f834922ce331411a87ff09fe22b459b84850896142a456c2350c26106c00e91e70042181420681bb00461e5c14a8b8b0d2a335422588f7172513fe36f840d08360d248b382350db61e5c27f8501115a265414a869519aa23de4ec8129150922b611a8793167a2cec3968dc090bb185c309841f083609fc129807f090621746ab8295196d21763cb8795115a1a546048aff0c922f522a9c60d0c2623dc294804b05e6106c00e91e7001200143cb87930c421a0c340841502420474405827f103a0cc2179cd3f05e6188447b804b00861054206826910ba2d745ab807f0aa626a41ce49e386722c924d4c6e101f6002c4d486170c262b222a9c04316ba154a47cc05f11f1217617992868aa7154c6b142f780be237a179c6210f261e5c340849f11ee20a4341804b0086185c309860d082a1b7436f82f3090a12f413f8269103a0bd417782f7032a2d740058b5700fe28bc564840d0c0a06e44f182951aae21746b349e39996278c65b4b5780862d743cb8795083e106c12a922b08ea1982517c60d0c2614a402587950f2601fc6b18a2f1b42146459acb5716b21b9c59a4a2f9b7a452451742f38dbe181436e82f291ef1b640258d3f170a0074011916711ed2e1602586d90daa103420a87970f26188420f8269073a1a0424780430f2a106c079800b001e2e6c47b8217043a0974330845b085621fc5808b851a8523de30b8613083e106c956825300fe120c47b4b9b8096010c1998b5d22cd2e5e346861c905320a46d94b958c26181420d840d06921b7c29f4b91902244d40ff4b8d8f4e07fa5c4c23917012e1e5c7814093cb27942014b858f2e1e4c0ed826b0d052e0e24f84889703006c10b4b7f88c210ac5bdc5fb08712de65bc8c5b044a312a5bcc2230456355a5bbc48f09112db635a878496cb0db43924b63832a0efc0904b618b762d7e1dc819496bb008c10d4b5b8ac215642284b558db6165407d850e96a7116c3324b51802e07c25a7c0c901862d3616780f096930d9c1a44acf84762b3c10c81f306ce0f9c1a44b4799c2337c2114b4581ea43425a1c28f24612cfe1998218967314ac599c5130a192cc63198624964f14ac289850896370ccc8984b19a5621fe40b04b17836e0322587c3bd0596108a586c63908a92c1e6428c8308452c166858d0908452b3e31b8ace95fb118c6ef4afb88c63792574c0f51f792b8e2318e1095bf11847df4ad389c21152567c23b042d2b362b784f8959713a43ea4ac581e6403a55fc52b09ed2aae27b8aa788b614ac22b4aa3804600847984aa1801a002a54ed15525612a063ac875507d61ed253ac36d0e4529ce07e82fe869f10ac40c81da86970d3c203834a94e30a348984a6f845207fa290c0f70a42143a534d1611361299e36d85109497464c2154a478812105c1a44a43a37610ea519c7230cd5279e36a89df8c5218924dac7230cc526ce1b284409363088c0ed49ada30e13ea4cdc80d080526664068862932f003c02c4993861244b24bfc46b1c19254663f84f692371ea4424912c921f0da41a4490789d203ba481c56b02410cae19581f492031d1c31248f9819a01da479c30305cd23c610e81da91df08ac0ed48e98a56129422c48e7a316205a472c4a508a9237e06687a10f9201da46ec30911b744b446cd16303bd234e0c5809291a303e417f48cfa26e10ea2e8c5d109ed233636a91c6884303cc21048c7803a015a462c6c723aa223a461c5b1255123061eb921688db1554236480f839e203a45ec1c123b122ee0e08b268e03136438047ff8d3a1ffa05bc1c3016d1e6e0e0879a888b1e2c22248b986d248e245ac1c123a114f62a8853c8e1f0dd438747b3801e1eca28dc1c30a3515ee3c5857a886b1e3421a48738f2a492a432c36f23f5197e3ca865e8e2f1e3438b47158f1a1c520c3c1c1030d06160e081848ef31e243bc477b8f121dea389c78d0e251d963c5876483b7073c0ed41dd839e07720ecc1cf03b103960e280e481c3071407046cb8f1e1b2a0a0c1c3028104f60e1813c827f070c09f47678f161d9a3b5c78b0ed51d8e3c587628ed31e2c3b446c78f1e1b1a41bc873106d2036460880c80072194001484b90ca212a3fec8650ff91f9e43287e68f8321943e047fb916a1fea3f2c8b50fc91f2e45a87ca8f7f22d43df489f91d2227a44ac8e9112920fe474883e906723a4419485991f22162458c90f1161224e487889290c3243c430466f923619ba032c91b00c922de46f88f08ff3237c3fc47c991e61f22459c90311a51ef648187bc91532404477489192022342337c8d90cdd1876466861c8bfb230c2fe488f917a17f2437c8bb0bf921b645c85fc8f8722dc2fe440390de100a3d5c86d080501963e1806480071eac001479d8f3a000a446c79700861e4435b41a9837e06a20d5c1bf0355038e0e280e29113074c8ae42e783a60b9a0ffc1d103fd07ee0e881fa83fb07440fe41ad837e06b23dac7910f69220e3ca920c8fab07343ea42e3875a0b8a3dbc1c50f6d21f63c7925e90e31584922486b86de4922433c0152391213e1b792009073005c8fa40f1839a03c2075c1cd01d503a60e680e881df073407740ed839a03b20cac1c9032906ee0e381ba836f071c0db46d38f2e1b4a393c7950e4d1e163c887848e4b1e5439247238f2a1c8a390c7950e411c7e3ca871e836b) (ReplayFast.packedGroup 6 0x4c08d4ba3a4d204f2068c80d117e03440d54ba18c5607ba5cfc59109152e7615588f6973709941f08266972b18cc36686ba972716c42db850e9717024c04682d501dd2e163668684961f1f3c3f080af11d204d201ec03d161d139601e84e48a9f00f42a74865807a21925bcc03d2475186e01e861a884700f42114b5d8da60b445acc27904c92d5e01e8265042e086c13c836908452cf62b791da9677123c59bc4a509112c4e1bd82689483290455b4a2d82a628b2531c05f0f51239e47384f8903310b440c81dc93f32c4c21749c193f2049c4e049ef93de04a44de4a61946a2a940a88bae8b2b03ec2ca817493d727ac531815714c12cd61cd82669627073c93048f583a223d2588c22903f92bfe00b81f295cf0ce48964ad18f5a10b2520cbc502a22902564c6d90c492b1e009808e957f1f3c0564aa78a3210b254dc02304312a468aa912c950b004c8d94a2f851a09924dbc013031603cc09149ad83a22ee48bc495181f20e540bd41e783ce02ba3fac0630fe920a62c9848a8fff2a4453f812b138d1e5e3968a9a8f27148c28647918a5610da399c02308ad1b2636d86248a0b004428246178a5613ea309c0130c1b03dc8fb460584d626c2283c22503f9141611c81f08887461c27c441fa2f60b9a20dd1b703f910568d588d6881b097c3aa420f86660c0c17e411780364aba089c01d154101fe0e787fe8097451c216403d807a012a028c9510879010e522848c807b00f43c889b7041e010c03f862f0226045c22a84590912123422d852b091e19f42b7842b04ce21fc43d87ad06f6212c8c389d91a66073c30e840d00a228ba08bc60d0c26083c37181130a5201fc3178627007a1e444db811704d619f412f8829091615bc021841b082a2a146d0441b8086103428c8a85102e350c0ef8309176e1ccc20f41178f2200f4089807f0c5e26dc3cb87930d0e123c24281170886106c3648db28887010c30986050856116c29f845688371eb420ac61d039e350a206cd990cda3692089c07f0c5e188401e8791136e0a3420a84bd094a18142068d43039e06ec0898ac91989044e2c980fb02ea044c287441580fe189c01e8791136e010c30b861308aa116424684830a0a4aba03fcd3f041e141c22187970f261a04247803d0f2226dc02189ad00fe10ac217845b0a3211546d28485022d01fe20a820f0f261e5c340848f0d0609ac2218507135a00f43c889b710fe21ec580918703be076c184821d00fe107c0288d6d0a32106a20fcd7f1b5a03d44778aa70015106e5668116882b083c3c987970d02123c22185070086105420f89ad007a1e444db841b081a34cc6a28519022e10bc242887b08b2461c55f49ad8cda350c0e7861d0f5a10bc28c8da08a0f110c3cb87930d0609ac340848f041e00f43c889b7051a010c20f840d1a7e097c31286db0dbe34b446f84a5097a121415a850708ae116c9338d471afe0c24215881903bd141e36f8d2d0db609ac0218605081a141c5ca81bb02f6086410e8cc5135a19b44ae916103b6350a46fc4590a061232221c7970f261a0c1358681091e083c01e8791136e010c46f8d3f1a76097c0e786250db61b7c6da8d730612077c40b91610f5a257421584431745237e3c887930f2e1a04341848f041e1b8c01e80430c2618342948d990a3210bc43f887b0f5a2c048c388df0c4a1b746da8d3f04d634ec12f81cf03be18743998bb691bf1e446cc87930f2e1a0424f8c8b0d0609ac247803d136e0a340218d7303a613dc2958459094a12f4563488d897a2e0a3c8c0430f2e1e4425d86b6841f36e402588df111a083c36b803d0086184c30289b70a7e11624dbc41f081a008401182b491bf1e4c3cb862d0d02127c247820f0db226dc135803d051a107c20684a5009634fc25d84bd1a5a0ad40118c99198a017c46f8c65001e002c0798ac99a4601746794ac79972017c46f8c5d001e002c0798d1300ba338a553c00f18d126b6693805d19ed22be247842a905300f43cb87930f221a1c340825f0c421d5208bc03d0f2e1e4c3c88753022e18848c24235935a21ea01ecd3f1a8608d4107803d1b711d1642387448f2b19b4575407d852a07f201ec1cf1052012c11a80430c4a099433e8489097a122c13582690c4e34fc20a840d00fa16442c9839d237a00f44d4879500462de40ed8817198a348c42ec0630f511e56309804b046a010c31286270c2e120c20d841f1a7e0974132867d0916085c22b8b7909fa1e5201ec5130a1a112c005800f00861e5c3c9841f0836097410b8b7916221b9401e8b130d2a2b4203ec829009608d4021862504ca19f4245826b0c4e083c309860d0a5201f400e802316f2076c3ca8519115d1e5620f8d3f0836094c414804b046a010c31282650cfa122425e885d158d01f60e7856f04ca09ac0218aa70a322a1440b81df06061e5430e869b0d2201f23cac7950f262cd2553cd9504ca09ac02188af03b6087411282171aa52a168c587ad0a322764553842c915f20548aa8b01039e2a144578da4950b09a41bd91d3145f22246b649d98a3213d24d4c01d255d265607987ae91ef0a1413248ad8a52047a3ffd26108591d8631786248ebf0a3c436455381ea0bfa27fc75f0ec21102179c1d1119108d641487970f26188434186810096184c302841b081a0bcc0048021003a008c57381bb23ce))))) (q (q (q (ReplayFast.packedGroup 6 0x214e07c88529b3346dc0ed4d959b02118c6c8c223069d363668384631889236646c82e69b13004c0464d85839a2b1a6bfcc410446333a6bec419083a097400d82549aef004c64a4d73827a2e3c5964ba387e60fd45d180fe9ae307346b6c49f158d359e10c8d638c2a181c31e85429abf09ac0ef4d5b8db20bf254eca9d05d1012e02588809aaf106420583489aa7071c0e58a53024e273a56bc51313a70c0c08f499f839a072c56b89d30052267a6a7c46b08c2313a6a5c49f0d0e1d2c2454d478036090402d8d4586d608624b0c4e312c10526120814900b5350e1b7836704312c0e00a8b02865709ec195498988ea007422a44ed80aa016427687d492e7262409389729a7f189c5984d3b80b201542ad84ed0c351f66253835e8a8b0d942ab813f0fb2038a2a0c5450c02150269cc369059a080c12d4d378af213e2699ca85126134b62b0855908ad0a2631082f103e90a1e14382890845349e27b8d23a32a10b2187d211061d346e25e84889a2713ac56986d29a2318f40118bcd08b2156c2414d0b85a22f442758bcc9a0b18dc3324d018986122267ec55d0e3d33de3dd803499e714d427b4ceb8916138c671c5db098933860c58172928f09f4133493b9072108a49cc48308ad24be1f885e90371249628981209247249449d8939124524964a38925014e24ba4a3c09b1272251a66fc195023d315e14f825f18ad32e6133826904f609d4153842298af08ec315826504ce315c5d082a706ce32e25a8c27d16a1335e5e891e2993309fc3178684988716cc3404c3184fe07c25a8c26504ce2e6c6184961859e02e4076494d8a321e8a4a5c72f0e7625aa349c94d0d26252c34e89608d271a543498946926324c413f8c43126208143178c99195e2d424b7c5dd0e9e1e024b1c3ef07ca09a24a6c96312de1a5c4a64cd587ce481a665c3ef185d33162f283e50f0132f6244848d08aa1164604c5d9181132861b481ee990b09fc31786889273027c04e89389863005413e8c31190a32840fa4cb9876a108a654c00504ce09940f881f519220ed46544cb78d062f441324ca1876a3282657c26704ca32a61f08ca1859a108a64cc931002e32460fa836f03e1322e235842a990b09f400a8c3106de07d2630c00914ce143c2ac8542988724c413d8c6118860caa5e6c0231799320e066803489d713ac3694c5b802208e462d4c75803e18ec159821a98db38fc634c463218d319600b81ec98c318bc4984c5d8322024a62dc1f1077a07ca62bc23b0c6e07c4002821898a7008c22c4c4b84f6099a621c017126130fe2f287828f9b1eec3e64c3988c610aa617c5e516d930a65ff84229817157c8f34c05804618f422c8c051815309e00d8241042530962ed85e10a2108261048265183e24a416a842297f70aa400f863b17f6013a611c63713cd30862c88a66983f09a41db8264983b0a7c16b8264983719c41324c198556099260bc28304cd30561c4818d02e5304e0e781d100520d843e8c7d1045930461228b808d7f18ec35f4c0f89de0b74606c8f701d9302e246802309122f34604c55b09c9301e36b8232980b17642f0848c98030aac3ed4bff85062ff61c58266958f0a145634bf78c7a008c5fb4bfb842e2fe613283df06d22f7a5fbc21706d209a45f8c3df17d32fa41344bed8bce06ea5f5c3e303752fa61328bdf85a60edc211493183a6073c833492d86d2108a495c23b0c6e199a494d2070425249e13a82649243007c5f44493839a072c00d80111241081620c81cd038e104c20e840b039e0744102849317be34a407a8bdd000a004c48f8c77194e2fb4491885317d633e2429c1c703920e540b94493840a07340e481cb03a6074400b851b092604746a4800901e6335c681891f195a214c62689218472015248fc1cd038e2fa2429c1cd038e06640668922840b10640e681c90826107420581cf040a124c63b80132395124e0e681c903a6146c4338c7c840b081413f84928a37005c0e481cb01ea47b2249c92b040a09ac2898bf117da2f7c30381cd038e072430781cb039e074c49689231242247c249848b2426249c1d5835d0616214c06f87b10a36061c498814d02a213f449483970b3124ae0e781d11a5218540e68619003e008c00d8ca71a5e11ec6238463019a24aa5f8c1cf03a234a4000848f085e21e43e4807717da007c00d8ca7019a311a5f6cbdf01ea073c0e88d29039a071c005800f188e03346538be985520302102c1cd038e073c0e8820517be34a407a826704ca0e5415582a919f2329c5f4800b001e311c066892317d706646674be9839e329c69c81d11a52181c0e386190046333c69784c50332129c49d420583a6074400b862f03ea0c7c6a480170c5e484c132820503e12f9e8ca84f897cb14d48d04be3844607f4534ca6910352f8601084bd01852f7e0e981cf1a552f760e481cb01ea04725edc1cd0396006c007805497b31b7c2864bd58d061a141e08bd38b7a1dca5e8c4e10d5a0b443694bcf88c2193421c91bb11a92f3631e84549797187c3448bc98d062f1e27386d2977f0aac1344bbd826a10f43f3888a977715645dcc5e10c352ede1f185df02e206da5c6c1d106722e325d8c0f1175b0b3c1324bab8c66279a32fc3770cbd2e9e1e5835324611ee64178272830b01c40c244158452193c20a81fe8caf195c3dc4ba58322) (ReplayFast.packedGroup 6 0x1c40ec81cd13561bdc520884f178219dc5d7817f100a0622427c5ad0f1605fc0e689ab039627740e38a9302ee185420c81bd039235cc26d8a3f0e4e4734320887d11d623b48ea87dd040e48141ab8ae51436197c8dc8ba901b615542eb888e8def05fc0e689ab0cea19fc5e08baf00e216ac37b880501fd1bde0e689ab09b6076644a849482ff05dc0e38a93029e07344d581cb13ba1064209860f083a0fec1fe83af02fe0eac1d98b2316d22f1433a8bc10dee009c014802b03b22b945d486e303c2213c3b9825d0dba195a37bc1cd1356136c0e589dd0c2a03944d787dd0aa2155c4758bb5147e1b2c320916e83b32c8c5b481cd1356072c4ee820508321074013802900562b945d487a903c2205c12e81d90cae1bdc69e520d8ed613543af410d8592136c0865209839207344bd8a2702ee0b041648a0d0cea28f25bec6731531224e26a807110da224c24a476382ee48246d686e3038e07240e58a7f01b646c40e481cd12f226fc30a8419039628b454c859f0ec6244c8ea87250c8221f4514865b0cb22df450252099b5a1b8c0bb8615083207340e381c90396055c0ae8975137629fc06d873b156628041d3876512264754392864110fa27f432d865916fa27a2559c1cb039246c251ec1c7039228f40a88ab2a40b00a41b080e502fe081a5e1c61508321c940e689ab0396277432d865915ca2df602d802918c529fe303840b0f0128fe0bb8a3f178529060bb81c703922902131c27f04c528fe0e381c9147d286e0bb81c703922df453f81531435240633c8900a40330bc3ab51fb8d6a46da8fbc6270d9a34fc8fa87470d0105de0e381c902ee347a8fac6cd0c661ae28f6c4c30919476e07a8300a3b30b2436348c58592136c46249b38aae26ca6b1c0fd0c4a358c2884ab9893e122a2a9c6d90646154a3cbcd8d1b211cd63cb87350e5e2ae23cbc7971525475e42f8384970f2e1c43751d1a4ee05020d1c1a309b60b24220840303021f7406f87b7033204f20d1c2c9034535ce164855706ca0ecc8e881a3834606746b951d1876616b426d82c90aae0d94220819b016d47360e38a9303920f741ea80db23722df28e5c0df0aaa46d28e4c615038e0d841ae8a5914f21bfc32f47678c2a10640e389170e461b8c37d8766a2eb1854303841908161c948ba8722a38f071c0e483cb07a22a0c8e1d1b901b546b61b091aca37b46e430a87030eae36fa8dcc6150c0e1064205872522ea29d28dbc60708161e123b3c767156d46d60158140a3631bf437d811ea35b00a416289e4a353009c24051a78dfe28e28d2c1cd038e260c1648a949457071c0e48a9702a628aa516c1c7039228b255ac1cd038e260c26d84cf152a1aa454649bf838e07240e589bf02a6271a51fca3f02a22ad28ccc1510b5a2ada4e5c1c70392072c4e581511385266e0938357133606b28cbc1c703921cec3978a409533071c0e4872d145b28b454c519581ea0bf28c8c3670699463e8ac888b08714636696861aa3030fbc8bec6b10f0932761c382669273455c49c4c6f993a017c6374b19838606fc29a8130838307040df8b18a2f71fdc0b0416982d245de2da8194a2eb1e045d58784a2df0dcc37f8726a2cf0b54078516380c6000a8aec2b104d1456e92a8c09161945660e88002a2af115c26f8458a28712ec24491430d75454e02385792411454624584dd091936be24b88289b5b1b543b687588d4b1a946c4c4e10da524b61ca8017063e0be417f8621103a099c0f982cb07ce09ec4964d71872a099a66cc5e90f01322615682a1084531fe07c82ff06ce0c020b5c00702d6024a3d2c6010c061e92638c1df10d20b9a5ddc62f1951299e26e86db17261b6c5338bbb0a1d27be006913c93ab0ab407384231343050c02a47b58daa1db431687590eaa18941f786b10f6926661e78385133206aa3cfc0f924ad110e22188868a771e7c45144f5909644ea035c43d18fe13d2000c0010a7612946b8856f1b824682000c00100d636b44c3c1cd038e2482035c53b090a3612000c53b090a07340e489a11a36362429d84851a36107420584bb056a35c420c81cd038e07240e580010ade36148a6885304d236bc1bd834518e231ac64f833922fa27544f7812900d601a44c349d58392072c4ea806b137931c602f8c711911268629d84851b0a353429d84851ae210640e681c70392102c0e580010ade32040308d0710a635a48a8817306f60d144d08cd8a2a3320403080f31a0d268619c917d13de01ac03489a098e3017c14a9173067231c28a6d14d00be018c639514d98d601846514d899956017c6c48c7aa29319b43f951438cee099289dd13122730ba4589c28d162544ce0078056a257019c6bb4e118c760aac35d49d98a32348c4ec453b970635c40e681c70ade14ec6d6ccc100be325229dc9211b42031c1468d8b1b8213c430a86070a7613ec45191351ac232546778dad2261370629a8cee9b7b0cc408f4dad839a071c0e481cb1b5936e61bd922e9b6b19b48b24db38a6a0ce44004daf98fa017c6564dad938201a44b94dab839a071c8dc4da79b4e0954008847900ad36a60798d089b4f18540e68619039611e402d4da5839a071c6d34d719ae236940308c949b4f0ac426180c69b4b367c2c98d1e9b4307340e38be09b3b32cc2c98ca29afb007430a81cd0c32072c23c8d7d00b5)) (q (ReplayFast.packedGroup 6 0x6b4013802b025228c451d843f10e106760e48071148206042d28a39038e05dc2d48a610bd6289c1d3878b01fe27ec1e781cb138607344bd81bd013a266c50e91b9147e0d943d592c7113e038c013802b146221c421884aa830329040c081898e52181c20581c7039205dc5208071144e1cbc3c080da830307240388a27074e1e2c07f81c713f60f3c0e589c302ee185420c81bd0ed2245448b820706ae0d941ae8a1d147e285c8dc80db0bae22fc2a891a70e4503fe0e48071144e071c4fd83cf0396270c0e6897b02ee18540de85f90be6135426d84cf14c228f451b86770ce6290450780ff0ed2245c103836106ae0d945048a1d147e196c5b240ff82ee181c0e381c908161ca439780e181b61aa43c1407182ee071c07f89cb02a206040c480e107ea0df48e38a3f0aae01c452091990af624445c7814102ee03fc0a881c7039a262c4e58181031203841fa837d00e24664520857b122a472c54f891323aa0f3453683cb1506009c0148a591a72190432e887d147901c60bb80ff139605440c0818901c2071c0e483d101b60f3453683cb150607344c583a5033a28f426d81a313d619fc55280710b560a6c475889709290a6e0e681c71316136c303840b23b2076634587848347136c0378273106a20bc3ee88e301ca1b2c01380290c8234e452c419d8c0e102c2fb4189839a071c0bb80ff02a2262c0e4878f0f1628f455b86730cea2a940488071185506060e681c702ee03fc0a8898b0c0e102c15d82c914da28f42fb81cd038e05dc07f815113160b2451e81c9058227ac33b8aa50cea466452083a50e6a15ec48a87b1031103860e3817701fe05441d289cb037a0724209860f01c217c42a885570aaa2abc51f8a9f22ea472406d82070ece1ca48cb86fb0ee503860e3817701fe05444e581c901c20d5c1b2835d150628fc53c91b901b605fc8cb91bc82ff185438140e1839a071c0bb80ff02a2262c1d289cb0c2a06f40e486190f56081c918840323aa245c8e780df23962a7c0bf91ad01c2060422091990b5629840a08673004e28f42418641021906060bb80ff02a2071c52c8a9f039a262c1d28619083a17ac0c086c7147a1974369819d14821da439a86a90d561fc4554419d839a071c0bb80ff02a2262c0e48675099a27aa0c0c095038e05dc07f81510c0e072430c840b0d1612a455484c5087e2ac42e7878501b503860de80ff074a48c40bf8207122e1eac8ea92c7039a071c0bb81511316181c0e4840b030203842f5806f00e227ac530867f0cee290451e876923b21ca439a868b0f0505fe0e681c702ee03fc0a8898b074a072426a84db14c228f433b89eb00de1ee207fc177083207340e381bd0392186420e840b03962a4c4ee89ab02fe03fc0ce8401147e1e342ab81d90c5a36b453f80db07ba175c0d18bc1088a1904369868b0dee2ecc5e886a51682189415d809b0db21eac4cd883f14360a6c0fb83468def06f40bb81c7152607344d581cb13ba100451f878d0aae06740bf81c903b236b453f80db07ba068c5e085d701fe133c04e818105822c8c33a8a410b5a22fc48a876a83031eac22092c7030203820ecc1cb13ba100451f85570f1a06740bf81cd1356071c5498177037a0724209860f03b22f046b982c909b6068c5e283dd033e066c1ec83d50ee6036c2a28b4114361d1c013802900562b945d486571a7107660e38a9302ee181c0e4840b03b20f741ec80db168217de355878483b3072c4ee8401147e155c3c6819d01fe05fc0e689ab037a072430c841d088a190436985f7040e076448b8b2300de323c0488673148216b43b545f7839627742008a3f0aae1e3407f817f039a26ac0e38a9302ee06f40e482c105762c8c5a086f70cee1aac5208baf01b616b43b584d50bae1d7a222c78d088a1c5c5e288ff0cea081c1608b228803067407f817f039a26ac0e589dd02ee185420c81bd239a100461987270c8204345e088730cb22b9402d802918bd10060bb91cd033a03fc0bf81cd1356072c4ee81c7152606f40e48dad14fe036c3c48bc317820b240d182070be2154448b8bb50ed61bec5e2419d81fe05fc0e689ab039627740e38a9302ee06f40e4840106ae0d941ae8a1b147e2da48dc80db0bae067437e86ff14822ed42d685510ed61e6c48a806f00e222fc5918a6109b619dc5e0419d839627741b28a3f06ae286c30a8a7481ff072c4ee86150dc603fc1ab8365143629d451f40ff839a26ac07f8b23058205fc0e589dd02ee06f40ce85f70be2155c2668a3f0f624734201419d8826183c371819d178a1dcc0e689ab01fe2c8c03782c10396277430a86190e022ea440185f30b4e26bc5da802700522b9424185290db6195a401c1cd1356072c4ee80ff16461c045d4806f05821b8c0bf81c7152605dc30a81bd099a2d9c40187b100522e3c572813d0cbe066c51f878d080506760e689ab01fe2c8c03782c1039627740e38a9302ee16b40ce8a3f0aae0d9445a819b1745067637181cd135603fc59182c1109e2f043c5817f039627740bb8615083206f439391cd10e619645728ba906c2472c20140ff8dc605fc0e689ab039627740e38a9302ee185420c86f714821e2c2d681d907fe0b141648ae5178221cc33b8a3f175e155c26a807101fe22f4401819d171e04f20ecc6f7148216b40e689ab109e2f0433b8baf09aa) (q (ReplayFast.packedGroup 6 0x260c01481c913e216841b285570f1a181c0de840b23a223b42fe85c7151a05fc54a86a90f0905fe322887c813f071c0e6898302ee072430c841d013e469416082bb13d6299433b8a8b09aa02dc0bf86ab0da5027e03881c7039227c42d081cd130603640bb89bf06ca155c3c681bd013e036c2e480ff1512067414580b709aa136c2678a8b152a2a3433b867317a227ac5168a65075e1da41ed8b42816f05dc03881c70392036c14585c913e2168406c89bf0aae1e3430a8607083206f4209860f0816072c45f89150af628b43b9875b0dba1b6c05b83490a7e1ffa145c4130c1e1ca43b98a98833b071c0e68983037a190432e819c81ff00ac26c8b86813f01c40e381c913e216840e6898301b205dc4df83650aae1e340de80ff013e19040bf819d8ba62a520bfc607081605fa04fc1c7039a260c30a81bd0c3210740ce8a950da606043458ab50d562a343e185fd14ca471493b91d1013e12c48da802708621204544419d8c0e06f4205818983b2231207fc1c702ee01c44df80d90c0e102c2f685c7151a03fc0c08a950f0a071c0e6898306ca155c30a86190d1612ec8ec88eb11da472c8e891a91511060630c841d0d521b4a07fc1c70bda181c205864101fe1b2c54a817f8d9a1e1207fc1c70b8e2a342bb81c913e216840e68983137e0d9430384130c1e102c47588e323960a3c544857b0caa28b43b98901185e47dc3c240d980e205dc30a8419039a071c0de81c9039603640a985a102ae260c4e38a9702fe060432f872710e62a2432080ff152a15543c7887d11d6472c45f83570b92470c50d418182fe01c40bb80d902a6071c0ab8a970b42072430c841d0dc636b453f8ab301b628b42e48a9907661dac485891903020fdc8d2877b0cb61a2c36941818dc603640bb807102ae054c0e38a97156628b41d985a10ed6244c8ea817f039a260c30a84190e4a190432d80ff0d962a520bfc07102ee03640a981c702ae2a5c0e589c7039a260c2d08419037a07242058a5106c20b14014817f0dc636b453f8ab301b628b43c48a9907661dac6338911122e2e3c42882070a7a0f5c5478a1b0dfe29dc18682df17b60d120bfc17700e203640ab81c702a62a5c30a84190e4503fe26d84d9152a196454440d980e205dc06c81c7039228ac0ae89fe81b301c430a84190ec61c8a038c1770c2a10640e681c900e2289c4bd80ff058a0b245048a3d01b228fc32d872481b301c407f81770392289c0e6897b059228f406c82c514120aec50983ff038e27ec0e589c30832102c2ab817f027e049c91b8a1c82ff01c407f9209148207240e6897b058228340bb8a27059228f433b8a350b520ff43f5828f03121da209ec1990342292409f40d9839207344bd82c514120aec50982c1141a072c4e184190c321074013802b01b2034c518865d04ba096c369828b056631aa07fc1c7039201c44fd81cb1386289c0bb818101fe06640ce83fb0742285c0bf8a3f0aae04f40e48071030203fc0e389fb039a25ec04d8a13013a28dc1768a2702ee036c1a381a1079e1fa40d1c9190ef106760e381c902ee01c40c080ff13f607344bd809b1426027451b82ed01b61e240cc8a27079e072c4e18615083206f40d1837d147e06745968b8f027e154439186fb14710df62ab836517ad0bb6303840b0d6a46043c189010915068e1a381c900e2071c4fd81cd12f603fc04d8a1302ee06840c08a2702b20f3c0e589c3040a181c20c81bd083a009c014802b141228c43d481a3147e1e341b2820b165a24648fc82ed0ef2036c3a391810cae1d8412e4347839201c40e389fb02ee289c0ac8205068d03fe0e48071144e05dc0e389fb02b2081407f83478e5229fc06d873915d503fe0e48071144e05dc0e389fb02b2072c4e181cd12f6081407f8027005228243d48817068e0e8c1d08a0d03b6285c43581e1009e329a1a3c1cb039201c44e18181039a25ec07f8029141200ac51881a3147e0d943c68a2702ee071c4fd820502b21ea401383cf0c2a10640de8619083a082c596891923f20bb41a387470cae120412d825d0c7a1d821a3c1c900e2289c0e389fb079e072c4e18177083206f420580db0eb6175c36e899b06922872176c1cb039201c44e18a091462068c51f83650aae235451381c713f60f3c0bb82050826183c3b986e314fe1c5c06d85d70ef62e5c32641a38396072430a91b10cbd03fe0c080ff039201c451381c713f60f3c0e6897b0c2a10640de80e30fba068c51f8723033a1c0c6d68a17186a0e8420141a383920734038897b01fe038c3ee8181144e071c4fd83cf0396270c30a8607083206f4205878d06ca1514201812702520e8c1d08a1d1476283450b8349069a14fc33d82ed1ac506760e581c900e2270c1ae817f142d060607f81c900e2289c0bb81c713f605640e6897b148206042d4819d068e068c0714347839607244e181cd12f60a6e102802b1495068e0c481c900e2289c52083a70f16071c4fd83cf0396270c30a8419037a1f5c3ee828f08061d941b286e30e4628fa0cec19d0eae071c0e48177031201c44fd819919e906760e481c700e227ec0e6897b033a28dc0d1809b23f6284a0d1c0710392067451b8a410302169451c81c702ee16a453085eb144e0e9c3c580ff13f60f3c0e589c3039a25ec0de899b143a46e451f83650f56100c963880d01c6) (ReplayFast.packedGroup 6 0x27c5008769122a22fc26d84cf13fa27d435592010f05027e06c878d02ee01c4029815702ba071c0e581c91376155c07283f301ba036c1e689ed01fe027c41b83f7039a25d430381bd081604fc4f98155027a27aa0aac07304e504fe33f826681ff071c0e484130c1e167c2ce859b140227cc4fb91b70d62240437a877281cb071c0e4817701ba036c06c807100a6055c0e5815d1376155c0e689750f1a181c20580e511da03fc4f583a30582027c2f9859f0b3a28044f9867313fa0764363409f922e071c0de81c90bfa1da404f8a0081ff07240e681c712ea06f407f85fd09aa136c4f9867713f903fe0e381c9027d039606c817700e2014c0ab81c7039607240ae89bb06ca07344ba878d037a03fc4f580e5027f167c2ce8a010cfe27ca072c1770392071c038805302ba06f406c878d02ae07344ba81cb13760d9407f89eb01ba036c2ab860708160394500813d8cea06244fe40ff87460b0410340e581b205dc038805302ae071c0e581c902ba26ec1b28557039a25d43c681bd074e1da4103891505920b0445f89fd13d6135433b89f281bb03640bb807100a6055c0e381cb039205744dd83650aae07344ba878d037a1cec2e483d101ba28042cf83a70ed2245448b88bf040e135426d82c113e627f433b89ea81bb014c1e880710b921cec06c817702ae071c0e581c902ba26ec1b281cd12ea1e340de80dd0b3a27cc339867f13fa27ac16483a301c3081c48e877881bb05dc038805302ae057404f83d10b921cec06c81c7039607244dd85570f1a06f40d187c2816f1854303853e813f07240e681c712ea135426d89f30ce627f2029c0d90f1a01c40bb81cd038e06f40e489bf0aae0d940298dad013e054c2d0898314fe036c2e480ff00e2071c0e4817700a636b404f815314fe036c2e481cd1306168406c89bf0aae1e340de889300e205dc04f8155040a292a04fc17700e226fc10281cd038e07244bc89f102b6027c01580b70b3a292a05bc07102ee071c0e489f1040a07344bc89bf013e056c3d4802b0052014c6d68a7f01b60f742e586e301b20d942ab878d037a02dc06e88fd11fe22fc10384d509b6288c51486770ce6283a06ec8d506ca155c3c68205037a1c5c3268b97118902de0e481cd12f205dc03889bf013e00ac5108029140a071c4f880531b5a29fc06d83dd0b9603642ab878d037a0b2416082bb01ba28a45058a110f8622fc32e867510aa245451684350301027e0e381c902ee014c6d68a7f01b601c44f885cb039a25e437180d9137e0d942ab878d037a027c0708a29016e0ff41608a0b0cee19d4511920d145902de0e481bd137e07344bc81c713e2172c0708a2907ba05fc26a80b716fa288a070c2c909b605fa04fc17700a636b403885730ae2060c6d1405381b205dc03889bf06ca155c3c681cd037a072404f85cb02a625e40708a290592136c0298a0b01ca05fc2cf859d145a19fc51140e5839201c40bb809f02a6014c50581cd12f2038451485cb01b226fc2ab878d0c2a06f430c8027005628840728a2d0cfe288c2ce85d30c82120a072c07102ee027c0a981c9137e07344bc8029140a009c0298a0b01c228a426d82c90b9603641b285570f1a10640de841d0b3e174c2fe80e50c82081c12e83ad03c22852029c07102ee027c0a9815b137e04f42ce819b02ee01c409e859f145a027c0a981c9039a25e40708a2909b60b240ad80d9137e0d942ab8205038e014c0cc809b013a04fc5088a250fde0bb48ea80db0d8e1a34575419b8392073414d897880a707340e4897909b60b24029413d839a07240388177013e054c4bc80e11452136c16485cb02b603644df83650aae1e3410281bd033a23142e987c30bfa22fc502864110aa1f7c0728403075204f40c08a110d222baa09ec13d01c50606038817702b603644df8365040a106420e802704b634e43d481f71436212409382e70675039606c817700e226fc2ab81cd0392027c0a9897901c228a426d878d0b9606f42fe87df0ba619041b2819d140a0b240cf83d907aa038c5088a1b004e34e2070c1cd039201c40bb809f02a625e42e580d9137e0d942ab878d0c0e071c0de840b051e038450281810bfa22fc3ef9277122a0a2c50582c101ca288c339819b145a283c394872d0882036c1ec87830d562842145c28f039a07244bc89bf06ca155c20c841d0cea28b421a8a1503c20504013802b04ba197451040e5839a07244bc86150c320b0403980e5004e00ac510865d0905066e14781c90cee19cc5078769145906060388177013e054c0e480e1140a07344bc80d9137e0d943c681c709aa133c26c8a23144a288433b865d1416060416080db07ba0a2c05b40e182ee01c40a9828f039a07244bc85cb01b226fc1b285570f1a181c0e381bd0816067426a84cf144628943398a2d03361ca439680e08337054c0e481cd12f206f44df85cb051e067426a8a230ce628b433b8a0f00520b1405b8769033624445c7813e851f07242cf859d145a19cc511419d80520b140bfc13d0bfa1f7c07140b7839a07244bc81bd0be6135451186770ce6283c5168207122e1da204fc0d902ee01c44df83650aae07340e381c9130627c42d0809f14a200a40bf80b709aa136c5458a950cee27ac1d7806f16cd05fe0e3809f14a2036403881770c0e102c0bf8ab50f0905fe4df81c7039a)))) (q (q (ReplayFast.packedGroup 6 0x1b2e231881880d71b2c03586ef004619d4377884f0fad128e251889f8326024a427c0130046189c00580f50dea3e0428c889f109e133a377c49f17061bbc55c4911911610ea485c01303220a0404549019ec614647af46f59ea614647ac449d89321272309c21b121e085a035c6cb00d6184c37a48ff880a1044207834904ba086247ec6210c3e23f2476c74b11d923f629b8d2d0a1923b61dd87728deb01ac36586210dea03dc288849f0dde2e0a324c38d0c911bd637a84fd15711bd607b86210de9238e24691511771237e00d8218836b177c0da48d587da06ea469c1cb0392046a468c2cf01dd231629b847103c122d610e83330429225e0ee8a9110291d961558c1e8c930e1c324829f08451bbe2ed8b9d0ec919261c3826504ee108a035c6cb00d6192444b8f6d0c4e004c01181cf093e2e0c44f800b12ba03d437783091ea5227e65987ef17063dac259866d113e3dc244bc06b116a189c65d81cf0b522ae42cf8f7b0cda3e0c1fd828514d61d2c44b48b580d6189c45a48c19602212c2f648b58046004c0e785a9093e2e0c55c800b096615bc07a918909f2228437783091eae19b47ae889f850a29ac5ae8d4a912f16a424f8d0b0d0d224e15583fa8ddf187c8b088a903ba077c377821d04d61d7410b8bd10d0d21f618485ec8c9319247af862717063da4439c4a50e1d1926365806b0c923d8c2b98f168c93004c439862715723d842b784f9114245848a388a9085a06046f3801b001603d47a883090c920772439c5730c4e2ae4789856f08c221465f3842c909f0dec5354835a2c2451c45481dd085a192632486ec900b0aac8e948038b3a13e23ffc817109217b62f681dc8fe3077c43488888bdb087459f912c80d73cdc0fb806b15461fc469985ec8fe3329c0fb8aa30fde3cec30f866d1e82189c1428a6b11ee0a7c6898d4a8fdf12ec246915b091101ae79b8f3500d63c223efc59d085d1f5e79e85191e6d1ee60e788751602088c4d886fb0fe51e6e07e82fc8bfb07442fe477b902e0772365c6cb0ef31d9c3138b8309662ae424f8a6b050a23dc5ae8b9b056a1a1c6a5841101b91da658d82fa8cb323dc89a86588ecf127c5c18ab90bb61d9626284e3158d1d8e0c5874f0a52159408d45ed8bda462238bcf3b0cda1c5c7a0406b8a6a127c035474f8b5e16dc24547499e9219b47a7871794d60a1447b83931a960b4415a46cb8d961c5a3a3c5dd0d6d1c5e2d48f648d971b2c38b473b80260482365c73308621b2a39ac4b509321222365c5130c421b2c7b747338a323e02397d1bb23161cb621e8043894a010a365c01301ee1b2c4aa47178c4e2e0c252870308c23dda387c4610e072dec2164701872e066a37fc265051a07f2035c48b091215bc252806a8dfb088c4d881fd0df709ac51746f7839e167a37ac0130d970484287855f0d7f17642a146b58b222e7c533848c8d6316bc30d46afa2c2210c44446ab803a11d422b46a986122b9a348c39511a119d607b8b4a8ce70e6c3ad465f851a23da2fbc3090bed19768ac88748cb722dc40a4659851a141a32ac22508c220621afc62717063ce4252835e8bfb21d419c85f9a3562c9458991308bef077c135826706f6133a048c091001917d640585f384ce17c65cd839c801b15dc006409194d62e0c47b82850d5a352a006c49f14d623dc55c8285012200341f0816f073917b62b78ab88bd70a045fe45d386fe15e4400449d893a186a2e4c59900a5107e184837f0af2107a1dbcc090919024620883b7077200362458489001a02422e3d1e723d216ae2af84508b5312ec5c145a5823647bc09145a1915634da2cfd18913f216762b7848f0915166e247857b88b6292a27bc51909ed15de13b82a304c915ce29a84f789ee228c4509137228e10bc59d843c8ae31234244856f0aab123c4a640d1838a03422a8c1c5112515160e189b284130734104453d8f122302086c1c5021913560e99258899f073c8af44cd80423182258c1c5182511b60e1846c831318bc0c4409f8796027a0aac2c102a912ae0e9916289530e845d344818c46237a222c1cf0f510576319815c886b03e449644018c72450a0c2c5ab03090ffe153892887fb459c5d843fb97ee47ca1fbc29f124d0fd626d91d887e7007c93e42598dbe17d212bc259082e095a144c00705110f4613f8bba86fb004c469434797f631d2186c62b12550bb615586be85670fbc5b6429b83961c3a038c3e500e10a3e31e8c52851718d44c441f587e233620f0c63d0e65076607e8bd883470f944b7419d8dbe45120cdc6df14e5062613f81ef03ea001c00882651a720bf20c0c46b085905fe1c3831905f505de31e862482bb1b34331415785563dea09fc409082e0d1209ec387191103fe2d1849481bb16cc3b940db87761d243b940d983860d74918409f87420d4c3d5400d89c603bc076800d090a024a038c74f0bba1e0a029c607038e0724205817700e2014c0ab815d01ba036c06c809f0bd617b42e389f501fe28041d38769122647543c281c9039a071c4ba868b0d5247644fe40ff838e07240bb80dd01b601c4029815d02ae036404f85c713ea03fc53f87470c4a19ec13340ff8c0e102c072c6af0f0903663948a7e813f071c0e4817701ba036c06c807100a6055c0e5815d1376155c0e689750f1a181c0de840b01ca0fcc1e689ed01fe) (q (ReplayFast.packedGroup 6 0xb7c0e787a900c2017c0798f251456299a221c44301ee2a2c2b880f51da9110e0798a3d039e15c45458a6d1526217407b8571151639ec51584431d8d2a4e07b8ea4947b073c2b88a3d15462a4c51b800300c2017c5a18ae701f603e459fc62d21a92b9e59f80fd14522b9a59fcf2514522cfa5a1c8230ae2282c5a0c0f701e63c9459fca2b20112ade07b90d0954715c4316862701ee443251cc7a9147128f60e7857115162a8c07e80f91dde3a943148eeb152628f45148e7b14563b1a551c57115162a8c59f862901ee3bba551c57115162a4c5518ed5156e03ec7504aa3839e2a4c41185711516282c3168eef154603ec51e8eaa967f15c454580f71dd52c8e02f8f1c95cb01844fe4adf844a366428345718c4e15c454580f516463a340798f8b00c224c47df8adf147a18b4509842d10fe45645724b2381ea15c45914a138a32284a591c6270c5a28444c590dc963714646794ab7951624c45148a3d156d2b9e8028a2b1e412b967d68a2b1e192b360308002956f3b0c5158e76914f074c45345718c4e15c2554d15d0562130c1004a1b943625d619c86f99046212489d45718df2074c2b880f315521184507862f08c23e1c0308a3d1e1228ac7cd8975231d2aa63178fa31ff60184552498980c22ac22b8c6f915521184507846115163a243188e970ae214644c44aa995162aa455acef50a3215cc7494ab38b3a1352558c1d3155f4674001848f11562b342454aa98c6218a475c4a0d8c5a3f82500ce9f144a18b41848eaa8df31be40e98a8b1402286c3d480611526189c7494a01904621245368a01145218b489d8339141928060e9862d140201845528fb514563c5c51e8a0c94032a2c5518e970a6a2802552c1d30a6a2822551cecd14563a0254fc0610f511be6079862d0c4e2a7c7c886f91f292a7e50d8a6d142240ea37cc5190df229b254cc6a922d2282a54bc0f31ff12a5607a80f3202d2216442843892f725ec2464a9388c22a468dd87ad14692a3e2468a8d851a129402e4a8b81ee05aa522ca4500c6066425287a1227e12343fb826b0ade099c544c37b02c92a0e2538a7f852a017253cc137025d29de41191308947217440b416b8c4e127c5c18ab9050a29ac47b816b0bb62f442518d4b0b3129ce4858c888bf317e443a4a6d861228e2533d0171f1e4024221c309088529962cb848c94c349844dc4a4580c62912524c22317220772522d13f0df60172520c46313e528fe0318aea947b118403191631496222c51dc48f166e10e251cc817109231c251bc461111621fc51ac439167626e2518c51d0a1128b6388864e8947001c2514a2b801227da514c225102e208c513c1db0df6141a512c61f00121ffa511c0f51f3928864b1839c941708945054a1d84360da410b4a1b8a6a285e8dd918b142b010c4d748b1935e04d405391308fd722c43f54a1381ea3f0a508c461141f1de444391871102451c29a842b091e29142454a0d8c4e3f82505c33903fd17ee2fd842a9413243459e84d4940b04c409a835702812806255872c93ff03cc80c49fd80061cb644588ab0e5927ee29a919f0ef127de48f861f0552191c1f98bf9009d27d6580884b18e127ce5bd8c3893e3118471149ed89861234004915d056227ae5db80c89357001c11189b1135600d2428c51910a1277602b805508b608741a749d982b204d24e5c3330c91271e5f28f0c9387118c4dfc51912dd26ee231843893670e5c133497b8012039c4bd85df018525ee004897a935f14d421e49ab84d6032c047499b8562099229dc5350a7633ca4c5c5190ae5262625287028303464c0c049838c3a46243efc7ad0fbd25ee073914f018625e61f681b68f471234244856f091e1e8a453c8a719e525d62528b77149525be21685fb8bf61de629a843a8c930aac10d406b85023272006c06b001a1de4011861f1a861954324912b0015192653583b50c920cc232ac61f06be19523bcc00d0b521de2496c49d0c3612cc244492b8c420e3418083e704d124a61c383bd04cd247624684890bb216c42cc490789721272049c08b120e024a006c6ef0019244e19883bf0239239e1b88c0a90e71314244476788d608ac40c47498392073404547178f7e205a387c4890bb6166232cc46313b1195600480f51a860cc21afc3bd076a099a048ccf308c6348a006c06b06be024407b86210a261434287852b0606164432a800d1e86189c7b0822503ba1964408400d81ee1884289850d0a56143c2c88655039e0c0c313849f17061294387843d110244dc8b091c103be07741358225196a3de43368013001a3dca387cb83094a127c31381cf060632ac7a38461002610dc440913722c247040ef874904d600360498b9b001a15dc1df88e68cab3cc46538f3503a2189c79c88070e2e0a145358913001902460488f6488870ce4221409180d60c0c4398627170612943878655196a1d9c048828514d6244e2bb8b9b076a239e18a84228e1f1c3c7a348738c4e2e0c4398f3886bf01ac181835f0fae240431388e7094a2e0a473c9130a323d144738f6892273d2c7ba88e7844a11840ee82e585ca10e2221d12d11b62114135913514e209921afc06b0c4e0c0c55c856f06be110c7a28f690caa3d7a221c30308863d0c7b0822511ce0772221c57310a21184789435f957215bc79b8f3508860d7a427c3e70079) (ReplayFast.packedGroup 6 0x4142512ca25001a02bc515862f170d28ae3178931001a02bc30f80091a6232f41fd84a5051a017454b4a25815e110c006862f20d5154631690aa801b03d407b8551001a02bc22190c5144a018c6a58f52944b2894057800d039e1ea4514862721a1289600680af21221544057800d1ad6110c86281cf0c3e002451583fb1ea60a3402e84a51979154600680af152905ae580884b1449003607b855102d630a45f386e303aa02bc0068a930aa105ae2a88309182615440578b4101ee2a4c02f80af02d6299a5f3c55117ce30a407b80af08863d7c3138a2b21de2f1484e4c5381e640c2006c0611a96003473d4c2980c62a4a5f3c0af17cd304e19c88dd04d6099c132837b051a45aa5f3c44301e62f9a2a8c0f70aa12f5e289842e967f18b43138f7488030aac2004b0f80121fbc25d8001091902a6135806f04ca0a340544a8f8012086410b8333161d2916316862721f515460578551167d17163d3807c8aa3304c61480af18a62f5c0e780630f42477495887f90fc6066430f8009148a358c54783030a2605f42d3811f026e072c098812f197a14ac2a482e1094a115c0b280ab08b617142a88c8e98eb073c51f4c29888602bc6144c538c5a366a614c62d21e5304e05780f30c5a03dc8194be781ee408a5ebc62d1a963db25d1c519039e0c2467a4a6d86f62efa512c61f001221f2480c1cf15d502be31780ae8b3f165c24540af920202bc2cf49a18df6076a4c4c51918661cce18489f48b3f03d42cf8d4b1e6613c431687d702d639cc07989891e39167e07a8733039e352c619862d144a167c5668c9c8b3f13c40b586270c5a1e8c25d8bf9039e352c5368f7519763dec7408bc500c23d2c2cf818107f619b46f782a7053e25847c189a1185128963998bf91a9628940798f20944b29b451249a18012001c12089a08e67352c3168732958b05f408f4a259a9618b46094a01860605f4279811f026e04c2068c1cb0826072420c8dbc815f240405780f509e205ac06889311ac630cc001805f01e63a72339cccb0ce5034630f80090a3218b469e80f501e632f449890651ffe12945f3805d18ea415a057c901039e02bc6b180f509e205ac31380d1039e2fe46198a290006017c50080f31d4128060798a0081a3073c5fc8c3301a2000c02f8ed68ce7165c33940d194da2e8a057c90109e218b40b580f50a2e145428c8c53015e073c30f80091aea3b640798cbd00be407425287a900ba28a414683fb212d02be0e7861f00122f140798bd71d562b1468b8d151a320fec65e805f051a12943d087a923ba289405780ad060a0c1c0d381a5019e03442014c75851a0fea629c5191d1a2e8a480cc7501ea24042218c531ea241743138a2b218e423c5fc8a2898a713c4221862d0c4e05ac6d18c5313123ad26d1c44317f229b46d18f629203110c28c8e930a3213c4221862d0c4e24048388da3a1f628ac5e290a098eb03d463a4cf5906a1e6263ac931088603cc67a89310886368c3168c7517ae41c267ac5191ac6314c67a8eef97f229b2749c62d21953a364988bb317ae2da26d1c62d20511da63d4913f10460c0c3b44d998682108a6b9c8ab10fe4674216848f08b6122c22b856f225d358e0318199256246743fc848f091612242b784a502ca2c4c02e4d4b8c3e348e0048c0899eb03cc07a901499b3241c2c58583125932760068e76991f018c5254c7581ea432a638c165025a0ba2630c7f902c92c3e1468b0e98bf1eb45364c5381e63fda61ac265150f0dec5434c338c3e00245fe4907891a241c2454c2f86722fe437c4c2b9b420eda609c0f31e55302625e8da119792a3665e8a8d07f52ff6455887f15552fee3d6918b15572aac2164ab180c62ac25fcc7ad2316200e401842e97ef0ce48bc4be78672187c5edc00900c606645ecc7a90f3a212489c8b0e93cb04bc0e189e497af018c5478199148a2ac43ce87a102fa0c0c28987e10fee047c09b8131025e13cc1708164978b089419c8a0b103620848b0915503b621a41744bc3890a2f34604828e876f346c25e8bcd076e0a3a5e0c0f31f1506de0738009229e030413485e707c606da5a1cb4301f603f47c54ae981ee2ba254ac0f7152922560798f86911f22544474a9383a62a4a5ddc0f31f112ee68b482e8976b03dc0799008976718bc316862721012ec607b8fd8951703cc5454baf8c5a189c8594b4581ee2d125d4c0f31f212e9e07b8fa08ef311843bc4ba381e628f25cbc62d0c4e4432506c627141923ee47d877896cb14d40e98aa3867213d437c88ab0fca1ea427d815b02692a2e07b902e8ae30ce427a444381ee110a27ad1ab09e9110e5b2857108862a8c5454a8f83324ac410687f906f60584134856f151d2d965b28b7d81ea24c2221ca8b16fa018431784430ae22a5a5bec1d316cb2d945be4b87a0a228ac79b4b7d8c5e110c2b8862720ed2a2e2218571151618bc75b4b6d80c63a925b4c62d0c4e43725b3c62d0c4e3bd2533c0f31d49110e07b85710886299c5744b439f1e03e47de4a6794ce2d0c22181cf0ae22d140308b65800628da5a2c0f31f1d299e5a28a6716852d162b884431fb218a47ea4b43888615c454580f71d212b9e2f381b695271ea45364a3d8c4e18b481d4443888628f407b81cf0ae22a4c51b80031547018454a4a938c4e2d1251ec0f7088628f4533c57114da))) (q (ReplayFast.packedGroup 6 0x74c006876d020a0dec2768f4d00b2018c71b846b030231c42798ab289db002425e8d1b091a125c5db8b5d230a0322082c7b504d1040e080819f047241640e9800d1866068485f920321860dfc2bc8d231ae63d32080c19f1f6d01663b686350c46002400381030202041419487051106016402b82d904a9040e3b686350c72188c00480070e1a1c1c08185250e4a336420b837709da2f2a171c1d3001a21d44c189f50a26284a0d0c0090a320c244fa8bfc833f067c47486c5001a18f4312901d05be074c690872906fe15e43708d7303a618f480e8d210af20dfc1db82df112600346608cc3197e3df41fd866d051a301425284b3097206847bb861d22ca470443a91892316211c44d8d630a2e145402387430d3e14cc17186c30ebd34861db863d001a2a3c68ecf8124063e12587c285093e1a12362cb0f0e5218f4474901d05be224c0e9800d1d1a327433680f31a3e3474690891d07f6129425984b9051a068481e91c110ea260c44d8d630a2e145436241a18c7a00248cf81a104323f5c30d836d1a861d3c3b787088d8b1a7c3518305060e110636186c50eee1dd422041a1980a12e4259863d03412c3e31e88e9203a003456ace8d240639fa474c23917122b541bf85790c7a00246a083b707f63cfc146806303321fd4474915295ab08e4846823917120edc006863d0c4a1b54004908b1e7e146458741a1a33e1c642388666833f003431e9197203a3fb49018ccb076e3c6403182df029a464c0e980091fd233bc6768cf11fe20fec1bf85790cda0a3448e84a5096612e456a83330432467c7f188c910ea46243fb814b1ac6145c28a81650d3e0c14183819f03421b0c3628440a33f0fec153829f0c7a00241218fd708461c64696835f23331dc4384519784723ea28c9c63d112508d631c84bb091a12242b7848f046940760048519203a2ff211cc239230318e431e800d22df32446d0916e9b5b356464847a78f4e45e25a2c76d168a36b28bac47308a5457e3b6870c84730024604914f05be00340048007192245bc303861504722b3c8af516f992209fc205841d0c8545ae0068009000e08e41fb8acf22d20fec153893b865624ea8b4c6070c2a457e29f8938a2b733bc648514f801202da5f7c27f17dd2b3e0048007159d042e205841302154516714866d1c49450e13f8c18a22f445c3369110a2772a4c855513980c2018c73d4bd999222f643078598a25f06640b24a3983a628e25eccc910816001c648832b17b144ae24580530936186a54ac1d3152931c60e987a1256213543fb915518e14376754866d1d5d4356797866d1e51420670c866d1c2540ce1dd839ca03b0c246b15019896612e47e1861a945b0c0c516870a9557146455544cf8cda133a20fc519083d200e455887f10053246003832b04fe07c46488cae9fb314648c448518af221422e4c40b0c1e104c1ce85c89faf186c1fd849b053e0a9c24584230b660a0c3444fc3893616142454fbb80c61e525c8cb9103b53eb650981dc9f0f1e143a94f759366474c135828d15bd289e1128a269eb30ce48564f3d8c7202da59ec0f51f7d2a3e31e81cf00c606643d0879d0f322a3c3fb9161043a076c135826504ce0a341bd8b3c95172f145454bbb801242a46048bbb1ed505ae07b816a98a703dc6294ef581ee03cc81a4e9381ee3f6a609c0630332304c958491d80122472559cab31495224e00488931aae19225ddc06317752cf602e8b3d02c93a360799046977706645dd4e7f81e6412a6dec0f32079368e3ae87429b3715e41bf8d7380c631860cc8c612561358e4258b01001217b211ac00908aa116422d852b046a10aa543c1d300c62a1a6a5c0f5209934566b08d149a3303d47e24d1596a23b3a67ac0f521c9332e0798f96993b03cc8214c5b81e603d480f4c3381e64042614c0f520cd304e3f1813497cf0dfc3fa48f391e61c325ecc39d00a508e62498238978301840318e7e816f12ec3f780b708b12eee0e8833900122f625d8c27d17dd247648e8458971303cc80045f983a217e2587c4ab17f9166e00484bb161e11542cd84888a0b4774056423998b62e2411c8505043207cc16583e71753350c2114ba79a8600f25a2c75307cb0f943c24b0996a209f43a443b78012247c1db4ae98c06184429f8452953b074451f49e3a0b242341bf89e294471d74509c3030e1926262478d1a82d703cc81b40af86722c22006c443001a02bc0b580f51f76188430f87610c5a3e7c7e788958a323bba0b5c0f71f9102be00680af02d603d45e0416b81ea02bc0068ae90c5a284c6a58f0d00c605ac0e7861f0012000c6b945c5839e08942e2416b801a02bc3178a22815f00340578b45112a189c3168ba9131214641848c33160205ac0ee8225177526260798f94912b02bc006862f112902be0578a9d131202bc310861f0ec22a7428c8d4b001a2ac47844b878396183c20981c9083218542948dbc953b00343168fec815f00346a580af153a188430f876118522e9a54ec62d1761289607b8fd6815f03dc788400d8c5e289400680af08862a725a0c7a912e9289607b8a24950f1ea437c491b8672246a515c8f7150e29aa512c00d0c5e02bc0798ff9144a34c40e8861f001228ac65e87ef094a29fc83c4a9d81ee41aa54ac3391539299e2358a4a9457352c79b4a2581ea00340578a250c5e) (q (ReplayFast.packedGroup 6 0x24c454b8fd9126200347d38ce70c3a2a7c5a88e96959f36b482a4a9781ea0b8c547c5791262232a539c37f05c615e420f8a730cda42e46d98fe694e70b8c2bc80f51262232c5394103850a040a539c41f1fd926ae2318c39091e26aa511c0e714e606da465c5351195284e5a88ee6923b00243b282ab0c7609a4547821a8de3455442386f105cd1dee31b8ace8e33087410946f194461d0a250c6370e8d0fc67e88d731ec90b8e02c800d142603d402c90cd05c61bc40a684a10c760fc2250c0f500120fc4324876505562a3c13443f180b23f445e290a285c7003402c8a1301ea24c402c82e30a32107c69b877b21910b8e3788641029a03d44988059001a0b8c86483f10cda2be476943f194d623dc142871907c212841ce8b5d07e11d1e1548c1f15a90b8e378814d01ea24c402c80090e8e188c8828ae905c624745dd804f0552307c132839d04d623c41ff491da2c224744ae42e386fe15e402c8a9705c52ba624f871885c701647e68faf0cda0bcc17189051b452a5e5e2909f1d8a19b457c474781ea24c402c8a970e8e1bbc5dd4a978e8e243e32383f319aa243a510c2b122ba307c51091f48e33001c53588f7050a0f8462e839c8de31bc454b805901ea1c6455c8bcb16a618dc5744b5396a62e241548c1e8e3303d438c85db0bbe2e0c5d18bcb80b224c48668bbb8af20dfc7e88ee71eca01846304ba3904a2d4a38cc05901ea1c6428c8513029a003427885990c16126c2d984890d021a2426282831712188c31b86510e8e1c148654b8981ea053456a8b5381ea0164574d0cd0e8f1d1c7e84ad5809e191c547c3df07391d1e851891d0bf91c662bc80f51262016448e91888de303d40a6805909e22a3c247849b092e2a5c31986cd0e8e123426184bf0d9a34fc319800d029a042c49886e10de21c643308f3508b6323a38cc48d097e1b3469f8633001a1bc40ae8661043a116c1a7826b04ce099434183e10ee20e72378c6f10e321a0c30d912b0506102c1ce4747890a1d1c2cc4a9780b243f2547c14d00b20034278848b0912176c2cc85b30d021b3487e410b992209fc0854a8b9a9a32448274a139b16284a544d1ab144d284e6489072939718ec4e549e3a056018c7b249798b32122a48ed1030cda4422474d09f0cda429202cc4f100b1226e557898300c63a0a449d0630cda41a2352d09b0cda4252339ca2721bd13b633987da85af2d143b6917e816f1db43404059820202dc31e91810d4a18e431a805901ea1a9484c8c2919ea43b486f866d2382257411ad13522c2289a02cc0f5020202dc8c086230c6a316c00686c300b208d428c89831db508d6614800d0d86437c8748edb044a1db454f8235102e289a02cc101016e18f462d9181001a1b0c761806100b2425c28c8aae80b3040405b863d0c6a424c6a48639001a0024082876d09da0b5c02c848f14ce38aa05bc0f5016d1bd60e881cf1fe51a960e881cf1a9502de4988101001a0024474814d12f21bd43528c09123a02dc252889b112615e47ad819900c60174958828d0ff22a24134489b9eb62a3c61446f591d225e44988101001a00249018c09016e1b0c37a916f170e32f4252889b155e01840318e768deb003490186c3001230244748979126204048b58b87197a0fec252828d00ba1bd473b898380c22aba4bcc1011a3123a60808c5a913724c428c86f5212e29fc87148939262426c8738a7f1eb91a96648860717b113ae141838904cd0b5e31a86390d121a0416b84eb0d4a2ba4369477ba30e36d23afc26505422f2a3a8c26b0d8b30d4133459b8d9a19921f8c3bb0d05068610e8b528207127c34441018202040c0d0863d1eb218d40e9859b07e21b1437c8bc5150e2a7c7b4888d1dd51b160d081010c7a42b2361c28514d62ae424f874b0d11166e0068bb515161b0a0d0c1030202074c00680090b3607dc19c81a10c4a1b144ba8a870f5201848a78bbb0cda302473d8f7114d61d4455c46c5820617f42cd46c39b52324454b459b8202040c0e9800903420edc7ac8c0917b63d121dbc3f10342040c1db8101151e3dba1f8c00d020241ec6cf8c908343040477a41039d2604060808103034218d40e983f1178a25d43d48dbd00c2018c77b888d1eed0fc60808103034218d47f1822507e23fb428c830917f21dea1f8c1010206068431c8fe90c6a0fc43368ff11fc60894311800d020a1db411a807d09da3c621f8cfe3044a332c07982df03a621d451f8b0113ea3c640ed830904d63fb4133826507c20a845e5876d206508d6006882310362fe48b085131f59079e1f887848343040c080800d0012079c19c82350b3617f40d08a8718123df43368d1c8b37074c2cd423980c60dfc54a42358202040c0f381d3001a068456a85fd0cda166c64e41e783a600340048ccb03423fb49018ff1046a30247f48fbb1e31040e0808239020618e47d4897523161f9419c81f7171242240a686c30a561b140f38a871e7d1b16846866d13c51b0e09a84fb033215bc09d8f3e83cf002425e8d1b1b4212345c18453092e162c272847307fa2f840cfc9790189040e08082391f520ce40048b891a823cf46918cbd21123cfc2528063052a06640f386f88203067c11c8101020618e431a905903a630cc85d90b50d8a2e8c85f86c30f2a430a362c06100c63b3c4468f4c8d8718d485a86391ac2) (ReplayFast.packedGroup 6 0x1dc006805922b63ea220fc91f0552013c1f982650726090c5ef42e388c22a4451441599016122a03bc89500b23fb403b876d001a1b0c02c810506f63a6403b86d503a6003454f89831092144c479405982b2016462d41b781ea27fa0acc1b702b2016403b8573142214646de8e8d184630ca0dbca1b02b30164171410b83320a54442405982b2016439f8519083e14d4006810b142206dc5be89fc836f018407a88c282172df40ac80590e7e144c20f853500ee00344fe8061021603d44f386d5000e170c3618eb28217146400680f50215056602c81b702b2107c0e98535029a28240318061141e11842ba4159801a107c0e98535141201840ac876a836f1cfc16f80590a3201dc00681b70c6e1dec4f3908a8b870cbc0f986530e1506de20f800d03a601640db856f091a12944d7888b23762b343a041b780ee107c0e989fb08c606da2bac4630b85016620f88cb00b21cfc20f8535039e27f428a85170bd615bc2ba815b0916123424784a50bf626bc22e88870fc62c645028b8f10de03d46bd45eb80c22f9425288a480b3016420f85eb1196107c0e78535029a282403180611422170e7318f770b863bda2f5c077083e14d40e7873f0a3218dc4f38db70bd609141218e6b08c62acc0318f810552013c5f886468bd7002410c83f30666304c7c040598e7e107c29a81cf0a3201dc02c800d12121b5431285eb036e18fc48a8a0904db018c1364915883e073c0ac45eb9196107a0dbc14d0a6a00240038a0900c601840ac8e371ac23d347678a23036e17ac20b825113a924260ac90be9197118c50748c39186042a025c46100961de2461ced717624182452c0f517063b6a3a0c9750ed51cfe2b9841e8b870aa40db441f8b86016420f45c38b861cfc03b8059001a001c5458d8b20e620e41fb8cb9072624ea39fc5c300ee0164006873f118622943a048c3801a01dc39f85c300b23bbc88288a5a4061f0e31d90a28e7f229439f864100b2003403b87c3240618fc289800d00ee01646c586d5020a2ffc3b683930e1a0ca421188bf853e2d62452c00d00ee1f0c90181d30e7e190402c863f0daa2fe4401884922c627d47b28303020a1b0c3b682a906f63b9c386870705d20184292833303021c946138e50913b1464882473f8b861cfc3e1c74100b23bbc882473f801a016403b873f24051d0628c805922091cfe851863721f91c264118a6e8b87003402c80770b860184378c6c31dcd170e20f855583a22d0220fc0f5219901de03b841f1cfd14f622d87110ccd13d602f8e88895f06fc0e1812e89431e243c5873e883f01dc62d8077199603d427a84a1083e01dc07a8931095e14d429e44f580ee30cc50d841e838314d427a81c08a7b285c30e44af8cda3272250c0f312390b8e02c82e2883f016403b82e2866b14643548bf910910b8e079902a81af42142508f4080ef0cd406b82e3083e03d403b814d15d20184782441f8a6a03d44988a088207040c47b8a6b0ee20ab41ce433580ee3fc2171c0f50a6a01dc0e0814d12622b345748edc8383222c4558a1482b314d455140d780ee0164884407781ae056403b8d1882b30b8c29a804711461f8458c80f5126222ac00191631142451c452890509e215e44fd846308be2f9426584a50cda00240038489091a123c461842f0b86145c257889d238a2e3c3e18a050f121e2c0ac874081af01dc17180f501ad042e76c90651aea2d4206bca8f1a3101de085866d01ae0cd403b814d01ea003448e8ad48217042c06b807701ea003429e410b8af203d44988fd905c603d40e040d7866a01dc171814d01ea24c400680d70cda24740859088866b01dc19a80f5029a19b420f891d1fd1107e19a866d00ee0b8c2bc814d01ea14d45f289fb09aa1294231806300c224747348f7d12f63bf219ac0f505c601dc20f81c11262035c2bc837f001a0cd229ec57906fe24c419ad18922ca187459285130de2217419986230c8e3c620e0c9311fda035e2bc88ca80ef01dc07a82e30aaa3eda03bc2e301ea15540a6800d0a7a0b8c2bc80f501ae1554384866d122a13e402385170a2a14c47f486e3001a22fc445887f00ee245c7f14077917e24241bf814d126228843668f19161e018c42e8a8703821e6440b8849066a0cdc3e282e7060e3a646788076917f05344988b012356458c51388be922f118451a4915829a24c4455918b22c63fa451488bf9e3228847f1470985c615e41bf80f501ae15540a6893115d646248b2861d238221d451f80610a2645548c388470f7e1eb489a8b0105ce011c3a183030eba3c643848a271fc61c6c6e08e99144626ac701455586fe15e449885351b6613ec45591870aa91dae68a90588aab458c8b2866d217609b64f68f4c81af0b8c53980d704da053407a800d0a7b042c7d4426d86fe15e454b8be5094a155424440d794e60dfc1718579083e2a5c06b8fb4840f040c5358ab90b66036a06bc41f01ea24c4171837f0af21a2c0a6800d19ca33a44f68ae91e2e3a5c031916310ba2a1c4c184d50f32242440b884914520cd419b85170a2a14c43e282e71fc20c1c366807780ee1d0429e821f04da076a03bc75d0ed61a0c3408915122e09ac24788bf040e035c03b4a978a6a36cc26a806313da3d2a539c37f05c615e40a680f5001a29cc54b866d159e36cc56ac10b1f492a5e539857901ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x108a379cf650672440c2aa86c500be0a548b9837b04d20b2c15a83ed205601066708ee6807f18a40c589b7023a1bcc01f80410ccd24b60c589b7023a0d7c1b883308afb0ce45fb85f90d8a208c336826b0fca462c46d8135026613ec182857c9237006472848cb94ca1b5427647eb80b2002a2bec5cb0afa1fac0a0489d920e161449644d189f622ac1aec3390fce212c09988cb225904c64018d270ba21f9c42584d1026644b41ae846c81af04dc4924087810e2844098889d003e035c48d891d80c63dda48dcaa5010d23ce00d8b4a913b016400580870a6a035c0e9872d159a0fc60098ef68263021c508808716ca035c6aa813107a223ca098c0871422227400280870a6a035c0e9805916ca414c39687e71096458c4fa80031e8e0fc489e82e11c62118c098489d810e2844043853501ae074c02c8b650e5a2b3448e4885855618ec10b47d7897e1232302c2a30845107e36a862d02ed083614680ae820b1db43a940af83a602ba043c087020a083406b81d3004618f402c84f11236002c0079168841b008c31e80590bd6002c10687d71e7e233420f420d8c7a1cfc2f58f810c5a2212082c93b1562227449d860522122ac4082820c927724ec04389751ec925ee0308e7892eb01645cc801720e524ee7b280d7127643f24b7c67f091524ee04382a904ca09ac02c8b99003e074c5a5800f1dce3944030914111dd247e31692029237008c54648f380b245b23ebc059001623cc3eb8061002e2d2c73947d780b2002c0e9805909e2005c4d487d703023782479c0d700b245b479c48b589762c322fdc30305c217ea434c46b0456320a329c0170ca51dee1bd826b02c30ba445a81da810f021c3bd891b10d241647a68ab10a322fbc0b04869923621a40318f4c90d3246c06b81d300b242d47a68ab10f32458447988ef10d2083248dc0590042246c0308b4b1d9d24765a58ec89237346c24780d703a6016485a8a6711e726a471b477ba146021e06b80590ef60ce4043861f0bd623cc2aa891b0d8917ee53c8120810f016447980870bf60dec13385551237018c0308f3f04fa3a0a043c3390042346c00585550d8a0184043827f1d7d23ce19c80d700b223cc2aa86c500c609ac46f8f7691e70ce4479891780c21552479c0211a36002c362808704d63bdc46fc22517211dee19c85550d8a018c0308f651dce1dec13e9072918718b482b48a79e8219b479d489b94563ad2106c1d300c64ac48aa87e30a260664106477b8672226c174837b04ce09a4135828d17222b7c111877a91370ce442286fb226a282c3bdcee113de392a3a3c4bb24a91bc600a8b08820711d433340d78206237c31b8535029a0b7c06b8c230e8e1bc4199834b0ef6018c7c288c31be11dee26a889b0af2118c73740d78206237c47980d70ef6018c1978df113863e023bdc535114e226c28c84631cd5035e46f863705be13c4370877b01ad24560e581c90239242600f89f691e7237c2e9c059022d035e46f8637020614d4320814d05be1d1c06b83330696174c28c89c3112a2ac46f045d38ba6018c6f78f831187118c46180468ba7135444d857908c639b206bc14d05be074c60985d301ae22547c148df8206074c5b2853511be41643158ae51a29237e08181d316ca14d402c872d0fce212c0018acd13ea237c1f88ecf05c238dc23180130263230c4b784fb0a2604c246fd163159a3d344f78ece82b709ac1bd82608263056c3f3884b05ce04c4465c303026e0482461c8a3114244dc8a38437114b2cec215489b83a62aca1f8c9d905d108ee313863705161aac23a82450bc2199c2ae853e841b35cc1068a0105cd040e0818637047630ac1f88629110b480c01181d300b2002c20f86051b7e2a32302c1d31b35107e7c2857906fe31c403080131d050fc611d8103004618dc0e983f1156214646db8a8c87e318dc2f581d31f02330428c873f07f6226c79f8c57128d0d2e31b824511bd0cbe00f8637083d08ee081863704764414314814d05be074c90191090e8e15e41bf83f08477146408186371dde2ac4839823b1ec904161bd81048207181408186290c6a480c0e9832f218615e41bf8d730bd63d32197c3390c5218d490182df0696053402c85eb0de214ac35588851186229428984f30bf60dec1bf82671b7e3e14846827b04ea0cbc5a8917101d23c148bb80cd134917ee54a85fb00c6330479f8b511d05230e0e986fb05d20dec1bf82671f0a09ac03188c1a28226c237dc223108a210c89a916103f61bec4d848859cde08e46f846f183a6174c6098f8482071814851862902061bc408186d503a601844c187410a260c0c8af4103829a0b7c0e991090af20dfc1f885fb02063b9a302c8850c0a146444a88a58c6a074c55885eb1e7e33043158b511135221630288950a32074c6c590730c56260c5094605a20a181431a85eb02c3074c02c90bf21163e0419c806303322ac460992b10e82144c27987f9060605840be91708c0b18d42f581d300b242fc7c080630f522a5440b837b1352099c3028e6a8ef718ac312476b850a3ad211dc23b07e51d368f3860903291d060e9891a8e7f008c28c830911822ff2329c00f1c3d17ee0308a948bd7008460445c38eda1a222bac6cd0cc101de8dd8a3a80b30164665807700b234620d0d137226a10e40d081fc8ae712343a686b680ef) (ReplayFast.packedGroup 6 0x2b7c84687b52115037e19c924f05d20a34422913514de282c70387db2289019619c803f0df21eb4362826b00ca20848aa82e906f609a41468adf1c4a11ac06f89890855019619c8a6f1416389201fc33900ca00fa083c18b0125020e19c806584fe1b1201fc3390382019401f80050672021c04181071fee1b142aa8aa91e6a017c3b541078fde12ec24680010aa9020e032808700b2020c7fb83350de63cd4532859707361f6c05f817a810700fc00280830a32041c2b88bfc810700fc00280830232037e06f805903ee155409c805f16963aea08cc5eb020f18d484140df83ee3cec09c8554810700fc04186350bd6003c2c24083801e388a032c03f00ca041c002808701062aa4815408386721b1413588db0606065c2aa808703a2041c06f902b0106017c26841078c72041a041c059155e200c02f884b05d20dec1348267055e020c0dd85df0fad020e0b98083001e373a083c0050fde12ec2468001044d037e0028f650fde12ec61d828b1969019619c803f032e019203cc15524321252032c339010e17e4362855504d6236c5c88307060a087c09285330a5e041c33680df012a04c41bd899904d20a3489888230f961f943d68bf9095e04bc28b811902821fa45c7885f00ca0e141fc886f092210ac26c807882630254002833905d245cc422828d05261f8413484af0262100c09985eb097a18d41008d0e8267003c62840df867207dc099837b04d20a341659131056a208c40f83c90fca052c1c284af10c6217c06f8131041605043c78789025e028c350413386720ba48b98845052a0a4c3f084af0262100c0078c3c8263037c4068141035604ba083c3390d8a07ec08385eb0c6a4472083cdb1067207dc7be805f02620dec134828d059644c415a882307920fbc1f387e5117612bc201820b01be24640a0877d143e041c4ed413186720ba48b9884501420a443f089e4824b0ce4362826b11b60c1418385f9010e016409885170a2a0694336857d042222ac09f84fb0ade122c24684bd0cfe04941bd8269017e0ab40bd92012059049619c82e922e6211414987e1026604d40a085cb024a06aa108c3390fce212c108813505d217bc4cc413f867204c428a85170d8a09ac5c8821f11b60c1c043805903ee22ac43f84fb0ade122c247842b027e0dec134828d059644c415a882307920fb43f2838502f604cc4308ca501b104fe19c9173027e0a3465287db199106960d281fb0bd618d40078e5e83f7003c72641a5867204c428a85170d8a09ac5c8821f11b60c1c2fc808703ee15c4455887f09f615bc245848f085636c409f837b0e7a09a414682cb22620ad441183c90fca0e14099886101b104fe19c82e9152a211442488430fc244d43e59161026604d4257813f134207ea09fc33905be07dc110821f08da135c26c81a511b609ac132826707c20ad416782d1027e269a0d2c141171e1fa418381d702322cb403c81a500c9084619c81970fce46ac42589f5026604d425782e9060e0c141e7837b028209a406f828d0806087c0fd403f83ee286c01f420984220822272c1d1150504363c7810c899b1b6c26644b1858a12c2103c621040d0cae00b832a89ab18bc648435d8c7619220aec62702b90d1e31a86aa8623261c1a34227891a12242b7848f09a900fe2e8803f004e1bec02c800b0042089c25d8489091e12342b786390672021c26a80011e7e017c188858d06ba16a475c435d891e15bc27284510a560d72188ca2b1d39089e02c800b00420ce42aa81391e76017c5158eba82730ce4013808700b21b142fc87eb052a2fdc8b9882306f61efc13482cb056a101c66a83ed17f2094c28c8311044e04e4527809700611fae78e88a704f2165c3ed839b02f60fb415a4311867217e433686c5010e0a545fb917310420dec8aa8269225a0b2c15a83a106220f248eb884c8ec722742c689068df7021c02c8ff720da002c01286fb0de6130c1588b948de741d419c86f320dd1bee2cb8a65073602f40bd45ab8df613ea2b4c5690b5513560e984d514961bee295845b08a1174601f8339032d1346289902b136e3b9a0cbc2230df60ba41bd826904ce0a341358a6903f500fe3f5803f2146007471b403f86721fac0438059007e134400e80211c0e388c6238de10c6a1d0471284bb091a12242b7858d09ca114429584fb09aa2004451805f06f61f846e48267026a02240cb44e588e213921aec05909f61744455851306b91d0619c82950aaa45cc02f837b14d63722268c03f00b2387c89e8f35066b0ce42aa805f113500fe3f5803f003a00847318335010e074c31a84d10a56161425d848d09121144247845b08e2292c00084e50b1a385a2c2c3390e8216146f7474193ce39a473786f38cda17e22c2c3391cce0a542aa917300be0dec5358dd689a30ce404380590262144c28b85150b0a12ec246856f09a1065e0cb81728b0b37c42be8e68807f0ce43f5891b007e3d842aa805f14563b820c6c18b04d210840b982af0b1a06ea01fc025066a0ce404380591eca1bcc319902b031a017c3a086290c4a3b9c39a85851006144c01f45859b16212c4fa82e906060dec21089b70b1a1614292861a8e830b7c02c8ee50e82200c289892c8e830b7c27889f506061d8c496418d810e40ac0e98059155e1d0454a851306060dec13482af0546362c09187b3031a)) (q (ReplayFast.packedGroup 6 0x24c410281cf03a6254c074893d07aa01341c3825f084625141a881c510b6215c4159215021e253c0dcc3a90615043e1a883d5039e07441b8837306de24d44b48943024e1e34116822f06c2009c322893308fe259a026c09f01d224f4498895112a600a41558045007601cc10281cf033a06e4004810f0846013410c863d0a8225940968fa8821f24c44a9810f12da078c49482fa83c71b743bf410f873e255c49e83d5037e074c0e88789021e253c1a984a9165a218442c838103320cea087c957127a24c44a881cf05e20efc1e08759021d06e64ab8931040a073c18082f90dba1dfc4b680e308460efc1e0810f926e252c0a8900281d301140398931040a033c13782f901c60c6c21140e3862a24c2067c0f90365027e0e781d120b101160148931039e07441f682a712a211bc49e403b8052073c0e8803b12660b044a28045013e0a9c79880cf050a3ac204fc03b12660b144a180290582251412f8045009a255c0398931040a073c0e8886508460f0c1408937013e0be41018f31019e3ac204fc931039e03e40d9893d02a23c740678e9c809b24c41b783690135011601d8933058209fc4a2403b80e624c4026896705860b1c4a28943008a078c13e80e9007646ca022c02904be24c4102804504060a9c432809b81ea0be2022c02904be01cc49881cf03a60744022825310d60da46a582f8808b073c0e88f31005224c401d8045021e3e6c37a8199127a0fb40d9404d80e613bc0768a6b08fe24c40398029040a073c0e88395070e0e3412f91e50846251449e82bf128601341b48241049624d44a981271f3500a64a48029057a0aec4b38231126500a64a481b900e624c410281cf03a2038c4998271127a026c14b883d088e216404f8387071a108c1a881c512a60da41b58943126a00a411641c586a2074c0e8833c8213170447b8194813f25240e881b901c624cc138893d01360a5c41d88610fa624c44a881c500e608140e98957035224dc084829912d61e2c1d3820b06a2027c21141098786098204fc1d3129206e4138893d03a2038c499809b052e20ec4308957035224dc41f87d3126225440e2840504c6254c4ab829912d61e2c1d3809f0416253c1ab810912690a662e08a6b0329098e4a481b901c624cc138893d013624c40e781d10686098c798427184d209be498839523c906e649883db079a0f644b68957127a0e5449740e3837225240e880e3053108c60398334837301cc11881b9129108c68e9893081c72524039893123a6038c0dcc1b9066a259a0dcc68b0d2a1a5c4b6895f035b258c61f40e38fa6238403980e3181906a60a883a50701038e26384ef0d8e259a039c93108120adc20881a900e624cc16a83c9035a038c0d9893c81c724c41e4894903a20f6414c88f701c506b6039893305ba259c0d48949081224c434586950d2e25b44af91d3187d038e4a281cf107620bc0718937075e09c2071c945039e06542e0896b076209c2039c1a91292104415b893103a2038c4a182d305b625141e48967080624f404d83d9052e21043ee87b700ce01bc039893712b616fc0ca40e38812038c1fc81ba81c7105c0d681a912920adc0e781d1127a026c1ec8297108220f43ee844701c608c411684d90c820d8c4ac888312d106b6014826f126906a6204893105460b2c23681a912da26cc3c141a9881211b416582cf12660b344a182d112ce1e3c24881b9127a0f744a28931035206b449a81270962254c1d483a309ae253a0d6c93105960b3c49982cd12860b444b3878f038a251420b82b709a206b44a7826f095e0d544a982eb04cd12be0e781d10fa109be013802d23d225620d6c2b7039e074c1ad920e8353175c1ee8933038a251415b81cf03a20d8449a84d10352253c1ad820b0f564ae44158833035a08b4066826e8353251415b893307ba0d8449a84d1095e175c1ee81c51262073c037826f105a20bc95c923103520d540a8895309af0bac4ab44d187520ebc4a784af821224da1b0c931039e074c0e8802906c212c411683a90746209c4a7895710aa0bac19d8952892335c4498446d926211b41fc895088db0b3c49982cd05960a7c498846d080624f40098491063e07b2248c1cf03a211be37a8f3103323e6a236c5ff128a104449881cf03a2065449b806f1d620c7c6324403881206ca1fcc5e709190f261ca8260870b18cc08c433589de3032149c931071a0e1c1028c1d1b320d72148c6d70a1d089e1f382d1084502d604684e3016a2e2a108c6270ae908060e7878683f7189c36686850d020f142dc87728383188c0d5c48b0a1e14442db81a58ab2238a0c6c9030e1505061b3836d0e0d04fe28c8d26827311bc5698660826715e46b9413183a2017c3d34125872a063208cc629159101961358d70807f00fc508806481bf1464401408389da2992032c0830aaa019406f803f06721b1413588df20e5037e19c863909761234244856f091e1be43d6918b0b5610aa032c0650a3230ba032c03f0672021c03286c50bf209ac46f90711fee41bc33688cb20e9019601f8339010e01640fb86c50df217e413587bf0fca2fe428988df00ca452c005801d01be0dec134828d226220848aa912d0232389479d822908d617ec04b803480cb00140078064823304e43a087ea80cb0ce401f86c504d617e404380650cda037c1bd8269051a) (q (ReplayFast.packedGroup 6 0x15e404f90508213038c5c981a481b300a42b78931040a254406c815102120fa40c4803d1ae1062640e893082a324c418a80d9926203e41ca80290ade254417c83e9103a12342f380bf037501ce0398931062609fc06c836918c9036613f807302a224c418980290ade0364126848d04ca2f4466e415180e6103c0c481510ee5062649880730db20c4c13f8189049a04aa039c931040a01cc8f08387071a108c13a81510ee61b64190812b049206220a8c0290ade16f42454109926203e4014856f12a20e5410282f9103a099c1f6803c80e724c4102810904ea09ec211838d02a20f9c18f807282a3054449841099262078c498820519ba09941688423071a099a071c6df01fa143a04fc6df01fa06aa01dc74f034900a6014809f01c61214642809f126200ec1c68387040a04242118275072e00a406e8caf0255042604f8109126200ec1cb8387072a00a418981a30b6603742cc863104fe32840bf41a3813e00a407184851909038e04f8109126200ec1cb838d070e0e540148205009a068c211831302fe0da4071893100760e341c382050346108c0148395072e0424026809f062605fc1b580fd04ca09f48bb811b002e027a0d1c1a9126200ec04f827500520e5c1c381a28353249c04f41a3859a0b4409580dd19b904ae190863103dd027e04f803b00522edc0d1893100760e341c3820502560aa449081a90682082421182d907e506a60d1812b12422094271801f055224c401d838d070e081407482d9084609946138d3322cd068e01d81a3005104ae084893100760e5c1c68387072a00a4102812b04be0a7c1558423068206a42a680230432350c121817f1a2616645e185b30d0d06a6498803b071a0e1c102812b053e108c1a082ab02120e5c1ca8029035216640d9c31502fd06a630585b110e504ae084893100760e5c1c68387072a00a4102812b0c761ae41498c1d000a00242118341042a0dd41b7817f11ee16648bb922682570424498803b072a0dec10281cf025612940d484e121123cfc7d490010fea06644a08695127d06a61fd84c48257073c09541098052161c084412ba1121a4c60789231e7d0426084827f021206a4498803b062604ac8ca8109040a24c43108ca9036506a601d8931021204ac1c68387040a108c13a8caf063e0362095c931071a0e1c10282eb02560da45ef8cae825718bc57f41098052027c2ed8205180a073c83d80290bbe176c2ee82ed104a073c79f90891f521af483940cf833a46440cd403b807609a4067809e807724c413482a7053e081460b842306822df401d40cf96fa24c406782f905fe188445c8afe819f0c7c498404d8b3216c4244403b862a0be2014c0cf23c2033c4988205070e0e34014803b07ee108a022c0c115ce031201dc03b12620e341a6802992620e5c095894900520f6c1ec8044805300ec1b489430256252415c836b126a070c1b689690f1a0d4449882eb129e0e1c1ca8029012a074414b804d0fa625ac1058109075624da095c03b06d224c417580cf01c7097c63240cf839e074482c8029055209a40148311039e422401d893106860d04102838708460e5401483110552474c3bf896d12921a7434a895f12ce0b745738920807700a44988205039e254c01d80cf01c605fc0d491f301d209a4132838d17be15041ba8965126a04ac7d441a98076027a0bfc6df0f35038e01d80290552027a067c0e3019e00a44988205125232220a8c38d04d1033e01480cf06de24c41028269071a2fa2067c95312920f4c04a81d303a2250c15c8355052e033c41e40e9803e084a01dc931063e00ea022c1a9127900ee4a98029012a24c4102817f00e60e3401d8151126a06e441e804501d22524644825f06ea0362074c20503a20a5c07482b7084506e64a980730076253c1a981d303a2033a0d4c1f512d905464a98073007624c41c6894f06a605fc0148095040a07440e181511912108c4a482b704ea0a5c4a280d90fa60ea416d820b0f1e259a0a8c95300e600ec4a78353005202540e781d3038a216c42b883f242a0114074894904be06e44a240e9882e074414b82b9057a0aec4a189671266093427786d2808b00a404a81d10d160ac414e8948807724c41cb838d00520f4c1eb83d5129225b449e82b10bd21e0a014c931008a00ec014831902fd00a60228931063e00ec0148073813624c2014c073040a24c41c68423008a00a412f83130c5e460a06cc1ef03da188400382fc807701140148073126208141f381e308460c4c1b4803b0352255a01dc07300520f9c1028931008a078c211836d12d21e34074893d06260dac49a894f0076074c1d083cf01b20544430838083c70e1c62541b381ea45b20bfc38704f605fc14482f882a324f40df802907ce011401d807312620814211835106260db41b4894f12d201344b581510353097c17a8ba10311054649e893112a2255c4a38151126e043e2e0819481d30f9c4988205086a06ca022c1cf008a3cfa067c859067901360e781d3075a1b9c1874045808a01cc4988205013e01341a0842306be24c40398045040a027c026834108460e1c014820312860aac01d894f06b603a406781b3247e05e2074c931070e255c1cf81cf03a6254449e81bf079e03a4918886103520e0c49b8729078e1dfc4a5896c81d333ec0cc8cd0809b011401d802900e6) (ReplayFast.packedGroup 6 0x5dc31b8289069e10ac11588790f920b1a161c0290832104c20e840b058631da164cd41083a106412982bd04d6185416b82cb0592189436f86d7136a35ba165c029029a0004303860f0b320b144608d48859300042c882db05920b2c6b242db8592355216bc46b04260d3a165c0290c4634fc3ca8d58859300a413588c0858f321c47c8cb4852709ac13f80e50ade000424282850cfa19dc247867f057a0afc0a68607189a0b1402686df04fe19f43128c37188e19dc33f826b091e07340e3829312420b1c61d42938052311c1358419039a071c20e825318920a4c61d80c7051a097c3b442938052298c89f919d14520c0c2898c590e1a0a4a15fc48f057e00a462381c9039644fc56b919c858f00a42478619058e31646888d4f14950b1e014848f0c6e47f41638d05043a128c0ed42c78c2a186422d847b0856008c147887b090214ac8c384fb18a90afe014848f057e0b1c160881711de26c40ed821d05920b2c2bd8d04859700a464382f719690b260148cab05ee31ea163c029039a071c0618005233a144c48a42bf805210640e681c7082610742058c7705ee329c49080c71a52083466742bd805209ac20c81cd038e0724209841d08160afc15e8c7719f205cc12f80c705870bdc65342bd805209ac15f82c318e60af417b8ca2857b07340e38da112420af2162c60708160e5c8e991eb0dba45f43aa42c3800209ac0e681c70392280c0b9825f018e0b0c20c8413083a102c5838d9d11f21f1c3e487bd102621e443489b103b610ac6c98d51043a116c68242c38392072c3d185130582205c4e981de858300a43d442bf838e07240e58c47188a280c0b9885318aa0dec62687a30a26047c18188d8857b33fc622879719f10aee0148d72854b118c14b40e5850a039214cc33111a5054e319841308162eac08c839c81cb12340e381c900a605d412f827f04d6123c0e6867d0cfe19dc0728da11242130c6318029083a106412986190c2a11ec02986070826102c0a986650526188c16b834d073a0bf41818d4103be44fc40b87ad0856363423180611901054e20e841904a6186430a847b038e0724144829904260d3c5298a0715e2054c67c42999a6a36446aa4213845608a469440e584261234252848f01ca113414c82a505760ae465a8b7f19610aee62c8b7f189d0ae601482f6854b321c5bf8c8081cb014c0e381c902ea1894072841308160a741ce4213891a071c0e4817500a6123c0e684130816030400580e5073a0a7431282a50816104c02981c7039205d41ce81cd01821234909832301c6084a152c615053210643928053053a12940e4860f0396047c38385130a5209642958449051235dc631842910ee21e489b87c9086e23e465842998c0e186431a86330989084e2058413073a0a74312914d06f6123c30a841903921864307841d039614a408f830305d648ac109829309061c9c15c84bb19820a24152829918c634c41118d50857300a48a684a50832104c20e840b19820a946cb8d51160a29fc66d42a5854a333c6698d7f19ce146455d42a580521e643dd82a5026633e46228c7310d23432099c02902650a960148c6705ee326a14ec6150392183c0e586d905de1b7c45640e580a60e5c07286d50db62e1a072c48d0c0e102c31280e50ea50a4e30a84190c320a4a14cc1cd038e07240e58af3139e294c5038af715ea263c561878f05920d942d683b309b60f642a2810d0b961754577848515d90a5e0148a4a852718d423d8a32852300a48ce42899a9e31642318d82850315bc1bd805284f707340e589dc84eb0cfc38a422f846e0c4c11781f30c3e188410c800905f909c6004830084df178429f42638ac61c8a130c31f02fd092e10a821b00360972124c219059a086a0d9c341036508c62af85650a1908be00280070432188c17e422d85b203c2105c5590b72186a104c3c10ee508161758b4883e318bc0f842038c3e1a020b6c16d001507d61ef834c83c70d3402783950691074e1b58c0a80db08942308b7f179e10e438188810b4645840ee83a9231e01b426982c3092a226441b827283a31d2430d849d113d073e1b389b3109e474a06bc7bf0f5a00dc06b842c831b18a429182910dae14342ec818d0a85071608d81210b7606520e1c6d905fd06e631a86248357196c37641a98446106c0ee41a5854a08fc10a41a380c644ba039c2af0c0900a6039893113661b74014856f072e25bc3ac41518682309a06cc53520e5027e1c38c1680e700a404f80d900e615bc4988259039e069480081cf035104268c684c4813f24c407a8931013e00a42b7848b040a04240a883fb0a810546014856f091a1784498809f0312054431181a305ea191c1c386d90c420814245810922a20a7c155825f08461314011853f04321824121877317a21a0a0d4c57920f506960e7908c834724c404f8189005215bc24685e102a2188c102848b021200ec8a880d904d2099c02782ab1016131429f80230abe2e9c08f4189871a31e20a8c09f034606241b381508313027c0d1893103120814211829f04d20bac0a841a39262062410280290ade122c08482fd06821504211829f07f506261c3835f05fd05461028931005215bc2458109013e0bf41808929071a15041fd863d00460a7c5d441098dbe042204fc0d900e600a42b78931040a073c0e886f520b6)))) (q (q (ReplayFast.packedGroup 6 0x7c436b820d051a181c30c841d081607a431686250d6607ac262420d99de122425281cd038e349402e821283e3102c209839d091207c41068d8519350836134828d0912129402980010ade08346c28cef18e62f9c635420d851a07a20f8ccef0816104c1ce805304d20a342528001039a071c0f88d171b7601741bf8cbb152a24846ae41f18816104c1ce860700a609a414684a500020d9430c81f11a4a07a465182c105b6205c42491dd015a0334622820d19fe0aac00d8493098a33e431e887c841b083467741e999de02bc0f441f199de0a3425281cd038e017407b81f106fe084e6638921015e35920f8ccef039a071c54a81f1124207a46b241f18c0e186465582ab098a008c1c0916d194d07a60e681c7124236941b08d588253087414683c0811b07340e4808c81a3116c14b40cf81ee0402046c08d01ca1d2204ec0fb0b260e9a04bc051083a102c8e9854b0dba474c1cb8051083a102c04b82b5013a1064205834d04e21d1a04ec6150c0e102c067853e812f47ac8e989b3072e1b7401182ab012e107c04e867b1501027618082fb1ace07a432a4097a3a647ac1cb89b3051e1b7430382b3052500ae0158635066200ac31a809708ae0024002809d0db60a6204ec02b0c6a279c04b845700120e0a04bc02b0c6a189c04e402b8c2a181c01581e1012e0e5c02985910a7d025e6ab802b0c7a008c20c81cd083a072c10c80972266097204bc63d0046124c04b409d8c2a181c1eb40978832107412e862f0d9245a2015c051083207340e3840b039601a402d80d1013a0d140158c4d1882312461d8c59188e0ce41128a4f131a025c5c6402b8832102c04e80d100d2104c20e81f10056334c5a38ccf14520b04000806300a60e6c666409d80a2106420e840b23a60ad41a683970dba0c0400488b4805701a4109841908160d140158d53013a11ac6b7409d8832102c1a28213013a11ac6aa402b839a072c015409d839a071c19c8129149e263404e8ad883e3084c0288419039a102c0e58cab193e32d46538f75068a32b419c802b933e263401589cc81a301a4068800504fe07c2068c017001601a40068c3080d310640e6841d0396096c12a801d0022015a028cda1039a071c03480190c32107402889210c2a10640e58da680ab0b04514405187b60f744f3805501a201a400c8dab094a093c36e8d691aea35ac6e0851900a10f76034801907b90156034801907b6185430386db00aa001c2a18c2081a301a400c80d107bb188c127c00f00ab07340e580570cae0152068c9e705be01a400c8615039a183c0e58529001e0344127805487b707340348019039611d489940699b4201a21ebc6c90a7d0cc636e91fc825310640e681c70816072c16f8339068a2734527898d025200ac56d843f133d0a4e33d875480d3362c0e681c712421854303854300d2208c4248cef07ae0cc414981cd038e248420c840b069a1b741cb80530602000400480c3094a0af21ebc1cd038e248420c840b069a0f5c36e839723b50f5e0e681c712420f5c1bd8269051a44c46b043d785d235e2034c1cd038e248463191bb07ae0cc421e843b094a030c004806919dd053e36e8397060101a620c81cd038e072420e81cb12e62704015802d1392274412982c110ce0004034814f074e31ca198c41908160d3419883d919de0a4e1498d6087b30e5c0ce43d7a37607340e389210832102c1a683d7039a072c4d189d7005610ea1ebd1bb039a071c490841908160d3430381c90662165468f83d70872129406184cd00020b02198cdc10662336a1ebc1c70392072c1eb89bd138a053c16043d7839a071c0e4802b058225dc0a7898087a70b0453b43cf8a6a1cb21e6c7bb05b90f2628981d8878712943c843c1876607f21dfc0591ad50ece89a82ea84270ecc1098d548767088c1148d34876344dc15f439f873e13ea1d6c48f052d0a6620c84130c4a279c31582988757233c42243a7838e07240ba43a584460e8e0a981dc874314643654381870222221cfc00311550e0e30a860f0a5207240e5811d002e2e1a1c0c2c110910d9630385c886c7000c48843318a6a367a149c3391af109ee21c80031115054e160881681cb123c13f80e504d609ec14980f502a603dc02c8c5500b235446b581011b290a4e07a81cd038e248402c829301ee35aa149c059052603dc659429380b203dc6d4810118aa3604231833a82a701640a9427b80b20024003827b02a703dc69840e584fe071c0e480e50526014c2468175001e181c20c84130c32002c89e8d7d003a13140a988d306620a7469f429381ca09ac2478001052607340e5829705ba116c8b088f100b50d8633682f0805300a4531435b80522b321abc029153d0d56014865c869f00a4533433f80523f6219ec02918250cee0148c8e866b00a45304321805244fa18dc02910b90c3e0149162861700a447d41818052060217bc029100d0bc60148aea85df00a48c442eb80521e7216ec0290f310b6e01487a085af00a495842cb805221d2164c02922c90b1e014895c858b00a446442c38052187215fc0292381000e014800280bb00a402e42bd80522432149c27f1a810396014827f04d6123c0e681c701ca000424282850cfa19fc33b82bd029a0afc14982c912420b0c16382c518fa0bdc65642c58c0e0b1436f804c858f07340e389210c4a) (q (ReplayFast.packedGroup 6 0x61a226c2ab04d218ec1ae83df0379111e36686b6887f002400281dd085a0c0c492443794ca1f6c2cb839b240108b6271822c886b018459144298e8a0b22211c6330c4e166a20ec56709be067220dcfc51f520c247f6441988c238ea209c9f11c3d102e2358c6888073f2c2358dfa87f70ec421c43f98a3243621f9c5191d490fb65858691072a207418a83dd84ce0f9c01e43db8bb61e92147c63d051e455c2ed819c87af0e54134803d1ae10f462218624877f44c48df8134874f19b44d642418676002a11ec23d0482061a1cfc40f06de07121c1d1a303f90e0618082fd24160ed40c3400180022e9a039c00100e5082e000820a844f0004113403b800200ea1b2c00111c5070600081c0839f00040e74109800204221a7c0010ec50d1600090188677000426a433180022f0a186c00118090ace0008cd8853b000435a429980021272149c0010fdd04f6000813c8513000421a428780020a1a140c0011971093e00083d08427000469d41f1800232220f5c00118ad07460008be8839b000465741cb80022f7a0e4c0011979071e00083fa837b00045ab403d800200f20d8c0010a9d069e000924c833b000430d41878002108a072c0010c3e11642ed91570a1a23f435840d18102459a054c1b1169d0276217808da28e0b1a034c0ed0faa2eb2029c003111610da028c0030e5900be36d850880570ec44d740018056214c034805101ca09940298001083a102c6d0854a8003071c0e4802b005e02743cf81f100020a748fe40018c1e071c0e4802b005e03e40ba809d0f3e07c430a81cb053a18943168529023a00140078051090a000424786150c32120c14b8455051100be017806981e600aa017c02f00a700ac04e81c7039205d40298d9f038e0724015817306f605d4000856f03d5014e000856f005602746778d6902ca35aa017c02b00a2071c0e4805302ea1214017845b00a2071c0e4802b02ea00041d640538056027408083be805f00ac04e8451091a14ac2b78001073e367a015c0510826102c0ce802f0c6a03448fe802b0db61b7c1ce8053090a140c228402b833a00bc31a802b13ce01a2015c02b03aa03440178627033a18d430a860708321074391853f0cce0d1c0f0825280570344017819d0c6a368402880e50c2a106420e840b00560234391830d0422190a046c02b00a207442478d3d1a621464148402b833a00bc31a802b19de02346988087023234aa046c8cd00d304641b2402f805606746d0808d196a00bc034800f08b6069a034c051091e0cea017c1d119de00ac0ce8da1011a32d4028849f190e0b6c8ee81990c2a07340e386190396120c62c80cd130a25c4055802f094a25f45e68068811b06740c3845b011a02a40d3c1cd0396231a054c051091e07441a7819d0392072c148851317ba04740678c4c811b33bc0158051091e07441a7849f033a36840e481cb001e30dc61d82db0522066404691dd0a26005c08f8c47060602a4190418780a207441d6402b833a07340e5802b188a0074068913280570744677819d1b42328c028849f18e60b6c8ee87c9000621fc616848f037a07240e5834f0572033468680750c6a0ebc0158d17052e0a4422d846708d2144c2d38519030e34248e780f710da04740d3800511ca02aa015c051033a039424781c90826102c0e5842b085e116c289811f04ce00ac191839c833b06746c540d183a2014424780d0833b07440e681cb0426000c175887f226a0674127845b00b60874122805101ca1bfc6b0424f915e01420cec1d1033a093a109c051091e0a5c30c861508f2014424781c903960a241488513042607340e580070012015a138c461052d096e06d868283a3347c030805101ca18543038619192a004c0e8424f875a01420afc0f31351025e36f852306461c32046ccef05ae1fe40af4051811a167c67786070c32122c24480510ade00042c884a5049e32cc651808700b232b436e8397012e474c18084c519620a3415583330a6a2784655424f99de1064209841d0816093c582825b02ca341a12dc40b0826106420e8b0500b233bc30a86190056025c681803f19fe26a41c18c230905095629a82bc849f0aec589805c82bf06640af8281041904b631685c2811b02340968c94811b04b46bb808c83d3144c148412d83d2214c09641658a6a0e7a096c24f1a0205944c3812c82cb181c3078978825b093c24484a503d2347c6d080fd06b6222c0968d4d0872118c3d78c48825b1224252812d06ae208c0ff835710460d6c445824f03d204b453881cd038e030400c8da102ca10e40cec46318c50596627851b044634ba096c06119de0b6c3fb824f1b420674245856f02ca04b415e8d8f06c2361a127cd1f19de0674245856f05763302109c00f023906761bd81e90a36014c0f8819b033a0ccc18180010912099c134826b051a084c16088171046077c8988d288427071c0e481f101fa05cc134828d094a33bc0e689211982017468f420d833245ec16d41f180a6181c0e381c90c1e166407c817283d3071c0e481e91b7207a404e848b000215bc6cf8d7903d707240e58003058222ac42484f915ae0b9a0f4c40b08260e740298269051a1224252800119de07340e381cb03d2340c02e8cad124236846a48d69231e0f0422d8463043a016c62641e98816104c1ce805304d20a34244800106ca) (ReplayFast.packedGroup 6 0x32c097813700b51a4e072800d022e2eba072c0a30cc61a445d782eb0f9e03945cb83c387862914152848f091615bc0b28a0c8787242459f80a3001a008c18681c7094a0a345a580ad019a2d9a072c0a30aea21fc445800d0786291401188fd01c90f0e006862108c60a94216848f0a2612241e1850c8d23198c5d980a30cfb0b741759161226a1bf233dc81710461bf2051c57510fe222c006861f014628f40318061167e2d9c2f589ef148a19ec33140a3801a12bc2488b9716d2028c330c1170cc1028e2ba887f1116187c33180a316ce017c59f85eb148a19ee231866588562cec4dd40a38cc612445b484af172e15d443f800d1696028c247842b08c629140118661975e00fc50640a38146122232bc7af167d15d65d98b01235615d45d786570dfa198a32bc657167e00343d745758cae2cfc0068b990cb6198c2ba801316cd196e00681168caf196c3308b690cae35c2331c62d0c4e3982330c6570956000c51e805f16ce197624f837c8cb70c3c51e46578006017c1428b66820f004c0834575800646ac5808bb300be2cfc48486fd175d124600686211256124223dc57505f910562af85ca87a70f8423d43bf81022b2a1c0c36906de05fa11ec00d0c420c0c3988414826b18b438686890a26466a068c0630889031e3138b84816b47b468084c322ba0ac45db80a784ca034406340a5847a2e02051c0b516d5028605083bf026a2ef43f180a505ad0286050888b087a029c05183d2814346ac8ac80a1226109260118249001a18841c08d4305f919561a081868c93118413d4645a2a2122c24d819c817313040ce408f8172023a321c33920b1187625f819c8c37186c30e8b290dd62cba30ec6e90dce2caa30dcb21163e1b9458e461986ea351230acb011511183e0048292892b12344128bb7009d0d9624a812281cb03dc07285390c3e07241b284b30c0f15fc0ce4605861217fa301c639123d15d62ba8300851f16bc696828e884f11842138b39087517fe11581dc89d303cc274420d80c608320c6c0f7031907862b381e0883311ac20c40a98c0602a22b9c6230ae511363b2844c851f008c14743ed81e60fb22f7c6290bdd16163198584838703dc0e1408b8026022a2dbc0f90b6d127636d849c87bf03e4585420587be0812108c6330421069631b81a4859f18ec16744af81f612ba2d9c5b311d917a631b8c1083cf17a40f345fb8daa2d122f7c63704861c6c331447f8a6a0bda1c7c6dd071e3e1a167c00906ba0aac60c8217143a11fc1344213859e2e6c15a40578426015a2e4cfe72082021c88844a98ab212a216cc5c91bd9084e0ce855f01da03ac16c82128bc73a6419c8eda8bab14941b945d18eda1c1a2e7cfb7214614d485645c984463d222a1c3ef07c21d521f2c5e307c913763ac85dd0ea9069e26e8543034e04122bec58b09190ef60b7880a86e715f42e486d50c5a1db43828373077a09e40c383930eaa09a41f7803c8b9716c42ec819c8b9318b43b686830daa1c142e4865123f9172648f812d0c5a1db434184e716ba1a9c13245b5865a061a2b8c5db0b0612cc0ce43b1894e19b41d8843c8963290c16143d987b2073c3804491872a20742488266892b12c4286431d862e0c740c341c38646070c24a85230306047c39d85710b6a2d7a2e1c591090d17060108292866b1eb48c58aaa850f3a2c02f8f0a817f207405f895080ef118419a80770585091e0c38287048e07b22dec62f0de116e6039826916b211ba2dbc39505f116b60118101001510fe011863d042d022e0c5808a833f1eec8b09147006e04dc21f40c3833e030a2d5c5cf0b531e2491e45a78032265a2cdd05308c2413a2cad0571c6a08ac85945858ab61574108457d8daa18b48af41058daa04122bdc4a70a7513f62c38492888f18cc22340e58c42039201dc1d3023e13f401d45758492086c6a184588ae313f40b7811e89a3187c311870a85df15bc177445588c21344334426f88ae09bc22a456b8bce02fe05f88d48acb02d424444438886002a1eec4e307b9153e2dd85288a9b0c8c6ad454b80b238ba1fdc46107f5093e6f48ddd1bca021c6ef4241849e0902117c341045d14ce36e853287af0c541eb45458cda0b0a1d7c3b902de043a037c5a700de0ebc45e45438bb613740ce453f8c5647fa299c39706cf0bfc1b383008a5f23dc5878bd11705148603181990a6a454a28dc5e714050f7605c88d086cf0d9c1ee82688a1318f454d42e588ca0b9447744f98e2e00d2277c4ef08c22b8a277c97f204913b6489812086cb1884290836482f305d45f5817889d3004c0c5842122962fac0ba44d18a562ccc216438984ce09941c8838909a1136611281dc89af123c2cf44d5a3761eb4269c8a508711056537841510461ba456840b5800a02d2257c6210b2612bc28844d1853e061a266c6ed11520b1a072c0e50a21131e5b1811c8963239c08e44af8c42164c01d850e8953157c08e40b5831602d2251c73b19bd12762c8850e892b1b5c3c9449384b200ec071449181f20bfc63f803c87331b741cc81cf0d210fae1ba8252871f0e3c3ad83eb06010786308855d03c21312240c3ef0f0111fe1ef81ca88f70eec0c3447986ee061a237c393030d11b636b852312a90de61bc856b23cd012602491e881a313a406844698ad60de439144678c5a1c3222cc3b507c2))) (q (ReplayFast.packedGroup 6 0x732241c9630f010f963ac83e50ea5030e06180f1169a102458b44518c6a279a1f3c4890ae2122a1b8c489091612cc2a442b38c6a47f2149cbeb04d1028e31e850d014614420cac593038102c614984f1032a183c15984bb0c72002c244848d003a16c41f3849708a206742cc8b5b06e205bc133867701610f2e0c885f086e3048c1b8811c852712ec24684bb09120a4c00e863907ce125c1e584518c0217642418450879712ec24480b10cee16c426981950b32099425d848905260f9c247801d061a134c14683cb1f6237f47ea8b111582322a1e5c29309761224058867707ce2e0c247801d061a134c2e0910f079637a46e88e2f00be02bc6b88e3c8797322c43b9135162242b2058c195097618e435d80b1079612022a4c5870c0d132624d84c889a7134c25d8a031706183c1598639091a12242c3857f092e06742b484c689a712ec31c8b5b091a12243a785870993125c0ce41958c1e065222bc08d0855065625d8b83032910fe114864c832b18e425d819508ae0dc453282b3087e12342c184c686e30dc42e344798a323af222bc01d052506561598195087e4904091443f8c7212ec21f4195856612ec31c8195087f2d6c14e874f0c0614a2159c0050525065625d8a650242048c2b482b3032a45dc2df848687cf12ec3138b95088e1b341e584810ae6477a1e5c4bb0bba12321e4cfcf0a323f221e1c0ed0b4e03c21dac3b516de2dc43728b72876b0f0c1da8bf287871ba43758c02876b1b9c5fa43a385a611e2156c36f06ea047a150c5c921c50a3e0068621184900f615082ad007a1164133424980c639d211ec61f0d721aec107c5e50f0104be11283aa81ff0a7c1c381868147008c147403b80760f2a036c4a5090d012610781dc8077028c76d806d078618b4780803b0a3218b407f864100da0034310861f1bb208f423587671d9e349c1818023049214ac00582ff0682115c49c80491a5a047c45f8b7880773bc4036812f00760034310850f0a7214dc2bf83a287570b1c165916102ff46ac0ee81ff06060ccc0bf403b80da0f0c289862d01fe08f4289812f00da03fc00686210c3e3b3c6ec82490ece0c0c17f84af16c200ea097c12f00d908f67808dd908d608f43b3412f801a188428881d90b5e161c09783a3833a08662598218825f147c0ec40ff8c4e04bc036c06d1dce028c76d86271dee325c64980ff12123a0c18784911d590c0621682758a560f22036c06d1d9d086624b848880db01b477341fd870e07965ac818680db01b40fe81e5103622448b088230f5a46ac112862d08c20774216864d0c9e1e3c3748c8d01fd01b603681fd8c4e3bda036c33300da3b14006862101463b0c17e8301076a0e5c768846101463b0c18184d5102e0b0c0ef866d04d63b2c132831500e501b619980a3044a08640fe881110ee076c4dc8b3b00d9086600686211da60c0417e8491072e0c0c7518ee903ba4584163866d1dc6049c73c8063074507f689a81fd051a22cc89b861f08c210e432684a50d821a5c35d8efc824f130c13a40a3814618b478040ff90fe222c2308439087626e421685cd099203fc2d18549111d028e1e5862701460b7c18483ab024e0874115822509a6264c42188350a263b3c006861f04320f9c08b8dce87cf003430f8023087e0f9c6ec83491a861eca269c3ab0c4e028c1e58127044a187c10e822b06663b3c10cc2190a12006c6e741278c4e028c1e583ab024e0c2444b84d308d615d432d8dce8aeb0f0c6ec41278c4e18b4184889703ba204440b87ad154e2064269861f0c421d8416f8ef1024e242473c82c100c612bc75141278a260034310850f0a1a1ef4199861f0a1247cc29b8023059a1c7c4d48e990a26376412e88ff1a86186401b811f024e45dc0b48b5514f603743728a7c89a7134c19c8ece89a70b7c2f18e8a87570f2c1848627014611842698aa7085a144c1d5859d0612003431082251d8e143429586691102221c8b091550fe10eae1e5862701461184269842d0a262a9c184800d0c4215d444b822b075614ac28681171ba10eae1d589928aeb0f2c31380a308c2134c2168513154e0c2419985750b3b077440891370b3a0034310850d1de1167629586688aeb0034310861f043a08ac10c80050036007c6e28dd106ca370c287817d0ade08342578dc689a7317c1e5c61f0c421d8475f43c3801a26a21acc52b08d90cf6161918b008d07e607d829c81470cf40fc80a30612210c8b081df04d6212c424800d112a0994775829d095e3be4753831b1cfa0ac4779866d05950cf60fc80a306120b9c0fc80a3001a225419e412f96ce07e41ac8ea7095e124409788951dad0d6630f85eb1cfa018c18782c11046205c05181f901be04bc1ac801d0046374c37e8ec886b3003414e8ef905261514779433d9dd612bc14e8ea706fe3be213ac61f0562099433886ba83f3188430f86270ec23ae2097c6271dd5039637683cb06b209d2065c46304f5028e05180cb01ca198c17587cf095e2e5c09783c3175d0596152859d02c904be34880e5819612445b484af172e003433040cb801a039406589a91489032e072800d0cae28f407280a30aea21fc4458bb3001a188434984d308b6283406584a50866123419e856f06720aec5b4837b06cd032e16e91610196268402e40cb85d61f3c16b87e3043a066402e80ab03f2) (q (ReplayFast.packedGroup 6 0x9de13b81868747108c1d182108e93178422484c4815f044c057414f99ee0b72057c0af029e41ea2cfc223172102be1f780af029e044c81a414f8e36053a1cbd0150162406a0a7c3ef072e053c80045978a6a0ce439686f90fce46ac8dd88b0829f0fbc0a74437960228da0a7c14f086e0e5c02c87af081a385a0a7c397205610dc68d871f092e053a21bc3ef072e10dc3a4803f1d0d10de1f78437072e165c02f803f1e0d165e54980030cf2411a21bc74b07df165c2cf839b0fb62cd433f843707de1d5a3a5c39709a6407a3a4c4d31d411d1e02f80028e8b2ffc0c381f116b11d060438f9e8e7b1184138873b967609ea393ceb501623aea1cbc727072d1cc603080631ce51c9e05780871f510a46230829104e11c9623184d4876718d42f54397815e134c83342fb86b6037a148cb3b231d020604081e6825b1b3c26240af8e360a4405781131de102be057812d05221c7c2068dd885230ecc096806105f60e5c5498113222a0dcc289874f0a4a0a4405c8b76872f044c86b42fb8dba0e5c4d991d304d60a34160882305f50ece09680af00c20b04411800307661c94549867b00b2200c3d7851306e639aa392c059081a1ebc72243b38dba0e5c4d991d304d60a3417dd13106660ecc17d470181ea1eba361c30f111519e630e8802881b118c26a867a825b02bc09684d305c6194433c82e30ca2103488746798b221b6c5cf848d091e12941488b270579194603080631cf9103602a82c1102e208c33980871fc504b608984d3015e04b489c812d21ae15547ed412d825a018403186c2825b456406f812d1eb60e960438f18825b04b45b284e521d22eac872412d9fda279c311861f06e61db428983a5091e04b4101826b0ca22ab419040af8e3602ba0f3c21304c9053e2f586350c4604ec25e8d1b004202c41fe8be1018a079c392840d0ebd02be0a780af1a3612f433c8705029a1c0426447258cfe1d2c13347018042184406146f38e0a0f9a150c8951d0102be0a784d30cf202bc15086f30e02018473b8e7d0c2a2254401861d1d011c0602a82c10cf637aa379c0630de60b0433d8e62854302c4278814d0c6a279c150824f0d860d5c33d46c39cee021c73842a189e20534031800301be0a8403e86fb1c860ce470043e789920f9a33cc0af0c32053e05786790e36247c0a7870100c21b0a38fc0590f5d1c6e55c849f170629ac47b82850e961672357c6af03bd1c5600180de8d873b9444a8ed28cf319e436180af00b214cc38080611da622547728373112a1c5477247018e0202ba38ac5250a261d3c05c87a28cf31b0c05786790e03000c06f88030a260dcc882467980c2018c73c43b386060c82057c0af022619e426986350d861c0468d83b3221d1c06380814d221e1c1c1d984bd00421c14386c49701850ece37983b31cf51c1e08089a88e0b12e42be4701a1a20ecc76a46ff80c6171233cc1130cf2134c86246fb80c6170233cc1130cf202bc361c61f0d851bd661085390a6e1322378c53714610e960318290822703dc14e40af8dea02bc4f386f1022618948f583a5218a081c33ccedf00c215547e443a5a3d60e9408090d6874b17ac8f589e70d8619e437d8f6d1cf60c2403083a5135237a237dc06300fa26a472d46799ea6018c4d4807d1c79044e31380af8dea1bc487a85eb015e18948f586d502263da47a98f6d15323c42089c295221e141c18d8822815f17ac0578f69076639ec0898de91452197c0068b111036458400986628767018402a407d84460ecc03e40af852a018c00680af0a0e111441140af852a018c29990d1015e3f521c7c6c9001a308429c8591093a0e3c10586790966170a37ac6f121ea02c488946f380c60152378c6c9001a0a72376c67f0be507f609e81fd03351b9e50e9207069108f660e823c8d970aac5ca91f5198a2efa089c00d02251b1e1e986bd8d9a1a0a35dc55d0e090bb625282ec837b007c1548647183e33540de46b780b214ca35ac309088a1ffa359cf2f0a8a3ca2358c3090bdb0b241659155160217b2355cb4b1d59040e12281028d43004c754469d8dae06e2302c60516020b2a34ac57700d624ac0c346938606357c5ea4235857e08d416346918672181a0e7c5130a320dcc7ff414f8dba18940e7814e8c9b0b2c580822300921932343c6290ccd19c636c82328cd311b4824466388d617fc11586618606035a0e7c00d039d196e7918e0d13de3a8a0e7c397039e0bfa32bc22511e9053e0a7800d23d5193611188f48c3b144c1b941dd85960b1c03f8b011122144c51681dc83fb00f4134413d827a0e340fe461980b226a2307c0170481181e3a88b908c071b7c69f45e588c610b22f1c0f7022d172631486d70c49171e191800f031917061d991788b63265c2348666837318a40dc423f830e08fc1a645af977207fa2acc2231c05144628785590a21169e23291af1621133631d8c06820b04142f285fa878f1464266410f878e043a056c7cd01591676344859d0d0d168e20882b4896b12d430e459d8c4e2f422c1c63313bd02e625b80b8878b1a1434083c501b915d629b837083b315842ad81d88ae7122424584b50a91158e2b1821088a7008422945698dbe03f41b344d381ea14ca25dc0f70a150e06155821483971b7c0e5419581f606520e5c1cb06cd07362df817883970e041c3838d0396) (ReplayFast.packedGroup 6 0x66e15486e70c8d01f603e8021097a280c0cd41cd972a1204223419b891204ec5c184970b0e1524061853722e9065e03082f08273099413383e10b4617c2098c05f05e101f6307807c82130d0c0cd407d82723cfc03e81390dbe042409882b31f0a02c47be866d025e3dda098c13900fa04c47a6417b80c23a1209cc07d02b601f409c8fa90ad2124c1bd8751200104e603e86df056602c403e80fd0dbe04e42b483ed09260dec1c6856f02f6065c03182bb0631065e1f69043207a0a542838adf103609ac8b0826509b20ad41818417252905ee808817785763eda0adc593092504e603e813180461b7c31e80fd08f60d042b480ff038d042603e80fd18420e3c22486f50b8501f6058807c810b205c42481db02b60ba203ec0851eb601f40428fc482070a548a4407d810a43940429067032e001c042810300fa04243368829091e06542c98007000a07248a884b902f227e42df851306e1042614e90ec80fb01f480f4103800e0a7400281090b2620a424781030d4a27e4289850b0a6e14e48a881cd0339040e0ca81028213001c14e81090896028c80f4109a1364084051c63d000a0e7c0e44085810a028c7be40858146422405180851fd1040e2c98829061a454425c844e810b028c0cb8085000e0ce40028103047204c42c988291406454425c81790b7e067429b850b032a0422098c6f900521a82081c1f7053a0b6441486f90d8a00a43f68efe810b028c0cb8007053a001489390bb0c7a040c8218593105205dc36b830d224612e409c81790582021402f8efc8207018c1bf82d722aa22242e240a381463cfc0518f190146065c003829d02060ce42fc866d000e1b1413589a91722088c6f941038146065c003829d1e9a3e14336863d000a1ac47c0818308da0cc42ba40a3832e05ec7d48007053a028c19c8131067212745158ec08147001c002829d20b218f40e381c9051a15ac25284b30972017405190010c421b5c081859310523054685820a82f7065c0bd80af03fe3fc433682c3000e00142ac8aa100523a620ffc17b015e2fdc41091550d520ce409886fb093a412c78291290b260a6a0bdc1ff1f6e065c00381ff000a18f40bd866d039212cc25c80a30dae106c31e80050bd905ee0cb863d000e0a740ff8005038e07242b584b30972028c31086d702f6001c14e80050c7a072425984b901461b5c7cc80630eb107fe0cb8007000a07fc14e90c30cda0bc402f80631d9e40441a78593032a14dc696850a889f05e42df810906e3067429b850a83ff065c00380050c7a07fc1b8866d038e07242b584b30972028c31086d7089e05ee2c98829182a040c0bd8bd316ba4612227c007000a18f40e484b30972028c36b81c7051a129402e86b1208d05de257817686e318f40038005038e072414684a5096612e402e80a320961b5c2c98829225205e4549808500be3c1214dc581069d082e0bd8bd32309028e051853706e22e4c0ce41ff800e0a720cbc19721ca065c7ad819720ce065c306820b09e243b4336829b089e07fc54e8b4283ff19b424381ff1f15113e22780fb203e121e3368a9c889f19b403e81ff203d01f614a80630dfe017403e84a521be0a2c722429ba1da0a6c07d844b890e401214dc66d090e40140ffc29b0015065e306820b032e42240ff8f311e82112c78441ffa11a416424e8fa8832f183410581ff01ee065a16cd0bd089e41120cbc1971e2a3d2419c800b003a0b643034197a24e42ec2dd8fe9067208e4005801d032e384a227cfeb00c60bac89a82d722aa282c354911f0d3a44920ffc0f703fd112e33685fc86f327d416541ff8c1a082c30081ff0cda002c00e8f4d058e0afc8b091350dfa37c214dc5931052123c4fc85130a16112c50141ff9e9e002c00e8f1b1be60ce41118a4903fe0c0c184882310363e0c8b0866301ae11b429181211ef2116c29b844f05360de434346018c1a180436d87230015156633682950ab21fca391c829091e164c336848d08961bc63ab850a8db719b4005801d0db61bc463a8f888de30a543f982cb044612ac6fa46db893a19b463a90108d2b19b448046018c1a082c7f886010b77164c005848d22a2112c25c850b0a3e16ea300c00b003a180402f806320263abc70c833904462e44135826703ce242c2f84601803a0b741758a93226a2fdc71c90c10d3a42dc0cfc22b08d6067a2ecc593030517161bf82bb0ade060c891439f838e12941cf449d86720e9a243c66d07cb0c3c165420b81ee1b6c2c8849d184214e41f2820b0dea12cc243401180220902216c08d08590c667f485c51fc5066e1fb818706320e1c0cd41dd845611ac0ee439f851a01721cdc0f3073508fe1b4823e86eb0dd41cf4589801a1a521c7c0b1071d03fe15380fe83c318040f043db8bb20f6a2c0c6d70de1072e07e81ca8a9b03cc67040978c5a025a284c0f50a990d960ea80ae831f03dc1b2413986121ffa081c8c5004618d431086d70a1204e408180fb0016063c29c85890f4a179c929850a831f03ec0ce8581031d14263918a75048614223acc6b51fdd063e0c781788b77067407d85810a1616ec0bc47578a2627e23aac4a507f51abe07b87ae8b1f129414681a08a870c24357439b87361f6c2108ce10b1e235226ec76d0daa0e6c3ed84dd0eaa1e1436a876d0a851d4e1bd87518ade0aea3a5c60904dd))))) (q (q (q (ReplayFast.packedGroup 6 0x8b424a8fc3094a02e40a3856d0a261494882853b1fd9086e345807b20e5030600f821b0c260fa4060422d86ee0db407440c981920ca42da40c98a4a047c8cc8147030d030600f80c9018208b410b44498622444a1ffc2a9003e2e64134890f183e18dc1ce840708120ffc1f1880881e3007c060822d01e2291c074442d861e1682208c0a300150f6e19983a686e3188c1f6430d872a03e41b386230bd50006011863d01f2071c0c48d7103920a7c000856b0b6e305432a41e985522072017c74903d200ba16ac195121d0b4e0438f088517008425e813b07b601320a4c4eb038e0c3445f82a712c20d140c38473029109d614684a5063102fe05f82d283fb189c3678680817f01ec05f84930b260a2c80080611d7e0fec24985870afe0d1c13a81fc851701ec05f87010516389a169c07b017e124c2b485930ade0dec8008f3f05763ea20cbc0fd008902fe844807b01ee01ec14e807b01ee065c03d80bf11ee0a1453583e105a60ad420882d10be212bc58742d388621bba05fd08d0cda065c05f866d00f610c45018593105236bc24784c50bc20b1c285914717ad065e0cb90690f5e38740f1c463037b13542a2419780f61ebc0de81e3058619b482d81970df1078e26a84631c4d06f63d7801f0552013c0de84950cea09940e084b7176e459c49041cf809e0e441548265082e0b4c0f180e8832f416c19c8faa817f10d4178407ba11201ec02c907a80f741ec0cb807b0a6608a4253802b1f5101ee79f81970a6601ec2608229094a14cc05f908d1f520dc4800415186da0d3205fc3ed017e1b642b7833f211501ee0cb848d0ade3ea44fd84630e02389a022c189003e2e64154849504ca207460f8045096e0b5403d80f102a2061a0cbc44b032e3cdc25381cf015e0fbc8288ff900c63e84324833d00ba41dc231828d0859073e82f8f37094e41f433682c3237626ec71081cf15423e8400d8448839f04c475b41978896065c1f781cf1e663fd4253806304aa3e720e7c3ef1f52021c78e81cf0af5065e225819711263ccc253802b1f39065e22584311f5200fc0cb866d1e82416c377830b1d81065e0cb802a88eb0b0c28c87df067d10d639884351d39084e142849f11ee084c563444ba0f6419c7d4808708960fbc800444b8896125484684a50cda00aa227c6d907d9112e32185350e5a46ac42582e906f609a4146913120b1112624e9050887f02bc8284405880a104415a8c1e8633017c18c443b9e62017c758442d8bd23882213c46308370afc89b843b167210b2145c463051501b6217843d091e01b218ec31d1ab50af625382bc882712942478a408633033455f82ea862f02e42be430b894e017c12a410b821641ca180c39514d509d636f83168217042c1808275209a0f04828859b0826415c18c86d90a5e0fb47588ff300c20c2c7cd4413937e3e6a18bc62d0a3a0c5c38e870a84eb042c13a906687f70bcc535427584ea02bc846427586020f0420983fb210618b429786d907da106c07a85090646154c66a838703ca0db41b5870b038a144c0078d37016a22ac13a830f1ce5106e36c83ed20010fee316852f0db20fb41fd8ff888270c041e0908320f6118484589bf1f51100619985b687f741dc13a8eb68783056c2b48387092615fc2c38343071a07941c7c6df01fa08c428f83150945079603981e4868713242b943018602413482a866d20b6352c2994301815e4224114c66d2119042e839810b0452420c23f8fa885e72e0c24f88f715720a14148c5b30b39010e161918b0a6a010c0154229852201dc83b82291e721c0405a422982b63fec16187fb0ad2124c1bd856f03463e8a085c10b06860c04114906d015e0bca19ec4a700c609ea179d0851ff60bcc7d14229821608a482e847f1f390bce29a833c84530c041a1810b00ee02bc83a8ff70af208a470f8059067e0bcc83887f70db2194c1b3913d06f63e7c0d18f3484533fdc11482c30fe60d5c14688f71d690dc62bc8be486030d0c180829120b90c06841908920e60c0440e828d0e021fcc1148e2686030fec0cbc4a71e7d042e08581970b26056c82e90610eaa12320cbd06b00ee41da085d0730686065c83b90791ff211841808f3700c6042c7d04301a0ee11847fc83011c4209d475b84d51046197c58843018e02417a0cbc343032e0a4603b906084eb01841484197871e065c13a8f3b1ffa018c83f8461051509d613a84011ff509d613a80fd255d09d605782751e820f047144275860209d478483c11bed0c067038f1d0452040a13ac4e51bc20dc45428730832f0e3c1808ffb01fa09d42318e231542065c75c4275896209d421643478172132424443018e020d1c2098300871f0e3c03b8ffb20fe100679c84a7052a10047d1410b894e042a200c56909260dec2b787f48783129c14a85a6871f00641c78e23073f118c180438f81fa1b7c15f82c307f644dc3d684a516ee109a1b8c22908ca45648c783c111ae1a5c21f434788ca0c021a1d04f0b360c0626a82c285170b741b19147060109be0098f0480af01f47b6891f1ee10076007801d00fa0d1c23a828b0bc209bc3088056866303cc090854f24450c6631788c2847701f411d905080af157c304805685b318f439f429b80fa1c1a11dc40120f108be03e823a8417272c1744085843a02120ffceb904523722084c22f0211) (ReplayFast.packedGroup 6 0x18f401181c9094a071c146807d1daa035471e8fbd00ba052480b40d580be033406a4101840a1864080814b80ae3b6a080c0b11c8209bc6e640d58a0a0b12042c079001a021403e90d9004618f411781c70392391c14684a506323b74056c059169502160068079040a438476e807d21b201640e3828d0c7a008c0e484a5010a26a4723408580be21a406680ac80f3003403c808501623df2042c08500fa3dbc16c8f810c5207841d28f2c810b01f47b7863d0046072425281c7051a3e147bb8cbf029501fe155835d110a0ccc042407980f208bc153807d0202008c03f805701a901fe117807e854f01e400682a705b201f40808023016218f40e381c9051a129416a831916963bec31481e11d52021c74a42d585b202c4733862903c202c470982d3810e37fa153c2d900fa040401182a704de2d2c780862903c23ab40438e98854f008c03e810105b20b4c5a58f030c520b5475781e1838e0a7c153863d0046072405881e085ab021c74d42d38c7a008c0e484a5038e0a3418c8e6e83c30d14275847103c2061c121866684df19b40a7c05f120100be02f802e80f301f4006870700f1052e33680230c7a0b0c16285ed17f6052c18283070a2e145434f86a30f1e110203cc07d00f201fc02b8101004603565a5807d1de1015e31e802300ad01fe03e8e5a80f3008c03e814f00f204045a580b1038e0a3431e80230392129418c8efc80f301f40a781c7051a18f401181c9094a0c642d683f100fa16b401181c7051a18f40e484a5063211ac115826f00fe0b0c16585ed0a2e1efc3d68b01060e00d464588ef01aa01e2137c1c7051a18f401181c9094a0c64336826e855304045a5414f829e017c15442ad840a3752154c2051bb1053e058814f1cd109d66ed82058a5e18b41fd414f85e2028e3368e6e80af071c13a81c8805f03340a7400d80ae028c00682051ea20b3c02c90c503f21b2480a80630b222e7c2469151091e00ba102c0a300ae01f410280591ea508160e3828d0c7a0034901800903921294259820500fa0aa418c805900fa1c6c76a42a980b238f2051c05701460aa414e90c4855341747a883ef202a018c1548c23218e045c71d84190456053c16e80cd1da6004c0cf800a8553018c38a90ca8147015c7ad89a9014508b618780de814718f401181c9094a071c146871b1c8a0c6476d405780ae044c051805921e9086e02f80631d4508161fd80690409028e03e83b680af015c051829d07de41ac3a08ff68147028c03e8f3707de0b4c78e40a38436008c00580130c7a072425281c7051a0fbc18c8e9d01463a2210dc023001626a41f78e07014637da102c1c7053e0a9c382863d17fe061c6a3847307cd07a602f8b6c833718dc2e44057853a015c0cd41af865a2e920cdc19b035e008c5a582d903d2021c1f7841f1d5507a60118b4b05b2107c74b41af80462d2c31e8e7b038e07241f7828d094a3a9402e8e908337045c0cd81af010e0fbc3778ea2835f0fbc44a81af16963c3c6fd8f8d1f9e018c61182dd033e3f2a0d7ce791d463b94255867883373d7c76f8e4900260e6c811806305ba2a4c879800b1846067c8774057853a066c4d481af1352008c31e872907de002c0f4820500ae021c20f8f2a840b0b6454980611e4907a631e8023039212940e3828d00be028c18c8a93083e38520d7c1af03d2107c78b41e985b23c420d7c63d0046072425281c7051a017c0d78319083e38020d7c0230c7a1ad2019c513024604840be813700ea1094019419b835e045c0cd8f5f010e0fbc791419b80be0bac3de83ef1526066c0438e0d205221a46119024835f06bc30f863b0c6e045c0f48f5f112a3d8c100c8bf06e6144c29285270f46069c6c480b683d3017c6fd8fcb08060334115814e839f0f3443441af835e3d7c44a891f1ec506be02f8a93123e3f3a0cdc05f1c9243cc61182eb21de1ef44344153881610e2046c6d703b901ee00f80f7053a0b541ff404f811a322a00fcc2b003d012e0a988ee803f0c44025807b003e0aa48e9819b21ae0aa4132826b009e0dec2a1911480970164154801f23a60994135804f06f6066c02590cd20e6150c882404b8552474c0cd826504d6013c1bd832f062202fc0d790e921be012c7e241af8a86448406487af1cd5066e154804f07261d1411691d3121e188c48483290ba1059e1ad8a368097146402540f1894a0952074c3730a4a149c18b8346819310dc47740c180c20116231873b0549007e02280f518560c44060807b21ae0aa4132826b04d20dec00f8205223219b422440c180b20112048c5351d31011602283ff03d20aa40e38091062201ec3d7801f16d60aa4134849504ca243c0e78c1f06f60e4425284c1096e09ac07886371f86061c0b88167033a08b424580c9091e03048628b7f21a103061028543222d01ee03d906a812330ac3d7801f16d60aa4188819b018203c431b81af009e073c60f8167030e03a428990cd017e4394100866d1f8e0244723420180fe0804636419b8f5e007c5b582a90622086c078819b0a8206bc31b804f039e099460f837b04d6061c881847d06220ab405f421b8f5e2e6400982a90a82030431b804f039e099460f847d06f60e44135818704360ab62a183e8840b0b1c592916106661c640ed40e9855a03a4102836b023d03c615488251242138c07843e98552)) (q (ReplayFast.packedGroup 6 0x118c6f9414b80120a740ac8f81152600c4218814a82b310c406a8a930e66018416581498cda04463778e8481ab37bc0f18f8280a7014c0158201015a00ac0068c1904d60aac134837b0012001406b88d923160c0c7b781591e31032e7b580311ed9014e006802b00a61a2c06580871bba1c94161866d039e3c6a065c4311bd21bbc0608e7a80a710c40298a9300c2085a029cf6d010e3c5a015c0ad0012003401580d500a60a74065863b055630643b2826904d60e741bd84070812335410a825d0336150c82340cb801210c470980cb0dae066c81c8427010a0442065c4310292032a029c00d01aa00ac0568053001200140bcc2ab04d20dec60c826b01ae23648c583031f2e40d40acc53519e613ec289856f02b2048a029c4312062384c7c9853500a6052602f8148826f0444021405388c60a9459d805281ab00ac056800d02f2018c25580051526035403182d70ff2060c080819b0ade05f4106816314da04da06ac31b1092205c06a912282f30034015831b00c6035c1054137946e3f7a065c2c11526035c820402b815a002400680cb00560a74015817900be10c40c78463026d063e345843109aa04441614179894e0af41ac822e8057129c0bc818f08620694253868b086209542778463184637d4840802a84ab129c21c8881228e10ac247848b0ade27ec7cb418f80be10c40c78895034b1bbc0f4418f88621bbc755417984f605e412a84631be9032e253800900c612ac15e888b0a562a4c065846d053a0d844dd8e6c819712ac4458063067a129c54980cb00c60bc433684ab094e0694611818e8197032c12a89bb1c0109be1ce8c1b12c61ae2127c009084e106c2308dea845f2a4c13d84631c2905e62318e0e8197118c72c40ad801a05e4065844d015a2bf426a81e11e4a044c35941e1912a0b0c79590d5039f308c0f040ad889a017c0568ea9193a2d2a056c05f089a02b4089867521ba0e7c6e340ad894e017c2268431015a118c4dd87031102451c215848f0912122c2ed84c50c161664377851307e60dcc75540ad9c1e02b46e340cb889a073c08980cb1bbe43541cf40cb839e19d422680cb1c263aa454980852082066c81c40cb839e044c22680cb210224020e7c44d045e073c86a82f0845f113411780451c2508be1b0822f0197129c065422f894e10c470c8e0f112a385413d8c2309dd080678a80871ed505e60bc844d00c2018c00684310402044c33a8e85045e370a100c00d02f2113403080630862093c100822f82c20e7a100c22f089a10c410086ef1cf5080602c8b4b1d0a00ec6118200845f10c410bc6ef054239ea0bcc179001a113410b8361008a37b210bc44d061e2a4c10b8361008a399c51b819b1cbd085e2268361041701141698e5682f300340bc81cf1f0907863168200839f2a4c0018a37008a37ac6118dee82f300340bc81cf089a449a0e7c30f094e069644589bb1cdd05e622681790c6e063c1878a37008a397a0c7c30f094e222c51b89bb1cc505e6549830f089a05e40c78c232245063e51b891f223505e6549833d022605e461180451c02021c72c4179923e01142308e6082c319b40a5c6ef178105263778ea8826f1bbc6e341118dde4372083cf2500c239ea02bc01b01e64aba006c00d20e60034083807d20be186400681071e663874011811100ae3aca088c07d015a417a083c023020e01f41544107853600347138f3f00ae3afa03cc5930119003603c90cd00f200347b241018dae148c0c740d7902e212406a4093802622fc1428a6b020e0f2c04940d58c760aac60c877b04d1023636b811080ff09a4210854d0b1a235203ac1750a3605e2006c0790dde0032018c2ab183209a41358148801b023403f800d00f200c42e98edf03360d2c1998ee511ba09ac00d844d04ce3b8c1bd84ce806301fc0068079011a00c402f801b089a066c2e981008063017c00680790ba62a4c2f190f2801b00340184033882e0d240d2403180f23b9a006c03100f2023403f800d00be00cc0cd84450a8a1b2c878403380be111454986cb01ad00c603c808d00fe017c31b803105563064134826b05820dec40b884902c100c602f863701aa033400182eb05ba28e43de87c5060601644018033000a00c410e81d7042e0ae4146848f166e0c62018c51300be0b743e282eb0f7a03340178031084a04dc562807481ab017c06a40d78a8a440206ac3611c99023603c800d221101fe06a807f00f2035c76f8ee10bc6373c115846b011a3b8c22682ab059e3064002826904d60dec47788d90cc2205a046c66d0c0a00ec0468ee482930dec2a140d781aa01fc03c80d70036113403c805f0bc604061b090f081af017c06b90ef1c96052454984cd21f5035e02f80d718322a4c135804b1c92133472740d780be052408040d580fe01e400690f71dd243fc04285e31ca501fe03c800d01aa174c728814b05563064167826904d60dec46c830300fe3b84235822b11de205c40a80d722aa0014105407f855609a41bd8c1904d6236418182cf00be0334222800305d60b743de87c500fe200c002803282973b9c0a4c05f06c2021487c41018d2a393206acee921fe016404281171ca5021602f81ce80f3021403c8f5a810b021406a822f004618f40e381c907ba35b206ac085045e01e40a58e44810b021403c807d01620404869866d040a) (q (ReplayFast.packedGroup 6 0x3fb419a85451fe1010602c80d722120394815881d072a0fb436c91050a32037c3d180030ad6017c02040e5861e04cc06f837b0aa6441206bc0d70046016400080c90db2411c06f800300be1aaa06bc05901ab008c20840d3800225e2065c6d9019318f4011847b0682071c07f8366815b142488340998d6e003201bc2ab103900ae04c8036801b00ac833800d00563cfa029c27b006712941d68488801b003401580bf055600cc029863b04d21d94056839d12c647d406440ad8c7602b2019c0cb001a00ac83d8fa9017e0aac134844d00361d9404380bf2002389c1c889c30066422c0c386cd0bdd032e006802b017e113400d80d3019637dc022805f173a3a22069c0bf089a006c710804500be2e7475b40cb817e113400d80cb00be28445ce8eb88197000c0b2888b0ef2388a064c40708123354125405790fe222c22a4053801a00ac05f863b0862113460082cf055600143b2826906f60e4c37781e500a60b0442482e906660dd410a405380560fbc21a40358a6a011a015c03500a63dbc2e9802a80a700d4015801b089a00ac02b8053001a00ac06485d3202d03260648bff00c6439434a90ec81930c3c872833d08b628dc86f8637048a0d2c2f486271a0a199c1b68226812718dc88987d9221d014e015801b089a003401584310dde178c08b805700b207a40018a93146e444c160801b001e110c25382c304f619b422d80532232308c88740538036443431b82450b6100d62f1802a8063018c0b0402b801a00c40298de5005600d450184a515f6032a01ac03100a6024c015800d1bca3d4c57d80d50c7600d40ac84888127003401880531eae00ac6f28afb01aa058a029c02b00a6024c31d81f9015b00d441440938056014c006803102de00ac07d800d086236bc2c98093140620a4262848f0bc21bc2029c00d006200ac02980ad006200ac00680d70192052c3e08b9d0d963b5443490d081930034015803101ae18ec60c86cb006a09ac244848b019212942b78be51f7d014629a8050815b38f405688cb0c762e7401a8dcd0912017c0788df8815b38f4721898b1bf1014e018802b001a034c1cf800d08c6039431680530e4a205c09f848f085621dc89b80ad21c904fe23184310912122c2c684c509be1384342826b0192076c10e8d0502a6436a029c37300a6144c38140e588c6035c07290d321c6270c7e040e5894e19b438183f921d5035e23180d580a626ec440914709ae10aa069c02b001a38f404980431bf1024e1f7809281972dec07240939c8e19b47204053894a299201acc19055619dc13486b91c220e4410740318062014c0498035001a37c439280d71ef9024e0498035001a032c06a8043073e3772065c0350cda3e12049c03100561a2c26e4035806200d4029c5d9005500d60de8035001a0e7c72d80378086380a01ac00d0196017c01a86cb086200dc3778efc806f10c433686ef1e0900d6006802b0062032c02f803501ae1c940498dd8806b032c02f86e3027e00d402f82051df900d602f8431094e19b401a86ef1df100d602f822b08ca014c21c826b11020e243dd916111220d4401a80370bfe193c0698557060e09cc41891f90e2504fe13a866d0559032e16080d7008a02660518e6880a70b94477822b08ca026427c4031805600340188053027e164c6f88463019504fe2c98def027e1232072c46301ca10aa029c43100a61bbc0fc815702df118c5018829094a123c4f940cb89161ccc24780ca82af0c2451c8733034a063c165405388621bbc029413f882620a2029c1f9033607e42c980530402017c15280e5891e20a2029cf030916017c24782a4806300ac006803100a5032e43f842a80a70fbc029873301be032c06acde903c63dc2029cdef1eda035423180591ef6055c06b8265089a09a43d6826b000a0dec2f2842b11b2144c2478303024605bc2454031801a07841fd817d03ee014c39980311526222c02f80ad1dd9014e23183090742014c28c89c3027e08ac43f887b0a5a212c45b888901ca264a0bec89502f9078600681bd07f6066c0f08f030403078c77d872501ad078602f80448337375c02f82c10336063c48041cf8e8e037a0dec3ef005505f60be8dd0834b017c6ea80311bad066e06b8e66831f19b46ed8e6d02fb017c549417990d21c5c47741018c4e1a14063812c805700ac080800d1e4210c40bc805f0dde3a820bcc02b020200340228e0a82c3017c750410182020034015816082c7078c7ae41619bca10c402280610dde39da0acc48b094a15bc4e3414b88c6222c43f86648203052c0804153837a43820a5c00d00563914187888b0862052c05690e505561d943658269073a054c4b182ec82970c3c445843118461b54205833d02a6439425282ab23e2306c7084101801a00ac080814980c60112080ce43045a38f40898e47061e0c6c51b8e3f0d96151472040ad894e26ea029c5190bc900ae0568009001a00ac0298ddf02020a7479781e31e520aac60c826904d60dec06485431e4e066c79541019bbe00240028f2502f21c940f0405380a600ac0568009000a003414e814b08da060c36b8101033614ac2b7817d0292058c0b0815882c718ec15587650c4a09bc134416188623dfc7b9816105ed056616b82c10ff2035c0b1837f1efd0526004829d086205640308149049d056617883630cda) (ReplayFast.packedGroup 6 0x17c74f417d80c209220b7cea300523c8a03ac18b0b2601d2071c50902de070c236800f03a501b63d691bb0b260964071852b0a2601b20b7c553064603d404b852303060ebc091416d9ba634fc6ea405781fa089402b8b0102fd012611280490cad05961a3857f0c89058e15186c68297434c0a58f5682c3194475340b98912122c2bf80b882bb18c4193824d03dd05662c387d682af18bc1898bd505a211620a9c6a716b9052e02c913c827f04fc24641498986073209fc58d039904c60a2801b81ee182400d4117802e0c7c03582890262188417f82fd070e07141b581168263005c18f806b05120cac0988116826f0ce42d7406b960609f403586210c5607b45cd826505fa0da41238d38822f045c0e24131802e0c941ba81f2823b18442b0806900b504665ea86d3178e182c1048c84822f1d342d2411180be1552083c05f04e1040e0f4810681ff01841aa40f1805228a2072c66708d2016a06bc81d072a0a34133826b17c50356181809a81970bf40fa82fe819301f414540ab881e0e3a00ec6350039029603e818c813301f42e3408b817e41ba040c01f20a101ee03d8000803f007c000400d801a3cfa03fc2c7228e10bc24782ef09150036006907b01320004055904f00fe02042289053016213747f9806300b226a470d861d0301020603f80010156415c1f784d31fe6413428c8ab080ff026400080ab209e416c05280b120aa19b4064904d00fe10ec1b0905480ff01644d480b1000210140098b4b1f36021c7f9834f00fe062c2b2852507220474040814704ee022a064c44f07ca3fca052c0ab0002416c04c904f20ae016428c89a90f4612e4052842d16963fcc27484850ac902ae06580c9013200040579075015641bc06a905d093a3e7a06ac3db0a1102ae055905d01a700fc7cf40ab85be02aa065c0af019202c40659067007e3ea2065c6d901ea154c2848395066606e44d480cb0df60e9c80140cb9ffa41fc712806305821c22064c0af07f6032c04c80c901a608a405880d481a7035c06981311d81035e0988ebc81a7026416482c3230e1eb409887271d6611e401d83a70206016469b8333043a26a474e85b701a60dc41818aa70a7a0f1a064c0c920e1034e39381ff0205032e065803f1f55032e04c80cb01620fec06a866d01a5035684381cf1d75034e2fc82c3067200a474440cba0e20fec064c1cf1d690266006809920f502ae1c2810a8133000482c8099000210c4055810b017e18cc08c90668123024c04840ab8b2e3ea204cc00d0002026421f8099000202ac02c83ef0a663fcc82680871f3502ae0578098814b00040524099801a41ec1fd80010132415c052c43b0e29026604c85971f4e02642cb84f50e2902660008431021602fc000800d005a0a3404884a50126087482c907b070614d47d44093897e1b34313815d0846159c20e84c918861912048c48d039a1774223404b83420baa019d13106660be2006c07d001a41ca00dc51f098d003600d800d017e419c01986331a7e301c1038ebf00be15547d44033a10608142308ebf00be00cc8c7402d972a47d425f84828057142c23b856280370b7c000807d0216180c05f400da0b20006006802d003607dc015906b00021a2c11d402389261d4c2b4400d803602fc0068023003600b483d40379f4201f47cf402d80363cfc000801b001a00b401b90011f5220148468a6d0a4100de0068037000100b605890728003000400d8f3e8003006c05f9073001a000400d800d01ea3ea406a900080470f64011401b803600ae006856903120e1c45f81b3030d008e31d81cb005a0e0200dc00d0046006c058802b00963d7a015c00d0046006c015804b900a18ec0c482ab18321d94052826b005a085410e81d103b6090c40b8b010e4a28dc72a402d855609a43b2818906820bd40c3823d23e100ae058863b03120aac01b8c190eca09a40528fc9204609ac1bd8e4900c6066415d80d105b615bc40b91dd091a122c0ed84a5091e02ac01682968037008c7b7801b00463f6a00dc023001a00ac0258091222603e488c866d00820e5440e858d11aa0e7c0b98e5b001e006c0b64091a226129c81a8189061e0174445814b051a024c72d8c1f0149012e36e83990a660f4404986c3206900ae011800d01ea43d400080d52069008e00680230056012c78c853509ee18ec5088f8102323dda025c02b00460034025844d006e006c7cb81491c05012e015853509ee00ac011800d00a2018c508863b006e40f408c90468057008c01580b11ec900ae04c8023001a00ac058863b089a00dc60c8fd31f1a006c1358063085a37ec02583c902323f2a015c00d0162442401b80e52055008e04c8023001a00ac7be8f19086214d402180cb0e5a4354336835b022100ae04c8023001a00ac0648fe880570034011809901a6018c02f80c900b2035c7f8809103c623cc01540d7894e10c41d891a10ade12348a884c50bce25447cc40d38046003404c80c90d2a3fc2064c53500a2018c02f80c9019701640c4881d1ae2010414f826b0ade163427d81bb114230548b0818703be0d0418185b6819310c409b4041903a25442b5848c804701047b2800d01323e14011863d00b2000406481c91e5a1b6425c85791f022534428848f08b61d2c0694041801a02640208fd1001a02640208059001a3fa406580230c7a)))) (q (q (ReplayFast.packedGroup 6 0x3df45e0805d026604e413582c100a60c8440b845b0606076c0e2821d007203947ef823921b50396313846901ca19ac0e086cf0a9104ce24984fd0046152406e84c903fa3f7a01ac04d00323df4051805d009a39a403182d7230e00d430c9102806b00d47f4405d809a0414893404d8cda04cc0a580ad0cda028c00c810502be01346f986191ee101360a68105052a066402e84a50d321a3c244848d0ade06d402682bb0bba0dec55e867704cd057e05180ad0cda04140af84e52211057e0a5866d014600640cb81051ee23d9c042817b00a1052e3368019020a3e1403e80ad0cda028c0828063029613942aa8023219d052e3368133820a3fc2056c0a3003200340cb8105010a060409e86a5015a19b47a78e39026642bc0118fb8826719b47a78fb900b219b418589a9214902b6082819700320034051813d0d4a3d247d9802321520c3c85e813301be0dec2a990b881470064006814b05be00bc0a580a30cda00640068105015a057c86e90d502223e4a0afcfe906721554362826b11ba00fc629815f00f2448a0afceed00be3daa0a5c0a30cda39a4051866d21ca028c3368019001a065c082815f21aa056c0a5415f814619b40af815b2085057e0cb8085014619b400c800d020a052c81890dd1f26016402f8003079e26a4813414b889e35c440e826b04f2057c15a8cd50b6e0c0c0ef88172316444c7f491031636448a051c197020a028c861413d85be00ba051c1050032028c09e805f1f0904f60828f05015b065c04240a3820a449c05180ad020a3fc408285552096056c87640ad820a4462051c0190146041486a8df302be3d9c0288f1a814704147378059020a26a47f881050aaa000c2e083cf01be0ccc05690ce8033028c09e915d0562006209ec14b038e028c09e81970f5e1abc0e7802f20a9073e0cb808500b23bb462989171449052e0e380a3027a025400786af0295071e05186af0cda041438f9118838702fc83a40a3820a028c0e1413d827a1c040e1c0b51cd106f618680c8827b19b408287011cdd00f609e8269007a0bfa082c10500f7183c03d41bb87ee070a082c10502cf183c05741058c1e059c26981130e360fbc5ff81c7001a05f401781bd020e247c0dd805902fa003c0a181c50606000c51c8104838f066c017871f0101059e38d860f07de386c6e58e0900c2071c715802f016238b40b38a931c622eac71a41c78a660f642a541c385020e2c237407b803e0f6403d41bd97fe16e20ddd13b212103ee1888000805703ec2c983430b0a00aa02bc6df00ad05268f685870291065e00f807b032e0002063c6bd17a6031a0d3c4bf0b1a1232083c633034e443c3198639020e069c0c781bb05c628a40cd80291ebd06ee17182051dbd069e307818d020e069c319862303360b8c7bb81b3160246ac187903d07da19cc01f8fe283670f3c7f141a7820e183c31c863320e643f40cd8a291eca08140148ee6834b0e1c1c681e4831f183c0c6c19b0019041e0c6818f0c76066c7a686330c7606940d38489091e081485a81071d9d069e2b784a517ca3eda0d2c6330c76122c246848f094a2dfc85a419b8562457405a8019898647b400c89ea831f18ec856418d8c721f0a0bfc60f20f505a6171800c828f122c6718488825b1c3c245410581be425a073ce311e8e1c7c853402f83aa01ec0179098819f3d3402f8ece8153185c229402f805e075403d80850152039c03e8ec700fa033c1618379061242ac2a889a91c5e04147a2805f0889041603e85eb0766188c0ee90a681d33b1c0148f4481cf02a40ea807b010a00bc85690a3073e0b2c71b8b010bee42fc062c0f7001e11b40c1807902621afa054c1d500f600bc054808501ce01643d780c52145039e27885cf120202dc39782c2818b0e7c71b40b79d8a017c7a140a9805e02a425e8d1b0276123c2b782c3231613ec295845308b6115a054c1d500f6021476781d500f602a402f8f4c81532404017c1d500f642640ea807b005e021647b849f17062b1c10980e707b900be0ea807b005e02140c6811307de42748548ec7201201842e782bd1e8a2a4c07490aa811f42a433690ae810b075403d808500261c6c14288f7093e2e0c1be808f0271021601781d500f606341f7808501d2225402c8ecd201e42843d78061008a38d2042c895217e247c1b9862d0baa18fc289874f0f46069c08280b70b1604b2017c1d500f600bc35283ef200a1c6c76186f300fa42442ea82fb212d00be03e81d500f600bc854866d215e01f438d8ec707de402403086f30baa44ea017c1d500f600bc041c88d042500be44a81d500f60214382802f01523b32017c0cf135205fc04280830e0a00bc01084bd0e1a346a017c17f010a1c140cd8635005e02a61b985fb0a2614942b887a2810b075403d818102fe0acc06788951352063c2758085004212f468d813b0f4602a426484970a260ff45f080c502d207c40a3811f065242fa042d0c30cda3d2471980852161066e15985eb046600ba0c7c0c9027209ac0bc417f83aa01ec0bf818da18619b485d4189a02619b480641819da219b47654179830219b47a48e3302f242c20c0cf4f1c7205e485b417f83aa01ec310862324060fbc0bf8895201d05fe0ea807b0c4618849018895010e3ed2017c1d500f6033c44a89a91c6a42cc7a5859508d600ba0bec17d1e3e) (q (ReplayFast.packedGroup 6 0x3a3a039c011010a000c03980510cf601d4001808b0cda1c94813408b80061c94816407580a20174008808500ea0184774866d1dc501d6001840d017d01ce001818903020304474406997c6000a02ec67d0005016e264805c80ab167c0014051838619b40454031907206ea011c0d7000500760d2826704d20a0c0394019a2620c0c2004003820a000c008c04b032d000e00185bd010a006401a400380a200c40118105000642bc7638e2f0cda00448548019016200cc7a2909d214e017c39e400380a2008c71b805100460414008801d0066000c0828011003a00cc05880510046006401880b700aa017c0738a11050d01560828011003a00cc02880231d92284474540038006015451b90b480ab02c485140538286016a028c031020a007c025c3f7228609fc317826504ce07ac02583d3046e07bc1938118809718bc13f8bc9190900c60288031228603ea018c02300a2012c6e580b51bc6017c03e8e2d020a014c22d84611c62108c016821106ee00c2025c01100320044028815906861844304804b00fa01a400780f7028a147c09880c50242280c2c984ed06de142c0d8805a80a3008c30780ac8097008c082856903960f0405691e304fe18bc0f7812b02ad00ee249806900ea1522015c57f0155008e01d81050c1e0074015803300460064006805505c6012c0488051167a3f54050809b1f2102861ad81b280a30244307800d05c600d4050865100a2443a050c091020e19c40db809b205e14d427b903a813702440838671006a13ac40e807302860c5400785b702420cc445c811c812300d40ac83430c2201a403a404b8046183c00c800d00aa0b8c01d8105003a00ac0198f5500be00d40078fbf00a2434455b8159068604c430881450a3e164c03c80690242142c276836f0095015601d81050c1e007401580330046006404880330162183c00681070136017c02a90c721de19c438a90fa8137041c058860f001a3d447b08f5f0ce2185406f8f62812300d4058860f001a05641a1861100d201d486380f11ea100ee3078019001a00ec514822500460074058869100520b8c787404b8ab6016a01dc1050c1e00740158033004600647bb81111fc500e61488266806700b40188251012100c6157862703ca0a0c0b182668047183c00c801d006a02c4773860f00320074058802b006a00cc0ac8343013618440348075007604140118e771dae18cc366802d007207341468031094a012a011c60f00320074058802b006a008c04d81051dee3a0c01c8ead04723a6204dc60f001a0b8c77340758dbe072c07e81d90462016a019c60f0032007405880351dce183c00c801d006a00cc778403980ea00b2019c60f0032007401a8107006619c401c8e9880eb0abc275813f03ca0944049403380b2183c00c800d003a00d417180331569017625a84888073286c76d4035816208145c1849f050a12fc080402b8c1e0064006802b05c6183c00e802b0c82081400c800d016201d4514402b8c1e0074058802b1ca100ce307801d0d9a34fc3138019001a0414370802d051a0abc01a828304be0e8c22d84d5102e208c3498032806b189c1338387018d00ae307801d003200ac39a8577006900ae01c860f003a00ac02e83c11ca9017601c860f00320074082805d1bd2374402f805308b6108c094802c80bb183c301801c805700ac01c860f003200740828e3d1bca38fc6e681590c4e18cc366805f039a00b42c782ea8057183c00c8df100ba00e4307801d0d16017c6e8816d0dae00aa02ec0390c1e006400e800d1526398c3198e5b0b9239aa01cc0391cc6183c00c8039040a0074058800d1452017403acdcf0052379a02ec60f003205a2026c02d055e13ac1ca813f07ae01cc04d8369012500e6307801d01623944307801d0d9a189c587803909e2041c082802d051a376402f82eb0006014c0d084330e5900e630780191be100d624f80ef158d00ae1fd8dd88047183c00c801d0162041400681f7005637cc7028e53004a008c01a8ddb1a7e017c02885551cba1b7c72340358cea2d2c02c8e5c80570414015803521da183c00e802b09e2041c02c803900ba19c40268d71103a13ac7e18279055e01cc1eb87b3028616dc2948561117218441e1805a809b183c00c81050099017600e805900320414092804d9fe23e14825806300a100ae3078019001a00e408282e3009a01d488c860f003a056400c800d020a0b8c02e815b0056438202ec00f0c1e00740ac8019020a0174098834280bb183c00682e321da15a4249805d06f615bc7bc82bb207d017639a86df09262cc42bf805c80eb183c00e81051f8e3f943018fdc80bb16240558548809b183c00c800d0072007408282e3009a3f947ee86330b923fbc54980f71e36017c0318e9b00ea3e62026c60f0032003401c810505c6155419c86c504d6237446d8303009a3dc47bc8f83001e0292026c33900c602840b5852b223219a42c9808d225100e63078105003a02c488440358c1e00740588105006a00fc7e94035820a286c7f8402385c6399200ec04d1cd2028c00c804d032e0214056803500ba00347be8039003a01f401190c904723f32011c07d00463f3200ecbc121e2007402a910a8073013401a9113086200e40cb8085018900e60568019001a013417180f7001e002c051814d032e02140988105080a) (ReplayFast.packedGroup 6 0x21c0648bef217d021e00b808705be00bc0cd80090142033a00bc00d0336005c0384087a022021c7db40df818a42fa06ac007135102ae31386bc8153003c09840598c1202aa015c4bd0276346c2b7848f00d2024422d91870151005e003802b2296005c003802b2296003c70d8d1b0766123c0279052800f016407b80e1000e009406a4007800e037c120808081bf037c5da80f5005e09b400540e181ea435a06fc33b003d037647b8b0f17061ab404240d7895601da06ac0591d2503461fd8085020e19c2036c28d00d903360fd88710422108c1bb82628193146404e40c78ee21bb205dc02f061a03d44d484d30191005607a80510e4a38bc3d78f4d01760c0400a900900c602f60058080817703d402887251c5e1ebc7a68ec70167017c00440a789ce2d72050c18b01e6029c050842102ea12341f18bec8143029c2c680b302e20282059c8f70a9a097c32e40a781e62d2c0c58013227a159405e84850176153405380b3246902ee05d8bb704d102f60ba80bd0919000e0018234818b000c23a40c1800617da03fc00300fd013e001804e816f000c1cf40b580061932057c003075502b60018428813b000c04e40a5800617e2051c0030941026e001833e8133000c54e4097800627e2048c003059101ae0018742802b005407a831f00d5023e001814e81170c24041c00306f101ee184802080ef000c165407580c20022039c02f00e302fc827406d80061fca034c00308ad017600182be80b705f4004405780060b1a028c0030585013600186f68093000c3dc4045800601da020c00301fd000607e804500021b7c17983668003010402280010077189c36f862501fa0d9c249803b0b661b3c24b8202808b000404c80408087061c0a0831c800300040218f4c8003010436f853f0001010e001860f001a1b7c07e864d1be101060208f4d000209840208f4d02120002020c00300fa183c0068041025e3d82020c60f001a015c00182c5120a044c7bc80410dbe03f41b3849306f615bc3a1875d012d01060218333008a0fec0204045800601f40218333008a3d8403682c2808b000c307865700190106001860f001a002432b804080870024001860f001a1b7c07e82c722c201241ef891d1e4d01063288f268057183c0064025800617f2011c00300850086001880e8017000c480400985e2000e01084d300460084005800300fa056c03940038046065c0058009011e000c04281810042009c0158fc306e20e542278d71103a0104248802504d609e42b7858d0a32011410c81bd033a003415a8179080e335423882530cce1c4406a81ab03bd0116004808f000623a42e78658805700240058023032e02140c08021031201841ad87151006144c01285530db21424191823309a20e340a84025801242e433690c08017008c0cb80210012000c01380b1016a00d400580f901fa05f402c80248017008400e800b0926056c0ac802b0685002e0588003004e008c0cb80b5006a002401081070ce2002c0be90bf0e2a0096022909c801702c4010801d0046000c0138197016a00940058541062a3f0c0268395008216dc0d3805b08fa028c1b5836d0ada04540b94023804203d40018027022d00860108023002301ec00840238c1e002482c4021804200240178003004e02d40ea8197006a00240674021801200bc00180b103aa065c02290a28013000c028867b0e4a026c1bd8051000619ec0048223004e008405a803500ba024409b8055004605bc10d897a80ab3d440148ed280430084336809b06f60144001800904460d943078fcd026e432401180728043026c1bd8051000619ec004822306ca183c0138fd3026e433c011808b01a23d9c05a80748013026c0fb80b10106000c0138021043203ac028867b0f5a0d9400480710cda01547c2829500d209ac13280b707aa06fc001805104460d940fb828d07c206a4034877f056a0ea41a982b705a202944c88b150f1e04343d5883302aa322a052c3d50cda06fc3c485d701c10156038809b004202c4001805104460d940fb805504d609941f080b70efe0ad420b82d1069a2b743468ae080e307dc058808300060084028867b1dfa00a47be40098136008405281f70162020c00180510cf60d940568009035a01c405b826504d601a4057805106ca19b414a8f8480e3000c028822303ee297c057868d0d36296c52686d107c20ad2004c0ad0c6a026c01080a500a2000c33d81f70162020c1118489091a07240028009015e01c40608a5f0d32295a04dc09b00a1030601080b10c1e07dc0018027016e2d6413283eb077a21ac08d40b787c20b3415a40af80a2111477e805f1ef902b601080a503ee02c40418003004e0864075843100a2088c307825716ba296c4be84db015a295c34783f511c2471425680cd1df902b600180510446009c30781f704ae02c40418021043203ac052897d16ba296c202807d06ca06b452f868d07ea2384475866f0f621cdc39c872b14b2294452e8485075e03743b78a5513d204b40a68184814b028c24684b90ad60a4a051cbb70bbe028646a82688043014400180270042223425e813b04322d3c5db809b84d2099c146826b00d101463078003004e0034057805100fa02c40de8893013619b47d5803f20f9026e3078fa5007e41e2028c60f015e00340018027016a0142048cf0f00be))) (q (ReplayFast.packedGroup 6 0x3944011801a805b00040178e5a803b02844f1401b9e3200bc70140018c1e0074000800d033602fa000c001000a059c00d8039005a0874036401b8002066c01a8005003a01dc30a80430061000601d800502ce006c36f83ed03ee0214022805100ee185401b800106ae3862000c7010166000201bc0e3000a059c77c80371bb500ee002801d0036124c2b7856906f60244423804500a2028c056806b09aa02bc22f845d043e088400281f7010a1b7c1f6803b20860d5c77e403b81c61ddc3ba803b1e02324c27f403b8dbe0fb401d87010052000201dc3571c2d00de380803a8037006c01b80451c8900de00d802f1eb601dc00d801d00860c3c80f401b800a0074206801b006e016c01780430082022c70a4041800a103403b8b01008203046eb405b806e006c00e804300ee2c04028800b01823e0403180291d55010e02e9137140620a42c984a5091e10f404e852b0a2612ea01bc1830b26161c2bf86d70036007400282e305be017489b846d0a4614ac21e84a5091200dc021800502ce0d1c31680c70d75010e002816703ee04e433f84c90c5a1aea01bc19b0b0600c6028800b02c219440148f2680370fec0c185930b0e0b7c0028167003a11b4009852b00ba44dc21e84a50912126414c8415003600c42fa40038006001200ec043006e15a41bd84930ade1b7c1f6801d000201f403b87fd2056068c7e8401d800a1b7c03e802f003a3942021c60f00fa41ca01bc043006e01f4866403780fa00dc022805b140620a42c98daf091e01443d6842f0a2612ec2f084c5005e016202dc037008a001403e80251bf601f4017805a806f183c03e905d000a183c2788025006d016e78780d71f19016600280251bf5010e02c8593000a183c0cd800d00fa060c02e913500ee2c0437e815902ce0d0c02d8025144e018401985850085018603e8fca80b70014307819b001a059c03e8e3b0066289c8634059800a066c345805b00b202641cb405b83360014307800d00fa016c02e8077226a2c0437e8de70956383202dc1590686066c01a80a880b301f40008f50807b18b436c82790cfe00f2025c60b092e04b2024c00503ee079c1df8ceb0911011602480048087033425d4007800e032a01ec007008500c600381ae805f001c3d7401f800e196a00ec0070169006e00384a8802f001c1b34015800e44f2008c0070245001600b8011000a0054804801b2122034476380610c1e02f200ac0170022183c0028081002a427405880bb003642446b88065103a09e401082b5060633542db401b802e00443078005002a4274058801a802b005c008800500a20054848801d033600d40744015802e00140088014803b005c3078005003704f40404005800e004400d800500f218b406e801d01c6401200ec0110036001431680dd003a01d4761401d80360014008862d01ba038a00dc007053a0b7c02887ad003a09ac00d82670dae01e42f983bb06be04d200ec00700fa0074008802100f60c0c85f808d0c5a161c00f83430279007e00386d70a3a1c2c2ae850c803b183c008800d033601c2002c00700220a743078031000a007c0178159068600f40ad8059003900f603e8045211d00be03e80110c7e189436f802e803f001c00d8011053a430c85f80771602183c01881db043a008404888470072007c244848d091e15bc04e86eb00d60dec02d401f800e0a74002804b0036004403b8b010c1e00c40ed821d007201f400f882921321b7c0a3803d0171007e00d801100421214249801e8097125c36783c522a100e6003829d02b2024c0e6403180fa003403881490215006e0038005002242fc14e90c30122211c03b884b04d60994133837b07c200e42478497013a144c00d80310c4a34fc286850f032a172c2b785b300d61a0c37586d1056a0b9c84c803d80b200f2018c26b00720044307801b0936099c03e86df01b602ac039401fa17e0c2484c401b800e0044307829d218642fc1358039091e0274034849b04ce001402b889100fa006c31286df0062036c2cd8683003e1b0418481d70dd2192c84940398072122a018c2670936029c12d401f800e09ac00d86250dbe0244423826706f6028c13280510f5a0fec14e899b02b20d0c15186090c22151c07680db196e1a242468a03091e15bc28085030be610ac04b806b081e0d7c1dc86e50e420ed44ce8a1916ea1734265806e8037001c1338265038200e42d9849702a61a0a002c007002242fc02887ad0c1e0fec03e86210c4e12bc018801f0c121844118804b0ade006c054851f000a143467e8087019209ac133803906f6123c242842b018613bc0bb8f4c8193001c0108303023e128c08782830c35021e008800d024e01c201cc4890072099202dc569005d012e00385108063161c147848c803f12bc00883fb02ca016a00bc4f1002e007c31784f1003e012c2788031003d005e003860f002e0324043839500ae0144067802b01be26a4704804d088a14640be90bf16961b640dc819f2015037e18d8f4c819f001c04385332186024442380c9072a0dec3078017009a144c28c90bf019e15e4035875d0db20c8c23340cfa00e008c7c44087810e4262064c08701924262022c0452125032600383670db2037a043c0c9010e123c24480cf19ae3262067c48f0916021c315827f0d12326413282670da20f4c0ae85b28193) (q (ReplayFast.packedGroup 5 0x7404f82e30016113c028807709aa116c003800100463e441878f12800f1b6400b838d01aa001401781f70b060c8c2848049000e08fc029400180023da404c902e80170024007802f001600040028077002202647b74011861e15e404d8f8080170024307802f001a035400e80190016008c0628f9480170004307802f001a00641fd81030015003e00080050c1e00bc00680d5003a134c00c800f002240dc0118f988023000404c8f71018a3e02007c6d9005e01dc8d58001002e0e341c383ed000a134c0258671020e03542848147066644c401e8a2e8013183c004800d00ee003c00c8e16801f0c3c6f8400989a606f40164003803e0024001800f002601440088dcd002a00a46f240158002005400e800f005638f200ac001001e38f40118df8801f000c00980d5003a003c00a801100a2006c0118fc4803700047a980291da9004e30780bf00423872004c01f0c1e0024006802f003e002400080050c1e388401f8df680130024008c00100ae458400283650142004c00d80250022144c3a78097091e04b2012c00506ca0c0c1af81df04d617ca00dc001014206440c985f3011204b2004c0050012014401480250035008606a801c801300140128e98800700240c7868b0336008405880030002001403b8025004e3c4405084ab1f1d009e00e800500a2135422e845f004a0d9403f872f014a020c28b853109e60cdc1708ff1015a33b42d44003800a02c400e800300a21a2c01284d508be1174013800b009a1cbc28b84f3000a020c05282e1066e00941b2805118de3c642d58029015a3c12013c00506ca00cc0008fd48043066c0048021031e0014012800b1bb2017c78c4021800a002403b819b004a028470b84ab1e310026307818d033602c400e80090042008c78640218016017c0318009016200740118edb01423e2a004c0011ea600240478ed48013000400480630142405a00fc01f016e0074002860f008a00340108d1b0766123c0279061007e3e8a010c4d3016e0074013860f037a0114006401f808a00040bf401d800243d4002802100a2462c00e80950142007c0188045005900c60b3860f20ea3e7c06c8046803f019c3078ff7008a007a00ec60f001a008400e800a804300143078031006a3b4c75a8021008a3a8c6e780990e0239e201ac031006a00dc010804500a238ec4ca8054804300dc00cc0051ae22074135828d00ee00848d58018806f183c83940358c1e00d403a8ff6806b011401a805100ea05ba01ac02f00ea3832018c031000200140128fc8806300140288031007e3c3c0148e8e806300bc018804500b100c6002860f01a500b604a802d005e) (ReplayFast.packedGroup 0 0x7c00180050c1e0024017800d01aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39979 : (runProg 6 (evenMask 217) (s39979,get4 s39979 0) p39979).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 60] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 58] [63] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [63] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h37 h50 h51 h57 h59 h69 h74 h75 h85 h101 h117 h118 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s39979 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3452,(R (R Z7409 u59 59) u123 123),(R u1 Z13 1)⟩,⟨(R (R Z962 u3 3) u51 51),Z5071,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u32 Z1638 32),Z5834,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2473 112),(R Z6776 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z289,Z3642,Z7554,Z289⟩,⟨(R u85 Z1129 85),Z5252,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1869,Z6066,Z1869,Z1869⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6898,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R u74 Z488 74),Z3866,Z7791,(R u74 Z488 74)⟩,⟨(R Z1306 u81 81),Z5400,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2115,Z6300,Z2115,Z2115⟩,⟨Z2989,(R (R Z7034 u59 59) u123 123),Z2989,Z2989⟩⟩,⟨⟨Z680,Z4772,Z680,Z680⟩,⟨(R Z1487 u21 21),Z5662,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2328,Z6574,Z2328,Z2328⟩,⟨(R Z3260 u123 123),(R (R Z7170 u59 59) u123 123),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3503,Z7443,(R u65 Z127 65)⟩,⟨Z991,Z5138,Z991,Z991⟩,⟨(R u96 Z1657 96),Z5868,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2508 113),Z6799,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z314,Z3697,Z7602,Z314⟩,⟨(R u85 Z1177 85),Z5274,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u118 Z1966 118),(R Z6108 u75 75),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R Z2812 u51 51),Z6935,(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨(R u74 Z509 74),Z3977,(R (R Z7840 u59 59) u123 123),(R u74 Z509 74)⟩,⟨Z1342,Z5441,Z1342,Z1342⟩,⟨(R u74 Z2169 74),(R (R Z6343 u59 59) u123 123),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3100 u123 123),Z7071,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z739,Z4840,Z739,Z739⟩,⟨(R u32 Z1520 32),Z5704,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2352 48),(R (R Z6648 u59 59) u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3321,(R Z7313 u75 75),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z176,Z3542,Z7483,Z176⟩,⟨Z1023,Z5185,Z1023,Z1023⟩,⟨Z1797,(R Z5966 u75 75),Z1797,Z1797⟩,⟨Z2628,Z6835,Z2628,Z2628⟩⟩,⟨⟨(R Z347 u69 69),Z3763,Z7631,(R Z347 u69 69)⟩,⟨(R u32 Z1215 32),Z5312,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u101 Z2018 101),(R (R Z6162 u59 59) u123 123),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2840,Z6958,Z2840,Z2840⟩⟩,⟨⟨(R Z591 u10 10),Z4249,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1388,Z5537,Z1388,Z1388⟩,⟨(R (R Z2239 u75 75) u123 123),(R (R Z6394 u59 59) u123 123),(R (R Z2239 u75 75) u123 123),(R (R Z2239 u75 75) u123 123)⟩,⟨(R Z3128 u57 57),Z7094,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4915,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1558 96),Z5743,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2390 112),(R (R Z6712 u59 59) u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3359,(R Z7349 u75 75),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3591,Z7516,(R u1 Z199 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5211,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u34 Z1821 34),Z6020,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2675,Z6871,Z2675,Z2675⟩⟩,⟨⟨Z377,Z3826,Z7722,Z377⟩,⟨Z1255,Z5362,Z1255,Z1255⟩,⟨(R u112 Z2064 112),(R Z6272 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2942 u123 123),Z7003,(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R Z640 u9 9),Z4633,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1430 32),Z5581,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2279 112),(R (R Z6442 u59 59) u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3165,Z7139,Z3165,Z3165⟩⟩,⟨⟨Z920,Z5042,Z920,Z920⟩,⟨(R u96 Z1600 96),Z5778,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2432 112),Z6734,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3424,(R Z7385 u75 75),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,Z7416,(R u65 Z25 65)⟩,⟨Z971,Z5083,Z971,Z971⟩,⟨(R u96 Z1645 96),Z5847,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2477 112),Z6780,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z293,Z3649,(R (R Z7562 u59 59) u123 123),Z293⟩,⟨Z1138,Z5258,Z1138,Z1138⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6086,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z6918 u75 75),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R u74 Z497 74),Z3872,(R (R Z7796 u59 59) u123 123),(R u74 Z497 74)⟩,⟨Z1316,Z5406,Z1316,Z1316⟩,⟨(R Z2130 u97 97),Z6322,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2995,(R Z7054 u75 75),Z2995,Z2995⟩⟩,⟨⟨(R Z697 u10 10),Z4778,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u85 Z1500 85),Z5681,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2334,Z6592,Z2334,Z2334⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7294 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z158,Z3510,Z7458,Z158⟩,⟨Z999,Z5144,Z999,Z999⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5872,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u113 Z2550 113),Z6805,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z321 u3 3),Z3704,Z7614,(R Z321 u3 3)⟩,⟨(R u85 Z1186 85),Z5287,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1997,Z6116,Z1997,Z1997⟩,⟨Z2821,Z6942,Z2821,Z2821⟩⟩,⟨⟨Z519,Z4005,(R (R Z7852 u59 59) u123 123),Z519⟩,⟨(R u74 Z1349 74),Z5491,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2183 u98 98),Z6350,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3105,Z7078,Z3105,Z3105⟩⟩,⟨⟨Z747,Z4848,Z747,Z747⟩,⟨(R u32 Z1530 32),Z5712,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2362 48),Z6664,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3326,(R (R (R Z7318 u59 59) u75 75) u123 123),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z182,Z3560,Z7487,Z182⟩,⟨Z1028,Z5191,Z1028,Z1028⟩,⟨Z1808,Z5978,Z1808,Z1808⟩,⟨Z2648,Z6849,Z2648,Z2648⟩⟩,⟨⟨(R Z352 u69 69),Z3769,Z7701,(R Z352 u69 69)⟩,⟨(R u32 Z1221 32),Z5334,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2032 48),Z6167,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2865,Z6965,Z2865,Z2865⟩⟩,⟨⟨Z611,Z4401,Z611,Z611⟩,⟨(R (R Z1409 u75 75) u123 123),Z5548,(R (R Z1409 u75 75) u123 123),(R (R Z1409 u75 75) u123 123)⟩,⟨(R u48 Z2243 48),Z6406,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3138,Z7103,Z3138,Z3138⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4931,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1572,Z5747,Z1572,Z1572⟩,⟨(R u48 Z2404 48),Z6717,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3375,(R Z7363 u75 75),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z249,Z3615,Z7521,Z249⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5227,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u34 Z1833 34),Z6028,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2679,(R (R Z6879 u59 59) u123 123),Z2679,Z2679⟩⟩,⟨⟨Z400,Z3830,(R (R Z7730 u59 59) u123 123),Z400⟩,⟨(R (R Z1280 u9 9) u57 57),Z5370,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2071 112),(R Z6283 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2962,Z7008,Z2962,Z2962⟩⟩,⟨⟨Z648,Z4697,Z648,Z648⟩,⟨(R u96 Z1444 96),Z5603,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),Z6498,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3182 u54 54),Z7152,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z924,Z5057,Z924,Z924⟩,⟨(R u96 Z1604 96),Z5787,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2437 112),Z6741,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3432,(R (R (R Z7393 u59 59) u75 75) u123 123),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3489,(R (R Z7421 u59 59) u123 123),(R u65 Z64 65)⟩,⟨Z982,Z5104,Z982,Z982⟩,⟨(R u96 Z1649 96),Z5856,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2481 112),Z6787,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3660,Z7581,(R Z297 u69 69)⟩,⟨Z1165,Z5262,Z1165,Z1165⟩,⟨(R u34 Z1937 34),Z6092,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2791,(R Z6925 u75 75),Z2791,Z2791⟩⟩,⟨⟨(R u74 Z501 74),Z3876,Z7827,(R u74 Z501 74)⟩,⟨(R Z1333 u10 10),Z5412,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2135 u97 97),Z6328,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3052,(R Z7061 u75 75),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z714 74),Z4798,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u85 Z1506 85),Z5693,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u101 Z2338 101),Z6600,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7301 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3530,Z7470,(R (R Z162 u2 2) u3 3)⟩,⟨Z1012,Z5152,Z1012,Z1012⟩,⟨Z1765,Z5942,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z6812,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z331,Z3735,Z7619,Z331⟩,⟨(R u85 Z1190 85),Z5298,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2002,Z6134,Z2002,Z2002⟩,⟨Z2831,Z6946,Z2831,Z2831⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4025,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1355,Z5508,Z1355,Z1355⟩,⟨Z2200,Z6374,Z2200,Z2200⟩,⟨Z3113,Z7082,Z3113,Z3113⟩⟩,⟨⟨Z765,Z4877,Z765,Z765⟩,⟨(R u32 Z1534 32),Z5726,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2376 112),(R (R Z6695 u59 59) u123 123),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3333,(R Z7325 u75 75),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z186,Z3566,Z7494,Z186⟩,⟨Z1035,Z5197,Z1035,Z1035⟩,⟨(R Z1812 u97 97),Z5995,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2659,(R (R Z6854 u59 59) u123 123),Z2659,Z2659⟩⟩,⟨⟨Z357,Z3793,Z7712,Z357⟩,⟨(R u96 Z1236 96),Z5338,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2041 48),(R Z6239 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z2879 118),Z6970,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z621,Z4489,Z621,Z621⟩,⟨Z1413,Z5563,Z1413,Z1413⟩,⟨(R u48 Z2255 48),Z6422,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3150,Z7119,Z3150,Z3150⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4946,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1576 32),Z5764,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2408 48),Z6724,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3385,(R (R (R Z7368 u59 59) u75 75) u123 123),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z262,Z3619,Z7536,Z262⟩,⟨(R (R Z1117 u21 21) u54 54),Z5232,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1852,(R Z6038 u75 75),Z1852,Z1852⟩,⟨(R u118 Z2773 118),(R Z6885 u75 75),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z405,Z3847,Z7778,Z405⟩,⟨Z1290,Z5377,Z1290,Z1290⟩,⟨Z2083,(R (R (R Z6287 u59 59) u75 75) u123 123),Z2083,Z2083⟩,⟨Z2973,(R (R Z7020 u59 59) u123 123),Z2973,Z2973⟩⟩,⟨⟨Z660,Z4734,Z660,Z660⟩,⟨(R u96 Z1451 96),Z5629,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2302,Z6512,Z2302,Z2302⟩,⟨(R u118 Z3202 118),Z7157,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z932 u81 81),Z5062,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1608 96),Z5816,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2461 48),(R (R Z6746 u59 59) u123 123),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3437,(R (R (R Z7397 u59 59) u75 75) u123 123),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3496,Z7438,(R u65 Z115 65)⟩,⟨(R Z986 u81 81),Z5124,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u96 Z1653 96),Z5862,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2485 112),Z6792,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z304,Z3679,(R (R Z7586 u59 59) u123 123),Z304⟩,⟨(R Z1170 u21 21),Z5266,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1954 101),(R (R Z6096 u59 59) u123 123),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2801,(R (R (R Z6930 u59 59) u75 75) u123 123),Z2801,Z2801⟩⟩,⟨⟨(R u74 Z505 74),Z3880,(R (R Z7832 u59 59) u123 123),(R u74 Z505 74)⟩,⟨Z1338,Z5416,Z1338,Z1338⟩,⟨(R u34 Z2144 34),Z6339,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3092,(R (R (R Z7066 u59 59) u75 75) u123 123),Z3092,Z3092⟩⟩,⟨⟨Z735,Z4824,Z735,Z735⟩,⟨Z1511,Z5697,Z1511,Z1511⟩,⟨Z2344,Z6640,Z2344,Z2344⟩,⟨Z3317,(R Z7306 u75 75),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z172,Z3536,Z7475,Z172⟩,⟨Z1018,Z5173,Z1018,Z1018⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5956,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2613 113),Z6817,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z336,Z3759,Z7627,Z336⟩,⟨(R u32 Z1206 32),Z5306,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u101 Z2014 101),Z6156,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R Z2835 u117 117),Z6953,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z573,Z4197,Z573,Z573⟩,⟨Z1374,Z5526,Z1374,Z1374⟩,⟨Z2226,Z6386,Z2226,Z2226⟩,⟨Z3120,Z7089,Z3120,Z3120⟩⟩,⟨⟨Z774,Z4903,Z774,Z774⟩,⟨(R u96 Z1548 96),Z5736,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2386 112),(R (R Z6704 u59 59) u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3341,(R Z7331 u75 75),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z191,Z3575,(R (R Z7499 u59 59) u123 123),Z191⟩,⟨Z1039,Z5203,Z1039,Z1039⟩,⟨(R Z1817 u97 97),Z6006,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2671,Z6866,Z2671,Z2671⟩⟩,⟨⟨Z365,Z3801,Z7717,Z365⟩,⟨(R u96 Z1244 96),Z5355,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),(R Z6258 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2928 113),Z6989,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z632,Z4569,Z632,Z632⟩,⟨(R u32 Z1420 32),Z5570,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2269 112),Z6434,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3156 u117 117),Z7125,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z905 u50 50),Z4998,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u32 Z1580 32),Z5774,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2428 112),(R (R Z6729 u59 59) u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3394,(R Z7380 u75 75),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z273 u2 2),Z3635,Z7548,(R Z273 u2 2)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5242,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R Z1865 u98 98),Z6048,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u118 Z2777 118),Z6892,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3861,Z7783,(R u65 Z449 65)⟩,⟨(R Z1301 u81 81),Z5381,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6294,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2982,Z7026,Z2982,Z2982⟩⟩,⟨⟨(R Z669 u69 69),Z4757,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1458 96),Z5651,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2314,(R (R Z6526 u59 59) u123 123),Z2314,Z2314⟩,⟨(R Z3234 u59 59),Z7162,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z941,Z5067,Z941,Z941⟩,⟨(R u32 Z1631 32),Z5824,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2468 48),(R Z6768 u75 75),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3446,Z7404,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3454,Z7410,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z967,Z5072,Z967,Z967⟩,⟨(R u32 Z1642 32),Z5835,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2474 112),(R (R (R Z6777 u59 59) u75 75) u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z290,Z3644,(R (R Z7555 u59 59) u123 123),Z290⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5253,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R Z1870 u98 98),Z6074,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z6899 u59 59) u123 123),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R u74 Z489 74),Z3868,(R (R Z7792 u59 59) u123 123),(R u74 Z489 74)⟩,⟨Z1307,Z5401,Z1307,Z1307⟩,⟨Z2121,Z6306,Z2121,Z2121⟩,⟨Z2992,Z7035,Z2992,Z2992⟩⟩,⟨⟨(R Z692 u10 10),Z4773,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1488 u21 21),Z5668,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u101 Z2329 101),Z6578,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3261,Z7171,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,Z7454,(R u65 Z130 65)⟩,⟨Z992,Z5139,Z992,Z992⟩,⟨(R u96 Z1658 96),Z5869,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2512 113),Z6800,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z315,Z3699,(R (R Z7603 u59 59) u123 123),Z315⟩,⟨(R u85 Z1178 85),Z5276,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u118 Z1970 118),Z6110,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R Z2813 u51 51),Z6937,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u74 Z510 74),Z3981,(R (R Z7849 u59 59) u123 123),(R u74 Z510 74)⟩,⟨(R u74 Z1343 74),Z5459,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u74 Z2172 74),(R (R Z6344 u59 59) u123 123),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3101 u123 123),Z7073,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z740,Z4843,Z740,Z740⟩,⟨(R u32 Z1521 32),Z5705,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2359 48),Z6650,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3323,(R Z7314 u75 75),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z177,Z3553,(R (R Z7484 u59 59) u123 123),Z177⟩,⟨Z1024,Z5186,Z1024,Z1024⟩,⟨Z1798,(R Z5968 u75 75),Z1798,Z1798⟩,⟨Z2645,Z6836,Z2645,Z2645⟩⟩,⟨⟨(R Z348 u69 69),Z3764,(R (R Z7632 u59 59) u123 123),(R Z348 u69 69)⟩,⟨(R u32 Z1216 32),Z5330,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u101 Z2019 101),(R (R Z6163 u59 59) u123 123),(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z2846,Z6960,Z2846,Z2846⟩⟩,⟨⟨(R u74 Z605 74),Z4293,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1397,Z5543,Z1397,Z1397⟩,⟨(R (R Z2240 u75 75) u123 123),(R (R Z6396 u59 59) u123 123),(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨(R Z3130 u57 57),Z7098,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4916,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1559 96),Z5744,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨Z3361,(R Z7350 u75 75),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3595,Z7518,(R u1 Z205 1)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5217,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u34 Z1822 34),(R (R Z6022 u59 59) u123 123),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2676,(R (R Z6872 u59 59) u123 123),Z2676,Z2676⟩⟩,⟨⟨Z378,Z3827,Z7727,Z378⟩,⟨(R Z1275 u9 9),Z5363,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u112 Z2065 112),(R Z6280 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2946,Z7005,Z2946,Z2946⟩⟩,⟨⟨(R Z643 u9 9),Z4645,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1431 32),Z5585,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),(R (R Z6444 u59 59) u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3179 u54 54),Z7142,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z921,Z5053,Z921,Z921⟩,⟨(R u96 Z1601 96),Z5779,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2433 112),Z6735,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3427,(R (R (R Z7386 u59 59) u75 75) u123 123),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3460,Z7417,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z972,Z5091,Z972,Z972⟩,⟨(R u96 Z1646 96),Z5849,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2478 112),Z6782,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3651,(R (R Z7564 u59 59) u123 123),(R Z294 u69 69)⟩,⟨(R u118 Z1140 118),Z5259,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6088,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z2787,(R Z6919 u75 75),Z2787,Z2787⟩⟩,⟨⟨(R u74 Z498 74),Z3873,Z7819,(R u74 Z498 74)⟩,⟨(R Z1328 u10 10),Z5407,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2131 u97 97),Z6324,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2996,(R Z7055 u75 75),Z2996,Z2996⟩⟩,⟨⟨(R u74 Z702 74),Z4779,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u85 Z1501 85),Z5683,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u101 Z2335 101),(R (R Z6594 u59 59) u123 123),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7296 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z159,Z3512,(R (R Z7459 u59 59) u123 123),Z159⟩,⟨Z1005,Z5145,Z1005,Z1005⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5879,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u113 Z2552 113),Z6807,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z322 u3 3),Z3706,Z7615,(R Z322 u3 3)⟩,⟨(R u85 Z1187 85),Z5288,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z1999 u37 37),Z6118,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2822,Z6943,Z2822,Z2822⟩⟩,⟨⟨Z522,Z4009,Z522,Z522⟩,⟨(R u74 Z1350 74),Z5492,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2189,Z6358,Z2189,Z2189⟩,⟨Z3107,Z7079,Z3107,Z3107⟩⟩,⟨⟨Z748,Z4854,Z748,Z748⟩,⟨(R u32 Z1531 32),Z5713,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2363 48),(R (R Z6668 u59 59) u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3327,(R Z7319 u75 75),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z183,Z3561,(R (R Z7488 u59 59) u123 123),Z183⟩,⟨Z1029,Z5192,Z1029,Z1029⟩,⟨Z1809,Z5980,Z1809,Z1809⟩,⟨(R (R Z2650 u50 50) u51 51),Z6850,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z353,Z3771,Z7702,Z353⟩,⟨(R u96 Z1229 96),Z5335,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2035 48),Z6168,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2866 u54 54),Z6967,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z616 u75 75),Z4405,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R (R Z1410 u75 75) u123 123),Z5550,(R (R Z1410 u75 75) u123 123),(R (R Z1410 u75 75) u123 123)⟩,⟨(R u48 Z2248 48),Z6408,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3141,Z7104,Z3141,Z3141⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4932,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1573 32),Z5749,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2405 48),Z6718,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3378,(R Z7364 u75 75),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z256,Z3616,Z7532,Z256⟩,⟨Z1095,Z5229,Z1095,Z1095⟩,⟨(R u34 Z1834 34),Z6030,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2680,(R (R Z6881 u59 59) u123 123),Z2680,Z2680⟩⟩,⟨⟨Z401,Z3831,Z7731,Z401⟩,⟨Z1281,Z5372,Z1281,Z1281⟩,⟨(R u112 Z2073 112),(R Z6284 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2965,Z7016,Z2965,Z2965⟩⟩,⟨⟨Z650,Z4701,Z650,Z650⟩,⟨(R u96 Z1445 96),Z5616,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2287 112),Z6506,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3184 u54 54),Z7154,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z927,Z5058,Z927,Z927⟩,⟨(R u96 Z1605 96),Z5788,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2456 48),Z6742,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3433,(R Z7394 u75 75),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3491,Z7422,(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z983 u81 81),Z5110,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1650 96),Z5857,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2482 112),Z6789,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3672,Z7582,(R Z298 u69 69)⟩,⟨Z1166,Z5263,Z1166,Z1166⟩,⟨(R u34 Z1942 34),(R (R Z6093 u59 59) u123 123),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2795,(R Z6926 u75 75),Z2795,Z2795⟩⟩,⟨⟨(R u74 Z502 74),Z3877,(R (R Z7828 u59 59) u123 123),(R u74 Z502 74)⟩,⟨Z1335,Z5413,Z1335,Z1335⟩,⟨Z2136,Z6336,Z2136,Z2136⟩,⟨(R Z3075 u59 59),(R Z7062 u75 75),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨(R u74 Z715 74),Z4820,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u85 Z1507 85),Z5694,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u101 Z2339 101),Z6630,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7303 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3531,Z7471,(R (R Z163 u2 2) u3 3)⟩,⟨Z1014,Z5156,Z1014,Z1014⟩,⟨Z1770,Z5943,Z1770,Z1770⟩,⟨(R u113 Z2602 113),Z6814,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z332,Z3741,Z7620,Z332⟩,⟨Z1193,Z5303,Z1193,Z1193⟩,⟨(R u101 Z2004 101),Z6142,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2832,Z6948,Z2832,Z2832⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4029,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1360,Z5513,Z1360,Z1360⟩,⟨Z2202,Z6376,Z2202,Z2202⟩,⟨Z3114,Z7084,Z3114,Z3114⟩⟩,⟨⟨(R Z771 u75 75),Z4889,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1535 32),Z5727,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2377 112),(R (R Z6696 u59 59) u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3335,(R Z7328 u75 75),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z187,Z3569,Z7495,Z187⟩,⟨Z1036,Z5198,Z1036,Z1036⟩,⟨(R Z1813 u97 97),Z5996,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2663,Z6855,Z2663,Z2663⟩⟩,⟨⟨Z359,Z3794,Z7714,Z359⟩,⟨(R u96 Z1238 96),Z5339,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),(R Z6242 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2891,Z6983,Z2891,Z2891⟩⟩,⟨⟨Z622,Z4493,Z622,Z622⟩,⟨(R u32 Z1414 32),Z5564,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2259 48),Z6424,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3152 u117 117),Z7121,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4992,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1577 32),Z5765,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2409 48),Z6725,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3388,(R Z7369 u75 75),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z263,Z3620,(R (R Z7537 u59 59) u123 123),Z263⟩,⟨(R (R Z1119 u21 21) u54 54),Z5233,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1853,Z6042,Z1853,Z1853⟩,⟨(R u118 Z2774 118),Z6887,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3854,Z7779,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1292,Z5378,Z1292,Z1292⟩,⟨Z2084,(R (R (R Z6288 u59 59) u75 75) u123 123),Z2084,Z2084⟩,⟨Z2976,Z7023,Z2976,Z2976⟩⟩,⟨⟨(R Z665 u69 69),Z4745,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1452 96),Z5630,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2305,Z6520,Z2305,Z2305⟩,⟨Z3207,Z7159,Z3207,Z3207⟩⟩,⟨⟨(R Z933 u81 81),Z5064,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u32 Z1627 32),Z5820,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2462 48),Z6747,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3439,Z7398,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3498,Z7440,(R u65 Z117 65)⟩,⟨(R Z988 u81 81),Z5127,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u96 Z1654 96),Z5863,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2487 112),Z6793,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z308,Z3680,Z7587,Z308⟩,⟨Z1173,Z5267,Z1173,Z1173⟩,⟨(R u118 (R u101 Z1958 101) 118),Z6098,(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨Z2802,(R Z6931 u75 75),Z2802,Z2802⟩⟩,⟨⟨(R u74 Z506 74),Z3881,Z7837,(R u74 Z506 74)⟩,⟨(R u74 Z1339 74),Z5417,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R Z2159 u10 10),Z6340,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3093,(R Z7067 u75 75),Z3093,Z3093⟩⟩,⟨⟨Z736,Z4825,Z736,Z736⟩,⟨(R u85 Z1512 85),Z5700,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2349 48),Z6643,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3318,(R Z7307 u75 75),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z173,Z3538,Z7476,Z173⟩,⟨Z1019,Z5178,Z1019,Z1019⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5958,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2614 113),Z6830,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z343,Z3760,(R (R Z7628 u59 59) u123 123),Z343⟩,⟨(R u32 Z1209 32),Z5308,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u101 Z2015 101),Z6158,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨(R Z2836 u117 117),Z6955,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨(R Z587 u10 10),Z4221,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨Z1381,Z5527,Z1381,Z1381⟩,⟨(R Z2236 u123 123),Z6388,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3121,Z7091,Z3121,Z3121⟩⟩,⟨⟨(R Z775 u75 75),Z4904,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1549 96),Z5738,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2387 112),Z6706,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3351,(R Z7344 u75 75),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z192,Z3577,Z7500,Z192⟩,⟨Z1040,Z5204,Z1040,Z1040⟩,⟨Z1818,Z6008,Z1818,Z1818⟩,⟨Z2672,(R (R Z6867 u59 59) u123 123),Z2672,Z2672⟩⟩,⟨⟨Z366,Z3820,Z7719,Z366⟩,⟨(R u96 Z1245 96),Z5357,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),(R Z6266 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2936 113),(R (R Z6990 u59 59) u123 123),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z633,Z4601,Z633,Z633⟩,⟨(R u32 Z1424 32),Z5573,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2273 112),Z6436,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3157 u117 117),(R (R Z7126 u59 59) u123 123),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5001,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u32 Z1581 32),Z5775,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2429 112),Z6730,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3395,(R (R (R Z7381 u59 59) u75 75) u123 123),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z285,Z3637,(R (R Z7550 u59 59) u123 123),Z285⟩,⟨(R u85 Z1126 85),Z5244,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1866 u98 98),Z6050,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u118 Z2778 118),Z6894,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3862,Z7784,(R u65 Z450 65)⟩,⟨(R Z1302 u81 81),Z5393,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6295,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2984,Z7031,Z2984,Z2984⟩⟩,⟨⟨(R Z670 u69 69),Z4763,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1466,Z5652,Z1466,Z1466⟩,⟨(R Z2317 u37 37),(R (R Z6527 u59 59) u123 123),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3235,Z7167,Z3235,Z3235⟩⟩,⟨⟨(R Z958 u51 51),Z5068,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u32 Z1632 32),Z5826,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2469 48),(R Z6770 u75 75),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3447,Z7405,Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3455,Z7412,(R u65 Z19 65)⟩,⟨Z968,Z5077,Z968,Z968⟩,⟨(R u96 Z1643 96),Z5836,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2475 112),(R Z6778 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z291,Z3645,Z7556,Z291⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5254,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u101 Z1899 101),Z6076,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6900,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R u74 Z495 74),Z3869,(R (R Z7794 u59 59) u123 123),(R u74 Z495 74)⟩,⟨Z1309,Z5404,Z1309,Z1309⟩,⟨Z2122,Z6308,Z2122,Z2122⟩,⟨Z2993,(R (R Z7036 u59 59) u123 123),Z2993,Z2993⟩⟩,⟨⟨(R Z693 u10 10),Z4774,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R Z1490 u21 21),Z5669,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u101 Z2330 101),Z6580,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨(R Z3262 u123 123),(R (R Z7172 u59 59) u123 123),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3506,Z7455,(R Z139 u75 75)⟩,⟨Z993,Z5140,Z993,Z993⟩,⟨(R u34 Z1723 34),Z5870,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6802,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩⟩,⟨⟨Z316,Z3701,Z7604,Z316⟩,⟨Z1181,Z5280,Z1181,Z1181⟩,⟨Z1977,Z6111,Z1977,Z1977⟩,⟨Z2819,Z6939,Z2819,Z2819⟩⟩,⟨⟨(R u74 Z511 74),Z3993,Z7850,(R u74 Z511 74)⟩,⟨(R u74 Z1347 74),Z5467,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2178 74),Z6346,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z3103 u123 123),Z7075,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z741,Z4844,Z741,Z741⟩,⟨(R u32 Z1522 32),Z5706,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2360 48),Z6652,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3324,(R Z7316 u75 75),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z179,Z3555,Z7485,Z179⟩,⟨Z1025,Z5188,Z1025,Z1025⟩,⟨Z1799,Z5970,Z1799,Z1799⟩,⟨Z2646,(R (R Z6837 u59 59) u123 123),Z2646,Z2646⟩⟩,⟨⟨(R Z349 u69 69),Z3765,Z7698,(R Z349 u69 69)⟩,⟨(R u32 Z1218 32),Z5332,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2028,(R (R Z6164 u59 59) u123 123),Z2028,Z2028⟩,⟨Z2847,Z6962,Z2847,Z2847⟩⟩,⟨⟨(R u74 Z606 74),Z4349,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R Z1407 u75 75),Z5545,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R (R Z2241 u75 75) u123 123),Z6398,(R (R Z2241 u75 75) u123 123),(R (R Z2241 u75 75) u123 123)⟩,⟨(R Z3131 u57 57),Z7100,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4925,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1560 96),Z5745,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2402 48),(R Z6715 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3372,(R (R (R Z7351 u59 59) u75 75) u123 123),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),Z3613,Z7519,(R (R Z218 u21 21) u37 37)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5224,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1828,(R (R Z6024 u59 59) u123 123),Z1828,Z1828⟩,⟨Z2677,Z6873,Z2677,Z2677⟩⟩,⟨⟨Z379,Z3828,(R (R Z7728 u59 59) u123 123),Z379⟩,⟨(R (R Z1278 u9 9) u57 57),Z5368,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2067 112),(R Z6281 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2958,Z7006,Z2958,Z2958⟩⟩,⟨⟨(R Z644 u9 9),Z4673,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1432 32),Z5586,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2281 112),Z6446,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3180 u54 54),(R (R Z7143 u59 59) u123 123),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z922,Z5055,Z922,Z922⟩,⟨(R u96 Z1602 96),Z5784,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2435 112),Z6737,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3428,(R Z7387 u75 75),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3465,Z7419,(R u65 Z62 65)⟩,⟨Z979,Z5097,Z979,Z979⟩,⟨(R u96 Z1647 96),Z5852,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2479 112),Z6784,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3654,(R (R Z7566 u59 59) u123 123),(R Z295 u69 69)⟩,⟨Z1148,Z5260,Z1148,Z1148⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z6089,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z2789,(R Z6921 u75 75),Z2789,Z2789⟩⟩,⟨⟨(R u74 Z499 74),Z3874,Z7820,(R u74 Z499 74)⟩,⟨(R Z1330 u10 10),Z5408,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2133 u97 97),Z6326,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2997,(R Z7057 u75 75),Z2997,Z2997⟩⟩,⟨⟨(R u74 Z703 74),Z4787,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u85 Z1503 85),Z5685,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u101 Z2336 101),(R (R Z6596 u59 59) u123 123),(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7298 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z3527,Z7460,Z160⟩,⟨Z1010,Z5146,Z1010,Z1010⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5895,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6809,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R Z323 u3 3),Z3708,(R (R Z7616 u59 59) u123 123),(R Z323 u3 3)⟩,⟨(R u85 Z1188 85),Z5291,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2000 u37 37),Z6126,(R Z2000 u37 37),(R Z2000 u37 37)⟩,⟨Z2823,(R (R Z6944 u59 59) u123 123),Z2823,Z2823⟩⟩,⟨⟨Z531,Z4013,Z531,Z531⟩,⟨(R u74 Z1352 74),Z5505,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2191,Z6360,Z2191,Z2191⟩,⟨Z3108,(R (R Z7080 u59 59) u123 123),Z3108,Z3108⟩⟩,⟨⟨Z749,Z4865,Z749,Z749⟩,⟨(R u32 Z1532 32),Z5714,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2364 48),Z6672,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3328,(R Z7321 u75 75),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z184,Z3563,Z7490,Z184⟩,⟨Z1030,Z5194,Z1030,Z1030⟩,⟨Z1810,Z5986,Z1810,Z1810⟩,⟨(R (R Z2651 u50 50) u51 51),Z6852,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z354,Z3773,(R (R Z7703 u59 59) u123 123),Z354⟩,⟨(R u96 Z1232 96),Z5336,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),(R Z6234 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2867 118),Z6968,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z618,Z4417,Z618,Z618⟩,⟨(R (R Z1411 u75 75) u123 123),Z5560,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨(R u48 Z2249 48),Z6414,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3143,(R (R Z7105 u59 59) u123 123),Z3143,Z3143⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4940,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1574 32),Z5751,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2406 48),Z6720,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3382,(R Z7366 u75 75),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z257,Z3617,Z7533,Z257⟩,⟨Z1107,Z5230,Z1107,Z1107⟩,⟨Z1843,Z6032,Z1843,Z1843⟩,⟨(R u49 Z2692 49),Z6882,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z403,Z3832,(R (R Z7732 u59 59) u123 123),Z403⟩,⟨Z1284,Z5374,Z1284,Z1284⟩,⟨(R u112 Z2074 112),(R (R (R Z6285 u59 59) u75 75) u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7018,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z651,Z4705,Z651,Z651⟩,⟨(R u96 Z1446 96),Z5624,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2292,Z6508,Z2292,Z2292⟩,⟨(R u118 Z3189 118),Z7155,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z930 u81 81),Z5059,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1606 96),Z5813,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2458 48),Z6744,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3434,(R (R (R Z7395 u59 59) u75 75) u123 123),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3493,Z7435,(R u65 Z67 65)⟩,⟨(R Z984 u81 81),Z5116,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u96 Z1651 96),Z5859,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2483 112),Z6790,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z300,Z3675,Z7584,Z300⟩,⟨Z1167,Z5264,Z1167,Z1167⟩,⟨(R (R Z1948 u37 37) u54 54),(R (R Z6094 u59 59) u123 123),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2796,(R Z6928 u75 75),Z2796,Z2796⟩⟩,⟨⟨(R u74 Z503 74),Z3878,(R (R Z7830 u59 59) u123 123),(R u74 Z503 74)⟩,⟨(R u74 Z1336 74),Z5414,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u34 Z2138 34),Z6337,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R Z3077 u59 59),(R Z7064 u75 75),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z721,Z4822,Z721,Z721⟩,⟨(R u85 Z1509 85),Z5695,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2340,Z6632,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7304 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3533,(R (R Z7472 u59 59) u123 123),(R (R Z164 u2 2) u3 3)⟩,⟨Z1015,Z5160,Z1015,Z1015⟩,⟨(R (R Z1786 u33 33) u51 51),Z5951,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2604 113),Z6815,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z333,Z3756,(R (R Z7621 u59 59) u123 123),Z333⟩,⟨Z1199,Z5304,Z1199,Z1199⟩,⟨(R u101 Z2006 101),Z6146,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨Z2833,Z6950,Z2833,Z2833⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4101,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1362,Z5514,Z1362,Z1362⟩,⟨Z2204,Z6378,Z2204,Z2204⟩,⟨Z3115,Z7086,Z3115,Z3115⟩⟩,⟨⟨(R Z772 u75 75),Z4900,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1546 96),Z5733,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2378 112),Z6700,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3337,(R Z7329 u75 75),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z188,Z3572,Z7497,Z188⟩,⟨Z1037,Z5199,Z1037,Z1037⟩,⟨(R Z1814 u97 97),Z6002,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2664,Z6863,Z2664,Z2664⟩⟩,⟨⟨Z360,Z3799,Z7715,Z360⟩,⟨(R u96 Z1241 96),Z5345,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),(R Z6244 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2924 113),Z6985,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z627,Z4509,Z627,Z627⟩,⟨(R u32 Z1418 32),Z5565,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2260 48),Z6426,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3153 u117 117),Z7122,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z883,Z4993,Z883,Z883⟩,⟨(R u32 Z1578 32),Z5770,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2410 48),Z6727,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3392,(R Z7377 u75 75),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3632,Z7538,(R Z269 u2 2)⟩,⟨(R u85 Z1122 85),Z5234,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1854,Z6044,Z1854,Z1854⟩,⟨(R u118 Z2775 118),Z6888,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3859,(R (R Z7780 u59 59) u123 123),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1293,Z5379,Z1293,Z1293⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6290 u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2978,Z7024,Z2978,Z2978⟩⟩,⟨⟨(R Z666 u69 69),Z4751,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1456 96),Z5640,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2308,Z6522,Z2308,Z2308⟩,⟨Z3225,Z7160,Z3225,Z3225⟩⟩,⟨⟨(R Z934 u81 81),Z5065,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u32 Z1628 32),Z5821,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2465 48),(R Z6764 u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3443,Z7400,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3500,Z7441,(R u65 Z118 65)⟩,⟨Z989,Z5133,Z989,Z989⟩,⟨(R u96 Z1655 96),Z5865,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6795,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z309,Z3683,Z7598,Z309⟩,⟨(R Z1174 u21 21),Z5269,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1959 101),(R Z6105 u75 75),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2807,Z6932,Z2807,Z2807⟩⟩,⟨⟨(R u74 Z507 74),Z3886,(R (R Z7838 u59 59) u123 123),(R u74 Z507 74)⟩,⟨Z1340,Z5436,Z1340,Z1340⟩,⟨Z2165,(R (R Z6341 u59 59) u123 123),Z2165,Z2165⟩,⟨Z3094,Z7068,Z3094,Z3094⟩⟩,⟨⟨Z737,Z4835,Z737,Z737⟩,⟨Z1515,Z5702,Z1515,Z1515⟩,⟨(R u48 Z2350 48),Z6644,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3319,(R Z7309 u75 75),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z174,Z3539,(R (R Z7477 u59 59) u123 123),Z174⟩,⟨Z1021,Z5183,Z1021,Z1021⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5959,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2617 113),Z6832,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z344,Z3761,Z7629,Z344⟩,⟨(R u32 Z1210 32),Z5309,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u101 Z2016 101),Z6160,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R Z2837 u117 117),Z6956,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R Z588 u10 10),Z4233,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R Z1382 u59 59),Z5530,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R Z2237 u75 75),Z6390,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3125,Z7092,Z3125,Z3125⟩⟩,⟨⟨Z777,Z4909,Z777,Z777⟩,⟨(R u96 Z1556 96),Z5741,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2388 112),Z6708,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3352,(R Z7346 u75 75),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z193,Z3579,Z7513,Z193⟩,⟨Z1041,Z5206,Z1041,Z1041⟩,⟨(R u34 Z1819 34),Z6016,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2673,Z6868,Z2673,Z2673⟩⟩,⟨⟨Z372,Z3821,Z7720,Z372⟩,⟨(R u96 Z1247 96),Z5359,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),(R Z6268 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2937 113),Z6991,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z634,Z4617,Z634,Z634⟩,⟨(R u32 Z1425 32),Z5574,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2274 112),Z6438,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,Z7127,Z3158,Z3158⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5007,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u32 Z1582 32),Z5776,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2430 112),(R Z6732 u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3397,(R Z7382 u75 75),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z287,Z3639,Z7551,Z287⟩,⟨(R u85 Z1127 85),Z5245,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1867 u98 98),Z6058,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u118 Z2779 118),Z6895,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u65 Z452 65),Z3863,(R (R Z7785 u59 59) u123 123),(R u65 Z452 65)⟩,⟨(R Z1304 u81 81),Z5394,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2110,Z6296,Z2110,Z2110⟩,⟨Z2985,(R (R Z7032 u59 59) u123 123),Z2985,Z2985⟩⟩,⟨⟨Z671,Z4768,Z671,Z671⟩,⟨Z1482,Z5658,Z1482,Z1482⟩,⟨(R Z2319 u37 37),(R (R Z6528 u59 59) u123 123),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R Z3236 u59 59),(R (R Z7168 u59 59) u123 123),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5069,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u32 Z1633 32),Z5827,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2471 48),(R Z6772 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3449,Z7407,Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3456,Z7414,(R u65 Z21 65)⟩,⟨Z969,Z5078,Z969,Z969⟩,⟨(R u96 Z1644 96),Z5837,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2476 112),Z6779,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z292,Z3647,Z7561,Z292⟩,⟨Z1133,Z5257,Z1133,Z1133⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6078,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6917 u75 75),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u74 Z496 74),Z3870,Z7795,(R u74 Z496 74)⟩,⟨Z1312,Z5405,Z1312,Z1312⟩,⟨Z2125,Z6314,Z2125,Z2125⟩,⟨Z2994,(R Z7053 u75 75),Z2994,Z2994⟩⟩,⟨⟨(R Z694 u10 10),Z4775,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u85 Z1497 85),Z5671,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u101 Z2332 101),Z6586,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3264,(R Z7293 u75 75),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z141,Z3508,Z7457,Z141⟩,⟨Z997,Z5143,Z997,Z997⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5871,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z6804 u59 59) u123 123),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z320,Z3703,Z7612,Z320⟩,⟨(R u85 Z1185 85),Z5286,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1996,Z6114,Z1996,Z1996⟩,⟨Z2820,Z6940,Z2820,Z2820⟩⟩,⟨⟨Z518,Z3997,(R (R Z7851 u59 59) u123 123),Z518⟩,⟨Z1348,Z5470,Z1348,Z1348⟩,⟨(R u74 Z2181 74),Z6348,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3104,Z7076,Z3104,Z3104⟩⟩,⟨⟨Z742,Z4845,Z742,Z742⟩,⟨(R u32 Z1523 32),Z5707,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2361 48),Z6660,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3325,(R Z7317 u75 75),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z180,Z3559,(R (R Z7486 u59 59) u123 123),Z180⟩,⟨Z1027,Z5189,Z1027,Z1027⟩,⟨Z1800,Z5974,Z1800,Z1800⟩,⟨Z2647,Z6838,Z2647,Z2647⟩⟩,⟨⟨(R Z350 u69 69),Z3767,Z7699,(R Z350 u69 69)⟩,⟨(R u32 Z1219 32),Z5333,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2030,Z6166,Z2030,Z2030⟩,⟨(R Z2864 u54 54),Z6964,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u74 Z607 74),Z4389,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R Z1408 u123 123),Z5547,(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨Z2242,Z6400,Z2242,Z2242⟩,⟨Z3132,Z7101,Z3132,Z3132⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4926,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1561 96),Z5746,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2403 48),Z6716,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3373,(R Z7352 u75 75),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z247,Z3614,(R (R Z7520 u59 59) u123 123),Z247⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5225,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u34 Z1831 34),Z6026,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2678,Z6878,Z2678,Z2678⟩⟩,⟨⟨Z380,Z3829,Z7729,Z380⟩,⟨(R (R Z1279 u9 9) u57 57),Z5369,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2070 112),(R Z6282 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2959,(R (R Z7007 u59 59) u123 123),Z2959,Z2959⟩⟩,⟨⟨Z647,Z4693,Z647,Z647⟩,⟨(R u96 Z1440 96),Z5597,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2285 112),Z6448,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3181,Z7144,Z3181,Z3181⟩⟩,⟨⟨Z923,Z5056,Z923,Z923⟩,⟨(R u96 Z1603 96),Z5785,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2436 112),Z6739,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3430,(R Z7392 u75 75),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3488,Z7420,(R u74 (R u65 Z63 65) 74)⟩,⟨Z980,Z5100,Z980,Z980⟩,⟨(R u96 Z1648 96),Z5855,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2480 112),Z6786,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3656,Z7579,(R Z296 u69 69)⟩,⟨Z1155,Z5261,Z1155,Z1155⟩,⟨Z1924,Z6090,Z1924,Z1924⟩,⟨Z2790,(R Z6923 u75 75),Z2790,Z2790⟩⟩,⟨⟨(R u74 Z500 74),Z3875,(R (R Z7821 u59 59) u123 123),(R u74 Z500 74)⟩,⟨(R Z1331 u10 10),Z5409,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2134 u97 97),Z6327,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2998,(R Z7059 u75 75),Z2998,Z2998⟩⟩,⟨⟨(R u74 Z704 74),Z4789,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1505,Z5692,Z1505,Z1505⟩,⟨Z2337,Z6598,Z2337,Z2337⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7300 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z161,Z3528,Z7468,Z161⟩,⟨Z1011,Z5147,Z1011,Z1011⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5930,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6811,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R Z326 u3 3),Z3733,Z7617,(R Z326 u3 3)⟩,⟨(R u85 Z1189 85),Z5293,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2001 u37 37),Z6128,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2830,Z6945,Z2830,Z2830⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4017,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u74 Z1353 74),Z5506,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2193,Z6366,Z2193,Z2193⟩,⟨Z3109,Z7081,Z3109,Z3109⟩⟩,⟨⟨Z764,Z4867,Z764,Z764⟩,⟨(R u32 Z1533 32),Z5720,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2375 112),Z6692,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3331,(R Z7323 u75 75),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z185,Z3564,Z7492,Z185⟩,⟨Z1031,Z5196,Z1031,Z1031⟩,⟨Z1811,Z5994,Z1811,Z1811⟩,⟨(R (R Z2652 u50 50) u51 51),Z6853,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z356,Z3774,Z7704,Z356⟩,⟨(R u96 Z1235 96),Z5337,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),(R Z6238 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2878 118),(R (R Z6969 u59 59) u123 123),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z620,Z4449,Z620,Z620⟩,⟨(R (R Z1412 u75 75) u123 123),Z5562,(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,⟨(R u48 Z2254 48),Z6416,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3147,Z7106,Z3147,Z3147⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4942,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1575 32),Z5752,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2407 48),Z6722,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3384,(R Z7367 u75 75),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z261,Z3618,Z7535,Z261⟩,⟨(R Z1116 u21 21),Z5231,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1850,(R Z6037 u75 75),Z1850,Z1850⟩,⟨(R (R (R Z2705 u21 21) u37 37) u54 54),(R (R Z6883 u59 59) u123 123),(R (R (R Z2705 u21 21) u37 37) u54 54),(R (R (R Z2705 u21 21) u37 37) u54 54)⟩⟩,⟨⟨Z404,Z3842,Z7776,Z404⟩,⟨Z1287,Z5376,Z1287,Z1287⟩,⟨(R u112 Z2076 112),(R (R (R Z6286 u59 59) u75 75) u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7019,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z654,Z4717,Z654,Z654⟩,⟨(R u96 Z1450 96),Z5625,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2295,Z6510,Z2295,Z2295⟩,⟨(R u118 Z3201 118),(R (R Z7156 u59 59) u123 123),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R Z931 u81 81),Z5061,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1607 96),Z5815,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2459 48),Z6745,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3436,(R Z7396 u75 75),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3495,Z7437,(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z985 u81 81),Z5122,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u96 Z1652 96),Z5861,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2484 112),(R (R Z6791 u59 59) u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z302,Z3677,Z7585,Z302⟩,⟨(R Z1169 u21 21),Z5265,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u118 (R u101 Z1953 101) 118),(R (R Z6095 u59 59) u123 123),(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨Z2797,(R Z6929 u75 75),Z2797,Z2797⟩⟩,⟨⟨(R u74 Z504 74),Z3879,Z7831,(R u74 Z504 74)⟩,⟨Z1337,Z5415,Z1337,Z1337⟩,⟨(R u34 Z2141 34),Z6338,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3078,(R Z7065 u75 75),Z3078,Z3078⟩⟩,⟨⟨Z724,Z4823,Z724,Z724⟩,⟨(R u85 Z1510 85),Z5696,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u101 Z2341 101),Z6638,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7305 u59 59) u75 75) u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3534,Z7473,(R (R Z165 u2 2) u3 3)⟩,⟨Z1017,Z5167,Z1017,Z1017⟩,⟨(R (R Z1787 u3 3) u33 33),Z5954,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2605 113),(R (R Z6816 u59 59) u123 123),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z334,Z3758,Z7622,Z334⟩,⟨Z1201,Z5305,Z1201,Z1201⟩,⟨(R u101 Z2007 101),Z6148,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R Z2834 u117 117),Z6952,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z565,Z4169,Z565,Z565⟩,⟨Z1371,Z5524,Z1371,Z1371⟩,⟨Z2217,Z6380,Z2217,Z2217⟩,⟨Z3119,Z7088,Z3119,Z3119⟩⟩,⟨⟨(R Z773 u75 75),Z4902,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1547 96),Z5735,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2385 112),(R (R Z6702 u59 59) u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3339,(R (R (R Z7330 u59 59) u75 75) u123 123),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z189,Z3574,Z7498,Z189⟩,⟨Z1038,Z5200,Z1038,Z1038⟩,⟨(R Z1815 u97 97),Z6004,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2670,Z6865,Z2670,Z2670⟩⟩,⟨⟨Z363,Z3800,(R (R Z7716 u59 59) u123 123),Z363⟩,⟨(R u96 Z1242 96),Z5353,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),(R Z6250 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2927 113),Z6986,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z628,Z4533,Z628,Z628⟩,⟨(R u32 Z1419 32),Z5569,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2261 48),Z6428,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3155 u117 117),Z7124,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z894,Z4996,Z894,Z894⟩,⟨(R u32 Z1579 32),Z5773,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2411 48),Z6728,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3393,(R Z7379 u75 75),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3633,Z7546,(R Z270 u2 2)⟩,⟨(R u85 Z1124 85),Z5236,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1864,Z6046,Z1864,Z1864⟩,⟨(R u118 Z2776 118),Z6890,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3860,Z7781,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1299,Z5380,Z1299,Z1299⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6292 u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2979,(R (R Z7025 u59 59) u123 123),Z2979,Z2979⟩⟩,⟨⟨(R Z668 u69 69),Z4756,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1457 96),Z5649,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2311,Z6524,Z2311,Z2311⟩,⟨Z3226,(R (R Z7161 u59 59) u123 123),Z3226,Z3226⟩⟩,⟨⟨Z936,Z5066,Z936,Z936⟩,⟨(R u32 Z1629 32),Z5823,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2466 48),(R Z6765 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3445,Z7402,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3501,(R (R Z7442 u59 59) u123 123),(R u65 Z126 65)⟩,⟨Z990,Z5137,Z990,Z990⟩,⟨(R u96 Z1656 96),Z5867,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2506 113),Z6797,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z310,Z3684,Z7601,Z310⟩,⟨(R u85 Z1175 85),Z5272,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u118 (R u101 Z1960 101) 118),(R Z6106 u75 75),(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨(R Z2810 u51 51),Z6933,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u74 Z508 74),Z3973,Z7839,(R u74 Z508 74)⟩,⟨(R u74 Z1341 74),Z5440,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u74 Z2166 74),(R (R Z6342 u59 59) u123 123),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3099 u123 123),Z7069,(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩,⟨⟨Z738,Z4839,Z738,Z738⟩,⟨Z1519,Z5703,Z1519,Z1519⟩,⟨(R u48 Z2351 48),(R (R Z6646 u59 59) u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3320,(R Z7311 u75 75),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z175,Z3540,Z7478,Z175⟩,⟨Z1022,Z5184,Z1022,Z1022⟩,⟨Z1796,Z5960,Z1796,Z1796⟩,⟨(R Z2626 u123 123),Z6833,(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨Z346,Z3762,(R (R Z7630 u59 59) u123 123),Z346⟩,⟨(R u32 Z1212 32),Z5311,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u101 Z2017 101),(R (R Z6161 u59 59) u123 123),(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨(R Z2839 u117 117),(R (R Z6957 u59 59) u123 123),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z590,Z4237,Z590,Z590⟩,⟨(R Z1385 u59 59),Z5531,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R (R Z2238 u75 75) u123 123),Z6392,(R (R Z2238 u75 75) u123 123),(R (R Z2238 u75 75) u123 123)⟩,⟨(R Z3127 u57 57),(R (R Z7093 u59 59) u123 123),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4910,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1557 96),Z5742,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2389 112),(R (R Z6710 u59 59) u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3357,(R Z7347 u75 75),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3589,Z7515,(R u1 Z195 1)⟩,⟨(R u85 Z1070 85),Z5207,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u34 Z1820 34),Z6018,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2674,Z6870,Z2674,Z2674⟩⟩,⟨⟨Z375,Z3823,(R (R Z7721 u59 59) u123 123),Z375⟩,⟨Z1254,Z5360,Z1254,Z1254⟩,⟨(R u112 Z2061 112),(R Z6270 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2939 113),Z7002,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z639 u9 9),Z4629,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1426 32),Z5576,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2275 112),Z6440,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3164,Z7138,Z3164,Z3164⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5020,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1599 96),Z5777,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2431 112),Z6733,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3399,(R Z7384 u75 75),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z288,Z3641,Z7553,Z288⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5247,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R Z1868 u98 98),Z6060,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u118 Z2780 118),Z6897,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u74 Z486 74),Z3864,Z7786,(R u74 Z486 74)⟩,⟨(R Z1305 u81 81),Z5399,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2112,Z6298,Z2112,Z2112⟩,⟨Z2988,Z7033,Z2988,Z2988⟩⟩,⟨⟨Z679,Z4770,Z679,Z679⟩,⟨Z1485,Z5661,Z1485,Z1485⟩,⟨(R u101 Z2326 101),Z6532,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R Z3259 u123 123),Z7169,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5070,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u32 Z1636 32),Z5832,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2472 112),(R Z6775 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3451,Z7408,Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39979 ok39979)
