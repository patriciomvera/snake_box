import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33200 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 756694357796782104) (lf 1204363) (lf 1204363)) (node (lf 3288702993) (lf 9298077833243826683932) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 1062926485121482764) (lf 1712209) (lf 1712209)) (node (lf 139104933028021) (lf 115454224252964) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 113810124972175) (lf 774711505823563816) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639145) (lf 74775447896072) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215151126) (lf 1098960780235292692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153060609204256956) (lf 115454224252970) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 84628054252200188107194376) (lf 927841589735833654) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516129) (lf 945866977925742625) (lf 516129) (lf 516129)) (node (lf 138003407855771) (lf 1108000964973576212) (lf 138003407855771) (lf 138003407855771)) (node (lf 3457327) (lf 9076861042636729712710) (lf 3457327) (lf 3457327))) (node (node (lf 7010483411371519295630) (lf 131952335110256) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 119310502109321) (lf 1098953083654029320) (lf 119310502109321) (lf 119310502109321)) (node (lf 16711753897) (lf 882790193923653658) (lf 16711753897) (lf 16711753897)) (lf 3424615))) (node (node (node (lf 1122313) (lf 981874339165716504) (lf 1122313) (lf 1122313)) (node (lf 168229171789875) (lf 7895981169550786134046) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948557) (lf 9076897039547911536652) (lf 16174948557) (lf 16174948557)) (node (lf 136905775308983) (lf 1107994367903711268) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 79724190736521) (lf 810742501865848876) (lf 79724190736521) (lf 79724190736521)) (node (lf 94905178124558541550665754) (lf 17247272980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804653068439) (lf 115454224138260) (lf 135804653068439) (lf 135804653068439)) (node (lf 3350935) (lf 1107996566926999594) (lf 3350935) (lf 3350935))) (node (node (lf 1270064576834289691) (lf 963872585778118714) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1515681) (lf 7305550239107557474312) (lf 1515681) (lf 1515681)) (node (lf 8389369885) (lf 82466727821334) (lf 8389369885) (lf 8389369885)) (lf 3473729)) (node (node (lf 3557105701) (lf 7379409277394614468624) (lf 3557105701) (lf 3557105701)) (node (lf 8634058123378647646346) (lf 8707754990291166740488) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1639378441600868396) (lf 909811792090578970) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3408249))) (node (node (node (lf 10403045515) (lf 918823944650850332) (lf 10403045515) (lf 10403045515)) (node (lf 1499191) (lf 7379535385880762466334) (lf 1499191) (lf 1499191)) (node (lf 8929206032956583854226) (lf 693632410759413774) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16711884985) (lf 135247849406502) (lf 16711884985) (lf 16711884985))) (node (node (lf 115459056910483) (lf 837765199141748782) (lf 115459056910483) (lf 115459056910483)) (node (lf 4094009373) (lf 10804838436) (lf 4094009373) (lf 4094009373)) (node (lf 8120901705) (lf 107756703268884) (lf 8120901705) (lf 8120901705)) (node (lf 3408153) (lf 1098987168514752562) (lf 3408153) (lf 3408153))) (node (node (lf 8043492070650799079562) (lf 927853684363739212) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 954875284611965122) (lf 675614713715015688) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967038111) (lf 1125982378402299926) (lf 14967038111) (lf 14967038111)) (lf 3457357)) (node (node (lf 163830319906859) (lf 6198817661073102192664) (lf 163830319906859) (lf 163830319906859)) (node (lf 130305886871693) (lf 891789696731086860) (lf 130305886871693) (lf 130305886871693)) (node (lf 16108044462) (lf 7748524308352129875994) (lf 16108044462) (lf 16108044462)) (lf 3359103))) (node (node (node (lf 774704907479523466) (lf 819744752982736926) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1107989974287310998) (lf 9297969755648862617644) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1098997070630109380) (lf 882783596854001678) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1130536563082215610) (lf 1098987168514752550) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1252047979033116695) (lf 927840490224205876) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228341791) (lf 141300398063654) (lf 4228341791) (lf 4228341791)) (node (lf 67626206978131) (lf 909834881834975252) (lf 67626206978131) (lf 67626206978131)) (node (lf 3408159) (lf 7748542345840383574084) (lf 3408159) (lf 3408159))) (node (node (lf 17044242358287) (lf 1080980469741125716) (lf 17044242358287) (lf 17044242358287)) (node (lf 40136939708425) (lf 74769341120520) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777873) (lf 9002893895968383074326) (lf 1777873) (lf 1777873)) (lf 3359063)) (node (node (lf 129754989961356) (lf 6862900449926877265948) (lf 129754989961356) (lf 129754989961356)) (node (lf 14027448523) (lf 891789696731217932) (lf 14027448523) (lf 14027448523)) (node (lf 16577896691) (lf 129749620146212) (lf 16577896691) (lf 16577896691)) (lf 819744752043212816)))) (node (node (node (node (lf 1597587) (lf 878297595049787416) (lf 1597587) (lf 1597587)) (node (lf 11879702701) (lf 7379454321087469649950) (lf 11879702701) (lf 11879702701)) (node (lf 5436465169) (lf 1098955282677383180) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982863540) (lf 137447141163044) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 783713206245908618) (lf 837761900606865448) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416622745) (lf 675616918576742412) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748119) (lf 84665214124052) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093889002893577273406) (lf 891820483057057834) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 828750302635278472) (lf 963870386754863158) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 466977) (lf 630578715964833800) (lf 466977) (lf 466977)) (node (lf 1126021967331868826) (lf 1108019656671526932) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227955) (lf 9076743951245441122378) (lf 3227955) (lf 3227955))) (node (node (lf 8191210140627843072142) (lf 5756068777307456864272) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7969930299079227113608) (lf 1107960283043020808) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16644636840) (lf 1107970178647621658) (lf 16644636840) (lf 16644636840)) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 1134996726496591896) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538661834789) (lf 6641611579735509680158) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948497) (lf 882783596853755918) (lf 16174948497) (lf 16174948497)) (node (lf 135805928128694) (lf 1126010965704917028) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 114908697059465) (lf 837764099630121004) (lf 114908697059465) (lf 114908697059465)) (node (lf 104466222637210) (lf 115454224113684) (lf 104466222637210) (lf 104466222637210)) (node (lf 9076798002144061571222) (lf 137447141048340) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3547567) (lf 1126015363751493674) (lf 3547567) (lf 3547567))) (node (node (lf 120407194837147) (lf 1116994973108994106) (lf 120407194837147) (lf 120407194837147)) (node (lf 9445588753034933305504) (lf 74769206771720) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 945838390623109142) (lf 8523604059) (lf 8523604059)) (lf 3178821)) (node (node (lf 3154452519) (lf 8043492064049366286352) (lf 3154452519) (lf 3154452519)) (node (lf 51132458688581) (lf 9076707886164538376200) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104396091597) (lf 882790193923768346) (lf 139104396091597) (lf 139104396091597)) (lf 3506553))) (node (node (node (lf 1946296333) (lf 981874339434151964) (lf 1946296333) (lf 1946296333)) (node (lf 65424767508519) (lf 6641602578033813061672) (lf 65424767508519) (lf 65424767508519)) (node (lf 51132995624981) (lf 9076491716680959082510) (lf 51132995624981) (lf 51132995624981)) (node (lf 69827377979451) (lf 115454224252966) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 46732801155093) (lf 954858789453594670) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107373) (lf 107762944606244) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 129749620178964) (lf 14564384981) (lf 14564384981)) (node (lf 3522841) (lf 1107996566926999602) (lf 3522841) (lf 3522841))) (node (node (lf 15944730714125) (lf 981896879892283468) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 7453160220494521352200) (lf 1630279) (lf 1630279)) (node (lf 778321) (lf 909809593067323414) (lf 778321) (lf 778321)) (lf 3408207)) (node (node (lf 26941055131685) (lf 6862900447727854010392) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 675616912469835788) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 9076707896060143026202) (lf 1974385) (lf 1974385)) (lf 3473791))) (node (node (node (lf 918828892453732493) (lf 900827138461597726) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1515577) (lf 8043618184630142189620) (lf 1515577) (lf 1515577)) (node (lf 134154915848388) (lf 9076689875064563744782) (lf 134154915848388) (lf 134154915848388)) (node (lf 114852675792889672658419772) (lf 1098989367538040870) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 118208171548823) (lf 981883685752750132) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341879) (lf 141301337702438) (lf 8523341879) (lf 8523341879)) (node (lf 67626072694811) (lf 1107993268392067092) (lf 67626072694811) (lf 67626072694811)) (node (lf 3522847) (lf 8707809066472044118084) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614550798358) (lf 1135023665269669972) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12101460473106039095304) (lf 891787497707962376) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1925283) (lf 7748542320551616135190) (lf 1925283) (lf 1925283)) (lf 3359067)) (node (node (lf 34637770743847) (lf 7822131141761518780444) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027448463) (lf 1107962482066227212) (lf 14027448463) (lf 14027448463)) (node (lf 16577880275) (lf 3355787300) (lf 16577880275) (lf 16577880275)) (lf 927831143100301328)))) (node (node (node (node (lf 303113) (lf 878304192119652376) (lf 303113) (lf 303113)) (node (lf 11879686313) (lf 9297915704756752678942) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 7453367388276404027404) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511255) (lf 1062957271447273508) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1187857) (lf 954870334661230632) (lf 1187857) (lf 1187857)) (node (lf 16711622809) (lf 891789696731193356) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 909811792090447892) (lf 122609976631495) (lf 122609976631495)) (node (lf 1056889) (lf 1126007667169984554) (lf 1056889) (lf 1056889))) (node (node (lf 972878685320454280) (lf 1080963977066709046) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564861) (lf 7231754255613330292744) (lf 1564861) (lf 1564861)) (node (lf 6241869901) (lf 693636808805924886) (lf 6241869901) (lf 6241869901)) (node (lf 3424565) (lf 9003074072938827055186) (lf 3424565) (lf 3424565))) (node (node (lf 270361) (lf 6862873421732043227152) (lf 270361) (lf 270361)) (node (lf 181424653697099) (lf 909801896485994504) (lf 181424653697099) (lf 181424653697099)) (node (lf 2056427) (lf 891797393312628762) (lf 2056427) (lf 2056427)) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 878288799225069596) (lf 110512261243017) (lf 110512261243017)) (node (lf 64324987412517) (lf 9297942726354516951070) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823505580115) (lf 5682272792713718054926) (lf 185823505580115) (lf 185823505580115)) (node (lf 13872528070710125068344) (lf 1099008059235991588) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 114910844559501) (lf 954857689941966892) (lf 114910844559501) (lf 114910844559501)) (node (lf 1548349) (lf 891795194289332246) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 108856349081620) (lf 1777753) (lf 1777753)) (node (lf 3408145) (lf 909834881834975282) (lf 3408145) (lf 3408145))) (node (node (lf 120407060603019) (lf 918844288233209928) (lf 120407060603019) (lf 120407060603019)) (node (lf 1728707) (lf 891787497707831304) (lf 1728707) (lf 1728707)) (node (lf 6376054815) (lf 82466727837718) (lf 6376054815) (lf 6376054815)) (lf 3490121)) (node (node (lf 26940786663461) (lf 6346382606463792283672) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114947140) (lf 639588115316588556) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135039063399416012) (lf 1062934181702942746) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3244411))) (node (node (node (lf 42334217805837) (lf 89620667678748) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258007) (lf 7379508371979579588652) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135043605) (lf 882783596853886990) (lf 64327135043605) (lf 64327135043605)) (node (lf 1702429936633724986) (lf 891820483057057830) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 5704687637) (lf 1080959579020197934) (lf 5704687637) (lf 5704687637)) (node (lf 12685058205) (lf 111061479538724) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 107756703334420) (lf 14564368585) (lf 14564368585)) (node (lf 3326235) (lf 1099008059235991602) (lf 3326235) (lf 3326235))) (node (node (lf 85837127663781805736280076) (lf 112161125810252) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5839118407) (lf 693629111821877256) (lf 5839118407) (lf 5839118407)) (node (lf 761889) (lf 909809593067388950) (lf 761889) (lf 761889)) (lf 3195219)) (node (node (lf 59926403964941) (lf 6715425574329711493144) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062962225558880396) (lf 693631311247785996) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657395039200477232) (lf 9224434971037418749978) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 878285499884830736))) (node (node (node (lf 43433863553039) (lf 954870333990141982) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639543) (lf 9150548929844295155764) (lf 8120639543) (lf 8120639543)) (node (lf 52232641470535) (lf 9076743918260092289038) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105067245805) (lf 1126015363751493670) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 819742003801809042) (lf 1116999922052169780) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819325111) (lf 135247849472033) (lf 12819325111) (lf 12819325111)) (node (lf 122610245066955) (lf 1062958370958917652) (lf 122610245066955) (lf 122610245066955)) (node (lf 3506473) (lf 9003074065242245660740) (lf 3506473) (lf 3506473))) (node (node (lf 105014032031895) (lf 981902379597906006) (lf 105014032031895) (lf 105014032031895)) (node (lf 13490512069) (lf 1125974681820889096) (lf 13490512069) (lf 13490512069)) (node (lf 133056612024482) (lf 9076743922658138800150) (lf 133056612024482) (lf 133056612024482)) (lf 3318163)) (node (node (lf 12819226767) (lf 9297870667660967264284) (lf 12819226767) (lf 12819226767)) (node (lf 14966972619) (lf 891789696731234316) (lf 14966972619) (lf 14966972619)) (node (lf 68727597867061) (lf 115454224187428) (lf 68727597867061) (lf 68727597867061)) (lf 981874338628845584)))) (node (node (node (node (lf 565261) (lf 927831143637172248) (lf 565261) (lf 565261)) (node (lf 16174686377) (lf 7379472335485979164702) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 9076689873965052117004) (lf 14027448521) (lf 14027448521)) (node (lf 8523800631) (lf 909835981346619428) (lf 8523800631) (lf 8523800631))) (node (node (lf 82209907356971112272592904) (lf 1116985077504344104) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 32439015923739) (lf 891790796242821134) (lf 32439015923739) (lf 32439015923739)) (node (lf 118211661586583) (lf 3355738132) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105585) (lf 1098987168514752554) (lf 2105585) (lf 2105585))) (node (node (lf 50031738724379) (lf 900822190994817082) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548473) (lf 5682236760618164142088) (lf 1548473) (lf 1548473)) (node (lf 8389369941) (lf 7748326147769501958166) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 9224480056511715786868) (lf 3350935) (lf 3350935))) (node (node (lf 1319065) (lf 6346391609265000529936) (lf 1319065) (lf 1319065)) (node (lf 129207314784459) (lf 1125974681821003784) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930637) (lf 1107970178647638042) (lf 68727060930637) (lf 68727060930637)) (lf 3277173))) (node (node (node (lf 109962438312073) (lf 810737553593761820) (lf 109962438312073) (lf 109962438312073)) (node (lf 12617973941) (lf 7600869293167915466782) (lf 12617973941) (lf 12617973941)) (node (lf 120410819158163) (lf 7231799294908138962958) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130745) (lf 1126035154961088548) (lf 16712130745) (lf 16712130745))) (node (node (lf 7674638256168252833928) (lf 1135001675037114412) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107771) (lf 84664811528218) (lf 8389107771) (lf 8389107771)) (node (lf 5973401625) (lf 134148203528212) (lf 5973401625) (lf 5973401625)) (node (lf 3522833) (lf 1126007667169984562) (lf 3522833) (lf 3522833))) (node (node (lf 102815008776331) (lf 1080973872671359048) (lf 102815008776331) (lf 102815008776331)) (node (lf 5704851525) (lf 1125974681820758024) (lf 5704851525) (lf 5704851525)) (node (lf 14967070935) (lf 945838390623125526) (lf 14967070935) (lf 14967070935)) (lf 3293515)) (node (node (lf 11879653513) (lf 7526974227183351070744) (lf 11879653513) (lf 11879653513)) (node (lf 130306155323595) (lf 76968364245004) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135039063399170220) (lf 7748515301152875118618) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3391869))) (node (node (node (lf 95118293082253) (lf 878296495940796446) (lf 95118293082253) (lf 95118293082253)) (node (lf 135802102669463) (lf 7896017206044386557996) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307530437) (lf 909805195020779534) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135045111048913114) (lf 1107993268392067110) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 47832447000599) (lf 819754099167117364) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091037) (lf 135250735710244) (lf 16980091037) (lf 16980091037)) (node (lf 14564270233) (lf 134148203626516) (lf 14564270233) (lf 14564270233)) (node (lf 3473693) (lf 1126035154961088562) (lf 3473693) (lf 3473693))) (node (node (lf 103364831715482) (lf 1117005968225271886) (lf 103364831715482) (lf 103364831715482)) (node (lf 117661167575234) (lf 7305604282303086018568) (lf 117661167575234) (lf 117661167575234)) (node (lf 1827033) (lf 1107967979624480790) (lf 1827033) (lf 1827033)) (lf 3342675)) (node (node (lf 130304812884109) (lf 6198817663272125448220) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322848423588720623686) (lf 76968364376076) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16175177905) (lf 107756703236132) (lf 16175177905) (lf 16175177905)) (lf 756694357259911184))) (node (node (node (lf 87420906365067) (lf 1116982328389730334) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825541145) (lf 837769594705231926) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907527) (lf 82466727706644) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153060609606975724) (lf 1126035154961088550) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1253401) (lf 107214464335924) (lf 1253401) (lf 1253401)) (node (lf 12819292319) (lf 1098986069003108385) (lf 12819292319) (lf 12819292319)) (node (lf 122610245001371) (lf 1107996566926999572) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260715) (lf 9076707920249398837318) (lf 3260715) (lf 3260715))) (node (node (lf 122608365592731) (lf 117658683949142) (lf 122608365592731) (lf 122608365592731)) (node (lf 13490512009) (lf 891787497707978760) (lf 13490512009) (lf 13490512009)) (node (lf 196820500791334) (lf 9224480004834669281302) (lf 196820500791334) (lf 196820500791334)) (lf 3473761)) (node (node (lf 3288719401) (lf 7896017197248293535772) (lf 3288719401) (lf 3288719401)) (node (lf 122609439662223) (lf 76969169731596) (lf 122609439662223) (lf 122609439662223)) (node (lf 1675407238955171892) (lf 137447141097508) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 734172511369134104))))) (node (node (node (node (node (lf 1335435) (lf 774708756306296856) (lf 1335435) (lf 1335435)) (node (lf 3288670225) (lf 9298113862040845713436) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 1125976880844193804) (lf 5436465229) (lf 5436465229)) (node (lf 136905641074869) (lf 129749620244516) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113811198713999) (lf 783718705078321192) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639129) (lf 88519813136392) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215052822) (lf 1107967979624251412) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827243728991) (lf 129749620244522) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 101715094462601) (lf 927848737836482614) (lf 101715094462601) (lf 101715094462601)) (node (lf 1056831) (lf 1062960569982205985) (lf 1056831) (lf 1056831)) (node (lf 138003407790235) (lf 1126015363751493652) (lf 138003407790235) (lf 138003407790235)) (node (lf 3522863) (lf 9076897071433748742214) (lf 3522863) (lf 3522863))) (node (node (lf 8191075032088930599054) (lf 1135043456478969976) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13490495625) (lf 1107960283042988040) (lf 13490495625) (lf 13490495625)) (node (lf 16644964552) (lf 891797393312612378) (lf 16644964552) (lf 16644964552)) (lf 3178861))) (node (node (node (lf 22541666230281) (lf 981891931351760920) (lf 22541666230281) (lf 22541666230281)) (node (lf 168229171806259) (lf 8043555122140730982430) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027432081) (lf 78067741655054) (lf 14027432081) (lf 14027432081)) (node (lf 136356019716310) (lf 1126008766681628708) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 97316511015053) (lf 878300894926897196) (lf 97316511015053) (lf 97316511015053)) (node (lf 94905178124558541550600218) (lf 2818842644) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804116066455) (lf 129749620129812) (lf 135804116066455) (lf 135804116066455)) (node (lf 3449251) (lf 1126010965704917034) (lf 3449251) (lf 3449251))) (node (node (lf 87421711769747) (lf 981886984287633466) (lf 87421711769747) (lf 87421711769747)) (node (lf 2105529) (lf 7748272096877392019464) (lf 2105529) (lf 2105529)) (node (lf 1826911) (lf 882787994900398102) (lf 1826911) (lf 1826911)) (lf 3506497)) (node (node (lf 3557138469) (lf 7526983229984559317008) (lf 3557138469) (lf 3557138469)) (node (lf 8634058124478159274122) (lf 9076689871766028861448) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639371844329504812) (lf 945840589646413850) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3424633))) (node (node (node (lf 13624270987) (lf 927831143905607708) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 7527109338470707314718) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929206034056095482002) (lf 7305604285601620901902) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445854497302812229816) (lf 107756703334438) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 29139004497941) (lf 900815593925050414) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107757) (lf 17247289380) (lf 8389107757) (lf 8389107757)) (node (lf 5973286937) (lf 108856349114388) (lf 5973286937) (lf 5973286937)) (node (lf 3424537) (lf 1107994367903711282) (lf 3424537) (lf 3424537))) (node (node (lf 8043618171440365453450) (lf 954875282128011340) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 112163609419970) (lf 675614714251886600) (lf 112163609419970) (lf 112163609419970)) (node (lf 14966972575) (lf 82466727870486) (lf 14966972575) (lf 14966972575)) (lf 3490125)) (node (node (lf 163831125213227) (lf 6346391613663047041048) (lf 163831125213227) (lf 163831125213227)) (node (lf 130306155323589) (lf 1062926485121302540) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957100495022) (lf 8707755000186771390490) (lf 131957100495022) (lf 131957100495022)) (lf 3383707))) (node (node (node (lf 918820095555379338) (lf 837759151492251678) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135252279746710) (lf 810742499382820908) (lf 135252279746710) (lf 135252279746710)) (node (lf 118761551708356) (lf 891790796242960398) (lf 118761551708356) (lf 118761551708356)) (node (lf 2072701) (lf 1107994367903711270) (lf 2072701) (lf 2072701))) (node (node (lf 87421443301523) (lf 954862087988478004) (lf 87421443301523) (lf 87421443301523)) (node (lf 8523341883) (lf 108856349081633) (lf 8523341883) (lf 8523341883)) (node (lf 67626206978123) (lf 945863679390810132) (lf 67626206978123) (lf 67626206978123)) (node (lf 3440927) (lf 9002920942854914785348) (lf 3440927) (lf 3440927))) (node (node (lf 52228882915351) (lf 1080980471888609364) (lf 52228882915351) (lf 52228882915351)) (node (lf 44535120453641) (lf 74769609555976) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153043564894748832) (lf 9076680872263355498518) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3424599)) (node (node (lf 1433647) (lf 7379409283991684235292) (lf 1433647) (lf 1433647)) (node (lf 114912858300559) (lf 909804095509135372) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846332147) (lf 134148203528228) (lf 16846332147) (lf 16846332147)) (lf 837759150552727568)))) (node (node (node (node (lf 106663500726410) (lf 810737553325326360) (lf 106663500726410) (lf 106663500726410)) (node (lf 11879702697) (lf 7600815249972386922526) (lf 11879702697) (lf 11879702697)) (node (lf 5436448841) (lf 1107962482066341900) (lf 5436448841) (lf 5436448841)) (node (lf 1117027414004367540) (lf 891820483057057828) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 927828394321764490) (lf 900812295390167080) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16711622837) (lf 76968230133772) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415303) (lf 84665750994964) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093889002893308837950) (lf 909834881834975274) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 972865490711134344) (lf 963877534855512118) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 401441) (lf 630578717038575624) (lf 401441) (lf 401441)) (node (lf 1126021967331803290) (lf 1126034055449444372) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277107) (lf 9076861044835752968266) (lf 3277107) (lf 3277107))) (node (node (lf 1318945) (lf 5829855753602429288464) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 1125974681820938248) (lf 1663051) (lf 1663051)) (node (lf 1941739) (lf 1125984577425539098) (lf 1941739) (lf 1941739)) (lf 3375473))) (node (node (node (lf 92919001391241) (lf 1135014318682636312) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538661834773) (lf 7379481342685233922078) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728595) (lf 891790796242714638) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 1098993765584617508) (lf 2039929) (lf 2039929))) (node (node (lf 114910844559503) (lf 900814494413422636) (lf 114910844559503) (lf 114910844559503)) (node (lf 137451705696443) (lf 134148203487252) (lf 137451705696443) (lf 137451705696443)) (node (lf 9076770979996205891734) (lf 2818883604) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3383707) (lf 1126029657402867754) (lf 3383707) (lf 3383707))) (node (node (lf 102814874558611) (lf 1135009371618508858) (lf 102814874558611) (lf 102814874558611)) (node (lf 1614019) (lf 74769340989448) (lf 1614019) (lf 1614019)) (node (lf 6376087583) (lf 1098960780235407382) (lf 6376087583) (lf 6376087583)) (lf 3227973)) (node (node (lf 3691323431) (lf 9297870661063897497616) (lf 3691323431) (lf 3691323431)) (node (lf 59928551710789) (lf 9076897037348888281096) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091565) (lf 891797393312727066) (lf 139104396091565) (lf 139104396091565)) (lf 3539321))) (node (node (node (lf 24740957921293) (lf 1080953531236483100) (lf 24740957921293) (lf 24740957921293)) (node (lf 34638307680295) (lf 6641611587432091074604) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135158341) (lf 9224065669270903930894) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727731871803) (lf 134148203626534) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 3557007381) (lf 954870335063883822) (lf 3557007381) (lf 3557007381)) (node (lf 12685107357) (lf 141300398063652) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 134148203560980) (lf 14564384969) (lf 14564384969)) (node (lf 3244315) (lf 1126010965704917042) (lf 3244315) (lf 3244315))) (node (node (lf 85835946946058649289785356) (lf 1080976071694614604) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 47834058006599) (lf 9002686722688942260232) (lf 47834058006599) (lf 47834058006599)) (node (lf 778273) (lf 1107967979624415254) (lf 778273) (lf 778273)) (lf 3440975)) (node (node (lf 33538124898341) (lf 9297870665461944008728) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062963875027697860) (lf 7305586270103599759372) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1657395039200706640) (lf 9224281848650087874586) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 3506559))) (node (node (node (lf 1171471) (lf 918823944785068062) (lf 1171471) (lf 1171471)) (node (lf 3825655861) (lf 9297996781644673400884) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 7748542316153569624078) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 1126010965704917030) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 118209782161559) (lf 981891933230809140) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243487) (lf 107756703334433) (lf 4228243487) (lf 4228243487)) (node (lf 67626072629275) (lf 1126007667169984532) (lf 67626072629275) (lf 67626072629275)) (node (lf 3260709) (lf 9002956971651933814852) (lf 3260709) (lf 3260709))) (node (node (lf 86441664369572614550798350) (lf 1135023667417153620) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12101460473106039078920) (lf 909801896485879816) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1990851) (lf 9076707893861119770646) (lf 1990851) (lf 1990851)) (lf 3391835)) (node (node (lf 25841409253391) (lf 7895918118056491204636) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609439695047) (lf 1125976880844144652) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846315731) (lf 107756703268900) (lf 16846315731) (lf 16846315731)) (lf 954852740864573456)))) (node (node (node (node (lf 565257) (lf 900809545872900120) (lf 565257) (lf 565257)) (node (lf 11879686289) (lf 6420241643651337650206) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 9076680866765797359628) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511223) (lf 1098986069003108388) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 26939175854093) (lf 963862690173468712) (lf 26939175854093) (lf 26939175854093)) (node (lf 9150418326558640242840) (lf 1062926485121409036) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804653068499) (lf 1125984577425457172) (lf 135804653068499) (lf 135804653068499)) (node (lf 1056881) (lf 909835981346619434) (lf 1056881) (lf 1056881))) (node (node (lf 1269787) (lf 1116992774085738550) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 8707493781512778776584) (lf 1564857) (lf 1564857)) (node (lf 8389369947) (lf 7231817313704694988822) (lf 8389369947) (lf 8389369947)) (node (lf 3359031) (lf 9076897078030818508882) (lf 3359031) (lf 3359031))) (node (node (lf 270353) (lf 5829873768000938803216) (lf 270353) (lf 270353)) (node (lf 181425459003467) (lf 945830694041829384) (lf 181425459003467) (lf 181425459003467)) (node (lf 1925323) (lf 909811792090546202) (lf 1925323) (lf 1925323)) (lf 3506545))) (node (node (node (lf 92369178460297) (lf 756694358065217564) (lf 92369178460297) (lf 92369178460297)) (node (lf 64324987412501) (lf 6715425577628246376478) (lf 64324987412501) (lf 64324987412501)) (node (lf 185823505596499) (lf 675618011981463566) (lf 185823505596499) (lf 185823505596499)) (node (lf 16712130805) (lf 1126029657402867748) (lf 16712130805) (lf 16712130805))) (node (node (lf 7674566190327676371080) (lf 963864889196724268) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094124085) (lf 909809593067249686) (lf 4094124085) (lf 4094124085)) (node (lf 5973401685) (lf 111055640772628) (lf 5973401685) (lf 5973401685)) (node (lf 3440913) (lf 945863679390810162) (lf 3440913) (lf 3440913))) (node (node (lf 120409073885339) (lf 954873083104755784) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 945830694041583624) (lf 1613893) (lf 1613893)) (node (lf 8523604047) (lf 882787994900414486) (lf 8523604047) (lf 8523604047)) (lf 3539273)) (node (node (lf 22542605918217) (lf 6420169582758764707864) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344237589254090412032012) (lf 639588115719241740) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135039063399415980) (lf 1098962979258777626) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3277179))) (node (node (node (lf 86321394720907) (lf 756694358199435294) (lf 86321394720907) (lf 86321394720907)) (node (lf 65425170161703) (lf 7527082324569524437036) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762089264516544363790356) (lf 891790796242845710) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139105067229403) (lf 909834881834975270) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1237015) (lf 1116988376039227438) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 129749620129825) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 108856349179924) (lf 16711885013) (lf 16711885013)) (node (lf 3375389) (lf 1108015258624950322) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736230924) (lf 963883580894396494) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118211393167559) (lf 693629111956094984) (lf 118211393167559) (lf 118211393167559)) (node (lf 729121) (lf 945838390623223830) (lf 729121) (lf 729121)) (lf 3227987)) (node (node (lf 59926403915789) (lf 7896017195049270280216) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963875027648652) (lf 693631311784656908) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13577380161132188794928) (lf 9224480007033692536858) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 734172510832263184))) (node (node (node (lf 43433863667727) (lf 963859941058854942) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639465) (lf 9298122882434240004148) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003847) (lf 9224317870850037137422) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067245757) (lf 1108015258624950310) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 963857191877664914) (lf 1135006073083625524) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819325103) (lf 891820483057057825) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356819) (lf 1098987168514752532) (lf 138003676356819) (lf 138003676356819)) (node (lf 3522857) (lf 9224480030123436720196) (lf 3522857) (lf 3522857))) (node (node (lf 122606218076311) (lf 1080981569252753494) (lf 122606218076311) (lf 122606218076311)) (node (lf 14027399367) (lf 74769609572360) (lf 14027399367) (lf 14027399367)) (node (lf 974919) (lf 9224317875248083648534) (lf 974919) (lf 974919)) (lf 3375457)) (node (node (lf 104465417232526) (lf 711654511487467548) (lf 104465417232526) (lf 104465417232526)) (node (lf 122609439694991) (lf 945832893064986636) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528305913909) (lf 129749620178980) (lf 66528305913909) (lf 66528305913909)) (lf 1080953530431176720)))) (node (node (node (node (lf 303125) (lf 927848735823216664) (lf 303125) (lf 303125)) (node (lf 16174686353) (lf 7527046288075924013086) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 9224263826554996965388) (lf 16174948559) (lf 16174948559)) (node (lf 69826975031351) (lf 945864778902454308) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 82209907429036952849072140) (lf 1134999476013858856) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67623924949035) (lf 909805195020738574) (lf 67623924949035) (lf 67623924949035)) (node (lf 135804116164759) (lf 107756703219732) (lf 135804116164759) (lf 135804116164759)) (node (lf 3187075) (lf 1107994367903711274) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 918836589504331834) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548465) (lf 639585916293333000) (lf 1548465) (lf 1548465)) (node (lf 6241820701) (lf 9076491721079005593622) (lf 6241820701) (lf 6241820701)) (lf 3375425)) (node (node (lf 1319057) (lf 6420178585559972954128) (lf 1319057) (lf 1319057)) (node (lf 129207314800843) (lf 7305793433487435923464) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930605) (lf 1125984577425555482) (lf 68727060930605) (lf 68727060930605)) (lf 3309941))) (node (node (node (lf 9597722763) (lf 819744752848519196) (lf 9597722763) (lf 9597722763)) (node (lf 134153036562613) (lf 7896017198347805163550) (lf 134153036562613) (lf 134153036562613)) (node (lf 8929206034056162730178) (lf 7453160223793056235534) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114393) (lf 3355787302) (lf 16712114393) (lf 16712114393))) (node (node (lf 10403111059) (lf 94568939765804) (lf 10403111059) (lf 10403111059)) (node (lf 4094074925) (lf 882790198017556506) (lf 4094074925) (lf 4094074925)) (node (lf 5973385289) (lf 135247849373716) (lf 5973385289) (lf 5973385289)) (node (lf 3211543) (lf 909835981346619442) (lf 3211543) (lf 3211543))) (node (node (lf 120407194820747) (lf 1117002669690388552) (lf 120407194820747) (lf 120407194820747)) (node (lf 5704884293) (lf 5682272789415183171592) (lf 5704884293) (lf 5704884293)) (node (lf 14967070927) (lf 1062931982679588886) (lf 14967070927) (lf 14967070927)) (lf 3342667)) (node (node (lf 12416524425) (lf 7600761203478323494936) (lf 12416524425) (lf 12416524425)) (node (lf 114912724082829) (lf 76968632680460) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175161551) (lf 9076680874462378754074) (lf 16175161551) (lf 16175161551)) (lf 3416479))) (node (node (node (lf 112710479126669) (lf 783715955963707422) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802505322647) (lf 8043591158634331406380) (lf 135802505322647) (lf 135802505322647)) (node (lf 134704738771155) (lf 1107963581577871374) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135045111048913082) (lf 1126007667169984550) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 47832447049751) (lf 837768497676632116) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 137447141048353) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 135247849472020) (lf 16711884953) (lf 16711884953)) (node (lf 3490077) (lf 7748524331441874059332) (lf 3490077) (lf 3490077))) (node (node (lf 846764701413228684) (lf 1135020366734786638) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 117661570228418) (lf 7748326140072920563720) (lf 117661570228418) (lf 117661570228418)) (node (lf 1827025) (lf 7305793441184017317910) (lf 1827025) (lf 1827025)) (lf 3391829)) (node (node (lf 103365905588364) (lf 6346391615862070296604) (lf 103365905588364) (lf 103365905588364)) (node (lf 12322848423588720623630) (lf 76968632811532) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1974481) (lf 108856349081636) (lf 1974481) (lf 1974481)) (lf 774708755769425936))) (node (node (node (lf 96216999387275) (lf 1134996726899245086) (lf 96216999387275) (lf 96216999387275)) (node (lf 8120639529) (lf 9298113888429124780108) (lf 8120639529) (lf 8120639529)) (node (lf 65426780905495) (lf 882787994900283412) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345131196) (lf 107756703334442) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 13745439023113) (lf 837769597188259894) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226783) (lf 1107993268392067105) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356763) (lf 1126010965704917012) (lf 138003676356763) (lf 138003676356763)) (node (lf 3309867) (lf 9224281872839343685702) (lf 3309867) (lf 3309867))) (node (node (lf 122606218043535) (lf 119857707204698) (lf 122606218043535) (lf 122606218043535)) (node (lf 14027399365) (lf 909801896485896200) (lf 14027399365) (lf 14027399365)) (node (lf 16712081609) (lf 84664945770522) (lf 16712081609) (lf 16712081609)) (lf 3490145)) (node (node (lf 3288719377) (lf 8043591149838238384156) (lf 3288719377) (lf 3288719377)) (node (lf 13893165199) (lf 882782497342308364) (lf 13893165199) (lf 13893165199)) (node (lf 136905641320661) (lf 107756703334436) (lf 136905641320661) (lf 136905641320661)) (lf 878287699444989976))))) (node (node (node (node (node (lf 1597579) (lf 878296495538143256) (lf 1597579) (lf 1597579)) (node (lf 7583703081) (lf 6420223629252828135454) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 909804095509250060) (lf 5436465225) (lf 5436465225)) (node (lf 139104664330421) (lf 134148203626532) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 96217938911371) (lf 810740302842593320) (lf 96217938911371) (lf 96217938911371)) (node (lf 16711622839) (lf 1157532865501102088) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748167) (lf 84664811470868) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093889002893577470014) (lf 134148203626538) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 119307280507017) (lf 954863187500105782) (lf 119307280507017) (lf 119307280507017)) (node (lf 499745) (lf 1098993765584617505) (lf 499745) (lf 499745)) (node (lf 1126021967331868874) (lf 1099008059235991572) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162419) (lf 9224471024023693590598) (lf 3162419) (lf 3162419))) (node (node (lf 8191210140627843104918) (lf 136350381621368) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14027399305) (lf 1125974681820905480) (lf 14027399305) (lf 14027399305)) (node (lf 16644964520) (lf 909811792090529818) (lf 16644964520) (lf 16644964520)) (lf 3244397))) (node (node (node (lf 40133852274697) (lf 1080953530968047640) (lf 40133852274697) (lf 40133852274697)) (node (lf 1482805) (lf 8855211861385427648542) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 78067875872782) (lf 16174948553) (lf 16174948553)) (node (lf 136356019716278) (lf 945866977925742628) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 114908697059469) (lf 819749701120606252) (lf 114908697059469) (lf 114908697059469)) (node (lf 138001394393243) (lf 107756703195156) (lf 138001394393243) (lf 138001394393243)) (node (lf 9076798002144061571270) (lf 134148203511828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3482023) (lf 1098993765584617514) (lf 3482023) (lf 3482023))) (node (node (lf 87421711769739) (lf 981891933633462330) (lf 87421711769739) (lf 87421711769739)) (node (lf 1450145) (lf 9002650693891923230728) (lf 1450145) (lf 1450145)) (node (lf 6376087639) (lf 891795194289356822) (lf 6376087639) (lf 6376087639)) (lf 3522881)) (node (node (lf 1315079681447624741) (lf 7822131135164449013776) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1679437) (lf 9224263824355973709832) (lf 1679437) (lf 1679437)) (node (lf 1639378441399271468) (lf 1062934181702877210) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3449251))) (node (node (node (lf 13624369291) (lf 954852741669879836) (lf 13624369291) (lf 13624369291)) (node (lf 31339772796951) (lf 7822257243650597011486) (lf 31339772796951) (lf 31339772796951)) (node (lf 1744981) (lf 7453178238191565750286) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 108856349179942) (lf 2056315) (lf 2056315))) (node (node (lf 46731190542357) (lf 918829992434565166) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107741) (lf 2818867233) (lf 8389107741) (lf 8389107741)) (node (lf 8120901657) (lf 111055640805396) (lf 8120901657) (lf 8120901657)) (node (lf 3473689) (lf 1126008766681628722) (lf 3473689) (lf 3473689))) (node (node (lf 8043618172539877081226) (lf 954875284275494988) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 116561655931074) (lf 7231799291609604079624) (lf 116561655931074) (lf 116561655931074)) (node (lf 778333) (lf 882787994900447254) (lf 778333) (lf 778333)) (lf 3539277)) (node (node (lf 163831125229611) (lf 6420178589958019465240) (lf 163831125229611) (lf 163831125229611)) (node (lf 114912724033677) (lf 1098955282677137420) (lf 114912724033677) (lf 114912724033677)) (node (lf 16107815086) (lf 9076689881661633511450) (lf 16107815086) (lf 16107815086)) (lf 3408255))) (node (node (node (lf 918828891648401546) (lf 878304192522305566) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1107989974287310998) (lf 9298113870836938735660) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 134154915848402) (lf 1098956382189010958) (lf 134154915848402) (lf 134154915848402)) (node (lf 68727732084845) (lf 1126008766681628710) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 100615582834835) (lf 954870335466537012) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228309039) (lf 111055640772641) (lf 4228309039) (lf 4228309039)) (node (lf 67626072694859) (lf 1062957271447273492) (lf 67626072694859) (lf 67626072694859)) (node (lf 3473695) (lf 9076707919149887209540) (lf 3473695) (lf 3473695))) (node (node (lf 86440483642843358226989070) (lf 1117009266760155220) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 48933166964745) (lf 74770146426888) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990891) (lf 9076689879462610255894) (lf 1990891) (lf 1990891)) (lf 3473751)) (node (node (lf 26941189349415) (lf 7526983236581629083676) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027448519) (lf 1062926485121433612) (lf 14027448519) (lf 14027448519)) (node (lf 16443662547) (lf 135247849373732) (lf 16443662547) (lf 16443662547)) (lf 900809545336029200)))) (node (node (node (node (lf 106505) (lf 819744752580083736) (lf 106505) (lf 106505)) (node (lf 11879702673) (lf 7895963155152276619294) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 1125976880844259340) (lf 7583965261) (lf 7583965261)) (node (lf 1135041812513849524) (lf 909834881834975268) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 927837190414786698) (lf 918826693899681832) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416524441) (lf 88520081571852) (lf 12416524441) (lf 12416524441)) (node (lf 119311441649815) (lf 882790193923571732) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056895) (lf 945863679390810154) (lf 1056895) (lf 1056895))) (node (node (lf 972878685320454294) (lf 981884785264377910) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1056817) (lf 630578717172793352) (lf 1056817) (lf 1056817)) (node (lf 1126020317460381850) (lf 1126035154961088532) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3309875) (lf 9076897073632771997770) (lf 3309875) (lf 3309875))) (node (node (lf 270367) (lf 6346364587667236257808) (lf 270367) (lf 270367)) (node (lf 50033081294923) (lf 882780298319118344) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846266603) (lf 84665751093274) (lf 16846266603) (lf 16846266603)) (lf 3441009))) (node (node (node (lf 110511187435657) (lf 89620399243288) (lf 110511187435657) (lf 110511187435657)) (node (lf 64325524299827) (lf 7527055295275178770462) (lf 64325524299827) (lf 64325524299827)) (node (lf 50033618231379) (lf 909805195020632078) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950812216) (lf 1108000964973576228) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 97316510998665) (lf 918828892922937388) (lf 97316510998665) (lf 97316510998665)) (node (lf 137451571470490) (lf 882787994900373526) (lf 137451571470490) (lf 137451571470490)) (node (lf 9076798002144061472918) (lf 3355754516) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260687) (lf 1108019656671526954) (lf 3260687) (lf 3260687))) (node (node (lf 120407060603027) (lf 102265521160250) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630403) (lf 74770146295816) (lf 1630403) (lf 1630403)) (node (lf 6376054863) (lf 1107967979624366102) (lf 6376054863) (lf 6376054863)) (lf 3424585)) (node (node (lf 1324087980348211239) (lf 6641602564839673528336) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 51132458688525) (lf 9224470989938833129480) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507057627309) (lf 909811792090644506) (lf 132507057627309) (lf 132507057627309)) (lf 3187075))) (node (node (node (lf 42333143965709) (lf 1116982328255512604) (lf 42333143965709) (lf 42333143965709)) (node (lf 30239992635415) (lf 6715425585324827770924) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 78067876003854) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827243499579) (lf 135247849472038) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 5704491029) (lf 963865988708352046) (lf 5704491029) (lf 5704491029)) (node (lf 16980091067) (lf 108856349065249) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 135247849406484) (lf 16711885015) (lf 16711885015)) (node (lf 3277083) (lf 1108000964973576242) (lf 3277083) (lf 3277083))) (node (node (lf 85837127537679366701088780) (lf 1117004868713644108) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 5302198343) (lf 9076473698983914684424) (lf 5302198343) (lf 5302198343)) (node (lf 761945) (lf 1125982378402332694) (lf 761945) (lf 761945)) (lf 3457359)) (node (node (lf 24741897609229) (lf 6641602569237720039448) (lf 24741897609229) (lf 24741897609229)) (node (lf 936861435992506508) (lf 9076473701182937939980) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657395039200706608) (lf 9076743924857162055706) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 3539327))) (node (node (node (lf 25840603766799) (lf 927831144039825438) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655849) (lf 9298113875234985246772) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254355) (lf 9076707889463073259534) (lf 65426915254355) (lf 65426915254355)) (node (lf 114852675792889672121417788) (lf 1098993765584617510) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 100615985488019) (lf 1080962877555081268) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341871) (lf 108856349179937) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357961242) (lf 909835981346619412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260711) (lf 9076743947946906239044) (lf 3260711) (lf 3260711))) (node (node (lf 86441664369572614550765582) (lf 116559172321364) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 114912455614661) (lf 1098953083654012936) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990819) (lf 9224281846451064619030) (lf 1990819) (lf 1990819)) (lf 3440987)) (node (node (lf 11142112670088899641358) (lf 8855148809891132719132) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 13893198023) (lf 76969169698828) (lf 13893198023) (lf 13893198023)) (node (lf 2007157) (lf 108856349114404) (lf 2007157) (lf 2007157)) (lf 954870333050617872)))) (node (node (node (node (lf 172045) (lf 918823944382414872) (lf 172045) (lf 172045)) (node (lf 16174686381) (lf 6641602572536254922782) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 9224254819355742208012) (lf 7583965201) (lf 7583965201)) (node (lf 66528440148023) (lf 1107993268392067108) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 26939175837705) (lf 981877088682983464) (lf 26939175837705) (lf 26939175837705)) (node (lf 1531963) (lf 693632416597884942) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 2550431764) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105597) (lf 945864778902454314) (lf 2105597) (lf 2105597))) (node (node (lf 32437673631771) (lf 1135007172595253302) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564849) (lf 9076428662987640897544) (lf 1564849) (lf 1564849)) (node (lf 6241869853) (lf 7305604289999667413014) (lf 6241869853) (lf 6241869853)) (node (lf 3359035) (lf 9224480037820018114642) (lf 3359035) (lf 3359035))) (node (node (lf 1319071) (lf 7895909104260166680592) (lf 1319071) (lf 1319071)) (node (lf 181425459019851) (lf 1098953083654127624) (lf 181425459019851) (lf 181425459019851)) (node (lf 16846250187) (lf 945840589646381082) (lf 16846250187) (lf 16846250187)) (lf 3539313))) (node (node (node (lf 109961364504713) (lf 774708756574732316) (lf 109961364504713) (lf 109961364504713)) (node (lf 64324987297813) (lf 6862999530218191224862) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410953392339) (lf 675618012249899022) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775554777) (lf 1108019656671526948) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7674638256168252850316) (lf 1080958479508570156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124077) (lf 1107967979624341526) (lf 4094124077) (lf 4094124077)) (node (lf 5973401673) (lf 115454224154644) (lf 5973401673) (lf 5973401673)) (node (lf 3457297) (lf 1098986069003108402) (lf 3457297) (lf 3457297))) (node (node (lf 102815008776339) (lf 963880282359513160) (lf 102815008776339) (lf 102815008776339)) (node (lf 46734412161093) (lf 1098953083653881864) (lf 46734412161093) (lf 46734412161093)) (node (lf 6375989279) (lf 891795194289373206) (lf 6375989279) (lf 6375989279)) (lf 3244363)) (node (node (lf 10920724719606218145828) (lf 6862891440528599253016) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 100344827939109294114897932) (lf 8707502790911056789516) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080994218401956012) (lf 1107970178647736346) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3342715))) (node (node (node (lf 95117487743115) (lf 878294296917508126) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424633159703) (lf 7600869300864496861228) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 1062927584633061390) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139105067163867) (lf 945863679390810150) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 30238650343447) (lf 1135002774548742190) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992669) (lf 134148203511841) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 115454224252948) (lf 14564368537) (lf 14564368537)) (node (lf 3391773) (lf 1126029657402867762) (lf 3391773) (lf 3391773))) (node (node (lf 103914386186381) (lf 981897979403911246) (lf 103914386186381) (lf 103914386186381)) (node (lf 963883583378350274) (lf 693629112224530440) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 663585) (lf 1062931982679687190) (lf 663585) (lf 663585)) (lf 3277139)) (node (node (lf 90673421238059478307602444) (lf 7896026202248525037592) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695823) (lf 9076491715581447454732) (lf 1695823) (lf 1695823)) (node (lf 1974509) (lf 2818883620) (lf 1974509) (lf 1974509)) (lf 734173610343907344))) (node (node (node (lf 1215997190170869775) (lf 981874339568369694) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 3825639449) (lf 8043618185729653817398) (lf 3825639449) (lf 3825639449)) (node (lf 47834326425623) (lf 82465788182548) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067180221) (lf 1108019656671526950) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 963870386017198226) (lf 1135014320561684532) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819325087) (lf 1157533969039278148) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066907) (lf 1107994367903711252) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162411) (lf 7748542346939895201862) (lf 3162411) (lf 3162411))) (node (node (lf 105014032031887) (lf 1117010366271782998) (lf 105014032031887) (lf 105014032031887)) (node (lf 14564270279) (lf 74770146443272) (lf 14564270279) (lf 14564270279)) (node (lf 974887) (lf 9076861016248450646038) (lf 974887) (lf 974887)) (lf 3408225)) (node (node (lf 1450033) (lf 6641602571436743295004) (lf 1450033) (lf 1450033)) (node (lf 13893197967) (lf 1062926485121449996) (lf 13893197967) (lf 13893197967)) (node (lf 68727329169461) (lf 134148203560996) (lf 68727329169461) (lf 68727329169461)) (lf 1116982327450206224)))) (node (node (node (node (lf 565269) (lf 954852741401444376) (lf 565269) (lf 565269)) (node (lf 32439284441139) (lf 7600833264370896437278) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448465) (lf 9076707888363561631756) (lf 14027448465) (lf 14027448465)) (node (lf 7986667575) (lf 1062958370958917668) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849072136) (lf 92369916510248) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 67623924949019) (lf 2416189460) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804653068487) (lf 108856349065236) (lf 135804653068487) (lf 135804653068487)) (node (lf 3285391) (lf 1126008766681628714) (lf 3285391) (lf 3285391))) (node (node (lf 1270046982769180699) (lf 927843788759089210) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1548449) (lf 639585916427550728) (lf 1548449) (lf 1548449)) (node (lf 8389369933) (lf 9224065673668950442006) (lf 8389369933) (lf 8389369933)) (lf 3408193)) (node (node (lf 29140078370853) (lf 6641539514444890226704) (lf 29140078370853) (lf 29140078370853)) (node (lf 8043708269824413548682) (lf 7748515291257270468616) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129722466349) (lf 882790193923702810) (lf 62129722466349) (lf 62129722466349)) (lf 3252619))) (node (node (node (lf 10403029131) (lf 837759151358033948) (lf 10403029131) (lf 10403029131)) (node (lf 16376070325) (lf 8043591150937750011934) (lf 16376070325) (lf 16376070325)) (node (lf 8043744303020015894674) (lf 9076473702282449567758) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114361) (lf 108856349114406) (lf 16712114361) (lf 16712114361))) (node (node (lf 14161207443) (lf 810743601377476654) (lf 14161207443) (lf 14161207443)) (node (lf 4094074909) (lf 891797393312587802) (lf 4094074909) (lf 4094074909)) (node (lf 8120901717) (lf 137447141064724) (lf 8120901717) (lf 8120901717)) (node (lf 3277079) (lf 945864778902454322) (lf 3277079) (lf 3277079))) (node (node (lf 120409073901723) (lf 1135017068199903304) (lf 120409073901723) (lf 120409073901723)) (node (lf 1459212463857270853) (lf 675614713312362504) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070879) (lf 1098960780235423766) (lf 14967070879) (lf 14967070879)) (lf 3391821)) (node (node (lf 101166882300040) (lf 7895909108658213191704) (lf 101166882300040) (lf 101166882300040)) (node (lf 130305886871749) (lf 76969169551372) (lf 130305886871749) (lf 130305886871749)) (node (lf 16174932143) (lf 9224254827052323602458) (lf 16174932143) (lf 16174932143)) (lf 3441021))) (node (node (node (lf 112711552868493) (lf 878297595452440606) (lf 112711552868493) (lf 112711552868493)) (node (lf 104465954168982) (lf 8855247897879028072492) (lf 104465954168982) (lf 104465954168982)) (node (lf 134704470319301) (lf 1062927584633110542) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135045110511911098) (lf 909835981346619430) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1252030385236410391) (lf 900818892459933748) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228341815) (lf 107756703236129) (lf 4228341815) (lf 4228341815)) (node (lf 9150562459341049888920) (lf 137447141163028) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3522845) (lf 9076689904751377694788) (lf 3522845) (lf 3522845))) (node (node (lf 103364831715468) (lf 113260637438030) (lf 103364831715468) (lf 103364831715468)) (node (lf 1646665) (lf 9076491713382424199176) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 7453367393773962166294) (lf 2105567) (lf 2105567)) (lf 3424597)) (node (node (lf 129754989985965) (lf 6420178592157042720796) (lf 129754989985965) (lf 129754989985965)) (node (lf 12322848423588720590862) (lf 76969169682444) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1974449) (lf 111055640772644) (lf 1974449) (lf 1974449)) (lf 783715955024183312))) (node (node (node (lf 113809185431691) (lf 1135014319085289502) (lf 113809185431691) (lf 113809185431691)) (node (lf 8120639513) (lf 630578723279699976) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038939215151174) (lf 891795194289242132) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153060609606975676) (lf 108856349179946) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 84628054252200188107210772) (lf 900819991971561526) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 860289795624386718) (lf 909835981346619425) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 138003407855819) (lf 1062964968028782612) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326251) (lf 9076743949046417866822) (lf 3326251) (lf 3326251))) (node (node (lf 122608365592727) (lf 119859854688346) (lf 122608365592727) (lf 122608365592727)) (node (lf 114912455598217) (lf 945830694041731080) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712081577) (lf 84665214205978) (lf 16712081577) (lf 16712081577)) (lf 3514795)) (node (node (lf 7583703087) (lf 6863008536317934354460) (lf 7583703087) (lf 7583703087)) (node (lf 14966972559) (lf 891789696731267084) (lf 14966972559) (lf 14966972559)) (node (lf 139104664576213) (lf 108856349179940) (lf 139104664576213) (lf 139104664576213)) (lf 734173610880778264))))) (node (node (node (node (node (lf 1335443) (lf 783715955561054232) (lf 1335443) (lf 1335443)) (node (lf 7583703057) (lf 6862945487022662680606) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 1062926485121548300) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982863572) (lf 135247849472036) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 113811198828687) (lf 819747502097350696) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622761) (lf 76974471151628) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415315) (lf 84664945688596) (lf 135804250415315) (lf 135804250415315)) (node (lf 115457138711704186634616894) (lf 135247849472042) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 119309428007063) (lf 954870335600754742) (lf 119309428007063) (lf 119309428007063)) (node (lf 466993) (lf 1126015363751493665) (lf 466993) (lf 466993)) (node (lf 999919527894007962) (lf 1108015258624950292) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195187) (lf 9224480031222948347974) (lf 3195187) (lf 3195187))) (node (node (lf 8191210140627843104910) (lf 138549404876924) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14564270217) (lf 74770146476040) (lf 14564270217) (lf 14564270217)) (node (lf 16107765928) (lf 945840589646364698) (lf 16107765928) (lf 16107765928)) (lf 3342701))) (node (node (node (lf 40134926016521) (lf 1116982327987077144) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339638579237) (lf 9297933719155262193694) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027399313) (lf 78068681179150) (lf 14027399313) (lf 14027399313)) (node (lf 1117028513516011702) (lf 1107996566926999588) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 97316511015049) (lf 878301994438541356) (lf 97316511015049) (lf 97316511015049)) (node (lf 138001528610971) (lf 107762944606228) (lf 138001528610971) (lf 138001528610971)) (node (lf 8191327264458147414166) (lf 135247849357332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3514795) (lf 1108000964973576234) (lf 3514795) (lf 3514795))) (node (node (lf 102815008792731) (lf 1080966176089964602) (lf 102815008792731) (lf 102815008792731)) (node (lf 2105521) (lf 693629111150739464) (lf 2105521) (lf 2105521)) (node (lf 6376087631) (lf 909809593067274262) (lf 6376087631) (lf 6376087631)) (lf 3547567)) (node (node (lf 30239724216359) (lf 7895918111459421437968) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921925) (lf 9002920909869565952008) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127639757) (lf 1125984577425588250) (lf 139104127639757) (lf 139104127639757)) (lf 3473785))) (node (node (node (lf 1155085) (lf 963859940924637212) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 9297996769550045495326) (lf 31339772698647) (lf 31339772698647)) (node (lf 51132995625029) (lf 7748326143371455447054) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827377979483) (lf 111055640870950) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 3556974613) (lf 927837191689322542) (lf 3556974613) (lf 3556974613)) (node (lf 12685107381) (lf 3355738145) (lf 12685107381) (lf 12685107381)) (node (lf 103972048106303450790821912) (lf 115454224187412) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3490073) (lf 945866977925742642) (lf 3490073) (lf 3490073))) (node (node (lf 1286173) (lf 963882481382768716) (lf 1286173) (lf 1286173)) (node (lf 116561924366530) (lf 7305586267904576503816) (lf 116561924366530) (lf 116561924366530)) (node (lf 778329) (lf 891795194289405974) (lf 778329) (lf 778329)) (lf 3359055)) (node (node (lf 1417261) (lf 6641539518842936737816) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 1107962482066096140) (lf 130306155323533) (lf 130306155323533)) (node (lf 15705161902) (lf 9224263834251578359834) (lf 15705161902) (lf 15705161902)) (lf 3441023))) (node (node (node (lf 918828892453707914) (lf 900809546275553310) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135252682399894) (lf 7896026217641687826484) (lf 135252682399894) (lf 135252682399894)) (node (lf 134154714497220) (lf 7453367389375915655182) (lf 134154714497220) (lf 134154714497220)) (node (lf 68727732084797) (lf 945866977925742630) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 100615985504407) (lf 963869287243235380) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309023) (lf 115459526115366) (lf 4228309023) (lf 4228309023)) (node (lf 50033349713947) (lf 1098986069003108372) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490079) (lf 9224281871739832057924) (lf 3490079) (lf 3490079))) (node (node (lf 86441664234464075638292494) (lf 1117009268907638868) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 99135164195684672269221896) (lf 882780298319003656) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925315) (lf 9224263832052555104278) (lf 1925315) (lf 1925315)) (lf 3178841)) (node (node (lf 26941189349391) (lf 7600770212876601507868) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858267791) (lf 1098955282677268492) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846348531) (lf 137447141064740) (lf 16846348531) (lf 16846348531)) (lf 918823943845543952)))) (node (node (node (node (lf 172041) (lf 837759151089598488) (lf 172041) (lf 172041)) (node (lf 16174686383) (lf 8043537107742221467678) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 7305793435686459179020) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 945863679390810148) (lf 2023543) (lf 2023543))) (node (node (lf 927837191354310794) (lf 927833893154439208) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16711622825) (lf 882782501436162060) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415255) (lf 891797393312530452) (lf 135804250415255) (lf 135804250415255)) (node (lf 1056893) (lf 1098986069003108394) (lf 1056893) (lf 1056893))) (node (node (lf 7969822190145161576584) (lf 981891933365026870) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 96718788214909369626001440) (lf 630578717978099720) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869909) (lf 693636808537489430) (lf 6241869909) (lf 6241869909)) (node (lf 3326259) (lf 9224480033421971603530) (lf 3326259) (lf 3326259))) (node (node (lf 270365) (lf 6420151563962208682000) (lf 270365) (lf 270365)) (node (lf 1486237360290627659) (lf 891787497708077064) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15906726091) (lf 882790193923670042) (lf 15906726091) (lf 15906726091)) (lf 3457393))) (node (node (node (lf 110512261177481) (lf 734173611149213724) (lf 110512261177481) (lf 110512261177481)) (node (lf 29140480991253) (lf 7822203200455068467230) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823237144659) (lf 1098956382188765198) (lf 185823237144659) (lf 185823237144659)) (node (lf 13872528070710259286072) (lf 1126015363751493668) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 114908697043081) (lf 927836092177694764) (lf 114908697043081) (lf 114908697043081)) (node (lf 137451705688218) (lf 882787998994300950) (lf 137451705688218) (lf 137451705688218)) (node (lf 9076798001593970114710) (lf 107756703236116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293455) (lf 891820483057057842) (lf 3293455) (lf 3293455))) (node (node (lf 102814874558603) (lf 918844286085726280) (lf 102814874558603) (lf 102814874558603)) (node (lf 1663171) (lf 882780298318872584) (lf 1663171) (lf 1663171)) (node (lf 8523604055) (lf 82466190966806) (lf 8523604055) (lf 8523604055)) (lf 3457353)) (node (node (lf 1384489) (lf 5829873772398985314328) (lf 1384489) (lf 1384489)) (node (lf 59928551710733) (lf 9224479997138087886856) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127393965) (lf 945840589646479386) (lf 139104127393965) (lf 139104127393965)) (lf 3219847))) (node (node (node (lf 42334217707533) (lf 1134996726765027356) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633258023) (lf 6862999537914772619308) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158293) (lf 78068144439310) (lf 64327135158293) (lf 64327135158293)) (node (lf 1702428837122097210) (lf 137447141163046) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 46732801187861) (lf 981880387217866798) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 141300532297764) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 137447141097492) (lf 14564384921) (lf 14564384921)) (node (lf 3293467) (lf 1126015363751493682) (lf 3293467) (lf 3293467))) (node (node (lf 85837127663781805736280084) (lf 1135019267223158860) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5839069255) (lf 9224047651573859532808) (lf 5839069255) (lf 5839069255)) (node (lf 761937) (lf 891795194289471510) (lf 761937) (lf 761937)) (lf 3162451)) (node (node (lf 59926403964965) (lf 7822194189957278826520) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062963875027697804) (lf 693631310845132812) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13577380161132188794928) (lf 9224317877447106904090) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 734170311808974864))) (node (node (node (lf 43432789811215) (lf 954852741804097566) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655833) (lf 8043744285419708792884) (lf 3825655833) (lf 3825655833)) (node (lf 48934106488855) (lf 9224281842053018107918) (lf 48934106488855) (lf 48934106488855)) (node (lf 114852675792886373586534460) (lf 1108000964973576230) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 118209782210711) (lf 1116991674574110772) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341855) (lf 111055640870945) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357895706) (lf 945864778902454292) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3424553) (lf 9224317900536851087428) (lf 3424553) (lf 3424553))) (node (node (lf 87421577519247) (lf 981902377450422358) (lf 87421577519247) (lf 87421577519247)) (node (lf 119310502125765) (lf 1107960283042971656) (lf 119310502125765) (lf 119310502125765)) (node (lf 1597603) (lf 9002956946363166375958) (lf 1597603) (lf 1597603)) (lf 3490139)) (node (node (lf 11879702671) (lf 9150296715071022415900) (lf 11879702671) (lf 11879702671)) (node (lf 113813078204559) (lf 882782497342275596) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 111055640805412) (lf 68727597867093) (lf 68727597867093)) (lf 963859940119330832)))) (node (node (node (node (lf 303117) (lf 918841536568459288) (lf 303117) (lf 303117)) (node (lf 11879653521) (lf 6862963501421172195358) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 8707754992490189996044) (lf 14027448525) (lf 14027448525)) (node (lf 8523800663) (lf 1126007667169984548) (lf 8523800663) (lf 8523800663))) (node (node (lf 44531361882121) (lf 1080956280485314600) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638576115755) (lf 882783596853862414) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804116164807) (lf 2818867220) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105593) (lf 1062958370958917674) (lf 2105593) (lf 2105593))) (node (node (lf 50029859676187) (lf 100066497904694) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564833) (lf 5534662808028219293704) (lf 1564833) (lf 1564833)) (node (lf 6241820749) (lf 7453178242589612261398) (lf 6241820749) (lf 6241820749)) (node (lf 3391803) (lf 9076897092324469669996) (lf 3391803) (lf 3391803))) (node (node (lf 1319069) (lf 6198817656675055681552) (lf 1319069) (lf 1319069)) (node (lf 120410416455883) (lf 1107960283043086344) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 1062934181702844442) (lf 1941613) (lf 1941613)) (lf 3178869))) (node (node (node (lf 109962438246537) (lf 783715955829489692) (lf 109962438246537) (lf 109962438246537)) (node (lf 93091568025198314593222676) (lf 7379508364282998194206) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 133605361361107) (lf 675618012786769934) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130777) (lf 1126034055449444388) (lf 16712130777) (lf 16712130777))) (node (node (lf 7674638256168252850312) (lf 1116987276527599660) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124061) (lf 1107967980363235350) (lf 4094124061) (lf 4094124061)) (node (lf 8120901719) (lf 129749620146196) (lf 8120901719) (lf 8120901719)) (node (lf 3490065) (lf 1107993268392067122) (lf 3490065) (lf 3490065))) (node (node (lf 120407194820755) (lf 981894680869027912) (lf 120407194820755) (lf 120407194820755)) (node (lf 5167980613) (lf 1107960283042840584) (lf 5167980613) (lf 5167980613)) (node (lf 8523603999) (lf 909809593067290646) (lf 8523603999) (lf 8523603999)) (lf 3260747)) (node (node (lf 10920724719606218145800) (lf 7379400274593406222360) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912724082885) (lf 76968230027276) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930401964) (lf 7453367395972985421850) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3375485))) (node (node (node (lf 112709673787531) (lf 774708756708950046) (lf 112709673787531) (lf 112709673787531)) (node (lf 93696104730989123407757334) (lf 7822230229749414133804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400518164) (lf 1107963581577854990) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139105067032763) (lf 1098986069003108390) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 47830836387863) (lf 95668451393582) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091053) (lf 135247849357345) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 129749620244500) (lf 16711885001) (lf 16711885001)) (node (lf 3440925) (lf 1108019656671526962) (lf 3440925) (lf 3440925))) (node (node (lf 87971467575436) (lf 1080977171206242382) (lf 87971467575436) (lf 87971467575436)) (node (lf 113263121064130) (lf 7231817306008113594376) (lf 113263121064130) (lf 113263121064130)) (node (lf 106390194915959185433296928) (lf 1098960780235522070) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3293523)) (node (node (lf 130304007577741) (lf 1116976278928293912) (lf 130304007577741) (lf 130304007577741)) (node (lf 43435743043599) (lf 9224065668171392303116) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177937) (lf 3355754532) (lf 16175177937) (lf 16175177937)) (lf 878288798419763216))) (node (node (node (lf 1216014783430770703) (lf 1080953531370700830) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639541) (lf 9297996782744185028662) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003799) (lf 82465922400276) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664527037) (lf 1126034055449444390) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 963870386419851410) (lf 98966986276916) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819292335) (lf 945863679390810145) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356811) (lf 1126008766681628692) (lf 138003676356811) (lf 138003676356811)) (node (lf 3244331) (lf 9002920943954426413126) (lf 3244331) (lf 3244331))) (node (node (lf 122606218076303) (lf 1135024764781297750) (lf 122606218076303) (lf 122606218076303)) (node (lf 119310502125705) (lf 882780298319020040) (lf 119310502125705) (lf 119310502125705)) (node (lf 581671) (lf 9076897045045469675542) (lf 581671) (lf 581671)) (lf 3440993)) (node (node (lf 3288719405) (lf 6862999529118679597084) (lf 3288719405) (lf 3288719405)) (node (lf 14966972615) (lf 1107962482066243596) (lf 14966972615) (lf 14966972615)) (node (lf 1675407239156768820) (lf 135247849406500) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 89619862372368)))) (node (node (node (node (lf 565285) (lf 963859940656201752) (lf 565285) (lf 565285)) (node (lf 168228903354419) (lf 7822194193255813709854) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027432137) (lf 9224434963340837355532) (lf 14027432137) (lf 14027432137)) (node (lf 136905775538391) (lf 1098987168514752548) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 82209907429036952849055752) (lf 783720904101576748) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67623924883483) (lf 10804822036) (lf 67623924883483) (lf 67623924883483)) (node (lf 122609976533143) (lf 111055640756244) (lf 122609976533143) (lf 122609976533143)) (node (lf 3318163) (lf 945866977925742634) (lf 3318163) (lf 3318163))) (node (node (lf 1270064576834273307) (lf 954865386523361338) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1515697) (lf 639585917232857096) (lf 1515697) (lf 1515697)) (node (lf 6241755165) (lf 82465922514966) (lf 6241755165) (lf 6241755165)) (lf 3440961)) (node (node (lf 3020234789) (lf 6862900443329807499280) (lf 3020234789) (lf 3020234789)) (node (lf 8634004080183119200394) (lf 9224254817156718952456) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792233005) (lf 891797393312661530) (lf 68726792233005) (lf 68726792233005)) (lf 3375481))) (node (node (node (lf 13624254603) (lf 900809546141335580) (lf 13624254603) (lf 13624254603)) (node (lf 16376103093) (lf 6863008537417445982238) (lf 16376103093) (lf 16376103093)) (node (lf 8929188018558074372242) (lf 9224047654872394416142) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641107641) (lf 129749620178982) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14161240211) (lf 819750800632234030) (lf 14161240211) (lf 14161240211)) (node (lf 8389107765) (lf 909811792090505242) (lf 8389107765) (lf 8389107765)) (node (lf 5973385241) (lf 3355787284) (lf 5973385241) (lf 5973385241)) (node (lf 3375385) (lf 1062958370958917682) (lf 3375385) (lf 3375385))) (node (node (lf 6862900449933387776138) (lf 109962102554696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111747322053) (lf 675614713446580232) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038159) (lf 1107967979624382486) (lf 14967038159) (lf 14967038159)) (lf 3440973)) (node (node (lf 32438747504683) (lf 8043483061248158040088) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713566560397) (lf 882782497342128140) (lf 112713566560397) (lf 112713566560397)) (node (lf 16108044494) (lf 7453376403172240179226) (lf 16108044494) (lf 16108044494)) (lf 3506557))) (node (node (node (lf 112711552966797) (lf 810737553727979550) (lf 112711552966797) (lf 112711552966797)) (node (lf 135252682408119) (lf 9150395803058917769260) (lf 135252682408119) (lf 135252682408119)) (node (lf 134704738771141) (lf 1125977980355821582) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298289549712696230074) (lf 945864778902454310) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1252047979033067543) (lf 918833290969448500) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228341807) (lf 107762944606246) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 891820483057057812) (lf 1794139) (lf 1794139)) (node (lf 3359007) (lf 9224263857341322543172) (lf 3359007) (lf 3359007))) (node (node (lf 1302559) (lf 963886879429279828) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 9224065665972369047560) (lf 48933166964805) (lf 48933166964805)) (node (lf 1826977) (lf 7748515298953851863062) (lf 1826977) (lf 1826977)) (lf 3539285)) (node (node (lf 129754184654988) (lf 6641539521041959993372) (lf 129754184654988) (lf 129754184654988)) (node (lf 114912858300615) (lf 882782497342259212) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177905) (lf 115454224154660) (lf 16175177905) (lf 16175177905)) (lf 810737552788455440))) (node (node (node (lf 96217938927759) (lf 89620801896478) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639157) (lf 88519813005320) (lf 12416639157) (lf 12416639157)) (node (lf 103366625961301253300994070) (lf 945838390622994452) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153060609606910140) (lf 111055640870954) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 84628054252200188107210760) (lf 918834390481076278) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516145) (lf 1062958370958917665) (lf 516145) (lf 516145)) (node (lf 120410684874907) (lf 1098993765584617492) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506477) (lf 9224317901636362715206) (lf 3506477) (lf 3506477))) (node (node (lf 122608365592719) (lf 1135039058432458864) (lf 122608365592719) (lf 122608365592719)) (node (lf 14564270277) (lf 1062924286098194440) (lf 14564270277) (lf 14564270277)) (node (lf 16174882985) (lf 84665751076890) (lf 16174882985) (lf 16174882985)) (lf 3539297)) (node (node (lf 3288703017) (lf 7822338307344378200092) (lf 3288703017) (lf 3288703017)) (node (lf 8191291231262545068174) (lf 909804095509184524) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028053) (lf 111055640870948) (lf 139104933028053) (lf 139104933028053)) (lf 878288798956634136))))))
set_option maxRecDepth 524288 in
private def p33200 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10f221dc33108753c6e3498f1a86830cac1a04359865a0d621abc32d06ad1106198844088870cc422143a3865e0e8a088c1990221042e0cc810a821b0664086439d865e0e721d0c32f07411a0634a86808c871a5c3214183832a060a0c3c195030d19fe34a867e8cfb1a5433e467b8d2a19ea33cc6950cf141160cd90449fc30cac7f05035833240d27c6c2d51f191bbe3d286eea0c3088c38581c28f4717241ea85c28e4b0c3c2ab87a30e491c6e38d830ea0bf0c3c39387249ecb088c0e2870b9eca1c2a82ec3fb0ead416e01d80a100c919762c8865d0cc616842e485c0a0b302ec0b78fc8a0af0284044501b8082406a82ac0bd04c1069611881a4a0a7007c57046af8ee21aba3b2c74d0f221d923d9c7890f6541462758394a09f19447a28432a09b02ec0b780f6a09700bc045501b82de023a364c10106d2406c3645049804a08040258ff88bfb17f42b845d38d2608142e95047842602d2822c429043602da821c2d90cfd3e8620b8fa0a083107c2b145d18d26174281fc427016940f6302867c82bb065c0ae503b858a19b281cc5510a8a035c8158169206f1b7c35f503581d60a0c80f5033899614fc20c8562a063162c2e3502f866a102c1da4fe98aae3fa40b6502d831e0adc08c814ea05712e406b80fca053064c026851f02a5409e0c782c10096054a812c68f0a3217d43375023846208d466946b584fa13142ab86b501f9408601f839ca03f133c086501d8d321a5c798501b8e4e1cca80cc0c50a363f9a80bc7930d6f1df435b5015840e105404d4f558a223d52809c03d1fbd3fae2908feb201e19ba353c19104fa131435380fca0231484162866f029e403e3df86db8efa1b6a806c5e10ae11ba619f83d28d531aa4374500b853a3cba804c29f0385401e34c85bea00b0cb41b883448f73063c3dc5003897a063c13e80c50f73040436a814e8d8f0b14290866b0f7218b2353c6c70d4e1ea43184fdb80823f6a800c277031e131406180fc9fcf06447f34fff81763e9a38fc30f01fe1c7c361c7a50d853ff6076800a9ff71c7c1874fbf9f7e0c3a7fcc1910202027c359c6c30f4a1aca389c7c30e253fde7b781509feb09f431681011fe71ea47f8c77d0d8d3fbe021800a9fdb162c2df4feb858a054a7e9c5f11fa53fa636f87728d6b1b0c3d287768d4b1a9435a46df8f861b7a7f3c1010daa054a7f2c42f1e5a087a7f1c4e51f953f861c183428d731aa435c4f75831e3dd236ac6d50f761b023c7c6a50f1d3f7e05f800a9fbb1e9c397c7910e5d1bce35486f29fb702ec0054fd9807e002a7ebc33f08c53f5610384150ba53f4e15f866e9fa30b1429086310cde1ee63d0875b8f761ee222ac5ef097a146431884550eb61e827e7c5e50ae13f367a687a09f970a6c7974fc9808205127e3c0bf0082002a7e2c4e5086104e617a8139030d3f0e25b869104e20b9430a8fc1861e18bc7dfc6a30e3d3ea620f8fa8825f3dbc0a9412b825e04ac0054fbd807a01927c5c2d102b3065c0ac44578aae3e2c22b4fbb8d1a143c32687c18aae1f043434fb98aae3d3c3e0cf810ee51aae35587c11e9d3ede3e087c30f6d3ed60cb82cb05e20ca27d9c2f704b93ec67ce85069f5f0c7c7d6c31303e53eae2f185709f530cfc1c44fa7807a002a7d2c4d108c93e5e19584190a763e5c2b1839709a20d1a2afc25104aa2fb22aec55d0abe0ca27d1c5e71ead2a865508a9f06513e861cb83fe8e3b1c741874f9f87ee158a7cbc4191f2e158a7cec43d087e17ac2854f9b872e0f3a7ccc32b06893e0e7c1830e9f2f0dbc1ff4f958aea33a27c9c24d19753e4601e80609f1f179c31149d78d1a1a444eb4f878536088a3d1c6a90efd1c1e1748f868d771c1c35d46a38d461e8a7b7c5570daa1eec3ba414b9ede052a7c6c19700be056a7c5c7750eb71eec3ad477b8d4e1dec2ab469d89d61a727c4ce2108ea38b20eac2c303a91bfe2ac83fe83ab14742cf81d5076a1bfc3a1c77d0e853e1e135861b1f0b0c3c7a78f838e363e063e187c09eff0e5c28347af8f5e1aea717ce2f09ce38a27bec43102421b2e3a9879d0d953dee14e8e7a9ef316342db4f7784220b3c0ed4f7582a608dc36b87118f4a1c427b9c5e70ae13dc62c68570821306640844181832a06027b7c6db061e1a9c3914f6d86563d5a7b5c2f105513da6196800a9ecf1b347b2c7890df13d8e1d283909e473c8c0e1410f833213640874f618332043a7afc4311ebb0e4c7adc7350ea53d6619585708d171a34297868a8e2b1f0c38a4f578b2215c27aac38d07650d5619683549ea716442df4f518d1a14cc3454f4f8d1a1a2a7a6c7bb0da93d2e34985d11e930c3c3c787910e411a7609086cd0d3a3d1e39b83949e8b1d4c3d8c79d0f610d6e002835a8ec31f0c3b047478f861d1a3abc32d06b51a7e3ab85f90d3e1e6a7a1c6f50f071eb43c1469b8dea1a6c3c185a48d7b1e2435e46fd83d60712350c6a10df93d061ca8f3f9e46071239ac79d0e693cf619783bf068d3cee0a4811e9e73093c2398f2e9e6f088479acf2d08613cce3b887568eab1e243aa4f3186e2160a797c43304463cb63ab87710e191c1e3d787069e57093c1114f2984721822793c23104413c963c4870a9e471bec39cc7710e713c861d583928e531eb43944f1f807602840464f1d8076002a37bc79d0ded3c6e20882050ba1) (ReplayFast.packedGroup 6 0x43e63a687c8a0c30a6c83050f78b1e0e7a183c1930eea1dcc35286c3013a0c1c08050f585f6061a879c5eb0a0202fc22050f185ee43be141825ea1db023c04590eb841a02e2874cf330865428e14c90a2a1cf1d6c38e50e585ea0aa2871c501017e4062870c2c70551404e19890129f8f0cc47e350df8a021982395c185011d1ca622585f8867b0cf4395873507220f543948756a1bb112c65c50db80262e0286cc4d50219435e35186309f073e0c34450d588d61d5a869c5c304360232868ce51003a32c2867c423208d43360078cb0867b0cf41ae83590e5311ac39450cb874a0d1a864c2991ec9431e70590c5803a3272860d0c10026430e0078c9aa1832d9c00e8b28a1570f94853509d8cc21964844c2cd0d01421600f90aaa00f0a1432147798ef2018a7cfc3e506e60d5a574c25104452b9e00f8eda95bf006c677426783861c2c110426384ce0c4c13145a38aea168a560c01d19311de616a81dc8b471de42d190888ef315d42d1909b0ef2377c5608ac306e23e641ab845907ca3e7a2d1c01f0b451e1e1278b428b4715d42d1465d8b0e160c14786428b471de456f8ae70b4615cc72845a38bd60cc40e785970b2215c400180070b461e1c35081c30ae60a5472282991b2214040a184410cbe0b6422e86808b4717ac19885910ae2001c0e7860f0cba15cc57483a50726168c26f85c920321104264833f08ba161c2c1909d1ec706ec3214ae99fc2427232ec1cf0e761a840e181c10ae60a540f18e4505323644280865c95cf15cc2ba8e5e89e713cc2b14adfa10a1de45738adf0df61ce42ba908f06e20d5c1ea8f6306852b7e0e78597038615d414a8491090a1644574835707ca401c56f8ae10ac5401e24884850bd640747cc843508ba197c340831d0ac52ba624884850b220d4c1b98371200e2b7c2b14ae78aea39545738ae906e20d5c29f83e5213d42161ac8575210942fe22e8346a03317ac22140a381460182394c42f0ea61d3c39a87290722406419e50bd9eba10ca85dc1d117b942e62c88faaa16f089410f50b580262cf2859c3951eb610c2801c591200542c67ad8394a15f007c856c01b19bd1abe35786faa157006c0088b2ea1530e0c7cc50a786da0d5a852c37106ad1de62ba8778a147093c7b250a18dce0c3a129c6a30f8d092612982490e4942563a68774a10f0dc41ac4779a10e42543bc90898ae6376a3bcd0892142073c2c88778a1434284844c573211142861c18573213b00445bc508586f20dc48425095a10e42545618ac1213a0d5c1ac83e507ee426c84fcf990992158a84ec3712137376484cc01d1929425e2668642a12b42440e7859106e21de2849c23119711de67cc8343088a0e9421787790ea5424600f908f803632ba843c473210e42366ed908b803632c2844c01f1ca1421e235835906f20dc4840d081210b007c0088b76a10715ec2e0508196c2004c6ec507f83ba22ea83ec25f050603ca83dcff50d1141e6799873920ef139c1c98431074a11141a350758f1e1742837c2a520dd41ce2f185910cc141c63ba872f06d141be1538328a0db0b640ae506b8f421d6c33550698eee1c12833cb3d0026348a832cfb3072a418e235904987aa1d5a81dc4e706ae0d641ea846b072a3d6c7d947a387f60d5a3bcc6f70e6a1de40e083910b46078c3d1502f889e08cc7f2502b83c6070280cc35d07aa0d5a808c29920c1400e1958faa9feb1dec3e545a583a20ebc2d24feb87aa0e427e9c21f0d76037a7e8c32d1ffd3eee2738299072a088c387873a9f67139c2194f9d8e720e527bac5cf0f1e1dd2364c4c30d9104be0c7812e8297063c0a547c385c63eea3ddc41320911b1e34786c68d6b064435a47ad831e3faa3d2c2bd1ee91e763478fd08f331a447fa479785023eca3c8c3311f391e2625f90188f0b146c8014781831e404222ac68f08a91a9e34886a68efb064481547718a2e40ba3b7c68f20751c9e3488fd28c631a44318462f8d2218ba0a8c18f02a1053e0c7814e829b063c0a64153831e054a343c68d0d0d1a2634686888d0b1a34342409983260262316c6910c5919a63478668813f064c04f409b8326026a2e6c6930b99172e34985ca8203064408040fd832203f207fc19101fd19ae347866a8cdf1a3c337466d8d1e19b22e7c6930b9d1c0e39387028dbb1c9c36e47318efa1dba38cc77d0e611b9e3be86e68e1f1c6438746d18e321b42367c7710d9d1d363c8874c8e831e443a047018f221c022bcc7a50af11d8e3d287628ebb1e943ae472d8f4a1cb23b5c7bb0ed51cf63dd873c8e2f1eec38b47698f861da23bfc7890f311b363c486cc8ef31e743c244c78f5a131a3bbc7ad0f2d15e63c085788aaf1dfc2ab47758ef2155a3b9c7770aad1d9e3ba85568e471dcc2ab44c78ece131a187c723061d1c86390830ea07b0cac78e4167831a059a0b4c18d02d105ae0c6816a82cb06340b2409d832602720b6c18d02d9174e20885d29f4314ec7d046958d2a40f2821c6952085411e0cd9046a07f066c81f501f8332407a810c32f2041409615f9024a02b064c80a502d8a2a40b27eac6931fa93ea62688fa88273065409c40b9833602e2059c19b016502de0cd80b686870cac1a140b5833602d20abc19702ad056e0cb815a873f0cbc1cf4189832a06220c2c19503090d1e1958346887f0cc421f443d8662)) (q (ReplayFast.packedGroup 6 0x480e234843ea4030bec0c45069841a02da3d5c37506b1076635487aa83af07640eb82ae8bf341a42fc51ff89ce0e4a89ec03f07c20eec1cf513987aa078227ec4fd227244f41d151fd86f20d623bfc01f0efd445e11891168eff007461146eb8efe1baa8fdc6370c4547e611191f7848218a28fac23123e70a742748f36a3e3133c1aa51ef8bba07ca8f6c5590a1146ae1f6839f22b7456c1d147078d1a1c1a38fc1910e3d3d260c98f489eeb064c7ba4fc183223f020cdc1930335448626a91208f8306343e04f3f8a3e3cfa364c1910d911f0e29487c28e430b743905149880a46aa1d4c19307510d1619583448e3b0acc38e436d86da45228afd15f073d1eee26187ba8d6b1a4435a47ad858a1eb23ccc1910f31478e20b91e2a31b0ef48c647818d1e1e027aac4031ea9475e26291d6a2ff14848bf51a38b1e468a0cbc003032d464e1bf9192a2e313148b84499817a12621cec03f073944b6141912ca0df162c83751398b2a44e28f5c5e70c511dbe290876ea35b0be48d651a785aa469a0cac0430329401e2669006a24f10a489351238522448a8f4c28d0219479e20e80b4a3cb17542c251e388320d0a8f0c45d1f31477e18a831f04b94776260862ea3b708240f94721856609ac39051d984161c4e17b81f284af03fc12b87130d7d475e13e862ea3ab128c1ac471f898a09f438f51d3813e1adc3c985cea3a3162c80649fb822a27ea8e7c24f11f51a7e118869f085d473601f83a0a39717542c151c988ca3e628e3c58b0baa17028e0c5e9092e110a7a4c207082a3d248e051c587ea463a8e1c6e70f963d3a8e0c2070b9d403e80781509eeb081c20a8f748783163c01f83c1074146fe3b486d28d331a6404f51bd8a26192c277419b84f2066a8ddc6330b053f0613e84c51f8146e634490750f91446629b9118a0d741ac31851838f1e1aca0cdc0230406460c08041998336066401a51b78ee646d63b18480a3671a9439051b1a36232942268e12a363112c2278c9aa0770de481d49e3831e064c0c68993005a278a8d7c539094d2b5e578823115ad46b60778541030946ae25a852d0aad46a601c80b6a34f017c0ae51a588be0ca28d1c3bd074146860e781c2a33f0d6420c8756a33b0b3c11c519b85ae08240ed407780ee07128ccc3a1082e0e8a8cbc58d0bc619c432f43af83a20ebc791519583be22b21a2cf99083e0d122b2c56508850e761df839ca13b165484e513d882e17ac80c913d0881464e22c8f98a3231134218518f8b260e8a7a2c4311e8a193a8c6d0f70a760e82887c3710b0d065e0cd8197063a0c9487d910ea31711dc797518988ea09347974195833606541f7808aa30f18cc3045185835e16228c1c6c31ff5460629b82ef02d545fe162866aa2fb0b7c1875161883a458280ec539203945ee274843283c30de41ab41df83be0c6c0f05179807200cc2658427065145de002821704160232359c207082a1742257c27d098a03fc359809c895712bc2ac84aaa2eb0cc419684cb094945ce03682eb02d90ea620785170ee50e9e1d383a90ee545c613e862ca2df13a4218516d89a213241ac469585a61a528b5c04307de0e7a8b4c5951ee5459e2c983f5073d459623a842ea2c7109c05b5161841a020c05a43458a720ca426584c90689457e1a383a10686134429d84190651457669880bb1b19456e1ab8757229f14e48a751598a8243d28abc6650bf142ce27290b28da31b4439d5155805604428a6c4e52299454e29d853f0885454627e9018a29f132c7da514d872a3d6c219514b859604cc0ac514986de0ca28a3c2f901de45162a08188a287150c2e3514184220b24157435386a6188a89fc541030544f6264913b8a7e0ca289cc4fd074144de17a853d027a061289ac03b0142416c031913385aa0562898c5bf01061702803c621200d44be05e849b0bd210fa38ec2dd04d61c72896c0e7021943de1de90f6a2570b5c2d7867ea253136c1488110a24f086c05c51258996136407a512389b60432890c1111fc211a236ac6d501f9447e1bf8588a13f0f241a1506f8baa16fa820c5d50b690c8e191909e89e70c8c2795033864641ba7dac32320813e5e191903299170c8c7cb456386463ed2194c3230ac50abe1918328855b0a6c14f8c8a847f0ab418882ae847b08fc18c823ca23b0414565479b9e661e6a88dc3bf1fc11f0629b82ef0f8144661778688a0a702fc2808140a03b10d42834acf8ad215b432c813d0cb52b2e050803495870544542d0150d331a9436c469783c63d92191c6970d32160c1918379203a2a1434b86990b060c8c1bc91008f4f09f4262862f0ba21e3c3d34327853e0712191cac30d321a5c19383230b0a160c2bb81bd159e0e0c00f8aca95871a6434b85830b0a0c9c1918ac3037a0e0c8295117849a087a24cc499088544562738430a2271a8c3b94f239e460e4a805c4e920151abe02284ff074101de3578076a22300fc1df839ea21f07740304ff782ba04fa79fc18f058201447fb4af582d21aa42ab4ae183f62b821c8cf3f07212b860b5809d0d4a1b92565caf50aee2b82542cacb00222a12886c70f1e4d442e2c58570a2133f5480b90149f3b3e7437d510789ca10ca882c3970a09440e32386c6a2030ccc00f90c09e6b3cd410f438f87aa0e3a87fc78f0f9143f62c68658a1f7163c01f83c1073d) (ReplayFast.packedGroup 6 0x31642258e69049a402c23591fd00262e9a62cc29d22de456c3ac870f0446093462c83fb03c2004c5bd4a699dee112c8f9823319d91cee14e84e9022610ac199873b065e164c806823f124647b4982473b94d21cea86ac57f0b7d29a61f681e10856044c2c98a692466112c86a824d21b543561f690d5201548ce14e916f22b61d643878223049a004c58e473b853a1cec12682230e1a3ccc919916e9cc3007c70f4a6980860fbc90e8a688e77376c39d8e60a2b70a74274915aa60b178496192eb044a198c11087b58f6a193a7f7c32f1fdd4c0e274829d22de1d64387822301b63df2980ce651c46445c78252ff808606528c3c5e1230d3de63388f78a48f178c92352978b2a4a5a929c59524a54bf62ba8ef8a5f7350405d8d9aa5f3007400f833d193a4bde2bb9098a54f007c95352f59b0602ec69252f38992189a978cc8f017631f2977c01d19514bb600e8cf6a5af05ec045461d8c3a185c96b8222a5d717843198606a5d315d476152af9e4a1ecc9578220a5cf036c8bd52afa55e193a8c5c25123154b962c9900ca5c7139c7514efb89d23bea8f6d1ed08c54b862ba92df8aee33d296ec57319754b6e2ba8d7aa5b317542c352d78f6a1942923c671248d0cf600e833ca5ab0a0412f433d803e426419e92d38aea329a923c60d248e18221bbc48d06ed4b4612884771fc94afe2f18f70a567347c05d8d7aa0c719c43064fbba27e060c1f587569e5f139c14c8fbb20c63cba19ec01d06792ba62f08ae88b770a74755433d867a001c0048571003e4acc880837923fa17542dd52b5851a3d8219ec01f067a162c65152b3867a328a945c29b1e8147d63b084828e77112c8fa46a18d421cea735c4e71cd5491e26984629f7f3efc31650e9853e1bf2808c2512565340612682511cdd2ba623192c294d30fbc3ab47a589be43a230fc1cf20210cf600f801d256a0cf22ddc61f0b05111e00e8c76871f11dc5348ae8867b340400480070b76007464c8c9f248e0eac9458f21067a329439b84470d9a3c9400c838f053a42e4654438f89ce1e941c745bb9a0200240038333003a4b341d58c99067a112c64b92bf195213942dd90bd048209448d88ca708d6178431452bf8b464afa967cde50bc2378a966c01d193d4b2e2f092c2a5830fb496052c99e9e4b1e0b692c58d521f32961c6330c1516ee272829b071d0d4e0048007201a16ec2f091bb0c660d4a95ac38b25694b0690e8756871f088c797870d08d61ce41c78756a57f16447d185710bc638d295dc5e1255b18cc3114d019a024aec6ef4d019a02007495d92ac9667004c59952ada4fa361a680c113003a4aec0098575166647f49568d00a57b13ac1c952bb803a0ccc86091fd092e329c2ba8c94a5730fec0f052b78536366a8abc23322ad4ad60008a9f193e46ae2c991aaa567346c1268d98a55f198c95752b185320a746fc52af844a1832956c4a3092e0302955cc7d017a33ba954c2331c3d1e9608f87a504414a9e00e8c96a54b095466d52a3801e2da27eec62f1fba0da21e3c3c706514a862288cc68ebf1b743af529f87da1d5a1fcc3f907ce0ca294ec3f90ead1b461c986d10241419618a81dca057071c815473b89ce1d6439d9064a5370ca494cc49d07ee1d5a94bc50307414a5600d8d82a2b705847be4195832a456a1ecd09507b14a4e14e8e9ca5230dd48b5c48b06b1456e8b583ef22b53c862738f20a51f141c330528d889e10c2945c3ab1eb94a2617a8184a50f006c6705285874a416a941cc77017a32d2697c5771a5d1cfe1b5872d0e7d1e9613587a4a5030a6c0e2527fa3ae3fcc07f527d817e328293dc6a323ad3d762738f5d222b112c88a5279803e00645f1526d803249b293bc29924eb07440e152738a860612938cbdf24df005c00a8c9a9da308d4768526d803a2eda935c21723cd49a6019903f0071498622692608f7f11342258d048e631cc43df4bc5845e2f12933c44f22c949960db86f30f29498e118822f199549862258ccaa4bf360400d8c8ca46f48dc707525d89a21354565525b803e3802917c001245e0e8a92cc5771929494600e801f1941339e9288ce6a133007c84c5257803e007465252558aee377a929c50307453a467488dbd05323ae2928c01b1c25493e2bb8d32a3430934111470b85323c9c38591a0a49b0284019524b81420182924c2990385491e63a80bb1909491615b8788a487123c7c747b58e1e1ed2920c01b19d948fe0078c74a47b028491e4f1188a23c4291ecacb247747a401b5239a45600ca91bc01b19c548be00080a1245e14f40455235841a0aba917c001245d48ce225844d19e53f367e691d6a463198c32c522f81423c7c045922d85f60612614c01b185148ae084810d09b200da914c4c908c5489e0ac8060a44b14ec2855223801e2c6a910c46b23f9487e10a821b00c948761d185390a11486e163823aa433139c7af52178cca193a534cf2d085d28f616682a893f70bc415743bb87760ca24fbd13300c9277e4fb89fb13be046451e49fb823627ea4fbc9f714d2045c51a437786ee0d6290ac2cb02b1484e1d19199227548462ac846894cf15842344a3385f6171a4e8ca671466035c4e8520f8a7a060a903c51d0ef5274e9038a3b01aa274a906cc37186a0a64618520b8bb216fa904c2830219481e06d80d9138d481603182d500c9))) (q (q (ReplayFast.packedGroup 6 0xc441688a3103e6284a518c1592542265c015815700b602b4023802d0aaa0c2c0c6831105b207cc5168a2b140a28a451881d5833a0cdc0ea443d887a10ec2f49054932f064c0c689972442267a55cc2cb0551265e8998aa3031a064c4cc81bf133647644cb815905a22ae44ce52a18322064c0c6898b25420b5402c815aa543064c0c6819113162a8c4e19221139206fc95089c4a58308340f94ab9833a2ae414c8ac6a08f016482352af954606440c692af037e2712957c193031a06444c592a1841a1c4a94dd29b01694a460509290a53708342e2529780660a0486e529185f23ff40c0527385024792937c42300b60f3a8f8d0d70f793f7e21491f0960b0cd42168af695f303940054aab86623f7a554caab15ee2aa42288b0495572aac552844f15f12aae225844d1555495e1688238a4a7108c1e650dd85aa0abc10890dca467049c910c2cb1ed543761098032958b11148544aa39546006c5624eef85a205724fdc27f13f51aee10f86bb01b927464e989d09ce30dec2c34dbd988e31ac2758c729b6f36dc6dccdb909ce13a47734db99dde13ac7704db79b7a36e42728db69cd738bc6c58d8709ca3612717ce2f09d613a47124e679f1234b26c9cd931ce236542758e669b2739ac27484e51b2539ae7358d9a9cdb0e5c2854e579cda395472b844f195d39b673690dd196939b6228844d1cd9486625584a909960d5a8ffc08924e602328f9c2b304e61c6a381c7030f9947c610d80b4a3db0bdc10782aea34317548cac5b50b620b5c33e518d8bca117421f51698992484a8adc435245144f62648539065144e614e92ae9efb3df43034f459e8a3e6288ac4210b05436e20c90b78836160a844c94f232a166c4a55073820a041c805c5891f77160c10c81bc8c7f18fc26d80f501e63ece17c825e9efb0b4c11c4f75847e0aac17a81409ebb0b1c11c4f498c0616227a2c347229e110279ac28103793cbe143828b0b113c8646e88e10696239a375c1d3115517de37585f69cc337546f9c01b195533ee09f853d0285339e1df8342979f112c9504b5f85362d7a0cbc577003a007c00c80df25f232745e7832f07da46ac0cb800a979f00fc0228bce98b340dc0b547078a5e1c1a5edd2911cc12b663498f7495a31a4c7a447c18d1a1f023d7c32f22d11eb692b8ce689fb165427e4345868a0d1a3d2c68f0f591d4600c926e8e9f163c8c6473b808a4a5a39ac04524a515e62c9913c898f13648f843a78aea38821c7c4f907450d6e14d8e64844b07ac7b2419585920aa2090c6710cb103e62b98de481c30a6411087090dee492206fd2f701be034c13180e1003e0074090822508ee0944805857501f237747978dd481f30cb408980d3197a178c2ca8571032a3eec07c8c4c844b007465d801f049a08941ad433b89ce3c3a112c01f00320892090c0d304c610ac2558e2108ee09444858909201642e467b40f982c22182070c0df01f2112c090801f003a004c070838f053215d465540e188960cec1d387590e1e0384111829919990e9e2259115085e48845d4435b9c4e3cbc6fb433b99760934666829904461c34799835a844b2b645f48163807e46aa090c0f90896037c00f8e21071e0a642ba8e3c81f3037c00e8d090aea32e2070c24d1bc9037e090873b003e007400980df044a038481d8b6081c3179c126816309ce093407c867101c10896112824d196108962f384e701f219c4678816387563c8490c8737088a3c9485b92c281f34bac8c38445044a3cd206fc013003e1cec0b180df09ce131c88a87530e6a0e5489c8b6081c33cbc6f940df849a004c00f8019067644543a887590f5e1c3c111829917b62d8c8fe837908d6038406f816101f22b2c627433b849a007c7978df482c7007c6ed824d003e1cec70f91150eb21c3c11182991bd904861d3873b003e00740098163024215e419d85791f6611ac8fe8b3886771d4c39a84e7067515e627387a482c71cec1d3801f09ce183c88a87530e6a058c19dc013072a0f540f08b7082c744543ac870f053a46840b14121803a342c273829d0af20cec8ff87370d9a3c943aa812125ce088a2bcd303201609346f144c7a0762e021d3c73b003e2b420b1c4e7053a112c88a8f5d1e8a4c0c8f98f7d0e9e0cdc34785f1201606340b180d5098e15e41d34ad189ce00745688cf70f4b316422287a495a3387c88a87590e1e2b44111829d26012b461268dda8f4b0a74982473b8e761e945688cfa9f57004c5b54ba783d64322568c01f174e2b44730cf9f253533ee39d87a5003e38625d3c48b151b18dc7c747a58f4a16541978ba71ee5065e0cb8a8c974f007c00191ab153f007454f4195800606523d2c595065e044c069842b174e18cc7d580031f1e1e9426491af094e0fc48c747a58bce18cc31282411f1e11ac96192eb044a0b4c10f8f6b20e61e943864bad80322f825d3c5e71cc2112c2ca801f1bb637b412682990032088c5f0870d1e6610c426f86590cc20f048444a698a7e18a239dc73b14d2007467d4a69822610ac197859314d2403400192c125d929a697683ed03c22e9c2258a68974f0d6c3ac8ba70532004c5c5435b87da10c421784df08d60d6c8c74ba78e1e088c1268013170929a60098bac8e770a74274873b14d22e9c62cc6330bc20a748b787590e1e088c1208624974f11149824a6994d2) (ReplayFast.packedGroup 6 0x84c02a80b523ce40fc2ad842313760d544db818713720d2c022813b15fa0e344df40a78322063c02987f90ff606344d780ed1546017c00581931312029c21381251fbe02d410689b3037e26d40958138824b063c0c8819300a626243fc87fb031a26bc0768aa300be002c17c82411ffe015c01f8187137214f42a189bf13760e3454d8abf024a4324577412583d62b92053c191031e014c3fc87fb031a26bc0768aa300be451c4de800b032626244db8039042e47644d981bf136a04e42ad853d0a8602d44df89bb06aa015c01f834b13720e3457e405f831e064402987f9032626240c689af0ff601e47fe818f0322014c0c98989031a26bc03f89b31546017c4d881bf136a0be4053818b024a0abc166913700f202843fc87fb04c21c440058135047e179c87e4125831e06440298193131206344d7807f13662a8c02f89b1037e26d403c87f90ff60c647b58085826a002a02fc18f0322014c0c989890142077c0c78191031a26bc0c98989010201fc818405380be014c042812302ad0216029805f05f21ffc092808502b605bc12e4085824a1c5435d805f154606440c982cb0fae1f443e78731010a002a3ebc7150d76017c3eb8aa2824b1c5435d805300be0be455181910326201418d82cb0e261cc405a855b030e0494336480580be1ffc38a86bb00a60be45518191031620140ad82af024a07542dc820d041600ca3ffc7150d76014c02f8aa3063e0c6414092690ffe2016093815a8fff00cc3ebc07f00f20644336c1d50b7316e4336800a8e63263c4c681bf13211c5635d805300be0be40c582d521ba0c7c0ed46bb80be0be435d47118e222b4c0e68a9280a7017c17c80530d770a0c2e2c0e704b904b607385592411014e02f82f90322064c02980a100761f4401987cf001603b409181850a861e5c78f405380be0be45518191031604b402c8053015a016c91986bb055e055416c8181030e03b429e854303aa408438a929110061c4c2e247158322159c40b8823100a20ac40d85b70b3e0e3458146bb9546017c09680ad2466014c02c82f903221aec09181d50e2a002c0f985b88e2b3ebc33646bb815a0be45518191030203b438981d50b724a44336c8030b8b06fc40345b9900a06fc40441d5901e2044005412d80be0be455181910316064c94b8033131a0a048ec898f037e26440938563030e0864095c5430b89017e0c8805f031a064c4c5812d00b2270c05081d50ffe1ff409592af139104b60c6819100be1ffc3fe81d5154616e432589c30e22057416582d905a227244e589c7037e271433689c1033a2b4c54e812d0d762b1c56d8233232e2b52336d1d91fb61e5a325c2d503b516e60c9818d0322017c4c58aa3042608344e189c5037e27240ea818d0322017c3ff87fd025510f610881da82630bdc91a405f80be41b4098802d00be0754336843d206a0a0c0c684d5021a0574072831b05aa41545108a271432010405a8fdf23ce108c51285b9143a0d5450d859906962bfa21ec7150cda04c4016805f03aa42a481a8283031a057418882d50596215c42c8a21144e287c50b812d087a288c3988aa9085a192c21183d3248e2c1a3dbc21303b51cc60c68a211432286c5118b05143d1c5614192568cdb0a0c92b8131005a00ac02f903503aa2a8c0c68715059619b451b8a3b146a06fc514916114720d54398471580be0572336c711031a0b2c336887b10fa2844523812d033a2a745698ac704660a6c56a919715b519b6165818d0cda281c0ce8a9d002a2a2a336c2cb0e22044c2a88305060206fc35d866d0f6e1c5415087d7033a2a745698adb0466163456a85e30cb51f5e0c68a09140a28348b0835514161cc61a58a91039a2b3235dc18d0536192c563819d10a621540968a0e8263017c81a828303aa064c0c689a70d76266c0ae831b05960b64168899f02621354086818d03260bdc3eb87d51fb607ca098c18d032626744d587d70faa044c2a88305134a17d409689a90c962174398866a825b04c4096800a90bb15442a5864b085a13b235dc05f1546064c0c6815d05aa0b2c4cc81bf133d017e0ea8283206a017c4cb8aa30326063435d87d50fae3ffc095922b133e1e5c0df899a8d770754141903500be265c0aa8aa303160634050802d015a016c2b182af05ee1aec43281bf10b91aee0c68aa31456284c01e828304821aec51684d5021a03947ff8a31037e216a35dc18d088a0cd41a08a971342216c7ff86ba934307ac56e46bb832206345568aa515d6034435d4997807a064c0c6899910ae2164510802d00b63ffc809800b1432286c09690d91446287c1a08b0480bf075401e90350506064c0c6805f00b2268c3ea87d7134e3ffc08684d909aa26841a08aab134a0cd45568af708ea0d6457941d5932e07540c88193031a055c050898b011228bc14180e50f2e48aa517c193031a1f543eb800a90e321c4437800a90d3219c434800a945729040df8a2a945b29140df8a2e942728b40df8a428e23073c0e88a8a846f1ef43888236932f075401d815683ab4a844cb802d005644cc5518157008e014c056805b142607541888158a0ab215c42c800a9463218c432800a83ab0a0c2b185550616062c0c682af05b20b4451881bf148629045038a4703aa28d2518c283031a215c42c800b01ca0972509c99702ae02b4899818d02b2)) (q (ReplayFast.packedGroup 6 0x248a4f9c063042607724f8ce85046a32fa4f7cbcf1d1a113c66049eda4c23a3a4eec6fb0d9e047a3dfc9ed13ba1efc78849ed9dd23bc42278ce493d708444f4c2c903b5279e146800300ce018c10889e5805606f24f1c5ad03bd1c9e13b87270be247c22d5c2d70b56278610a81dc93bb33943df8cfc93b7276c1178ed093b7335c1188d0493b3001c0018f749397100c1c683da93930de48ea49c78592050a4e2c713119d270e9718ea8938336842728da2937f000c92549bd800e000c1638f74937726e4606829917ad26e614f829b17a526de4db81cf17f60eac5ff49b797be0eac5f149a39236254432489a3136e074c0e88df8934726d44d18e32936f2fac0e78c02936b307c603829b180126ce2bb807a90bb21746d149b1925624a42f7891e935f00c40de49ab8096013445649a98ad2077c2d8821503b5269e0d98888934b15dc5f049a3839a3aaa4d0c31b063e08e24cfc84f0b3e21024cec2f521c1266e6408cb9049a33624ccc1fd22f9265e103809c932b0a24084498f931e1d5a2e2c0f301ee13542e2499382de03ca4c8c14105960aaa4c7c53b233e0ca24c6c2d902b1262e4c58b6516da08cc594498b93162e5411a8b2c931708c41178b3493130dec1a149318a7e0d0c20b8322925f489422149038bca11740cc454b8662152a43ec34310cb0f14191485d9b9e0a6c6d7407783d601da2dcc5b903aa1a9c49445b990b216e40df86a7116d216640386a711a521564808903001520c62ca92fe90570f5c8a64199833210fa411c419084a3d4a40dc92f126215c22bcc579065106660cc8f44826306640984135833204d240bc19923d920460cc9168901306649094805833244f23ffc19913f51fee0cc90dc8faf06645ed43c783320f1a1fcc19907f113f60cc84fc877706641dd41638332058a3e8c1992355075e0cc81d68f7b06648d24795833245e23a7c199229d0d160cc83448e9706648a0436d83320db2398c19922bd0c8e0cc832289e706642794719833240ca38ac1991f691c460cc8f968de70664645432983320ca2157c199055d1bc62258f5e8d8f375435ec5771bd91aee02191c48d5b1a341748ffa8cdf010c3a7466b808205dc87645e781e6171614181108aab0e947f543258bd63db2190c6490d8d0c761f690a4862f13941c9430b8fc2069c3ee41998616066418b8a83003629fa18bc321063a0c9418b8011001e2a822a9c497210d15462ea85b28a9717ac7b8430b86162a9c00d8ac889df010c8b34165a06e05920ccc383033110de1de834287bb125c8244355874a3c8a0e0cf9d03810d3e0de85868617007c54f4309886e15c2182c28d203d0c0626a810a84cb056c086418b89a610fa0adc4cf09aa10fa0abc217017104ee14f8139853635fa09ac4c9065104b61898311047104ae17c80f503050496169867c81db14cc34682071f09039607a818481bb0a2408640858a5e19243438fb70cd501f61a1846280f701ec6df8efb1de901ee02f8eff09d6370202fc4e709ca371a02ac76b09dd014e02a828300a60be42e2405380be0154029818f032606344c98831105e01f403d800b01ca0bdc141825c80fb063c029818d00aa064c4c9805f014220bc4f18831154615542a589dd01da1d2c042860f024a03744f3807d001603941314125905e20c4035828307ba279c03e800b01ca099418882f10f6e27840df89da823b0d2c1ee408581da1ef40c6818f00a6008402a805f13c6064c4c980a1015200ac4ec808513da20bc41882830aaa154c2a88309060a04944f3807d0016039486c89e9023a0dac199833513ca448c4f783d30b2e16a44f885ef0cdd047607287190f520472092c0ed0e96014c0c7818d00aa017c4f1806b0aaa152c06e83dc81db06340c780530042015402f89e30aaa154c396812501da279a092c18f031a20bc4188193132601f400580e5024a183c13141258d46063c0c6855306120476317912313dd03b61b480dd85060d2c4f580eb203d02160c7818d13ba0c2c18480ed035206da02fc05500a6063c0c9818d0042017c042899300563f7c4ec80dd13d903b6377878d1e3503760c6818f13e6155418583090602152c2e8878b0f2a3e043798f4f0aea06da053c55506160c042a591b880eb43fc344405f80aa01d402f82f901ce150c0c4405f831e014c0c680550326264c01589d9015a278c02f802101ba063c0c689d90aaa154c1858309036e1bc438c834f06d1017e03a805500a6063c0c58193031a029c057805f13d6133c89d40dd8e2606a44ee407580ea063c0c6805300aa017c81a89ea814f264c8a3899480eb11ac3ab805500a6063c0c6808513c6279c1a58a991546064c029818d031e029c4178831048201d435686bd0d9a03747ff8abd15da0a6408e40dd8322063406e8ab0814f07ac571408580aa017e17c80e7025a062202ac0530322063c0c9818d135e262417c805f228e26f402a81890302156c29e8543137e26ec0538085136201744dc9021071a2acc076875715f903b60c8818f0ff211d48098b00810b0644029818f031a26bc02f82f900aa060455181890ab6150c053803d03262624056808503e626ca042c191031e1fe40c689af0ff606fc04289b4814f063c0c8819313123f7c94d405580a6017c0c78191031a26bc8a389bd05f21fe40c989890ff603b400580a71362) (q (ReplayFast.packedGroup 6 0x9a418c831f00fe1754434868103ba05b449e88ab0dbe0afc0ff871a91db0eb41458291101600a446e8bfb0af623b25fdc5c907b52c763ef88e1000622f404681a700e22c725f5c56917d610942df4beb851e2f8e2ed8586979f15a42ed85c294d32dd45c0823116c11d1e2b485db0b7d0eb614787470c7a0eb4148828b110a29a45a5c57b07b529a601c898a8e8f1d1c145828f110a18f41428291168629a23a3c3ad05160a3c442863d050a0a4426684d700721d1a5a1c41915b7106c2c34897885216fa3a3c801000e03d456d865d967a2d0c1188b4a875b18e41d643db8ad216fa1d6c28f052220045e78b6d0c820a2c44282850c7a0eb42ad88010322221c003856906320c4c7cf85db0b8612b444b865d1f5e03c4349842702de1f6415482070d6622243c78720875b223c2008801032215a4449852d0972176c2e188970cba3ebc3498427083e01ac3ec888d040e1acc3c587930e8e1adc3bd83db075a026a5e7c28b051e22141488801050a221c31e80070c722f3c07a889315b62e2c30d889c97bf093c5edcd4f08e6354a5e7c6410c7a0a3c14882850516221453483290a46200444385690a8214e4429889d112a03541738bcf11162f4e2bd85be979f1a34429888f004206441ae84c3004a10142c387d9208a01ac0b686e50dbe1b9c3a687230f96446427183da94d30ca42b68a691002221c00383290a8614fc44e80f115a6224c5cac61b1717356469682311aed2db620e84190fb22d3e012888a9627223444b87d9000615a403288810b6a013c2ce8b12969309441268b829677009c40949a3915a268c4a74b07921a23a410e8922960b0a7414c8b8a9607223c445834b11252c0601180290fc92bfe5a78b49168227ec59d4afd897e130c4994ab1910a237441c88e300522ac257bcfaf0b852bce730829b17092bbe512832895db220c0ce889e95d70d2c03d4ae5849a093c6414ae3910e00a447e4add8a82129256dc88701b2224a56ac8af069622ca569cad3121203544394ad381ae03644304acd907e211c1a58842959303240618844958f020c7d74abf8a7e171a55ecd351a7e11cc69c4ab39002069c4034ab19016491446d4aad914a016441d4aa7852e14dc5534aab899e176c1944aa785320a6c54dc169258a1a1a37ac5310a6e25e234bc5f304ee18b2217c42f07fa15dc217853b0a8614fc34b8a9b146a001c37a8aa701ee0de41ac8d64954f15b400380030ad2098c0798a2f0506097c17888c1028a198414c829b1ba52a6e0038a9b1ab22a9607b8a9981e61e0e17890ee8d2f10bc2a1853b146a1a5c2bb86f515320fdc76146f583d60fdc634469787fa10be2b6800702fa10bc3ab86f50f0614f40bd81770886098c552824d1212243434b8dc509ce3bf234bc24d146a15a423a8dcd05321a5c2e34aa582fa1e0c0bd842f0eae28b23c1c42f0eae05f4001808f145e28ac217800302fa023c517826303c61bd40358523146a09344308f6505c20a6414d816b0dce1f2c34389168deb10bc2d0c757154510be0be8a350ada000c2b485390a82023c0f1842f1532381c54d8295153a071432c86f50b7e198c3c185c90baa3b4c0e785a0953715b400380030ad219840a28a9a9533034c1318a350ada001c0018569049a243443089171eca0a54326811b0cc205146e9442f800605f42a0808f03c6022c1068539146a15b400385691532198432c829505e60b340e282a90aba1bec37c85bf02823ccc7928aa5093e10bc120857704463b0a552c37906ae28ae5158d64885f15042358007093e1254078810305120a44893805b154210bc551c5771d852a862bb8efc885f15b42178221088a0d1c30591b1153f00444c54a998a8214e451a800700062a740a28a99153635e46e9849505323c542738922953b001c001823f05e6264254cc5410a7228d40038003028a27ec54d8d1b0536125449184e51b9905f651a856d000e000c2b4857702fa14e42a08a9703c616fc107871303e60bcc330814515322a744fd8dc5093e346a54ecf07093e35e254cc56d0ad219840038003028a2a6454dca351db227ec6da4a998ada15a43308a35049a243448b88fb219219346e94a978ad2171a0bec5690b8e28d42bb875718d207ac76185591f5e05f41318d65049a242454b853d10c2035c086880c952f3b0c51a856d000e15a4221890d1dfa13947b28f07052a19820bec569150605f4549d1ef0b7d2a461ba8328948315b40038a40946b28d46fb4995971237dc7438ccd045e39841318d4b049a03ec46c899510192a2e2bb8e9a950715a453fca2f0b8d291e484834b11f929162bb8e609487082c0f94a4189a2132c21f4a3b86b20d5c29f8a3987ca0ca251bc3c9068d28d600d8ccc945f001c07990f101ed0de669f8379145b15dc6b24a2b8aee34fa514c56d000e10fc29c8440944f0dcc1944a258ada001c24887570a76110a1bcc37106f2358c0098b4c9447033c06487f8944310740314a05940a228250fc98312d217cc4794a1d8ada08f41448f7c9437001c0018923022e28c250cc41f2229285e26c828d1f75284e10881bc825704ac0c34a11859a0aaa507ce031c6208cc6514a0d994607445db413b82762822505d1b11c1e38ac2288ca0941338249588d8a93e7000c0ef82c913e5281e11a8bbc93f713ac4fd4a059162033c41a49fb853e) (ReplayFast.packedGroup 6 0x26b405b80211946295c25e87850ece2734202802d14a1328e16b82cd05a6293c17088051577296c53186e98c9a1a2224ac2d305ae0da452c82d913ea146c6e984c914ad101e16982d706d229641668a4f05c20b644fa81150d22063c18c82b1029e101c52b89cf097a407c04980d31576328c4d6440785a60b5c1b48a59059a293c17082d913ea0454348831905622014264813514b6298c20384c5139a407c06984951b7d101e16b82cd05a6293c32682e105b227d408a82b106363394344436985ae0b341698a4f05c20b644fa81150d22063c18c82b1063612dc1b486e10dbe1aa47a68e3302a24524391804714a210242038403135a297452980b91a7a16a43744e3386360c6416982d705b227d41668a4f022a0b841b486e30ec612dc28d8a571ba6135426889cd14a2035c1a587250905374e16b82d305b227d428a8a5b1ba60ca21b4c4b70d22063c0b5816900d601bc06980d7135a273405b8021005a2944202834b06d21cbc3ba851b21b2295a672c18f0f8a1f2c7a686e70ef605440b58409008e01ac6724dd385ae0b341698a4f05c20b644fa81150a72296453186111ea21f2c373816901a6036c06b8a4d241227326e7c5230a7614fc5318a5b14b219346e6c6110d0d36fe0b486e11e9a1b7c348818f02a2118c6df87230982131452889cd067e0444529802d009a26b26dfc4050806294419f8a529b4717fc3214d0581a60b5c16682d3149e0b840b486e11e9a1aa436f856108020b644fa818f0562147c0a8804d135a10a4213841d14ba294452a869322921c8c52c84c10986297c4e685ff17d6126c2324b1b822a046450a8a5b0a7a061a55dc2b10dc23d340a880470d521b7c16b82d3019e228c22289cf05b2281418c831b1a0a0434088802d14a212ec6c585570d2629742148fdf1fb62aec2d48b1b07a5362e16b82d30802102c2088a5314ba34f62d490a907a534162b084db09b2133c05c8a5f14a2296401586911492452413d8a550e3645840fc8a4a8127293c170811506320ac418d816902d6034c035810d0212448c80f85610962136452f8a5914a2036c5268093135a00ac05a8a49008e09ec0a886d70d4618bc392c61114c5024e3488a4f05c204540c682b100da104c52587671e9a0544049872504f61e5c5244ce5816a26b255dc9cf019e294c37086df1e9a054402380b9005a0d04528840b066a12ec55d8722939f273c4e680c514ad273e06780c3139d335e06a826f01fd1a5e25e869699470634204806f194514962168525236d328e29a8fe899170a4426d8f6098d30bd40c44c1f81c643625ffcfa9067e107c194849124512fee01d905b05aa018a5f5c4db0522190a5cac61b0d0d0476296811c96970644262877a932f10544cb4b3b96962cec74b81d317f92d2e70e8be103a237b259dc1cf039a305a58dc44506ba3e62580c4cf06512b1e20b8f9a94d309dc31849d181ae03fa398c5e90926110a32ec2c705e60aba327cf250eaa1ecc11084310bea193a320d0f723461bcc21b463d8b260efc39843ad883a055a0dac28f05160a1414880070ada18f41d681b50c82156c2ac853b0a8614fc58e84430cba29a44068ae30af62742534c56d0c5229a456987fd01b6207a534ca69158e008c405882d172a207a563c7f70fde2e543ef4a6980420c7c56380b707f229a40d981a71a5a235c30d88cc94d32af468f8d311a7a08c447349d1804215a418f880d00461f8489880b68cbb190431e8285036a15b429f862905222c742a18569051e0a2c32e803300722b1c841465d8cba0c2c53489d1167d197640688d915a61972575c4d708320ca23c6cadb065119060da828f0c822d0c194478796022cec3e741b784a23e4a0dac1b517d618f4147828b050a0a44320863906522c740db83db0af600e418586ef93162362185cb1b0f0e2d320dbc1b5075a18f4147828b050a0a44134830b11b2240453480390af624441028407036e1bbc3c685d086170c2c5f58641065218e40da828f050a0a4418f8aeb169600e2336c007000619b258ec00701e2150407a4aeb800e02dc5ba8b49167e05ec078430b97d619041948639036a0eb431e8003051e0a2c142829100660c2c5ba8a6911b22c745a48faf25ae2cfa185c291051e00cc5f58641065218e40da856d000e000c2b4828506320c4c185808b07b615040bd81770a7a15ec3ab82a90746110c3308aff1636240447e890915d6243258dcb4904aa2e5a185c3ad050a3ebc1858285075a3ebc5fd8291051e00cc0da863d05162ffc46c88bf00e22c9458d8231163d2ffe4c58b1c97f724040d388c695672acc40641b597d60eb41488641065206d45fd87cf004e2d2c4094bfb97d6190419481b5075a15a45e98b0091db12743ab486985663d2a0dacbfb03691ab63e586e7230106d6291831f17d6008405b806b11da0eb431e828f050a0a441348319062621a44068819104a20b434682e917fe1ff40c685d50d0207744148803057e06740ff86ad0e361bbc7c086df036a3d4412a816c97ff15b400380030ad215040bb853d00fe0aa41d1844310422acc3308d9290d318e418f8beb004202dc47683ad0c7a0a3c142819100520f6c2bd8ae310d2036406a89350a82219a434c93f05d21a341ab85230ada001c0018869011e230c2a0817b0a7a069c49a8443157921a603580070006))))) (q (q (q (ReplayFast.packedGroup 6 0x101c29b85330a5e285452a8a59026a133c52b89cd139e0cd43548a4d0c260d0467446a9a28e46b40408113135a00943c2440785ae0b4c0178a510816027419482cd149e0b8c0cd8a5f0982194c16c89f5031e0ac42ab87230dba3e047a786110c2629645268135099e101c4e78a15029e044c8d64389813a0ca40cd809d005e0b4c1c492cb0bc204d431143898c1e0b5c16682d3149e0b8c52f91cb0cf219147c78685099e1f1c93d89cc8337027432982d705a600bc528857d1492298c1c4819b092b18ec1944389813a0c3631b832883370b5c16682d3149e0b8c16c89f5031e0c6415890970c862fac52c84b109a627344e7852f14ae00a413c819b0f1204044d680470d86449c6c58772813b0b4c16b82cd149e0b644fa8ca30a4600bc528818f056202744d6830d142a0b841c487cd092a194c2ab840514aa14ec55d465385a60b5c3468a62892b156429182d7059a0b4c52783190976130425a8a5714be29646d185390c1e296c531864d0d0d0e26158831b0dba1aa40a88d3d008e01ac05a430d9946063c2a1854114c6295452c868d22921b7424a409d85a60b5c1668a4f05b227d46518523005e29440c7831908260e2432989cd0986027450a85430a82298c52a8a590d1a0d2c838409d8a460b8404e806f14aa14fc5318a590d1a035c57a409d82d61b9436f86a50e460c3404e465385b20b5c16989f5059a293c0178a5106320e242098523031e1ad450a80930ca61b941b486a514be265c04e8a5d040615f452446b58ab2148c29e8541225a296c5318a59149a193434682e3096a3fd45ca46538826148c0c7806f0126295436f853f14c6296434684b50e450e262ac80958042009408889cc805f0ac416982d7059a293c16c89f5005e26b404a832919460e2424a446d8f961a221c4ca4f13ea0ca465185230da63e0436f8769071211b450a82e100de05a452a87110a7629645318a5b0c9a1a1c23b84ec88db148c29e8a5b14c60b8c37443898da61da436f8f810dba293c4fa8ca30a46063c4ef8a591a7a285429e854314b6298c52a868d05c61934343840909da11b42ab409585a60b5c01789ad05b227d41668a4f05620c442ac84b109ae132c26c8ce514be29644e6827d071201ac04a8fe70202011c02686c514a61a944cb8a5d0b520dfc1e94389812e053c36b86c301fa1df406981891429025e0898b1a812b0b4c16b84d9139a135c52f827d0d22132c52c82d913ea33942588559031e0b3452782b1062201ac1c48095012e194c0a78113022a28540c280d30d6a1b6e2978a628ca71b5c36d8f4d0d860c3c3b3877d05be14b450a8a4b010e29521c4c4d9139a008c5248ce502a61b6435290150afe2972017c2d905ae0b4c4fa818f059a293c158831b0622194c4e683890ab212c426b84cb19ca297c52c869104fa00bc01080b9016e011c0a986d70db61b0c3be8a1500fe292c16f8999061e29740fc857f149100be13e86910f723f9c0898115008e2c6c50a80b900fe06140178a4b01a6292416f81f90e3d0e2616982d70ca6273416c89f5059a0ac418d8329071240fc05c806b004200bc52482791b7e2ffc4e74dbf949e27d465187b9029e12e43698a590dbe277a651c1150232285429e8a5a97ff0b5c169831b071202e40178a49207e194c4e68ca31b7e2ffc2344dbf85a609e4194852305b20b5c4fa818f0bda19dc2ff845d14be0f4c34884c514a618c43d4877b08060ff452a4ca388c62ffe19f8fe087130ca416982d71146228432989cd05b227d415880470712008401780a1149209e43c48a5717fe3e9c01e80bf1fae019a5ffc2d705a60ac416c89f50f12295c1668a4f06222c6c0a886d30dae3e0436f86c317fe28542a0818114b2034c25c80fe97ff148c16b82cd05a6293c170816901ae328c52c43898ca60c6c05b8329007601ac023852305a60b5c4e682d913ea0b3452782b100ce2ffc52b89cf097e054c36986d70dbe1d744ef8a5907120ccc229842d14b614f45318a1505c604540b54389a53a0e224efc523149e150429c8a1513be34f6170816a97ff2ffc94e8fa88ca70c6426c86529a0b05440a7804d139e26b4329c02d02210da602b82d705a612f41b48a55059a293c17082d913ea045415886e10dce3d343e5814f1b9e194c528832919cb134426c89ce8ca70ac402b82d7059a0b4c52782d913ea04543708f4d02a2011c35484bd06d22954348818f063613042ab8413081610444d68a5314ba02d42d4854d87ea0f3a02bc2d705a612f41b48a55059a293c17082d913ea045445088a30636153428d851f0a2a295c5298a5b0a760e5c402832914b2135426889cd14a2035c13e81690dc61b0c4e88021004a26b405c8057001610e428286550ca615c225ec2d7059a0b4c52782e105b227d408a84bd0a3e294c2118421082e26b452e8a5500de05ac8c186e4897b100416b82cd05a6293c16c89f5022a1a440c78319080e12f436f8723098212dc2628a5114b2273420f901f1a0a294a25ec401149e0b8408a8691031e05ac25e8f4d0ece130425b8a5114b21c442138a5500de26b225eca4f022a0ac424ac151002a053a203ca4f022a1a440c782b114ae12f43b385571e9a1aa40a78093139d0da616b82cd05a6293c17082d913ea0454348818f05620c6c1b48a59092a101c3698f4d1f021b7c0b5806b00de) (ReplayFast.packedGroup 6 0x242a1853f01e501e614782ae80d301a447285f112cd01a62fa85ef11e1015e25d833508ad01161bf8f98805f0b5c16982cd05b20c641588a4f13ea063c01784010ac2011452b851b013a015c4d68429084e10742118a5d14a229545298693066a01a44e7810d0222098401087750e5e0daa034c2d705a600bc02b89ad084e29440228a570846294c19a842914ba1a4c20e831105620c641668a4f05b227d404e851b0ab610040c780690aae1dcc36e875d029e40b42298113022a025c52d842b142a01e428385090caa0e7a034c2d705a600bc02b89ad083a024202bc31105620b6416982d7059a293c0178045012627d452b851b080201a404b814f0db21e3c02b8a5d040e174202bc2b105b20b5c1698045059a00bc0498311149e0c6402b841b012101a618882b106320b6416982d7059a293c01780450126015c4fa806b00d2024652a853314c501a620b841b14a629740268a852051015e4fa809d14ae146c2b0805702222734034869315022974012842514a101a62b08401031e04bc2ab804d0dba294c0a7841f012e29440358095060d015e4fa8a570a3610040c7802100d2297434987750aae1a9436e899700ae053a034c09114ae27d4212842114a20d045298069066a01345df409381220c441588319149e27d404e8a570a361584200818f139e0434088802101262974212841b084229441a08a5514a601a419a8261009a2a3c04c85568127273c18c85610222008408680d306220ac4527809d14ae146c200818f0d26038c0268a53083e105c5288a5504c21c8c3ba86df0ec21cbc0498a1501d229641a58367089a11fa130c52d0a6a29640748a1481c7081c3498a570a36156c200818f1146026404f85570d623d340a88113022a046404b8a1514b603a40718a591f6214b41f18a54813b295c28d8561097612fc2598a51139a296420f8427084a294c4d68a5d013a341408a8261142902768c186d8808b00bc16b82d30632011452e84250842294404e84c10986297c4e6819b8bfe448204ec2d905ae0b4c4fa802f008a29742108a530a3e10a44d6804d083629542128a510ac210041668a4f06320ac4188809501321d1404e873306660d9c7aa834b14b6296403ec43500f9027618882b105a60b5c1668a4f05b227d40178401008a297421489ad0842294c026851f063215842128a51012a026420d8a55031e299c23185ff14be1a442ab91490a4e296421a8a5a81331b7435c81510132015e0358096808b0b4c16b8a6305ae0b341698a4f05b227d40228a5b02321454017856106320b8c326852900ae297c2ff8da30c1e1a1c3e2876b09da10ac23240578a520b5c16682d3149e193417182d913ea1454349802f0802063c18c84bd142a1a243e5877b169612dc4e6826114b10116017856105b20b5c16989f5059a293c02b8a5f008a19143398a6305c60274529851f0336296421a8464813b10042118417135a295410385332371011616b82d300ae297c017855b08020114211841f082e26b45288a55040e130404e86790b2e0ee42e785050f1610ac21a876114b20d2c296872508f9027616b802f008a108c2ad82d90cee0274282850b08ba3e441e8409d85ae0b4c02288a111460e642fe404585ae0b4c02b8a5f005e156c45082d913ea228c18c8a530a3e027418484350a0a14240228a6306d2151c26284bd139a285460f800a86d30e2c21a82d905ae0b4c4fa8a530a3e1a4c01785610ab610040c78369094a0d241ef8a550a660f621b4c2d7059a0b4c52782e305b227d4529851f0d2600bc200818f0c1e0da41cd8a550a663ee21b4c2d705a6228c45085fc86130b5c1698a5f14b2298c0cdc4b70d2600bc20082d905ae0b4c4fa818f059a0da4527409d85ae17240cd867880af172401782d305ae228445185ff00ae19e404e819b8b1616d204ec55b0772169c184850480af0c6401785611b460b5c16988a111460e22017c2d305ae228416c89f5059a293c4518319005e15142a7851b0a3e295c5298a6305c6015c52f84d30bfe368c307819b14ba3d3c3e4878f0b96165c04e43898caa3dca0cdc5a9013b3e8c33c405785ae0b341698a6305b227d4017851514b6146c52b88050a8a015c50a853d0652134426a89cd04fa294452c8611149e0b8c8ee86ab0f3d00be16b82d3005e066c52e809d0ca60ca41c484b105ae0b4c528841105b227d40c785972396172c266879314b21b6c3bd438985a60b5c017809d0ca6066c19484b114a2297420882d913ea063c1668a4f14c60b8c2c1863b099a19e452c86450a5e41ea1b4c2e30a5e18447dc427b89b6160a0cdc2d705a6066c531426181d2407a0cdc2d705a6066c52f809d059a293c171832904c204d426a8a59139a14bc3088f4f04a6475a130c31b05ae0b4c2038a53013a0ca41c482cd149e0b8c0178a510336297c260865305b227d40c788a111460c64188836914b2137429786111f723d3c20284130f8e29544d686a30c5e09c413d8a4d149200ac1d680b704c200ec57c436985ae0b4c52b85a9059a293c17182d913ea0c641588311099e27344e786a90c26293435a8a15022a14dc1b4878502d60084012806b208a26b235ac0ef04c11aa617191d70f3e1e847c08f4d1ea240b40a98a5514b6011c5634407813a0ca41c482d705a6066c52f802f14a20b644fa82b1074a)) (q (ReplayFast.packedGroup 6 0x1c8a3d2c86b12a21dd637a82ef1535167e2ce859f12fd1cbe4ed8a0e8d8b254c436895d096a1f021aec5691f1e06d42b6865b0cb218a4178800704ba03cc26d835d0a0213cc15485dd86360e162ed8d0486bb19147c785690ada196c31482f1036a0974069865913520d74362800701e64ab41c245b781161dca1c2c1b50ad215b432d86591352136c232921b070a0c6c68285db0af60ca449988ab127a237429d82cb107e033c028859f0bea1e921c2c1b5055e177426d81b505520abc27d85b70652161c1c291288d8b06d42b68569103621ac456894f0dea0b0c63f85ed0b02486c52645b7837244a21aec35d068615a47c781b50ada196c32c862905e226a42db800704ba03cc26d860f00061914397863319460abc2b186c51a0a0ac4033857d0bb631ec52684f308160cd4427846110de1f044b6472f86ba0d0c7c781b50ad215b432d86590c520bc44d4800704ba03cc26d86451942328c15786c5056234142be85db149a0ca4279852308c234ac2b184db08c2102c42791290042014c1b5872f14921a343ba4a49913a25b445d8a4911ed34ae25d84b512bd34161ec8f5303e614ec672c3e90651328e2ee858704160f62650c56d255926a60ca82c9026626a40eb89f298ff25444a782ef22321f143e5875b0dce45fc0b4884102262ae263dc35d06b20d7c25a8b3b1165213e28e851f109d29364358951111a237c456818d0dea0bbc13981ff13dd286e50d8119022a21d24b4c689223214bc43947a5831e1e944b4893d12b6253c526898698eb0bcc32d4c558a7a0bd409e818693330bc412f468582be11ac56980db10190e2642888370712210a2f1c5610799154629b92c70d09015e29b8056851726642a885e30ce2181c145919c983f14e419445518b1a19c42a84c0988ee09544844bff8ae636625f3c53b1efd2f5e26d912301ee14f41944bd19aca35ac1eb8c3c8b97186c2e5868a978b475c2628ff301f917e62fc822097632ec40e88c54972b0a645a5c2310bf23c9a21bc3bd086e13441a34b33947208cc1188bb6965f2bac1ac4b238bd2110a58fd009053e277258dc28921b1111e2238d329633426458bd08f1bb12c4601d80a123fd20461b8881095f719c42d94af9811648b40464aed866217a48854ae18002240a563c2fb22892aee71582331c0129ee53d8c811ac211346b74a7b94be31fc2288d5e94db34ac690823318e929963e387630905297e227844b18f50ec628b83b08d17186c3454a578102062215fc2bf14ca0aec53642bf85860afc52b4a038ab244121d8c40b07611e062fa80cf0f0128062978a5e93ff280c4ff85190a3628024ffca0313fe148453d4a038a2e147428f8a0287630cd41d84a8f80fe4562542c9b31b2505fe00283fd02fe07c40474a8183261dea534c53b0b8d298e11782351aad297e3468fb88c030b4c3004a5d8b520f2a52dc38911792966576819d10ae22ec457838985d60e2236dcf9900521b6c4994a55818603144714a5395ca31e2528c263127e24cc46e88fd102624d406480d90c36320a526c4050d1a14cc3a040578816145c02b49ef8d1a3e0a3a0c51709761dd43a0877093db27bc4f68ea49497328467f823119a91a2e174868a8b97172c2404a49833a282a51ccbe7178a302250ac3350a5e1a34174861b15f63ee24fbc68d0a5e186c7dc45a78b4e19fa4fac6570cfd180614586010475277e177868690cb1d3c29c8864939f132c26691ca939b156c2b084a69373108419449ad876e0ca24ccc5e320c5265e29d853d011d04862f1858d0241259e1ef90a68cdf19bc02187bd07c643da248c4910651101e100840691e327dc03148a387c60e7a408c35912620d5a3ffc0bd0912041407a478b89ea1cc23c4c4d5065118f601f863c8f0b0fdc51c4653883a194a3b9c5911ea6171c10787128ed71214194469d82c21a723b4c5390a151d9e5918b17163e037c58c475d8536099a051c03b01451d161978fd88bd717ac1988f568e671ccc00e801900262c22399c733165e00345df4733802a003c5884725803a2cca38fc4e909d63a7a37fc5610dfd1c7610481dd21f6076a381c53d21e91ba624b8443087e1b763ab919f0a7645b419442a18566087438e871705411b6e72b81b314150c3e0ff82bb061d1b6626c84d50ac23e641e646d784de036407e46d585e61d2a2a7c02d0a9d1b1616387fe8d7314ec20b8328846f17d481280cf046d1ad626b86428d6714fc19146b1a3fa42a40f084c90a7e478c19446ab89a64bca354c3bf09dd1a661e48fe08cef0c4418d81f28cab17a421f84870651194e04190688bfb082c7d681bc8ba709fc12f8311047517461de84ee8b971d8c3e34259836a096431345c9828231a40a14557902211022a7c20d22c5151e2978dcc897b14bc5ca447f8dbe05a223ec0e70311115e10c8281055d1046062851b0daa053a203d02700961a621ecc5910b810f4603682eb0a8a153c57043ad805a043a08ec40502390e6e2f98a68804f174c0139264871314dc03992c886d33d3c38181ec86cf0a340de43418a520ba430982538d0e094c317430985ce14d40b641b795ca06dc63b430797a226e45eb42618aee366a09cc5b1233616d2071cf31221e0a3c84b9086813b132c1944099859a0aba04bc1391af9025620984c3004a09d40618ff881271acc80b89968123) (ReplayFast.packedGroup 6 0x1f2c30d868d0a5e001c5788d5915a61ff426a84b31d8611d4237838521c6454480c84f31b6a3b2426f865708021b44903887a896739348cf8757065210bc1f58ec886cf21cc322887f014e0d74131886105d212f43e6861b033621bc346856d000e000c2b4865b146212cc56987fd1636217c159826b043a2bc47268e871c0e417c0fa81c90362215c42985ab06ce00ac43b82070fa912ce00380031462098c4308d59043a217c22bc60504790d760cd886f10fe1a34439852f014e15b400380030ad219140698a2f01ee03cc42d82410506135417689990cb619845188da309be21e430884b70a8e1f1c3e686a30ec612041ae8e87037e215c226c5ab0b810d7621887590e1e087c13b82b30c5a2b5c118905f1bca07946fb419b90fe21cc053856d000e15a4222843f06ba066c3308875085a0e1454c8262870b21cc00380f710c2186c7668e6f049a35c21aec87f10e6029c2b680070ad2196c43d835d036a266407b88610c360e142f685f52436217a1c2c4450ada0e147ae860c86bb21ec22288730ada001c30388790bde18441ae83850f0603da1c2ced71cea098c6bb824d10c10d7600380f30ffa098c5698d768337001c2b68445087e21cc259887f014e000c322865714620b8c0cd88790c22151c3e386a30d861a5c42f835d01e61ff41318ad322e209f46b8844f01f90d762228a1c833721fc00380030cae28c42b68445087e21cc05381b50c02217c0cd861b10c2098c12f8a2f01e60c4418a885b17d619c40ee8857037e44a41ae8e811be208bc663435d88e611148fe90a91d121134661419b8c02217c00380030cae28c42b68445087e21cc053819b01ee218410e8d591d9a2b4c23a87fd1d8608de8fe8c8a8337191443f88730a5e001c001865714620b8c34387cb09661a34053826301e6136c22b8a82814f15b400380030c8a183c3148f8f036a08dc053819b10e621fc297868d06ba21bc25983850cae28c417186870f9618dc22bc53b0d720ca44358401083a145c54087d4870b12cc43f852f0ada15a4322866110ea0b3417882a90a1e10b412e811309da034c8da876c86bb029c11b8f8f000e17fc269835d164611921aec4d30bfe14ec35c8aeb06520d0c533419b814e08dc7c781b50ada18a4307856f000e19141c282f704ba034c07984db0a4a115c1ae853b0d720ca41f0819b12da3ec408987748337001c07981b503350d76307856d0c523e3c0da8237014e0e1400382f704ba03cc26d852508ae034c2b486450cc22c8c16682a902261dd41ae452585ee0974069856d0ad2191420083290a76198416682a90262205c0898775130210543fb44578ada18a47c781b5070a0bdc12e80d3031a08dc30785690c8a115c33082cd0552205c089877512f225ec4c084b30a1e1a4c2924457800e15b4222843f1f1e18a40da838505ee097407984db01a61bd40c680a7046e183c32286570a761ae4194841b07c2141c08987750f4a25e449689810a2e12cc170869315e90e160538f8f046e06d42b68629000e15a422b831106360b3412e866101e614ec26d83850651115e11b84571f1d16de2598d2b1269151628d85171081115e1ec863307131754340435d92da17fc23240a79f1e08dc0da856d0c5215a40538661059a171c40b8f52814f15b43148569014e0cfe17b85c6840b22f44418457040a07fc46885ab113d029e11b86571f1e18040da856d0c52183c322825d01a60cfc05386f506ba24cc1c44457918247cc44143898c1e000c496895d11ee214444e82d91ea616ac40b88bb11ae023c52c8073037e313a1aec0a7046e3e3c2b686290c8a0e2442882d906b90e2637a856d0c5206d412e80d30c1e0bbc4ef87c90f961e3c373816d00d647641c482d9055e115c0fa82170c661a042cb85cd0fe601bc4ab40a79f1e08dc30081b50ada18a4307800700061914518887310fe20bc42f82e30a5e0b6434382af1f02029c429835d88ae3d4a053c1f50d1a0b8c8f98193014e1f5410d8876867f001c2b686291f1e06d412e80f301a608dc32b860f0c8a0cfc0019129005a16da19fc33f12f221fc496895d127e14c41708115069612d40b484830ec61b8a19fc5450d8a0cfc48c835d10cd1b16439892106bb04543ba433f800e000c25a833f146221b4171834b14ca1a1a19fc4b50eea277c08a87c7123a1d8c1a58482846f3e3c0da856d0c52183c00385690c8a196c32c82f104ba034c07984db06ba1ae411b8549067e151442786c5127a25dc43d895b096a0d2c53289de909f20bc4238545159a20fc4ef84b514c915260998ab88a8b15142a446c5846e15a42b686591f1e001c31481b50cb60bc412e80f309b60d7435c860f0c8a148419f884f0a93152429785330d8a24d2427cf8f0ad215b432d86590c520bc400381b504ba03cc26d835d0d720cfc290818f046e1a34069860f0c8a213c499c2ef13be1f2c373816d00d61dca427c87310da213c433433f8d7215ec7a942378ad215b432c8f8f000e18a40da865b05e2097407984db06ba1ae4069860f12f221fc4c3895d0a62063434789330552065418d82b1058e0b2c45d88f710a21484427893f083e26bc279889d04e606744a7823712da0cfc9568460929f166c2bd8980909f12d41a58405109d24ce34786b912ba13ec09987150652214449f84010a4212d41a5884fa3ea))) (q (q (ReplayFast.packedGroup 6 0xdf4123c3c3068508160a98573040908de45d8611116d081610281530336029c2b685690586098c12383590eae0d9c1ae81b504461ad457582370cb219c41f586851aaa35442d18d4286cf184430a891686bb261430d8912848f098c6a782470d0a245c308912312250b0e1028153014e15b40038569145e03dc07982831332097c32d866106220c541538e7d1bfa0b0c46b861111a62fac3388ebf03ba073c44f42c39c8a39f42b481eb18c6171c1fe83e906520414669800f171d08160a980a70ada001c2b48205058628bc07b80f3119a0a0c4cc865b0cc224841538e7d037e113445942c392f2098c4848613048e25d41ac875707ee2baa123cd4f04aa3912111c35909ae263a102c57302a5079e143921a82a7066c37a80a7000e19140a98e4d03ce03dc6ac8ad3040a036c123881f12f2277c3e386a3044612cc55142a39c0e007c00b8eb719ce302a111c4b109b618bc4ba420582a6029c00381e701ee35640cd89090d0a08146da90e31d9a11d4761835909b212ca102c0a70336054c0f3800701ee35641028645122e2424342856d0226485441d8117121a195c15389151d86148423a846f0f823b34200815b09e5081648486850ada15a432d866111f60a9c76184751d9a438c6da8115131a20ea0f3c0a702a615b4003856904c603cc14189990cc2001c07982a703633b0c0cac5771c99054e0cd80a7000e06540f38205154a0a54003856d087e1bd432282630362245c48289090d0a277c3e586e702a646041118475085a24341538e9b044a398a111cea7044a39ba0a9c6f50c8a098c48b89df0f8a3d343ad82ef121206c44828295000e15b421f818d0ade15a40898a3502c2054c7378e2d18e23d940f181e50b8e0d741fa83fd11b23ec41638159121a045c41d4153852a19142168223121a1c3438486570d9e1bdc48a811f0a320b143b780cd24ea054a102c0a7000e090407b8205049a379400d81b684ef10bc6b5422781b6093449082991cc1079e0538007032a066c0f3824101ee089c49080db0409089e10e820501aa036c40f88e722462872102c3791a7e0d6451641e783ce15a42b6865b0cc619840ca80a7040a09dc1138e270586087c382877705463c2c3388f0d002e1ca460e8a371dc90a8e713861f1b9213ec15142c3840a029c1138e27045e33e2113c0a7032a089a153c35909b2263a113c2a3085e089a151c2a7194e003c00e8b6f05463852153c01f0022006c59b8ce905470d1c7cc83810e2909de003856d087e39bc2bb8efd06b20dd44c7420583ce15a42b68661032a066c05386450a06081414c88fb125a098c17780d3145e0a9c113cde5003632ea102cd89002e007c5ea8f3d1b75079e0538a34832b066c37a80a70ada001c2b48645032a089c32d827701ee245c48489df0f961f347c086e7146a23ec15186851636236415982ef0d1a063414c918100d64364134828d1f5e417c0f3820485472a9c6a542778ad215b4113866109be196c0ca84450336029c003864504c6034c51780f30506135412f8da3131e0b6c188831504ee0a8c54582a7853224b446081eb0aa10a8e3318e611bca0a645ca8e750ce239cc0ee81cf115109de37a818d0eea05a44bc88d7125a261437086e30dbe1a4425b87170d461d8c24084310eb21c3c10f82b304ee1c6c151862d03ca08c46f24227814e001c5528295032a066c37a818d014e1914131891712121a3417789df0f961f3437381b10d0a2c6c46c82c32302089c1128df7045e3332113c06b1cc237946cc822704520a9c82f81f503ce07cc45f42c3832a029c131819b12121a1458d88d909aa28d41618de5045e32ea161c19b02c2029c13189090d0a245c17786f5031a19147b281e303ca0b0a1aec227045227ba161c2630006088c38486f70586221c1468f61038600ac0d1808918ad0b0e0018273034227bc62b82b1057a0aec04488a5155a1eda0d8c6f504c6245c4ef87cb0dce0bbc69f8d4b0eea05b4089806b03d60d7445f419583360634053800704820b9c07b836712f2036c69f8243070a115c089819511760b0c5c581b111ed0b0e6a58d2d039e072455b86450bda14944c382c321ce19a20cacd4b1a7e000c164819506260c5417981db11ae069c0f5889d187a415c0de45259a5a352c1668671055235d418a81cf20fd115e14a8979088a1bd468d816921c61b843718d710eb61a8c22b85ed0a8e17fc29289848a8f15b42b486450cb2261c099917f10a1115e696856d0ad235dc5c58f371696137c91843858ada15a432d892d043a115c47b4367888a1bd42b685690c8a277c3e386a3070a34fc6a58d2d0eea0d9c1218aa70cb624843318b951aee17fc4948525896e18b21c2c0d501b6093440f8de5163613b447343678dea277c3e586e705ce34fc6a58d2d0eea05b4089806b03d606c41ae84ed11790d761798677055106c616382a9062608e20cdc0a70c8a21cc43f819b10de0d74131886105d2186c25e87c70d860d9c1c281b10ffa2b4c25c826f0dae03fc69f8d2d036608bc429885f050e3d720d8c0a710fe066c437835d06ce0e14439864504c6218417484bd0f9a186c3468b1b10be1494131886104d62ad469f8d2d0452417c6a581e5039206c442d885710a60a3436a452590e6098c430861b049a3794276c22f036d0e1614a88730c8a098c43082e9097a) (ReplayFast.packedGroup 6 0x17cc511899a949b171448988d9120a17cc0648cf3190211ec6844a1787ea1cd22a3c00701ea15b4313881f104e202c40e880d0c0617cc30a8f031e2611d42a3454d9aca2e2c790437f8a9a0dfa4efc7570c06174c06c8d651a5a35644ef8a528a9b029c50b8a4886ff0c640da8a35014e15b41bf854d04fe29342a1832914922a04340459b904a200c2cd8828953302048d44a819472182a526c54d04fe0dfc18c81b5146a029c2b68a4d21ca2a043058a83151728e41944a838ada15a429e86609503029c18c8a4d21ca15b42b486810cb5295e5118ac9103929360da8f8f014e153418f831304c605bc0f98a968f3b188c131454d86320c7c18980a70ada15a43ce800701ea0c4c0538189149a01fc2a68a96949b029c189800701ca153439a8a35065206d41bf8319063e07740018061079e210452584d1068e15b4313835d178e00746094a4b836a162251cc4d10b1115361bf81b5000e03d418980a703120204019800306320c7c0ee8061010e28d4194856d0c4e0d742a683d310822fdc5e68bc7162a03ec559454d836a447a1bfc313014e001c14080f50a9a0dfc2a18a5686ff0c6418f80a7062615b42b4837f0f3b14f433082a9078705dc0f9914286ff1d5c18c831f03ba000c0538a35000e0a1c2a68a3900ce0a0407a856d036a189c189832901ca062425890e30e6a02841e5804506fe1ef43408a4b14ca1cbc1e1857308ad0f0e14083c302a61e7473085a31c8d1e761408c0904aa1e7474043c394da0f0c6eb8c091c010f0e53683c3149a302464a4a6591ce236452cc5d30c05293655d8a6d046630246f14a4b932a292c5b7800f194d292e54f875711423c840e78f008f3b0a1c14081b504d2244c45288d9107624542f881cf0f3928e618f81bb01711536003828101ea15b40da862706320c7c0ee8313146a029c00180611472150c0c4854d10820d745f4801b178d28e60018319063e07740308313146a029c2b48a39079e0e8c39a84f7030928e63ab800306320c7c0ee80610ada06d4313884106ba2fdc2bb8c18940f2ccc51c8a0717b928d651a841b0e8d292618c83130ada15a432d8659027a0aa251ac9e5014d1e0e3c18818942f28344c64a0f8ada15a43a582110cb60b5c157484f86224192420c841109e22b2499c933177528362b685690252049c33049e58ad217042df83e905f610640f9820b0b0d261e20c841d006e261c400436785f243ba1aec36706ba25d24efc22f1e410d9e1b389790c2624224d5c2f925a926a613e8bc4930f105c5b68b128f07207c4098783100516e600380030b7125fe5fa89578aee305a4a7cad5115512be01184ae916b20d445080c31005213e420884f10692106420804b116921063e9804f108124ce50681cd039e2f0a45cc7e1043a1f8a32fc56d0ad204a432f48b5909e1f9a3d2c1af0b0d167e2cf87a4909f26ac02887da905f26ac56147d58fb6009440147c9842e27923e2c835159a2cea12cc56d04b11f064498881111e1e0c445459d809e1674884465f824e197a3d2c8b50b3222e23c7c7ef0fb61fa43f2878386962cea2e2c0d90b891dde104821116862f3a150c2dd05411dd612591b28edb272c28890948ec70fa40018569011a10a42e140ab87d2000c0f780ab01191d6e76184751d991ca6394885b00e21f52394c07300de1f7238bcd3707ae30ca382c88701b6214a36bcd4b1a7e07ac61e46d18006022420e808e8d8b145428888408d0f146428e89428d0b15a420b841b0b6119a62b6800702b615d430146578ada136c313800702b60d6430184d51f3215dc7108617803e3b72302ca1d0c15180e55e86031cc611d4737460388ee11ec72f45d3849e09545ed45cd885e31b22e2cabd17be0de22a3cd57049e35da292cd2d003e358a27dcd71049e354a279c68515a61ff2276c85b01ae201a25bc4d920e512ce50b858888ff1624212858488e739841278d4a88db343c1278d1a840b43644af41f982820aa20cdcd2102a7298c63c40a7814e054c0fc819b12f2098c30c8908833711cc0cd81f912f20bbc10286f5014e001c32280d301ee03cc141899908da2482239c47302a507e60a981f908e715d4730446f91ae18444694237925a184449441f9840a054c05381f9046e185c131836706ba06d42b680070ad2245c127825108de23dc90d86010c06196421f8223157911be2768d1e846f054c05381f904c60d9c1ae82050ada15a432d8601046e245c496821d11ed08de30b815283f308140a9819b0dea029c2b680070ad219140698a2f01ee03cc141899904be196c16d8311062a07e433881dd046e0b0c237860108da236a237c2c3031a11b446088a903ee0aec88c89ef0f9609cc373888922e606f401587e288db0a640b486e708d90b0e49688d7037e22ea11bc2370586184449681bf11ad0b0e49481bf11a507e6053800701ee03cc141825f062a0b6c4cc8a2f01a608140a9819b0dea06345f585d3070a0b0c0de846f0d1a184449488d311320a640fc446f831a24b446b8985113a0a6434881f983f211fc8f942c382a6029c00380f317d603dc2e983850506097c18885690ada266432d86810cc20a9c10282c3078611cc22bc457045e08c46794457a5523272161c00701e6041416184f28787292c55d822f14950e1647b861111dd0b0e2b6800701e6056c21f92030b8a)) (q (ReplayFast.packedGroup 6 0x439433047c1886a3e923d5d1db0b8507f60fe82070fb91dce52b87c510711cd605185410ada15a40c18c6921bd151e0518541048d05f6051854102fa091e2658823065105f605180ef04c60be412e8281020f18842c440cf94ce091c34040a787ce0d5a051c0a7146a041c0be8329019e136c05182a585f218dc12f40a38e6a028c0be80a70ada001c2b4812b01ea4a243e0873a819f029c0838f8f1f661cd40518a3502fa0ca40038773047a033c26c84d1224a0394152831102b2151a3b9c0a7020e3e3c7d98735014628d40be83290ada001c2b487730f5619cc87282390c16135409587c187ea4a3a3d5c56d000e181c30484d504720c4407240cf814e041c7c78fb3014628d40be8329019e1dce1e1873b8ad228cc0c240cf8ada15a4067865b014e041c7c78fb3014628d40be8329000e0bd4944907301c9033e05180a7131a033c17a8a3c819f0d647c78a3502fa0ca439d84dd20e6033a39dc735014615b42b4846706862f9c3304735814628d40be8329020e029c2b680070ad210fc0ad8a4108b6134c7c78fb301ea039494483110cb6472c340445788ae3b048118dfc8abf08f440f88271016204c41488190be20d2c22b8ec08a37259442687f5116e146c81344b7804200a401288850fbe085c0de42a58ad215b405380a302fa4a243308183146a0ca42b7800722da20c47d840a3814e28341528a3502fa0ca408380a70ada12dc05184d709a246743058f8f1f66094e1ae8a808147029c0518359096e28d40be832904a6134c2af89ef0102041c15280350bc7284c2c4455f820e029c00381710abe03d2129c359096e0a940518a3502fa0ca408380a70ada001c26e825302e205bc07a91db07fe097c39d85030c6a0f642d6909c84a70a9408384b70146029c1ac89ef010200d450982530b0d12de51a817d065213641ac84db096e1f02152ca3502fa0ca415285e3096f136c25b45e3800e05f405382a5146a05c4194810701ea2a3412f455f9f1e097a152ca3502fa0ca43d58773146a05f419481070ada0a9426c84d709a2157c11e82390ce6181a2afc107014e27bc0ba825d21c628d40be83290ada182c2a342a5820e029c3b989ef02ea09748f588ad00061dcc05180a713de020403090e3146a05f41948107000e3ecc4df84d31f32157c0a182a504721cd44208a170bc51cd601a800300c21cd44a0840714ca295c0db8bbc8abf28d40be83290146029c3b989ef010226fc2698f99020e3ecc4568035000601848718503079a210439a894114aa157c203c83b114a23f448287e10826031428d8025080d29562b98bca93df028c0be8a35000e000c1ff85030b9126fe05381071f660d74456877321c6000c0308035128200345c185771745250639a8bcd162a03ec5e348ad8ee628d40be832909b61f067c780ce8cd3136c25940cf946a05f419484d509b6287408380a71f6619a42b6860b12ea2424423895f11ce033c3c1c5f313351dce50680a68cd319a432b4735903e20342efca550c05063e0c981910f9d028e51a817d0652063c26b84d31f32136c053877302ea1cd48718569141a2b3c30080a306360b5c33982cd0cea0f2c2ef86db8afa16fa2efc7570006019c3c180390f8202e413c86db1082262c55840a3946a05f419484d709a63e640838569055e22b405185e31282177c2da49418c761a02456c00304260824046418f820e15a40c785bf04a715b42b485ab042a1c6432d418f814e1dcc0ba810702de09741ae8a3502fa0ca42588645031e25d4484897912a609c4174853304a5063e3b980a7020e05d40c7878f0ada15a438c82af0b8b19d432d418f814e28343b98175020e05bc12e873521c6044c51a817d065219140c783cb079e028c4df81bd223d063e3ab856d0c4e180c1ae84b10006019c5418a4d108201fc0c788b7109a01444a6418f8006019c3ab8603149a12c434882710b8a22bc41a889f115a22ec299818f05ca100c28f8fb88b8b1d5c59d8941159a13642e287f89283063c1608051128223144a8853305ca07dc4f74a839226240448b883b114a23fc348853308063cfa52ac5d3149b2f341268c0a944709343ad45478ada189c26e8547149a288a3c7c0030ad207bc86947738ada1e3c3b986288f8b295c52a880a8f1f029c51a817d0652041c7d983c303120bec54b455d8c162a021e1c00701ea449426d907286ff183c26d836706b905f60838a35014e15b400380030ad215642a1853d15061d5c1d184430cb20bd416682a9024e15740bb817303ea0974314817d06ba190c30085ff0ce2299489183db0af6086c2d58f9914a201841e587c50f1e1e0c420809482fb15a42df8003043616ac030817d108216a41e7417d97ee05f460e4107946a029c2b48313063e0dfc0838aad09b20f0a556c37f036a0a342c4410786fe0c641898a35014e43945418329020e0612524c7870fb22d3c400437f94920c640538313000e439454180e5036a49cc1bf4a9f9cc2395c48f88b1037e23221e1c3c3065129260da8a4923ca0dfa54dc80b103a1fe43c088289493438c1bf81b5014e0a041438a49141a0d743388a811f4a119c1a185a90b052a0600380f50ada189c5118a81104e202c40e880d0be6295c4cd4a819502244c46c89050be603246844a8181b234fc5298b8b14aa20e2511c00701ea25d4484895f11ce) (q (ReplayFast.packedGroup 6 0xc15e8329084602c40338129054102c60a5802701460a84013814b0146150415e8329084e0d5c058828b02fa15b428084a7094a05c456782d70c4a06d415742bd82960a2c0be80a30ada133415e8501059e05c4172414d8d823fc47a687a9029a20e4426839b10890b9601380a72582052c54b42cf8a82189490c42bd8146052c01382a18ad22a3c2e3414b814e0a2c62a8027014615042b680030ad2107419480b3029644fc547818709120c4432d815917ce1134033414b8146150401380a7083a02cc38886b306520a2c00185690a0604a437f848d02962b1c2e085ab14ba019a145c0a7004e028c2a082a1083a1c4419484cd05160af482285828517283414542bd8146150401380a70542107405980ad057a0ca42678795099a1324145856d000e000c2e48143091a0b3438c83ff050e0f043058680857b2b3c14540b38652133c05942a1804e029c2b4856d0cc20bd49608a96816702d405982170f290a2e05380a30a8215b42b4818705ea1982136c9cf0d0109ae1268a7b11c6087448f4215992e27b493188e2814f009c040807f152d009e0be80a30a8215b42a3802701d2133c194821504d6029c31284ac84d708540518027099e03a40be85410ada1cd431284a8842b028c01380e92245052e56780a30a8215b42b492890cb503f6797900a804f009c5068027131a009c32f80fc809b132402640fd8ada15a490a865a804f151c01a80a30a82000c013806300c203b410a85ad084207741948319099a178a076c0ed015708442c3409b8ada181c11e404d886a407423083b70685009e0138547006a026c02686010b1101360268027133a15b42b4865a804f009c055854701db00d42c18049836a0d3a013c04d0a8e028c2a0856d000615a401384c90652106c210839f0686407423480490c1219cc3e24049814615a4001854109920ca4210841b073e40742b685ff0cb1009e02481c7014615042b68773004e0a2c3058933099a26e44204027804e01240e3817d0a8e101c1378773113602ac01a856d0ad203b4188831305ea06f432d86810b5221045998ab081db1dcc02481c7014615040768329084221042eb893281db01340518541030a034c02481c7004e05f42a38407099a1dcc1378afd01fa1b047a681c70a36226c7cc8899192a007c65740ab809a151c051854100060c540c380ab0432083c046841b019f0ca4061c4cd0b1102ae02680a30a820c540c385470b0613340558328809700d480540498a8e01240258211042a161a024c0270a8e00d445587db106a1f54061809b047a01240628f491161030e41a88b5009301245844095814615a4338828b1ef216cc26489b8809715b42b481df03b627a42e24027809a151c01a818f02fa028c2a08645101a204c3e787f90096200c0ef8597012a202c13582bd004e076c4f483190cea203c0de882905ba2004347876f0406439a013c1f50422082410a88011566009c4124095859e26840ed404b90261f3c20987f9006a063c0258095013620043c3826d0185026e14389a1037902563e787f9009608040e38813082600d40c7880b06821e1c4008095037a0c4c18c81b5030e4394413806b101e1a4404d86a50e41025618d820b21ca19b4407821d17f101362a3803502fa028c2a08113009a06d4266832901da025440687cf0ff2202c13582bd0542071c100804b06821e1c400857d037a082c412831b100e1a4c172814b15a21dcc2cd85ff019d0a8604a8547009a03b440181df159e19c425b40958a8e013407680a302fa025456782a10c6612de0da8035058216ac5098586858300d445588a10faa262a150c0a3099a06d4089817d0a82190c6d1867121e62bf40ef84a9114a228441a88b101a609bc15e841081db180456740958a8213341948401036a00d40c7809511ba236441c87df096e09bc02580c394fa0b0204ac1b5022600d404a80c3107e012c3f240c38a82133419481c71082105c21082bb04ea10040c787bb0986030c012804b0eea20cc421884b0496093c076885081870aec08987d30fe61fa40618693113622e409e87f10a2a149c7b7814e812b0aec13a803505421eec1a08029004a1f643e981bd018607d404a43418eea2c2c1178b0885430aec13a88fd107e1f940618201012b2a1c44d8bb90496052a026c1130a8e00d40be8645104622b40268fbb04320c6414381db0a3a025449d881311fa20fc3f288dd0096030c44d8899177102560be85470c8a044c41188ad009a00d47dd828704320c640ed851d0542209c3fa884d106223bc1008094854305f42a380350c8a044c41188ad009a3eec134828704320c640ed851d0f76063c34884c1110225043e7880b04020a84407813d10420d044164941804a1f4c3ef80c3113622647308bb9039a325244dcbbd1932073465f4899849a093c4d447bb901a1f8441d88d901861eea440c8330eea1304348818f0d4e1f3c3fc8413058120ce7308b61039a2c323bacb65170e073458746a7849a093c93f451d806a229445b88ab116a228440187d516522cac5968231049a1a9a026c035031e2264443888b10021f64419869104fa009420982c1110201340ef42c185820804025809f161a1dd4587404d8b2e16ac2d6889b111a1474162876f009a403a456c547230920c63fa884d009a012c4a689e3116d208e2a385828f8b) (ReplayFast.packedGroup 6 0x30c02480a30ada15a414089990bb2196a061c04b047a028c26484cf0ee6079c26680490ada15a4921854723be0a042b1826d0cb5012e02581e70092009c0518569018615242c282a107120e6a0f3c3110a35030e051826d009615b42b486592296196a028c0c3143e17bc477404d836a425a025c04d0092009c05181f90b0a13342e282f300960a042eb92d48097171405180270162012402681e70a0e07e42c284cb0ac20c8c02882f32582020c266804b099215b40038003035e13f482982a9063206f456589cf24a6129c2d845c58146009c024804d03f2161426685070ada001c00185690b8e17141fd85dd06260c6414082a901e2189482984aa8bbb15a42e385c507ea028c01380b1009201340f3850703f21614265856106460144266804b099206f456589cf24a616c4253899905e2175e921825c894f15b400380f10c4a129a2e2c5690b8e028c01380b1009201340f3850703f21614265856106460144266804b0ada000c05a80670bae0c444e786810b89175e05880030092028c013804d03f216142658507099a012c2b081e70646014405a80670ad2170482285c70ada06ec15782cd139e171632c82c1872e0f2a028c4cb099a13242b0856d000e000c030803505823eec14089cf01e218941e98051094e250a2c2c0030ad20ca42d782930b0916be1f488970515141e0268049004e028c0018569099e0a348aa828b03f22aac2e0829385e6290a0fcc0a30ad214fc28e829303f1013605185490996133c26685690ada198432d80070006009c09f8407009202c4026804b0bae176407885c50bba16bc28345dd804e028c2b68007000613f41cb81ae8bb34b54188826c8baf028c26584cf099a158402480b1000615a492184870a8e1e5c28382810b8e0fd41cb81bd00ce02cc01a45498ad215b433084070652152418885dc8b5f001c2b68199000615a42b084cd090a121c24485af0b8a0af452e913100c11716131823d0006019c25385c5123d129e001806704c608f42538051114a22dc3c188a080a3098c11e889b036e236441d80511665171645888e3120a087444d45b18006019c45888451286014449945af8ac215a41ff85c70cee09b22d6c23d042a32fa293c4412431012e18f82170095140e34786911305012611e804886070154123c86b12a21ab488c404981460124388824705421474837868080ab0154181816b0dca1b9c3a687cb0d1225744e5897a80ab21b443a851113960e3402a87488607063418182ef05ce25744c2897b122e100c3b68283098a20b2123c0a3048e0122061c5f5143d0126024831b17c6161c2ec868105420ca406180a28093028c02484cf0a061474293459b914a067446c450381460124267856914960abc2cd83290a7e140a2cdc5690a920bcc2c2c5c10af3106c2e34549816215b42b4865b0d02175c2df84170b69151e2b6862483f3009c0518007000614e40fc4503880e0a4e17985c6809301242818293055e028c28e80c30a4f2f8c194451d85420b34203451b85b20b92149c1b50525012628d80390092161228dc3110a06028c2b6851b0c4a13342ed92d906521a04150451b8626028c84b85888a07028c80385888a0332e42bb8cf2891728ec245848d04c507e60fc8406809b1f040268804896f14dc0b642bb916223244378905103a25944b682bb03ee0b9c30986911f8112a600380f110be2364471880b01aa29ea253c23d11be23fc3c1894c88d300dc3ca841d160111862bb8a9e889b132c2138328880f028c2b685690a7219820d7c4cd099e189407892188297093411240b1814615a40a580b10e22132c2138329035e0a821a0c861120201cc45f4213836e336c2ba8cac816302c40a58213015e028c2b483410b061334194839b8a7e16fa1a0c0b10296084c05180af0b560a8419484cd0b1206ec4e7884f141d084e1098a13079a0c640da91cb13c1084e058814b0426194c1a080a50146161c2c485ab099a0a8419442138296084c01380a300061b44047853f07360ca2109c2130ad2411405b841d0b850f3650983c7836a160a1cdc4cd0735052e051814b099613342678035073706942c443418ada15a48ed8c75035f16ac2df41a58996133450989cf0b060c644f0414b8162071c01380a30ada000c2b4814b0cc616ac16b828b05ea078c10491db03ba41bc179867107aa1c4429f86611476161c2c184df0af206bc3158341073615dc1e381c11cfa069474c43c79dee069475d439b9cc2070473481a51c8d0d061a085771cc207046ee43419c3207046f642f58ad217020d2c2310bee0692145c08b07fa33920a5c0b100060a84194814b0842487c03182d50bae07720a5c2a1065202c401380030ad2052c427828b082e022c3d542e58ada15a432c85490cb50a2e00180b10542052c03182d503ba1ddc194414b8ad20f1c2d840b1804e15b4001856903be02c42d685af05420a2c0a583290d0a022c2e18c7523b50b3e2458328857b0c8c1e642a1814615b42b485390cb10a2e0ef80b10b5e15b42b4821313d2196a0a5c1df016216b40a580a28163077c2ea81df014615a409c80b10a7e170a0bec72910da1fa403688c68163028c05883290297133426585828163077c2b485b105ae1ddc0ed40a790c61f8c03688c0804f052c01380a701623f7c7a940b182960a2c01380a30a82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3afa4cec91d12ba19244ad4611804e41bc33c4285915a009c11f8993133a24744ae86490c3618444ad890112b20a142d8499d86a215d47224993885e39324c3c351109d26167cc834709961c524a0c97b115a27c414f8941055925ee013813b1bd1066e11e80070006236c518892103aa035c0cd494d89ca13ac6d749438aee213a4a0c2351b6524ce11e8027047e213c22b88da91e315dc6c648b78aee37f21e4c3c9226922d62bb8cd2916322b4013823f1afe37a44fd8dfe915b009c704801b19b9228e001856919ce0efc88883a10de60e041f1489b8ada001c0ad8489025603ca2ddc89b114616ec6d248a385360a646e8489b9d063b5414f8db08c9f193c7a34899874a11141c988979eb63f12357d087214a11ac1ea914c8cab05cc194458f8bd219542788440807f00fc4784565817e159435743f38b1e46521f1c3e307e510a6214808c910308cc2fc486f8de6171a435c593073e0e841f088028bd7009c2f545e78bce03da3c8c329099a134c3c84863884641a242bc4591005213e4278e7d2526367a427c84f10960a7c762484f9b560a6c6e3414982922c7a21dc45d0bca10ea426c0810069144e5d180fb19e904661628513023246f48df815090970a7414c8e9c9013202424283df092120268538485092112763888ce6859f1274167437d86fa0ca21b8c37123c11cae57c80b921d60c5439543b98b1e0ee460f88088a97009c2a5483f87da3a2a021c04311451d7e3af814e906312341944829a33e2a441ac4825803e42d2411c015002e0034594481583e6171a401c4f1065120061dc83288ffb3a443fcc7f9053e0a6c6d447f99ef636721f6c29b02950c7664a80171771058e1f68163063a078439947f583a2073471847f1846a2aea3f4c5751b1d1f6e73d8c6103d6390a3eccb3f16fa037c5a9409581622ecc04a8c4e8f470d5c3ab849f0e2919be1b887a28c3b02845fd4437877a10dc1a3866f08c91866272829b0c3a0a6c2728fe30c32413a07fc27d01fd1f4e266858280f3084403c47c59f9a053a3e0cdff1b0a389406f8d268f77396c2728e548f57134419447a981ce02223cac6770b851e1e1278ba68f074aec9084779804e3e8a3bbc2310d251dd62a080e903091dbe2678c1e81330bcc04c475d896a27da015c28d00563d82005c02b1016002a3a6c53502d5017602e90ce8e9314d40b447358082023a32cc2810cb11556818855506ab162c820406180c2018c0e383548e533cf4673911109a20fce1f9832886df0dbc390c8ed065119ee0078b60805f00bc33d46c187e20ca21b7c36f22d51ae689f81830a861d5a356c6ad1d9e13ac76346ad89ce13a476546a5894e00da349c1cf0eb91a060088b448ceb42c49464673803633a2203c24d080d19c62ba8e148cd7003c5b3466380222e72330d0c316cd197e8178c9a8cb7150c095430793760c1c5fc829d180501d603a8fd48cb3082c0de45f9853619942fc436985da0da212bc26f04ad0ae61958fa2810b0ae404245ad88ce16b22eec41b130d11b62ee846c8aa30bbc2a845cb8a5e172a187c273061d104625f84108bef156c33545e38b1646822eec0d32021014622280508bb312e44e845d7865e4b9225bc2ef096d16de22285b68b8b280c35c447d85f211f22d8c4d31b45158e05d8992897b0ba425e45498a7639b228ec2cd13e9146e26887148a0f18cc2f0860705a64b2a27ec0bb01e5129e0ef82110ef1101e1288e58873718a431289cd0a820e2626683288607003c2bb82e580223252154c53b072e141405f8e6c85430bec17b80f084db16f42c14247850e08e202bc0c30ffa204c40e89d7105a015c40a41f984de09f448941cb8396417a051cfaf047101262bb85751d35009e0518027009213342b684c90c16181c33984cb1e5e08e202ac29913ba0712013c0550bb6009a090c857115e01bc3ed402780aa009c03580a30ad20ca4123840680ab0f6c02a81210145009e02a80a3004e0486388853f0f19009e02480270146000c2b4826d054210841948c1f080e07e455f880902420bcc937820f051607ca150c26d00aa028c2b4839b0652107c2c3426d80aa009c05180030ad209b414582a1073611342c342a18006009c136808f03e20a2c3c780a30c8a10a419485230a72101c28e82a9055e044c0da830284db028c2b487470652101c1cd8247957e055e17991ee81632ec40e681cf176902560e681d318b9015601380a30ada000c2b480550a7e1614194865b0b5e107420d84170b823ebc38880b1000601940248673012a28ec1a185832376368c300815d1082055c0f3c5771631055e59d8a051781015601380a3000615a432285c70b7e082c2be87470652148c29c84070a3a07e414982f305520abc035828b022606ec02a815700b6091a025c01b003a49c2024c1e70096012401380a30ad215242e3853f0b09079e0258049004e079c2a481f90b09079e05180490416079c0ac826d009a044c02580270ad219142a4858522961c6414985230a7e0a841cd806b0d0216a4181426d809601242a48719036a0a042a341af9142200c06488b0818706340c887fc8097012c11e80a30992133c3b981e701860c4c13682e48187001c2b680a3004e1324025823d099e1dcc0f3815921e6156406181af02ba132c26680491f7600d40568583055e1c642de82fc8187) (ReplayFast.packedGroup 6 0x2d41df921d000e14f40798757033615b42be862304c60d741918e591cde34fc06f8d988647001c0798263033628b412acad3049a13cc4ea4121812a15a42fe85c6812b000c2b4839f007202544318a96812b00e401380030ad2074c90e80070746142429e80f30eae137c52485890b0e06d42ea832304aa339c0ef8121012a253c590412183be1d5c2b6817d024219dc40b8b3b106618a418582a286471d5c0cd8027047e15b43b387d902fa19dc40b8629061623ec151884e84ab066c01387fd17362ddc5a291891739074e2b4800307460e7c27881d30e2a0ca421180350842161c2fe8bce83a715a4001839f004e15b400381d308b610fc266860b0c0e0b4c33f82390b522bda0e9ca4106ae009c2b48003074613c444d81d3109e066c2b68007047a095421f8f2109a608743ce82a3948e240212ac23d0ad2000c1d184f11136074c5208435090e09543b9815906220c6c40a425584c60d5c013884f033606dc480834d11f9074e52083570ad2000c1d1819b004e08fc003891903aa24740e9823d1266236c1a58921086a121c48f8263019206dc47d41d38ac2066c013823f0ada001c22d843f0b1e247c26682630c0e23ec4c681b7018a20f20cdc56903a6078c2e381d3072e0a8c1918255004e08fc2b68007000614ec2a4850910d610fc0ad845b113604ac11e819b1282239c405885f01ae34c46a181eb186d0e5e12a83f50546001c2b68323004e074c0f183970a1210fc12a856925fe08fc001839f011a0f0428d84231232247449083290696116c49943978006265a151c25506460a8c1cb81d303c62a5a151c02704aa0c8c29c8509086a001c0e984ef0ada06643ed801d05450ee60d781e3037e19b4156c91f0192236a151ccbf195a07ac6134223800615a41f0839e83a70c8c12a8027047e000c2b482ad044614e42d0839f054613341dc83bb03a50a8e1568027047e0c8c111800304aa15a42d0839f12520a8c50c8c1e854716841918223000609542b4839f0e9e009c29c8509047e0ab4243848904c624b447d861305451686013823f055a0c8c11185390a1210d448f856d000e066412a85490e220f8448d891906520cd42428e4307e715dc7574223804e0c8c12a856d000e0fcc111853b07c214240c5c18b0651088e1f9856917a6088a0e9c1df1152074c6f490bb1c05074e1938e8303a62fe2193c1cf039a301a111c2ad004e08fc48e800304aa15a41cf892106460fcc11188ad12320d2c6d58e7d1bfa0c9c37d8f330b423e6448f83391d5d168622284d322de007c75e8eaf076e200a1f9c027047e0ab449088c1064609542b68623046e0fcc29d83e10a120ca4520826c87e7168472642ad86460954456856d000615a436e83f3073e0f0429e87ab055a188c517826306ba1fe2156c00304aa15a41cf83c10ab622b401381b507b615ec40085a90cf219fc82186330622097c15648018eae009c11f899d004e213c4008649135225da400c979069624fa156c1b5064622b400386010b622f5c3b982ad197d1eae01386dd07e61d5c42788c706a223321f9c6dd0646095445680270ada001c29d85490a1210fc3d588d70c92235440084d30bfe0ca433c841b07e5200636e88cd115a15b4311846f0ff336d414f8e868f57009c19182550a76001c2b68509087e155c1f0832909a609b2375c6131c991b76191853912f622b42b680270a12001c21a81990ff11ab621085be8c23231446483351185155e20c87aa8783009c1918509000e15b421f86dd109e25ec12a83970a36155c40083bb078216ec18381df03a62b522abc0270646001c2b6843f0dba213c22d823d12823c821e0c02710020eec2dd830703be1baa1b9c027039a073c18383c10b750c8e12a800306e61f44191437384aa0a144568027047e23c41b98923053e29121b9c4e90aee3922191c255050a22b4013823f1b56213c75e84e912450a162b68007000615a42ab844284ab22b4013823f0ada001c142837304aa1264191892f0c2236ac4fd8e7c8c2315b4003844109921e12191c285093209541b988ad004e08fc4a68923109e0f944568255129a0a1424c86ad0e22009c11f89230c2222c419187f9803e1fe2356c373004e08fc14284991246213c4148611850a126412a8373115a009c11f856d000e14fc221894d12460fdc4274499804e489212ac373004e3aec3088a250a1609521b9c9b9050a15b4003802706e624bc29f850b13250dce013850d13261842142c027050a143430884990aee0dca308c0270a1a08fc6d689870d5a248a1b9c8ad004e08fc24c894d1246213c1ab875709960dcc19482cf0aea10ba142c8ad004e08fc2b68007050a11043088255137e247449184eb071a36ac48d8a250a360d5a4dfc0070ada110c22084c9004e213c5128a2706ad12664568027047e36344fd8e6084ab009c11f856d000e391c75d8987093247046a882631d92095447d49b98aee391a308c2850c22261c4c9ca45115a009c11f89fb11e1261e4568dad053e39fa308c285004e08fc4918577115a391c2758d8c850b009c2858539144a28a41428e470aee3aea142c8ad004e08fc14289791242213c32489770c224aec2b98992850b261c14249a9804e08fc495893d0696213a4c3c8ad004e08fc95d8611133a26a44c3892a9353009c11f88ad133a0d44760866520de)) (q (ReplayFast.packedGroup 6 0x1ec04a8121000e000c013823f03360a642a18a310a76248c29f816101ee09041128c6f09ce36f208ac19b00f6009c11f8115032e12640c0839712460a7421a834d0a86286c4248f8b04c2072a21ac027047e248c20c8417126e0d0c4a483370ff90d3619483ff099e13641ac4197822a39840cd8027054e0d3414e8ea9086a0ca426a84d91f321ff40cb801306460414582443587e201ea1a6c07b022a0a9c0968027047e248c3608115004e08fc26784d509b2248448f8f99123210b419c8e8c825b14ec09642a7804e000c2b4855b0a12466208ac07b004e15b4003815b012a0ca408a83e10a15045603d856d000e056c04a8329082e009c11f80030ad2466422084351436060408a81cb0d2a3e2c144919d0d0a20f441a899f0b75072e46d885f023623a20c0c19b004e08fc9588df91bde13ac49141158336009c11f822f022a0a7449184eb198904560138cce812b15b4003915280f7066c013807b03020d3404a92b105320a740e5871310da04544218f8b11c209861178cce812b0d3404a8181004e0984153850d07762552153c0271b4e35f40cd823f14520a9c47086951339028e33b80a2854f08bc644426180f6009c153884f03360a6c130434d80f6009c153884f0302066c1a684730536312c1eb8dca88e731041eb8da0869b009c14c829d1d460f5c62f42a7812a060451287570a82127c1a64095830201ec04a819b004e0a9c2398299053a3a8c62f83d71096131c7cf832888e70a9c0c0807b012a009c2398c411b4235f41eb884f098e0ca4855801f0ff911ce0e9807a854f009c0c0850b00f62554153833b83a60eea153c0950ada001c0ad87470651072e4aa818100f602540cd829902360eec21a886c830315a400183a300f6025401381810ede04b43ab84f10a7a213c1e081c98336009c11f856d000e18a407b832303922424236822710e507260cd802708ea11ec42e82991d4d06062b480030d5a0e7a03dc56900f6171a096c0270ada001c284815b065101ee2b4800300f60e8c1cf80950b7e04b4210876e825b009c11f8921000e000c2b4807b07461c0c518818d0cee1c74454819b0ada24b4096868d05de23ec31480f701b6186c34584731a7e34b43e681c90486072a03dc027047e247404a856d000e000c03d8a31030216841538921125a2a5c09688fb0c5203dc06d861b17a1060604a8181099e009c11f8923123a001c001807b146214d44968a9705de3ebc09688fb0a361f2c373833b0219146e013823f1246066c2b680070d123d3c323860f049e184c4958d93125216c4220433b81a619dc1778027047e1d2408b851a8303001c03d856d08860d3407b80e7825a2a5a03dc027047e247404a819b0ada1c4c21a812100f61ae489f818112420be447d839b049a174c5e8407b804e08fc3898923012a10d41dd892d123a15b407480e70eae248431488fb00f6186c38b871506763c5238bcc4907ae372238ac9fb09d23c2221ac56d000e10d40748442812b15a404a86dd8dba171a389c0270a7a142a36ec0070ad20a8454943c18b8e04b62b486771f5e205c2df4095812a009c11f8007000615a41e0842b086a04b40ea8a310dba248c2d08921125a035c25c85c70b1e172e2e588fa8dbb009c11f891d152e137c0038003004e08fc21a8a310cee163c47d80d50dba066c0038d1708da30c41eb91c11a291b7650d851b82b220f2211c0271a9234442758d4c825b0f0421a80950336009c0968323152e163c2118e61049a218408d8da70c9a245a211c0070ada137c22184410992066c01382990536372c6258d9b049a2404430838d07ae01bc47f884f0fc2108c57743238336009c1918299053a3532191c19b004e344414d8d1c825b0f0421a80950646483428d85a112aa21d40968073119d04b62b485bf1f5e19dc0cd8027047e083c40b81f3025a2c1a2d0c0270ed1146e1e0842b012a009c2b48757109e2a5c33b8faf0b7e205c28d85770e2d146e003800312a621544ae88190972172a191c3c1086a02540cd80270ad2146c2858a250a72213c2d08e6106460952276c4ed119916861e08435012a066c01382990536372c6258d9b03d60f5c12a88c70b1f477c389451b878210d42b4882110ea0354191890c886b15b4003920f227e110a1e0c0950ad20d345198180869b0484013850d033608fc0038003069a248c51883bb0296058427584e91ad20fb463541618782139c63981611ae50f0663781611ad9052e013823f0a1a248c1dd812103360f0468e814b18950f061e08c4707da34621e0c4e51a2e052c62243bb804e0e5c4e08da6872f1c7c01389c2869b009c286819b03a60d3414e8ea31d52353462f84e702c221d21a6c1d30242009c286819b10ba369c6888da118821394126895510ea243403991df1389074e0cd802705320a6c09d801b19250486013850d033608fc6c98e6112460a6495b40958336009c11f856d000e000c2b483a303a6142490e853d0eae03cc1a68629012a3984301892112120a642364095869a025401380030ad2074c90e80070746142429e80f303360954090434d804e000c2b481d3243a001c1d185090a7a03cc191d1df0e26171a090c027000615a490e87570ada2a5c33b8faf0b7e205c2bd862906ba28b204ac5690b7e000c2b4839f024200d41d1802703a614242ad8095042e) (ReplayFast.packedGroup 6 0x4e419b8d131a6630e455781eb00aa1e1c08a413980ba0cdc6a241158a3e46da06bc075000e04ac02e83230232163c2768115004e035c08dca45109d04560cd802705320452053c0d7000e01d40958027047e142405380b1109e04e423a896f10e6046c0b041398336009c42e8299053a3aa2058c0070006065c0ea40a780ba01ec03a80070256024c1538329027205648ef858f0ad2000c0138509074208fc1918181077e468c8f381df014e22a40588c34830315b431184d30c6a29ec48f41598ada18dc3134139804e142406b800700ea04ac02e819b047e098c08c8323124623ec490846d0c0613ec12784e91af1046656984f3103d035e94f809280bb01d403d8007039601ec06b871115b6035c03d853f00ea001c02e80f1030e0c54189871106522a64266813881af01ec29f8075000e01740788187062a0c4c188871101ae034c049838b0336009c11f856d037a00d4498841d23ce0ca411c8159008e226c26484cd0c161dcc2848583239619f410a8b0713c20b0c2dc8529143e01444d881191089017603d8711012601d402e841d08360a9c01a849b0b0e0a040de831525a9017603d853f0e22035c194889b091a123c266805d0502162202ec0930ad2000c03d853f004e14241d08329099a132438886b3047e15b412f8311062a04e402e82390c161184499413980ea00d40de858881af024c03a807b000e3ebc1f082a107e2061c19480f301e2123c12f409380ea01ec003809301ae156c87a8139030203ca09cc07b093201d406b8419083a00d404985fd149204e4013823f1cc22e145a989fb16f506067d78007054203c412f862121b504e603d809301ae0f9420c841d093201d40cd8027047e163c09c824d128623ea06bc09300f616f406b87110a7e04ee3e9832881af04ec090802700f6024c03a819b047e15b400380d70a8603cc2c782550c520c8c8e7827681af04ec090807b012601d40cd800707fe060c0958359145e098c575825506ba0de2049c07500f6001c049813b0242035c0c081cb8cb603ca0c0c53f10620ffa09dc07b004e15b40038095125e1dac1ff40d7812601ec24c80750336009c11f8181049a072c06b87110a7e0ffc1948485091604ea06bc027047e01ec03a80930302066c12681cb093215b4003892f03a60eec410890d12de098c06b81830a8621d20e5c0070006075447d8263030614fc2a181979242035c51841838ada0ffc1678b2f0c45060603d8499004e08fc19188c11246108c0f58c3b186213ac61f413b8676243209cc035004e08fc003800306462bfc096c1d5123200943f14115832e052a049c07b08360bd203ac07b0ad201d42a190f501260d3420d85c0812701d42b6807b0a86060c074847d0c5204541f0832909aa13641bf81051f3236ec0098b5c80eb045403d8075025a024c1f086c11cc2133c26c83590aee367a096c07500f60f842de83f10652136413d409380ea045403d819b004e15b400381390126052c0cb885b025a056c04a832907be250a096c02702760e2c0018569054e04b41d08373119e227c295912b1f1a235441b80170231024e013823f1182029c0f5841d025a0fc414289230652365426784d5012504e608a807b0336009c11f8c4b05360fc41f0812d06520a1449184cf09aa311c049c921085a247a03ac11500f6009c11f856d000e000c24c8075030228c449188c1031a14ac17581cb188a312c0b58a9509ca138c36f8dbd012a24bc09c834d0e22310c200841d0836246439187e3124e0d9404941cb839601d4013823f0302230403d80a703d6107409080950699072e013823f00f612640c0892300ea045462083bb014e025420e834c830301ec08a80270301065e14d81eb189501d608a807b004e01d40c0c139109e05862bb814b8336009c95b8e6082730fdc1f2834c80eb01ec2de80270cee126411f8007000615a45188923125a249c0c6852b05de052c0b083a50a2210340c081970fc601d47ea86470f2624ac3a1867f076a011c09c4161804e08fc03d84991246246c20b834d012a0fdc4d981208297009c11f807b0932248c00380031462078c08a83d50336058448d8417069a14fc04a812102960eec07b8391048208946224161804e08fc03d892d05de06342de89270932248c288840d032e05843f14197925a3ebc33b841d0a9e04c41a6891911f614fc3ae892082c3009c11f867700f616f449381810932248c28883a5125a0bbc2958faf022a15b4003820702c2056c49784410f0a1c4448c8ad900ea0d7c26086471b8624a449585e3237616c20c0c0270b2e166433f892a82c31034013823f00f61264491852b0296034c0b490750dc9045603d819b004e08fc08a829902c2060424c834d083a065c50d883d0396029c33b81588397009c11f811503360a640c0807b093205841a6841d0836249c20b891b032e286c41e87e30b3a44cc454419780f605840c0834d083615a487a85c08303058403d856d000e06040ad83e1065106060b0819b022a0a64013823f0ada14241538923065212c426784d509b2136c490891f12323e64494842d0302286c41e8f8b0396182c2f983391dd506060b0819b022a0a64013823f030611f449680d30b95058608a807b07e2009c11f819b053201ec29d8923012a14fc2b6812102c227ec2748c6b0f0e08948fb8f0882c3))) (q (q (ReplayFast.packedGroup 6 0xa6414d8dcb071a22542d0871310a6227469e92c512d1025e011819b004e4ac404b8a0881e7008c0cd8027160a2d7c5aa40e581ca03cc0138023016204e61ab894281e715a486a40e58046009c07281b508fe1624194837501ad039608e805503e207bc011802700060abc079807f0e76039419485db17c639c420f87fd240a006418340e5823a01540f8800702721624266863709b6097c07241398ada001c26b91250996188c7d940f3823a01540f880070006022c0a583290272097c12e848f0c6e03cc26c85888297109c5f14139823a02c4011819b0272133431b84db145e095419141398046009c2c48375089a29040e4884e825707844a140d781ae213a08ec11d152d0486169809a823b008c02a80b10237009c1fd894281af15dc058c0230336398414c814a80bb000c20d84288047009c11f80b111f6008c30780550ada001c0018569125a18a4312868d00ba0ba40da88c103de07c415782b101ae01fc3ba80870fc6075448e85bf1ea215f4444818f04de1f34101905e81af009c11f892d00ba2304058856d0046189431484cd11f60ba4307805500d6066c00380030ad228c414585af0a6e020c1948f4f123a124c3e5921d0dce048412683088163008c307805500d6009c11f80070006035c17f80b11252046c8d6892d1462017429b88c11e9e07c43e387cb0dce12dc069825d050649ec0ea40b1804e08fc058892c8237008c2b6862b0c45035e013823f01ae24b208ac52d069604743b2848281ff14c40c6816d0dc61b7c361871b04561df206bc0230c1e0154035819b004e08fc2b6800700061a3402e88c103e202c44948623235a28c40c6853705de3d3c3e387cb1f021a8c37384b701a60974134828304fe1c6c0ea88db045a45c2058c055004e08fc02e88c103e2008c307806b000e000c0da862104ba2484069852f016205ec51882ef259102c602a80270ada001c00185690162110c21f850b09a60f8c1cf86ad100502c602a905d004e08fc28489230d762a1202ec0230c1e0154013823f0ad2078c17687630b8e0fd41fe84990652248c2948f4f0f8e1a8c31b8027047e01541fe83290046183c2b68007000624a431184cf23ae0752011c0550336009c11f856d000e15a4011892d00ba23048a187630b8e0bb419483f5010212c424c87e31246064c0fd80d711f646b47d98921125e09a40da827f1cd624a411b80b111b5035e013823f004624b42b4805d0b8e01541fa8499124614a446091430ec60ca425882ed0b82066c06b824f0486069c7a788890f8e15f4351862f1251035e013823f004624b42b4805d0b8e01541fa8499124614a446080810fc607ec3b1914300d6001c1b481210c261e44494405d804601540cd8027047e15b400382fb00ba034c131818511f6150429e824d12424174221860280bb009c11f802300aa021c48e807f0fc610240358007000601741b38fb3135607540da88891252080c257405d804e08fc0118055010e247403f892d00d6001c00188fb01ae2be407f8329224a246402e89210d1643e408e405d804e08fc011892d05d2001c00180e900ba075207fc027047e008c49682e900aa021c48e807f0fc610240c985330ad216fc346806b000610942108919073e246c38989230a221db43ae84c3124203a440740d7804e08fc011892d00aa15b400380030a8214f40bd892120ba110c8c7861b04ee180a011c027047e24b40038003004e08fc518805500d615a429b82ef01ae045447d826301a612dc37286e70e021f2c34480231182023c36885c107ea0ff424c83291246191c49585ab115207dc0f680ff124203cc26d823681ff01541fe8329004e08fc1fa849912460fec24489b28047001c0018027047e28c402a806b01ae045447d826301a612dc37186c30dce0bbc346818d05ee28bc0f7825f25aa03ac18c81b504fe22240ea892911b6131407f830f2002008c454883d0fc601640ed4115800e000c013823f14620bbc29b805500d6066c2b482510c36184c25b892112521b9c26681b50f9601d414585af01060ca429c918f0a35035e0038003004e08fc51882ef0a6e0154035819b1e9e1f2c37384b702d6034c13188fb01aa0934113880f1cc23794267828b005622240cf81a101c102c6348823104523efa053c00720fa098a049c2630ada0be431181b504b901ee11c860a80eb000c04786d10a7e0ca202ec0d30336009c11f84b1091a123c24484c9099a132c284898512522464491861300ba01ec03a8dbb1de613a4776407b9b8a3c1c2748efc80eb09bc1b086a680bb095c72c83611cc50156013823f014e015403d87110a7e024c1f08329099a017413688c080bb009c11f80a700aa01ec29f809307c20ca4264891f099a1c4435980030fa201d400381d500ba44fc51880b111f6035448c819b0a8e12ac36b8285049e15246998335123502c603a8027047e000c00380a703aa01ec02a87111232130c02e913f146214fc049858f04c6188449688c10c1e24a4176853704fa0f847a783290f8e1324351891f0c5a1a5c2f689b1024a236a053c0930336009c00180a70532052c2bb87d1109d029e049802700061f4408d4055812601ec1f8805d012601d403d819b004e08fc2b68007000604ac06180a708560a1421f84df0a92155c1a180d703aa2484518891b0162246425c85310816) (ReplayFast.packedGroup 6 0x201425884cf090e3e8401a91cb208e410c3039257153e15dc22b88dd001623bc46f840b04fa3f7202ac023000e000c02a826323be188407980e500ba0a040de825d109a2b2c1888ff680bb0154083826280ab14fc02e846900aa15b4058857d0c4902c629f83e90275017629f805d099a339202ec05d2015015602e853f01620ca42668055201504e6571880c81270c2c0498b74812f055415740558a7e02c419484cf00ba213402a83110652133c565802104720ca426484cf099a12c403580230226009c2b680070006182c0ae867d02821dcc04b842b09fe0af402b81f90202058435f80b90dbe460448b40558a7e02c419484cf007201740dc8acb109a008426484cd096201ac011800700060abc1588055058e0b3416581410ee6025c21584ff057a27fc09c8057903a014402b41398046044c0fc81610f7202e441d405580ba14fc0588329099e00e40dc82af004e2b2c426802109921334258805503c601ac49880230226001c0018fc9027e1fec16882d9012e10ac27f82bd238e268c09c81f902c202e448988d9120a056448a4161800e000c43c885f10e221ec0acc0c908a904e601a80390ade001c001880f1026203440e800b0cda0cd410e8e7a812f009c2b484ab25fe141202ec05503c614fc011800700060c64095805d012e02c419484cf023721345658ff6812f14fc0118027000e1d8c1fa8329099e121c42685051f9101760da856d0c4a06d404b805d104e2034095880f0a7e15b4058882d0652184c264881d0b120a1c405860b043a17cc76b405d836a01742c440b18a7e15841f384ac81270c2c5a48b3e80bb025c09581b5063201540f1853f004e15b4143858300ba0ca431284b10992182c33e809302360c2c08e80b101f6350c0d283b8823b2b949528a5282370c6401381b50ada182c33e812b04d2244c47d88d9122e241448a82b30be6192428c906a8163009c15680b111b223dc479824d049e19246bc40b1843a03244824093812602c447d88db123e03240db40b1812639840138af30536350407d8cbc812734c45ba80fb195901562b68093118601540588097100e046c45f8139023a06d4143812b11a622f4460821d11ae189437541398a7e1624266878c823b009c0de83150636085c15587dd118200945798b748237098c8ef86211e6a1622079c12b05e20972058c093118601ac0118113004202c44268039100e216c26180b9117e03cc178828104b902e617380d502ca335a058c53f099e0ca420e8305006d01562bb8054812701542bb80b109be020c1ea80271cc2024c04b807514922dd45798f4107ea2dea03ac20b04da06d40de405580aa01d405883f509be398429f83d5004e141405c8e451cca4a2c72e40b9890a0fe2058c0870046001c08e8fc880eb01544618075017222fc04b880707f634d45bc80d5004a216c04087dc812f14fc058407580aa39840138075099e046c1fc88c106b6391203ac0551cc214fc013884d1596201c368807510b61acc04b8e451a6a39946ed8bf101aa073483040978992009c2b492ff090a0af42828611119e1eec729405587f6015404b80931182046c4268039006a2b2c03a821713d2227c4e78b3a8257009c095411b80d614fc0118113004e133c19480750836105c20e8175027a049c46880370fba0aac46788370d8a0a343a582b1105d024e0018087010600d4267828a80ab0fa405c853f004e15a419484cf0236024c97f848500aa141408e88c3100e22fc1858029004a220c3ee8217037a04ae18983190555047601380871539024e29f8329099213342b68092823714fc19484cd0a8e02e601382630c42436c05c82f105560c6412e4097852a025c131862121b602e607991df04c61884072853f065212c42648487017209b4131860f1186234c40387dd04fa104c0128fdc817301ac0118113004e001c0018083010202e446188d710b623247e4813f008e016c8c08505118a1844370838b0816145c39e83b281e7098c31080e50c1e01ac0118113000e213401c80351f921e5c20e880511a6201c46b885b15fa09f48c081d90c5d039629f84cf01af42dc19440978a7e025c058c4cf19c9025e29f8ce5052a015405884cd0992025c13688be812f025c0418081100e035442d40b1804e353c6a3829b1acd025e2b68035012703f413688bd0c16115a02ac53f0046009c003856925fe0fe41f38485059e141426782631f92021c040884d1186201c45f87dd004a0c2a011c0b10046015408d80b10046009c09c80970162008c0138093036603cc0f080d68127039408e80550006024c09587970cb205ec825412b81260474105814b01ca025c0f180b10046066c58e8323049a06b440686ed1e4a445c09581b5050e244c46c84c5045e05642ba879882b3004404b412b8046024c08e820b0162009c09581bc82970a344d7409381ca02c4011805500d6066c447809310a60b840a5824d049e0c2437387cb1ea222720a5c0e5029615640588023004e221c0ac83230f46250a0acc0b10046009c06982632532250a049c0b1004601540cd817b0a820c8c049824d110d052e44680030ad20e7c44780e50ab202c4011819b004e052c0ac829d02c105660588023004e05646d041619d4605661c688950b42263c4a1414b911a000c2b4839f111e0394291802300aa01ac0cd8027052e)) (q (ReplayFast.packedGroup 6 0xca41118504825b0094041828d025a43644b6412d819e0094041828d025a04ee86c8904825b041c00580cf004a020c30d865723d1046e30d81b0820f15b400580cf0c520094041828d0f9224244bc8921040a1fbc49a8413128e0d0c0118113000616dc28b8335020e22cc10884a71eee076c32582d70b2e239c423878112ed041e3468193004e013c10082b518262fbc60a86830491033e041800b0ada15a413187970c4615f42e0409787620cd439f40838b12448c012406789b61622012c08300ce00940678217037a008c0038003012e14ec2a181410596041c565815c820f020c079800b012e150c08c80270a762a740018023000e05042b68629019e019c2b4926b00b60e842e0857d01ff0d74061c2771a7d025e04180f30ada002c314802500ce033c10b81bd083a030c1ac8329012e31a41ff926b02320404451835d0a49025e04180f30ada002c314802500ce033c10b81bd01862b2c426811902020d7469680171799020e0128067019e085c0de841d0186002c02b8329020e098c04180ff012d040608382630232134c31d8f99047a040204bc057042e062493581f3012d041e2b691fa81070c44067841d00ae0ca40128067042e06f4061800b06b2008c013856d04c6020c136858309ba0bf40ba83ff1fbe1754451867f1e52119a041c2630622033c20e80570652009403380c3001615f4269863b1f3208ec17a808324020464080c4a914f62e2c4af89050c3625b2067c02500ce002c01a81bd23be02cc0128067006a06f418a802706360aac8ef821903ea284c03a80c30016033c4d08100819f00d40038003019e024c072812d006a024c0c7821d0566041c3ea81bf1cc23a047438c091a85041e49f87071269033e0c788bf11fa203447d87e11222104c13a82df10d10096033800b004e15b40da828102560a1c313835d078e16f40678035020200940498b97175e23ec14d8b88804b039408388fd101a00943f04107831e041c40f87cf104e203c0fd811a820f15b43138107004a07ec49a893b1232046e1598fc2820f1fbc45c80d91ab1040601a88d911ba202c3ef80250125033e03380cf001606d41408027025615b4313835d050e0c7c0dd80b70102265408c8c831ab235e4696822f027503fe02b8023004e001c001884d01fd033e0da90b68187033c85b80cf0ada002c03381010502189c14380c3000e110c01184ff087e02541ac83ff0652116c08380930ddd041e09583190046001c001811a8203033c003800b0ada110c01184ff087e02540338359004e3eec01a8583083a0ffc194884d08b61754311826302320d746bb8d4b1ab235e469687771ae9033e061806700160d6401380030ad206d42be8107082e107401a81bd14260c6c2da80650cfe01545bf85771741030e033802100ea030c2be82f48187019c0108075000e002c2b6843f012a009c7dd858306320a04095841b0c4e0ca41ae845b0baa26544f0866d018603ec6538d071a1234343bb8cda8187003c6414067819e030c033800b020216240da810704ba0bdc36841018186019c080802282770a6c46d40cf818603cc0338023000e033c7e4810182ea292c12e40cf80ce030c0798057004e033a07fc145019f0fd428240c38016019c06780810232030c041841d00d600e41ac80230226009c2c480b3020204e408380290c062acc27d85d304de12e455b8d651a9635646bc8d2d08e2092c14d81b31116220c429836303ca3fa407f903909c2112479b40299126207c0148934820f15b400380950315040608c8b47167e2acc59f8b410046044c0498b4d110e22fc484886108f209e40f48c590bb1033e03380390016000c52485890b0e033c2de8088819f106c011856d02ee0402033c03900ce292400583590b0e106c0678589020e04645a38577167d041e2b6854302030ca4314863b012608f437740cf8b0e106c005856d04c603cc02b91fb065102ce2b68628816303cc31440678ad2194c82285c080af008c00380030a76150c0a2400b8a7e002c0678adb00170c1400540558ad216d42cf90888017015429f8023004e001c001800b0652106c20b841d006a0f342c18065036a06f418a831b03120aac7fb400b8162132426684b10ac2002c02a89310a7e008c08980270ada001c00181071f76008401a826d0b0602cc023805718d2062416d83110472182c33e81590b921dcc09d806713fe27840a6859702022a6a0acc5030ada182c01180070252411c02d844109562a7c1a48159035e03244f688c912da259440e8905057e07dc3098fc081930ee433688c9019222f20acc5ad023a19b447e88ff03f2102c3644057804e14fc26681071f7601542b080350166011c0dc826d0042132400589310ada001c04b8159062208e4305867d00ae452c823844109520aec02887ac80af132426684b10046044c0138007000605043b9813b13fe015c0a6810183f204020acc023004e001c00182af0e960b2c0a0806702773e8424285c4812f008c0038003027e0bf404b4107899a158402a89310a7e008c003800306260c7c18c812b0312051409f815d037602dc2c185d5034a0b0403240e59186201c01287dc81631334005854680bb15dc22b400b80aa24c429f8023004e15bc2b680070006163c8a3826323be18840798281028a04fc30781bd0042160c20d8329059e) (q (ReplayFast.packedGroup 6 0x940058007208a0204078858901cb0a047dd4075812a009400580d3004e15b40a68931099e1324244803502b201d47dd8f2f063204ac305867d034a056c4c5808701ca02141dc85b882b7238c46d88bd114206fc4f64159804a16220a6c0250016008c2b68007027613f407a86231356162209dc095004a41cc005410f804a160a06bc991028902560058025004602540b980d6812b009404a812b021d02560128095021f015c06b4095804a025429f80d6820f0c5418d82aa81b704cc06d40c593d20c541554095801615b4003809501ed009600580230ada001c3888419004a0ca43118173154a015a012c00b000e4494268802504fe048411c4083804e0b1c15540258e22001c0059125004613642b184fd02e2020c2b68025025602563118998810715b47d7862304bd0096268856d0c16002c011871109b213f400391250ac6009c3118fb3063219f40128083010f014450f85f112c9020e2b686230c1602140438031010611bc46640878ada188c3058921046e203c1568d08810b332c742822f1be9020e0418e4b03d63192041c027053638dc00d8d0a8063009c76b8f1905363ab2012c8e711b6238c45e838511ee23cc02882df0a320212005c02504c615b4005871101e6015c5758622804b002c388856d0c52002c38880250062135c1ae4031804a002c20c8711004e15a4194803106b9009600580270ad2009457580318af614ec08340258062009400587110106021c2ac8a4102b20e1c0874087810600c400584190e220ca42a18087023206ac69f408780161064194805702560432041c02500161064013800301060314194853b0a86025402b8087121a2a74430812b005a22fc04487e1027601b42168c70818b0e1c00540838062244c012800b08321c440118113004e020c4068087065213445208905021e13cc48b811b11f604b448685c50252151441d80c5056e1f12096c64d085a3c5208dc023004e15b409e8127137a1572087cd3f1a5a06cc5a6408780161c442a181190235020e005841909b2043c194812b00ad00c600584190e2204b4443858106ba046c04183290a86015c08c812b0062043a041c00b0e2204b4443858106ba046c01289130ab21364041880d09e6062404080870fc222fc0fd857f122210543d3412d804a002c20c8711025a150c194814d023629040acc8290297288c301412d804a002c3888023004e001c001812d0a76015c0a082cb05560c540a5811b029b0d7430d85811139052e08c814b0e0904b6012800b08321c44575832909b213cc1ae811b86f2002a041c313062a020a012c00b0e2200944bc4083870e06f2012c00b0e22009c2b4802501060d74575857b020f150c02b80db953a1702041c00b0e22020c44980250ada18a44848419004e000c06d80cf09b20ca402b854302562a7443983ad119a1fbc04481a700da316a06dc96f0046009c0038003028626f44ec88e705920b344598977033a191c71c4083804a002c38880830b020d7406784d900624ad2067c96f0ada18a44848027019e24843268ed91cf209346bc40cf92de14a448482e90046044c093811910e6470c0b440838832008c01380070006050c4ec814102560c6c2a181bd070e0ca2012c56d00161c443148909083214ec575832906ba1364268881f12be009442380c519b62b9465d40258ada18a401181330252248408c88731a962a9c6ac400b8046044c005802501060a343e480cf020e046c4f5812d0686036c49a87ef12f2251c459840f0d1a053429d813d026621cc42386f51e7e12c42c2414d851a1f243f78947009e1a342078193000615a41d0896f136e14a43a0820481b727ac2b68629051a1f241ac8007029a245c4a8893f0fee22ec20584b5009e036c22185de81b7008c089813d026621fc428853101b62a2479f414d93d615b4314828d0f920d64011814d0c36195c0ac8133108229345fb41598c3627ac011856d000e000c2b484430742180c5268841024e161451180c2829b14bc34683430046044c001856911fa1f8447f88a5096a102c0c9804f1e7e20ec09d81330e820e844db412d81060094146812c82370094041828d023604b608680cf004a020c14687c90016009c2b680070962136c0ad84d506ba171450e8657126a1fbc4bc897512be239c4b7841303261a3434b850f0a52444a08dc107004a020c14687c900160d6401180030ad2279c7de812702661b5404483a10dfe0432083c0cf004a020c14687c90016008c013856d0006046c08392051f7a08e4253810d21b2448c305859709620d7433e865712ee25d447386870e4d046e02b80cf004a020c14687c90016009c2b68007082e0ca425884db02b613541ae85c51f32287432b896f0c1624d43f789791242257c55484130f85041e2b6800b019e18a40128083051a1f241ac80070686041c09684450b6e10fc0a6851702b2046c3f287e1081628520acc603122e24fc2e983351d6e09346b1411b8b6e046c47d891905d2056208dc1930b6e103c28b868d0a5e1dec3e5856d0c520d640038445087e180c171815911fa186c25e811b053609346a541598a5e1a341d4872d081e064c28b833502b20d745004159991600841b5414d8ada002c0678007088a10fc2db8057004a020c14687c9004e15a440d88ff0fce246c4a884130c36064c3e186571292) (ReplayFast.packedGroup 6 0xd5c551824d145901ee2f6800b0046044c013856d000e000c31180a701ee0d7403281191af2352c6ac8d3f053624a4407892111f628c448e91710a5a092c0ec816880ef009c0018007004601b403c813f05b219f48218077004a15b42b485590a7213d43118081014e03dc06e860b060241b486c8463213e00b40268faf10dd01e60138a1080ef008c0138007000605040a282d9055501b6012800b0046009c003800306220c4c18a867f00da01e403d832900ee0206011856d09fa188c131808080ef14e403b8144812b235c4698613117d021e11788d8810315b43128b1d00a6046407f407b80f2009c188867d0cfe0c54189800b0046001c001855900f6116c04090fb0a0a051404c8a96810301b403c802300f6132427e8311062a0c4c012800b0ada001c001815d027e0264178808f0d5604641ae80b502fa30f203dc027062219f418980250ada01ea03ec1f10e6901e601383110cfe002c17d903080db009c188867d004a008c036817900ca0ca2036c027062219f433f8313004a002c011800700060194194806d21b201e40a2853901ee0bdc81840798626009c188867f062a002c03bc099206101b601383110cfa15b430240658ada13543024063804605cc013800700060aac12f81450a7203da02bc00b07b5014e0058023000615a41c7404f80160d5c04982a3168d01360058023000600de0bb808a804b002c013802520de19fa012c0250046001c00182d9059a04fc0a1853d092900960058023004e15b400380030ad219f433c82d9059a04fc0a1853d06521334269843f0a0a0e7c2d483da8017008c013800b004a013401b804f012a014c0318329099a015c2b1867d0cf219dc8e3406380ca013401b804f004a014c30081b5004e15a420d8417083a018c2da8035108219e433f85ff06361dcc0de8a49161101960268037009e014c04a80270b560b5c33e8057065210740764057804a002c00384cd0c6a18fa029c04f012a013401b8025036a002c011800700a60194342805680cb013c04a804d006e00940da800b0046001c0ef805700c7013c00184171441014e031868500a5018e0278095009a00dc01281b50016008c00380578652133427e82a501e9014e027804d006e00940da800b07aa008c01380070836105c20e8fbd006a210402a87a5136a30045fa85dd00ee06f427e80f1062a188496a404f80a6013401b804f0a7e00942668329083a00d420d81b506360d3a029c04d006e013c29f8025099a0ca420e8035082e106c001815d00ca0f342c3404f809a00dc01281b50016008c00380030ad213f407a817302523ecc02791990619013e02680370016008c27e81730ac60d641ff841b13c90136012871100a62baa01bc02509b6002c0118027000e000c2b480370a7e03a4194841b082e10740278063027e013434285b5059a0312026c003001600dc0748023000e013c0a0813f004a136c29f8329082e10744f9851d1082000c29f8329082e1074031841b004a002c2b6807d029a043c30691d50099013e01284db006e14fc194841d082e106c00580e9004615b400380030ad2015c0a2807902aa0b5416c82d100aa01f42da860d00da1cbc0274079804a136c01b853f0652107420b81b5000601e40ae80650d4a044203cc025036a08e426d80370a7e0ca420b841b0ad216d403c80ab03b501e62b4802509b600dc29f83290836105c2da81c7010e165c0038023001603a40018057028a137c20e840101d624c40da83d5008e044401080790fca1fac3f987e70fbe22e425d809f066a025c0f181c11cf501e60c98079040e474a03cc961130224e443b894b0d1a14dc3a04057804a136c01b853f0652106c00580e90046009c2b480da806f009426d80370652014e02b80810596025201bc00b0276009426d81b50046009c2b680070006106c20b841d068600dc0ac80532086129c7de8eef02ba015418882cb00da013c397860d230e118c12f8443025203da027c7df1142013c46f406d804e2f9460389b5178608bc46d405382b204ec20e8037082e0d0c20d84010016008401284db01a6008c08980270ada001c2b485970d0a16d404382d920da180421f867d00f2011c57482db02e228bc07b8053013e25cc4c0893910ee23443f984b50d1a14bc03683d11fd1027e0fe85cf0f261adc3a1809f0fca1fac3b887e682b304ec20e8037082e106c001856900c6056434285b505ae10f20acc00b0006105c20e806308360d640118027000e15a40ef8841021e19fc166813f02de19dc2e0410f83be043a0a6c003082e1074031841b004a06d400583d50046009c00386010472467434282c71082015409f8c01136a01dc5fa413ba2520092087c05512fd02560058023000e000c0b9853b028101de0af816f00ee2ed2043c4170836009401385690d0a17fc8ca40818016008c013800702e6015c07b807585e20aaa012c13b004a020401c81bb012a002c0408377004a00e408780750436034c01180270ada001c136814d02e205bc15786ff24d6055467391cb02b203d43ff84c902421dcc30585ad0cf20584028c051010e238a0b0c859185e07ac65c41598ada451c31189aa829b01d40058025010200e4136809506ee008c2b68007000613f407889310992123c24492d513320c4409f82390c16057402c8a9f00ba056a040c075021e))))) (q (q (q (ReplayFast.packedGroup 6 0x2760138cd9199632e46858ca5053624a4407888903661e6204dc0eb0036009c7028e37053637d203cc2630ada451c3114073804601bc0b7800b00f501b6037800b004615a403c806f004a008c013856d00da137c094853d065201cc304809b0c4e1aac243846b00a21dcc6658d0b133633647e58cfe813701cc037806d0a7a0ca40118129226e009404d88050ee6031204dc56d0c12002c3ab835d150213442af809f00ee0364490897512ee021e47385f1006101ce037806d0a7a0ca42588023025244dc012856d047a026c2f687bd08b620148b686ab06ba01cc29280ab004e052c126892112ee25e43248ed880e720344898915122e23ec41d81f9064101b603780250046009c2b68007000601cc11e860700da0ca42688087137a050a043cf2f24ad01b6011856d02f21894041806c80e701bc012856d000e182403985590a821894221835d00da119408d407380de00942b6800b0046001c194854700e603243ab844306ba049c067809d06f213440a5875b1f12021c06240c9896215b4304800b000e01cc3ab844306ba2a047d2855f013a07e44ba897712f2211c473896f0be2440a02cc2d500b21eda04ec00b0eae15b4304855f13be01da037c00b0046009c00380030ad201bc042c145153a171a037c0250016008c013856d000615a40378539100a0d1404b83290c0e08f4028809d01b61dcc09980e5091e1224282839f234e021417b92d50b11021611e815b01920212072c56d004a01bc4028607047a025c29c832900a2027406d87730016009c001856904c6477c2c484870f2e0394282808f006a0e7c02d80b481b7002c1ab8500813b00940378805012e14e4194800701e215b4303823d00a212c41a28503004e189404e80c501d6036c7308e770536392a075c2ad101d036e2ba8030818b15b43128607047a009c062811d1226245447d891711b217c43248d0a818b15b430380271cc232e46568cbd053626c204ec23d004604cc3b9809d008e084c0058901122a245c47e883b058a14842998405025d02763a8823d17722ef4599811d11b101be01184fd0ada1e740374081847a002c3ab88851606115a037c02500de008c27e800b0eae15b400380030232189c04e813f025602041ae83291aca320c6ac8d2d09a208bc7ae8f20813b009403780230266027205cc00b05463c84536815314c606da04fc00b0eae153204ec56d0c4e046401184fd00161d5c012802701020d741948d651a9635e46ac84d10536267448c834b124101be01184fd004e15b40038607087e08f4037809d0232189c040835d0a0a35c45c58d771e7a297c471409d8ada1e72037c02309fa15b43ce802309fa15b408c8627013a057409982d500dd027611e825280df0d7403740978a72027203dc5690db901ce005856d000e1324293406f804e35e46a58d591a5a2f3414d81cd115101b613180070046000c0a2856900160e8c2a0835d0172030a032c023000e000c67d4025804a002c011856900de01cc03d80650a820ca426584cf00da01e60b786dc80db002c2a089850ada18940118007243211040948079012e01b400583570ada18943058773023a017446c409780160d5c2c480970ee615cc65840978242091a03cc09f00160d5c96f877300db048411c82870b11019603d856d004a01cc312806f00da01e4003843f06ba025c055806500a602e413b4065812e01cc012835d00f6001c2b6843f00161d5c312806f00da01e401180270652019426e80c50c16036c0948379019e052c47d8917120a04b448640cf819e25e206dc027024219fc0058023000e000c2b481430a0a0e7c2d48fec818b009c33e812505b22a02032c02700ca13648e58678812f01cc037802302e60f0c194407b80e601bc011800700f6025c0b9878901e9025e039802500de01ec1ae800b0eae009c2b6862500da01e404b8d791a9635646b2829b124224741a583791231025e039802500de01ec1ae800b0eae009c34a856d0c4a01b403c80b90652025c2688077012a3c840628e4d1bca08c473a40c5823a093476b82351c0d02e601180270ada001c029853d02ee110c05585cd085e3b2475083ed1e1d02ae0058757004e39843018e4d1cf20a6c490409780161d5c003832909a2116c26a80f500ee0254790819500161d5c0db821d045e399c49040959aca398c1268ec280ef002c3ab88d9054633d4761822f1c4101ce037806d004a008c2b68077050201cc03d862304c605cc545407b8a8204d203bc56d04be0974077862280e7009c2b6831904fe182c33e406f80da01e40128023004e15b40038003027e0b6433e8077065201ec09a860b00de09fc12f848f04b901be0138003000e008c03c813f05b219f42b6860b00f6261426784cb096217b4821800b012e01bc05c80c500e62564309895c80e7002c2b480ab00d601cc04a920b03e5031643c861310fd02ae16e802302261d340ec80aa817324a4309892c8157008c08980ab104e02e401080fc815709c4318406f804e000c003802300f204fc16c867d0bda002c0898901101a244c47d891710c214cc0fc806f1a7a435c371406f90c2002c480806b00de0d0496087e0812f001c078856d0c4a009c001802300f204fc16c867d001617b404f80971202203448988fb122e45c4171879f1f023d4204fcde50133007c72c40978016) (ReplayFast.packedGroup 6 0x25d40298b1b0c0e257c2f7803080a725d42b68609010d00ae011904d008a002c3ab8029000e000c32b832900a601940bb804d0186016406e8145005613d4382814b0b363e22027c00b0eae256c4bb893d122a260c1a5861501290116022804f025600a4012800b0046009c2b680030ad201bc07986270b8e0d74179865d0556182416582c9010204f40bb807f07460ca47c884d50db201444208c208103002c022812b0052000c04587c90b1101be022800b004615b40b7901b0c4628ba022c04f025601ac01480250016008c089802709b60ca429180b502ee15f439a82f3153a197415582b105920114079899901a6183c036868f00e201f402a88dd10ce24fc445806f115501f600580230226257443688e1111e01bc45740718046044c439897911ce22cc449806f831a059c177827303fe4282036c00b12b624f44bb8055896a0452022c029000e2f5a014c0250016008c2b4806d036a01bc03e80290afa013c0de858103c201c456580b513d20ca42d984cd09a618ec02286370ac6027c90d83d3133201543978a651e2d01c6036802900fa002c2be85690526170a027c027020d00a603e806f00da00940058003013601c419484cd09a6013c040808f0c6e00a2040c04f0072008c01382f3153a020c0998080809f00e40118027024e04f44de80808053001c03680710652133403e81b5133203d4269809f013600e4005835718d204640278a49005204e405b8603041a2acc4d089de80e3026c01c800b06ae01f403681b50ad202c44cc8b1d0b0e02cc0ab90451492024c48087e1117e01c45908abf054502ce03e806d036a02c44cc8b1d00a6026c01c800b06ae008c01381770e6a2a7405984f50232013c061802914b204e2058c07d00da06d40058023004e15b403c80b90e6a2a7405984fd016102e603681b500f2026c01c807d00de002c02b8157208a29240be86331649026e03684d7065215ec04d80b58016008c001856902ee44c4045409b80da01f42bd800b004e15a404d87950555026e03e800b05e62a5a03ec06d013601f401c857b00ad01f6036807d013602e40da80070046000c0a2832902ee05e40a18581037200d41578155016902e6005856909ae1b6c01c409b80da06d404d857d037a082c17a409b800e008c001807d028a002c03681b5004e026c194817302f205dc2a0807904ba1d5c02b857b208a29240498917121a23ec151864d1749026e0038023000601f40a1806f00da00942b684cd0886026c0da925709ae134c7cc800b06ae13342b6860d0c6e098c52880c508ae262c15180b906c2101c75a40c584c63e64005835711c6202c5328f210a2629ea04dc007099a002c011856920b20f0407a407d80da06d4059807d0a7a0ca404d82a50785026e011807d025201b429e832900de009406240818ada18343b9809b010232e40d98ca4818b002c2b485c709a6135c0da800b240201fc3c78035037a292404d863b0479026e2b6860d0ee62cd203ec06d016606d40058023000e000c2b4813f09fa01f412e80c50b8e16fc2be820f0af600e4157809b02aa17da062c06d0166008c27e832909ae134c04f810080fb008c005807d062a008c03680b309fa002c2b4807b05ee026c2df40b38a720e2204dc06d0afa15b431481190af646a401c8a49009d01ee0058a9680e744343ac406f80da01cc2f6806e80f301ec00588ed004615b403c407b8046001c3c5407982e605e403ac25d073501ce03985ed00da00940118113004e027c11e809b11e6202c4718191097e14640598d03196a331c66a86650cce0a6c67e88db00f601d441c814f0da61d84062807904de093420840c5801623840da900701e6266447380d30c1e14b42404075847a008c0138127059601d4254407b847a23cc47185190046044c199807b08a61d7c41c40b38bda08f447181b50016112c0598cd1195a3e6426b86b5065223b445a40b38bda08f401288f3013e02cc471844b018e199400588e1036a000c06289ed19923e641a390f709ae1ad41d28cc5065223b427290bd06a2330a063c23d004e33ac65e8f990b02221485481b3167103162f6823d11c6112c01288f30a32002c4708023000615a414d82210e1a1c2439c8f330dee1ec406280c7074613e426f83290866135c1a883571f32337a063c1b5001633846598f990aee135c35a872119d9031614d84e5220e18640e283930ca20bb42018a00816717b411e88e3004e325c64a8ca91932282c14d8f990442160438488850dee06a40e2409b80e617b40598231195a15d42bb809b19b502ce2f68c950aea329c2bb809b8fae115a039c5ed00da08f40378073103a031c471407b8ad23e641a391a70af616ca039c06d0bda01bc04f8025047a01cc03c8451089e1fc4036809f036a01ec04d8642813f008c2b68007088213d41c4843e8137202c036856d00f60ca404d809d8a7218a204dc60f001623840118027000e000c0598541028a217c47b8a9d01aa296a03dc00b09ae13341ab8f991e423b6a039c5ed00da002c011900700e613f40b7807a80f3236448a85f5120901be0da800709a601bc19484650e62190a039c06d036a002c2b4833f04b901be01184d3065213d4232406d804a008c037806d05f201cc079826304ba0a0413f807902ee0ca404d8a3900a1026e258856d0c12183c04e8a390135)) (q (ReplayFast.packedGroup 6 0x21407191fd03c211ac1ea81191582033c00e914d19b904666fd80cf229a3ae2071c09324b63aca042c6b101c5015697c8e42804f1ac40398027004a015400f808480ab383419e8054810b009c943404b853649d2013c6b1004e01cc014832d067a01f40854027804e02140718119009604b4196805700fa049c64d8d2323fa0784126846b205e0d4c7094127825a47f40f0846b07aa453400d8cea82330464071402781c6049c196877923fa11ac049812b019e0cb470a824f0b463844013865f1c25049e07180cf1bd5038e58b808500320cb419e807d003a2ee2042c02900e71ac4039812f024e37fa039c12f00e6021407185751c4e04bc089809313921f02071c073025e3832042c073025e3772039c01f0272033c099812f02263b9c3fe91fd08d602148bd80731dc502160978139010a4ae463340859d16033c07187871aba02147724139803e04bc72941338d62024c0978ee1003e3892097c6b1025e40ec04992508263340427d8d38825f40ec096c093246d04ae72a80cf1c1d045600f801917b10436275829f075d03ae086822f0229038e758883f1dcd024e075812b01c603ac04985530d622ea40078cf8825720241ac875707d60db2071c60f01c5049e00f8eb080ab015409340eb82c6024c07592cd1c1903ae049816301d504a62f48034824f49e460880171c1902ae95380aa81e703cc5968011193103ce00d80f2824b2ee40068b2a816b02d4411801100362c2208ac2331bc504368498c94812717ac0494101821a007c00e8ca6815702ac6f540ff8d02419a049c0e3092e47f407185530bd2125c07f811b0202024c1ee81148127440404940ffa20203fa090d085218104763bf8c2918a1012e3a8804b02162efa07fc0ff1c2d046e8808b8d001e3342071c11b06e2038a08dcb1902330464338801b1f29046658c801d003e4b4a086c6731c29038e0719005210e176c0864115a0a20a7439b8f2523f1044617982aa821f456c3c1410d88b21242085c01f24d9042627f856480070cc400141078b1a2bea080c5e9017e1ba207fc011173d03f63bb8cb681e7003c5b240f181e2204467740f199de0cf467140efa4ba48f2076c01b19a503ae00f928681cf002401840e5a06240ac1aa40dd8aee4ba2067c5770022006c06e832b0aea033c40887791745033e19586b1019d037600d801f0aea33a43bc832d19bd036e2bb8e9281b3006c00f857719bd03562bb8e7c80ab00f402a40cf8ef233d2064c5910af20f62063c5771c3503162bb8e9481871bcc67340b98036005c5e040b79c16037c692400b8aee002c2ba832f02c61de471040b590462c2c0078bb681674be401140b197c2005464e40ab80363302053c32f245e01ba005c57702c6006c0088b31003e005c00d8bc119be16541df91cd09ee002c67340a388621b2c08f4043877e010c394409b8aea3b7204ac0bd00a501962c8806481272d5c0078c8c805300a46bd801b190d017e2f4804480b30cac02c402b9f32117c91e4029805200ac0498577004a01ec04a809b00be371c0088b59013f42a444c8fe0813700ac2bb80950d62004400d8b26812b360c3588b51001e3212049c02b005215dc0498d871b821ac40088b5a8127154c6c1801b191d021e2f4806508ba141c97585a7068d021625192ba810708bc10f402ba4be007c015400380063f3a040c00315d901fe00185d680fb000c7d3407b80060ae203cc0031fdd01de00187ae80e3000c8e8406f80063c72036c0032025019e0018fc680cb000c7ac406380063f4202cc0032019015e0018ffe80ab000c7b44053800640f201ac0030ae100ae6c0801d190900a601a8d990052014c5a986b10055014e01a80111af50116001832b221500d602280290aea00d4358801116b901460019002809f000c192404da5b23d8c8e540458aea362201ac5771b8900c600190b8805715cc6c840298052362400f8dba80531fa400f92da804f000c95f40259b0a006c648402380061d12005c38106f9001e91d80348007015c2ed8023000e00a400180270016009407b81050ca9009603d80030ada002c01491230c4e00ac01280071f5e028c08690d904ca182426c805100ce3e641ae8293015601dc1358ed6805b093c1268d6a801700ac00580e6804f000c014856d004e00b46458622805b009c00580030056001c2b48259005a0ca403c83c101ed00b601484db09b212ca013c0030052008c003802709aa0ca418081730bcd009e0148027021215b40128029004e322c3038263000604ac144828d00a20d745d58e350062269c73a4027800600a400580230ad2009c26c832902e629fa013c029004e0c5418d831f00c619a41944027800600ac005856914fe002c011856902e22052001c0290016008c0138007000615a426783290a8214e4042402b8052002c0118027000e000c01584cf0652150429c8735153a0512015c0290046001c01584d9065205dc026802d0bce042a015c029004a002c0118045005606d426d83290a4601940bb804d0e6a1f240278a2f2245013e00580230e6a0164035856d0c1e18a417b813104ba0ac416880d300da1a3c038807d00aa219c49f89190c921542015c56d0c46002c0118003009e00ac0ba808e8057013c17b802a809f00a401582831f66029a015c35d004a008c826804f008a00a42b6802b1242) (q (ReplayFast.packedGroup 6 0x6660678026831b0a6414e8ea281bf352473f8e8b01be3a7a0c3c1431c790496010800f024905b6595801516190236067800b002637ba01dc0a1007605bc145404da1520e0c8e584d300990106020808c802715dc06780270c8a050c337838b00e6004a0a6cf2b23161c3483c92f4828f382c0678ede81e7007c07941439bda033c74e412f812634d42b980811a7d049e2238d350d622cfc0078c768243048431e8bc88243005463b411b80360c72076c0ed0022019c0b1807301da033c5cc809317260484357811a80c3028401d84eb053e0182076c067024e009c19692f901d9049e0c692b9004d042e01380930cde383a033c067003e042a08fc06f1855042e0338577218903ce0138019024d03b6037810a80cf15dc03380ed004d02a600d802680cf019c45b80a90aee42b2054c0a90aee1aa402740a98aee2b7c92080a5819e006c0c0809f19ed01860308147023e2c7c36681c70e6e05b201fc50d006e1412000c03f017a02fc00086bb07ea13bc21c84f1076e029204ac32901520a2a033c0670156006c97040678252019c067814300cb17a4032406787e6019c04a80f301420532033c08100ce0fcc48190bf017e0e94014812f002e061a097cbdd180a3034193812e80cf019c0cc823f047a077c5ee8a0713760c9c5274199802e22da0a1c5771c15029e2c983f5014d033627486cf1e66033408f410985ee189201ed2bb0926061201bc03d01420ff401b40a582861caa01fcf3d08b204241df83e3073a215c052803e832f00ec925415b81260204024404b8cca012a0abc5771835054e01d80a103e202240ba922682870d1c7cc8381135904e64488907034e232a022c3ef008904ce44b83168253164c059c3310251012e059804a825f0a7c2758f22824301cc5c8411d82c63b8208ac01917f903fe067832b10221de405540c38aee4bf205cc24d1a5902c62bb8e1c815715d407c8e2080f715d47834059904a03fa027c0b9016101164b3836e8087010c0614027804e31342bb80271846314c08e80270d62488a013c04f004e011470d816302b5009e022802700b22c62031c01517b101666ed86b10285009e022802700c60164863859100f5016671180ab1c32164c2ba811500b23882055c133218d01ee02c83a680c70cb40138031008a018c0b1815280c7058c031802902421ac4055807b02710486097815700f71a84874406382c601cc05a816300e603cc097815700c60fb40a54027808a048401390c700f60e9a090c811004e002c0c140e58bb60f3a013c045004e048470f8e2309ca065c705844b0de23f1485983a507561d4c1ea8e1d0dee03946f64197804e01140908e230267053c04fc4e5013d0486013804f0266282c09c90b307aa07840904139a5de385a099c0270d621abc09740b39e861692013c045004e37f40b18dfe804f011405981151c32009c706411582c6067a013c0271f5502ce02280b310223862059c163008a065c0584045809e49542bb80b3008a014458c40458aee02cc6f3811507ae13941ca87370eaa01146ec9191192901166f385731bca17b496783d7008a42cc2228158822b15dc05980f900fe3772059c577163203e403d804f24aa04e42bb8dd9022a02cc0994139809e49540d581390aee37546f38de31bba0a6c1eb84e50c9d04e60d585771baa04e40cb8bd88273379c14d800d16c2379c6f181af1fc237841d2866524ea074434d41338aee04e40998de71bba112c1eb90b2826715dc6f1404f8662068c0cc804f0062024c22e8ddb0856388c0d2912f1bda06841f68dfc809f068c0278132834b024c0d241338332024c7118e1f1bb6068c2158ded03d615d4710805f1c3a37f41f6829b2502068437c80bd02661ecc26f9216835f0ef42f141ad810203e20ccc1a3035603e42f4806501f215dc2f480451baa37846f3829b035a378c075823d0cf219942fc8a6b088a08fc05f8198835b11740ac41ab8aee375a0d1c1a30aee426a0d4c081012603e40d2c3a71bb503e62bb80f88347024c86341a19a52024c692419f9c164be40118bac833b004400d8093166100d619785930069004e5b180131bd5066e97c8cde82130efc27f8109093a0e720cbc0230b26030a0cac7b51e4d064e2c980028323005c60d418f803630b20c6c8110cc105e60bc8de88187000488883bf01860e820c5c81102c6009c090418982c601ca0c3c015193106168c98328830701cc0904181803605f60088b3082f3007c73d4177a48238620b9c5a31c4105c68568e0a82db4a141c9416b834604661108f370e1a111439c811881073cb40414169817600a20b3cded0036330a0b2c01b19ed058600d8cbe82bf028491c415d817a04ca0adc0851c4905265f08b3b0291056697585070cfd055e64b800f16c5054e70c8c9f00e6003c5b5414fa546327208ac1151bb104be0978b70829b464c1c18006829748fc59e41438cf6325209ac5e9017e066422c8135164613d419483c5131104d6249813510f904f6082848f0ac50336066916e827701bc39941398aee376209ac37b026904ce24d8b22825f003c654412d889e455a095c001086e1902093c06f17c10466865839281c700445c1408590220e2c04980730e4a024c70780930cc601ce013808501c6009c0428dff00e60094196807d002e3012071d2f90d623ac2042c6b1004e) (ReplayFast.packedGroup 6 0x2946764071803638642738027053200240a681191c42115c3bc80711c463874007810d16d201845f0407580e6059c02092f900b20a6472e8e511962139c08c822f1bb501ce846816700b20114039819b193a060488d804e80e74be40b8800b017a04ac00d80271c461aa4274814880b3011405d929525e1011603a8087008a4be46ad807300b102262bb8c76810f01d404380451a4a01cc0a5408780ea204403d40758aee347c00d8c76808b011403a8575024d01d62b9804582c628ac022812100e9011603a8087004e01142bb8d24810f15dc0b1807b803631f203ad2f900ea058c6ad4075a5f2493a037ca3702b1015e02b8cb480db027c5b940438b26010a035c8111ca9015e00d8dde809b007472a4019802a006465740478216386a01ec04d170500b6092816c804b393c2b987791c99000e02d845d215242fc1d281930006011c32285e508ba02d40368903078a219411f8029017a061401e829d0a82098c0128013005a29d451f8a79022e191c4fe898d14ed0096275806a8007117421d8347000611742f283470876137c0238645231a0aa405f8ae10126142c29e806f002600943228057031a44e437c80db21d207140f1808f031e009a037d18d017e011c22e85e5068e10ec1d284df00b600a4035d2bd22721cda02dc05b1bae01a600d8cac80b703b40b08de880af03b473f4047808e014465e8057001e2e1202bc45d2151011e0498047019e01940554047812615dc043807a80070e64001404181da391201fc0090ef100ee3bc8e628073006c6ed4037839e03ac07040339bc6006c65c401380263772002c00500ad004e00d8cb2800f01bc002c1a702f200140098033000e0cc4196832f007e00dc014823f007206cc0c689b3124900e601c833106560cb42bb8ae680730cc419680c6800b00140098033000e00de09e803a800b004c0198007000a447426b9242800b001c009800504b6090419780290066023414c8f6503c63c7c0d880c901220ca2002c0130066001c00291eb091e00dc25080e9012900de9268acb0ad616043124013806602840038331065a00dc0818105008e010456e8039066205bc19780290656016c009850d1b6e25c44be890f0c360402009c33106560cb432280cf0026051c70a8e0f0532139c79c405b865a007c0554041866200241968005011603dc29f84a4806f0284004924d159601048ba80f5006e011e0d5825e808300140bd8091011500e6196832f018500de0048103050203d2019c02706560cb406c40078ad6001c01b86390c46001c01b804100b60a0c1408039006602bc31c827f03320c642658577008d016e31c856b0c49011e04b833106560cb49148ae90cfa115c47a88eb11f201a43238f04808315ac02081af0c4901061478291249900de2ba832d145a0cc4131832d095615dc7618e21049a011c485400786620cb402d8263000e00dc2ba804115420cc4196832f0aee3b0c7838ef9049a139401f890e806f0cc402d800704c60cb42558027006e242c2ba8047865a0cc40208aa106560cb423a861680830cb4516403786620cb419780370082093c016824d0262359461e882b1af1010619680dc806f0cc4195832d0ba600dc1268524806f0cc4196875b1ab1001e02d832f0332033c0038029006e2c440f180c502f20a647b290a3017100de003819901420cc42b580050ace0cbc0f8817f01124a24947400783320284002800702ea07c404440078332033c01b80a103ae011c020820903ba18740358561083e001a023c1990142011c2b08419000d011e0cc80cf006e075c023806b86560cbc1e5861c808f06640678037034a0aba01bc0a100d60cc4195832f008e416c0cb815502be054c1579177043200dc1f48329079649742cb810714161fb4884896280b70cc42b5832d000a02b405b805b00ea009a02dc0b7015a0cc42b5832d000a016c03ac0a1011205d403a405b819e02dc0568331001200142b3832f00b6097417882f9028a29a4282405b819e02dc19880090ad60cb4002839b00b6035c198856b065e0274282405b866215ac196839b016e02b4004832b000a159c18886250c5213344e691af0282448c23180df00b6411c0848039027218cc2bd8a7b13da16d407687bf049a073c45341098472033c198832b0ace15f431985b50cfa04243df8a7b13da073c076824d114d0426472894512d6258c2cc89da81bf001c2c09238816f02b406f8199016d037e198856b065a00140508b11011206ac1cd40b7865e0cc4286823f01be02dc49240df865a250a05bc331065a0cbc4d940ad865e02dc0cc8677022202b401480c502f20a6406f40ad821207cc056820b2471042619880090ad60cb400282f705f604243148145099a46ba05bc0b7027e0cc40048005065e07bc0f8803f055e05544e38196827f02dc19880090ad60cb400281ef03e20abc38c825d02aa0e6c09f40b786620cac196832f005205e4062829901be033c2bb80b71c35037e197802906620cac286823f124a38bc00f8db8818b0cbc014833106560cb404680df018a06ce11f832f0662143419684e7128624920bcc32b01da05e20d8c0a1000a1ea458841af85060a0492641ab800a0bdc17c8088834f0cac58c41a58422057a0d1c4770345019e3858066834709447e9419f81523092087c331225e057402b810f0a15)))) (q (q (ReplayFast.packedGroup 6 0x24c0948048805701cc025805300b201b4015804e80db024c198802709de000402783bf1c1501662bb80538096014c08d803b004d014e011804b8096024c0298ddb00a6012c02c405380a6012c039806d00ea00ae06780930662006c022802b19ed01d6036804b0126009c003803680db012c027c093009d014e025809302cd012e025806d009615dc6f9404b8aee0c0c0098053006617ac007829b00ea1c3438487390dee4a040e181e3038e1554025801b01f9012e5b080271bc2001c0258bd880eb03ac110407380ea34bc039407580e615dc03a8d1f045e04bc69d85eb0d26350203ac08900e7024c215807b0341010e0128331000e010a029c00300a6000c0f340418126010473e407186620002036c0930d8d01ae049800319e501a600d8cf080c700047054053812600c2026c09f002500360108011001a4204013802517b1011e00d80f88003000407940458002047a021c001027500fe000807c8077000403c40078002001a011c001004500de0c0814e806342bc863402b87da03b2012c00100a5003e65e801b1bcd0026227888080030024023881100860094000842b008a034c02680330056180c018902f001e2d22018c02b0062010c96e402b807e00aa018c04500860024023881116f232c407d802b0c8a00040128e63006e068a004c02b001200c40008045004a011c8548445007645943ac870f08ea0e0c021842b01a603048e480eb047a044c25884d309aa13249688fe5044229c44e982450c5e048c09b87a113f229bc7a68515056e054400a902c8077011c8548445005620440218025000201140048ddb009a00cc11892d100750136073802b808e2044021804d1bb6010c015803300d201340238025000210ac022847500d6004c0958063070642a48e48de101d608f433c84c90cca29ca031c0010856011c021806b002604ac031802b006601a4012804516562dfc933879b025901ae03480470002027c031804d00862d82031c3030086011c40890cc8057011c408804300564334181802b809a011c021804501a6009c5b083830056018c64a4069809a010c6f3404d80d60114000807108ea01a40238043004a01b402680331c7e1994181869f158a2dca026c045000201c423a8069008600942b98e4100fe01340098cab0482020c883406d800201c40348047008610ac0958013060601b2038c0471022010c8454069808e2044021908b002e010c034801300e2006c5dc40718c7a011a034c001004a01ac30c806880d7010c00d8cbc80d301140008475008e010c01284e50536027c7f18119060609041188b81009a2e0a02ac1892101011e97c8b170087010c023857725f2326c0cd81892109011e2bb804300364be470581890cd5010e0128045049a000421580d31022011c2bb8069004e01545b480ff01560e0c85480ef1c46010c2228be1025637b403f8e1d20c222043fa40698036011a02ac00f008f20442bb8c9d008e1114854881102f9011e00088110aee011c02a870d1e663f1467680618c7a013a02ac0450aee011c012824d1f0e330a021c577102205dc408804306860e947cc8445000204cc2bb8047993a033c67b40439f32204402280d30aee006c0a7804f01de009a01bc025001208bc22b80311c45009601b802501da204406a40259bae00940088b74804b375c71d803710220104004801717da446c0098025000238ec01b88110082027c1818b74806f4be473d80ed00a9000601b800101da011c04980d48003010c0008037008e024c35e4043806e15dc00d8001008e024c6614001806e01141268047017e024c0218001002e01846478bc10c3e33c485786990301018600d8001808600dc02380930002431a021c577006f00dc64a8047006e02fc0078b61008617ac6f34043804e35ec02280d30086004c05380628087009c00a8bd900c2375201bc069008e02fc0498037005236440948bfe806f37cc023806b023600dc0218012806f0a640228037033e0f5c00d869d0bd632f201bc0711632006c0018037196d01c605f8b19003600441e48b2a80d7011c02cc0932115011e02c804700360164078404780e2011c19e8e1a808f011c0358e5e80e30114069927d018101662bb8056808f383c00d8001003615dc0234001812602ac04980bf004e000401480650aee38640278e23029e01846f6404d8bc218cc3124045808a02f402c8071009a01cc76d8085023901360268059008a02f400f833d018d01ce2bb804d80e2016402280bd009a4a0a038c81100b2011405e8071018e01c402c8045017a377a038c05900e2006c941407180b2204400d85772555016602c881100b2060c0b1805980e601640388df280e701640388dd480b315dc02c407180b24be402280bb017a15dc03880731b1e321c8ae822f00ea04ac6cb869325f615cc03b8d9880eb05a4022407380e201642bb8073002601d404586fb010d022e39c8f3320ee2c62043c29909ce15dc924816b163101d602c857700d201c2039c07300b215dc038804380864242039c07100b215dc08d407180b215dc97c80712566375c64a80271bb20a6435485d10d762f646f084df24ee3d9c79d407180b215dc00992f92566375c64a8dd90532139c08c80eb00a201c406580d1014501c611081190e1a03347144059a5f205c403a807302ce01640208071193a) (ReplayFast.packedGroup 4 0x1604980490079000601e802f0042002c0cc8093066203b400885750056013c00d80011662008c002802900ce01ac0878edc804300bc010809300d215dc01ec03d212200ba00fc01f005d00f60178df30bd6003c0018033005e00f401f8777195900fe0108cb6807b006c017c0270017024c01e800b0d7a00f42bb80210086024c01e8b3b0016050c067804503be00fc74480031d32330c3328235005e08f4530403f8126002c02181148017010c0498331007e002c0258001181d002e01f803d0016033c07680450086024c0018b330d26055a01fc017001700f40058093066215dc031400b807a03b402280430126000c005829b134a074402e8266801700f402580931c46002c032803e809715dc01e4045807a008404980b1002e00f402180210126255a01ec043008a024c01e8dda808b010c08d403f8042024c6f68e1d02e6386201ecbd9002a4962010c03d0042024c01f8e510102026a01fc09300e200f60d485770ae600842c580b3013100860228053007e00840018573010200f2022c577007f01640ad80930006012c02084570a960cc4022884f053600fc0c8404580b2088438486f70dfa024c198801b008a013a02cc0932119014e025819d009615dc2b9858b0166038a025c093035a376c049805f015500ae02580530056)) (q (ReplayFast.packedGroup 3 0xc65886b105ca2caa002c003102200e2001c577001a15dc001802d000215dc0018b2b16fa00745bb832b000a1de4007863d00261394012819f07ae42cc33a844500de00ca001c0010aee015c97b80050aee000c657832b0ef2325465e811b22360132001c0a90aee001c00180190015000e00080031969001e00a800a8007001c001400b8002001c2bb8bb917e600745f780039fc20e0c001803b239603942c140058ae615dc0238cba80070004854838309a6472402885fb001e00d40264001807a15dc02080930002061c01e802100160664017802b000a057426f801f1d12000c74c8665002e06545fe8135109d) (q (ReplayFast.packedGroup 2 0x160028007019e000c0c581650316000c018818b0006002a003c0010006062c0028e1b0156001c705832b0ef2388c0048e190017027c01b40098002062c00280030156001c705832b0ef2388c64e80271c3617446f6807f1c3a002470f40078006062c8624005800e001402a4007800a000c8684005800a) (ReplayFast.packedGroup 1 0x5b0006062c0038001001233b403090ae80030004001818b000a33bc004c01b000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33200 : (runProg 6 (evenMask 217) (s33200,get4 s33200 0) p33200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h74 h82 h83 h85 h89 h110 h114 h116 h119 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s33200 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4058,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1215 32),Z5163,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2030,(R Z6977 u85 85),Z2030,Z2030⟩,⟨Z2985,(R (R Z7515 u82 82) u89 89),Z2985,Z2985⟩⟩,⟨⟨Z335,Z4254,Z335,Z335⟩,⟨(R u96 Z1444 96),(R Z5963 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2212,(R Z7185 u74 74),Z2212,Z2212⟩,⟨(R Z3210 u110 110),(R (R Z7636 u85 85) u89 89),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z591,Z4482,Z591,Z591⟩,⟨(R u32 Z1630 32),Z6601,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2340,(R Z7276 u74 74),Z2340,Z2340⟩,⟨Z3540,Z7789,Z3540,Z3540⟩⟩,⟨⟨Z771,(R Z4718 u127 127),Z771,Z771⟩,⟨Z1859,(R Z6815 u83 83),Z1859,Z1859⟩,⟨(R u116 Z2674 116),(R Z7401 u82 82),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3787⟩⟩,⟨⟨⟨Z141,Z4102,Z141,Z141⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5216,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),Z7034,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3035,(R Z7537 u82 82),Z3035,Z3035⟩⟩,⟨⟨Z380,Z4318,Z380,Z380⟩,⟨Z1489,(R (R Z6180 u74 74) u82 82),Z1489,Z1489⟩,⟨Z2234,(R (R Z7208 u74 74) u82 82),Z2234,Z2234⟩,⟨Z3328,(R Z7665 u85 85),Z3328,Z3328⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4530,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1653 96),Z6739,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2364 48),(R (R Z7309 u82 82) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3617⟩,⟨⟨(R u2 Z897 2),Z4774,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1922,Z6851,Z1922,Z1922⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7426 u85 85),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4154,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1360,Z5258,Z1360,Z1360⟩,⟨Z2134,(R Z7070 u85 85),Z2134,Z2134⟩,⟨(R u116 Z3098 116),(R (R Z7576 u83 83) u85 85),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4378,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1533 32),(R (R Z6350 u82 82) u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2259 48),(R (R Z7228 u74 74) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3433,(R Z7702 u89 89),Z3433,Z3433⟩⟩,⟨⟨Z666,Z4590,Z666,Z666⟩,⟨(R Z1759 u114 114),(R Z6767 u85 85),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2434 112),(R Z7331 u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3675⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4921,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1960,(R Z6908 u74 74),Z1960,Z1960⟩,⟨(R (R u119 (R Z2835 u115 115) 119) u127 127),Z7454,(R (R u119 (R Z2835 u115 115) 119) u127 127),(R (R u119 (R Z2835 u115 115) 119) u127 127)⟩,Z3880⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4206,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1409 u89 89),Z5441,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2183 u110 110),(R Z7118 u89 89),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3157 u127 127),(R Z7602 u83 83),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4438,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),(R Z6412 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2301,(R Z7249 u74 74),Z2301,Z2301⟩,⟨Z3462,Z7741,Z3462,Z3462⟩⟩,⟨⟨Z735,Z4658,Z735,Z735⟩,⟨Z1822,(R (R Z6793 u82 82) u83 83),Z1822,Z1822⟩,⟨(R u112 Z2481 112),Z7359,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3716⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5062,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u119 Z2006 119),(R Z6950 u82 82),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u113 Z2921 113),(R (R Z7496 u82 82) u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4068,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1229 96),Z5198,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2039 48),(R Z6989 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2994 u114 114),(R (R Z7521 u82 82) u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z347 u67 67),Z4270,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1451 96),Z6039,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2219,(R (R Z7190 u74 74) u85 85),Z2219,Z2219⟩,⟨(R Z3235 u55 55),(R Z7643 u85 85),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z612 u74 74),Z4490,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1637 32),(R Z6714 u74 74),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R Z2344 u110 110),(R Z7290 u74 74),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3557,Z7801,Z3557,Z3557⟩⟩,⟨⟨Z775,Z4733,Z775,Z775⟩,⟨Z1866,(R Z6827 u85 85),Z1866,Z1866⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7409 u82 82),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3823⟩⟩,⟨⟨⟨Z161,Z4114,Z161,Z161⟩,⟨Z1312,Z5222,Z1312,Z1312⟩,⟨(R u112 Z2076 112),(R Z7043 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3051 u115 115) u127 127),(R Z7545 u82 82),(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨Z386,Z4326,Z386,Z386⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6205 u74 74),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2238,(R (R Z7214 u74 74) u82 82),Z2238,Z2238⟩,⟨Z3339,(R Z7672 u85 85),Z3339,Z3339⟩⟩,⟨⟨Z648,Z4542,Z648,Z648⟩,⟨(R u96 Z1658 96),(R (R Z6750 u74 74) u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),(R Z7313 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3632⟩,⟨⟨(R u51 Z943 51),Z4779,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1929,Z6861,Z1929,Z1929⟩,⟨Z2774,(R Z7434 u89 89),Z2774,Z2774⟩,Z3863⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4170,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1369,Z5314,Z1369,Z1369⟩,⟨Z2143,Z7080,Z2143,Z2143⟩,⟨Z3109,(R (R Z7581 u83 83) u89 89),Z3109,Z3109⟩⟩,⟨⟨Z475,Z4394,Z475,Z475⟩,⟨(R u96 Z1547 96),(R Z6362 u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),(R (R Z7233 u74 74) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3439,(R Z7710 u89 89),Z3439,Z3439⟩⟩,⟨⟨Z676,Z4602,Z676,Z676⟩,⟨Z1765,Z6771,Z1765,Z1765⟩,⟨(R u48 Z2458 48),(R Z7335 u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3682⟩,⟨⟨Z1096,Z4926,Z1096,Z1096⟩,⟨Z1969,(R Z6919 u83 83),Z1969,Z1969⟩,⟨Z2840,Z7466,Z2840,Z2840⟩,Z3884⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4216,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1413,Z5603,Z1413,Z1413⟩,⟨(R (R Z2188 u74 74) u110 110),Z7143,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3180,(R Z7609 u83 83),Z3180,Z3180⟩⟩,⟨⟨Z545,Z4450,Z545,Z545⟩,⟨(R u32 Z1579 32),(R Z6424 u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2314,(R Z7255 u74 74),Z2314,Z2314⟩,⟨Z3467,Z7749,Z3467,Z3467⟩⟩,⟨⟨Z747,Z4666,Z747,Z747⟩,⟨(R Z1843 u52 52),(R Z6797 u82 82),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2517 113),Z7370,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3733⟩,⟨⟨Z1159,Z5066,Z1159,Z1159⟩,⟨(R u119 Z2013 119),(R Z6957 u82 82),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u113 Z2933 113),(R (R (R Z7501 u82 82) u85 85) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4080,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u96 Z1238 96),Z5206,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),Z6993,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3005,(R Z7526 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z353,Z4288,Z353,Z353⟩,⟨(R u96 Z1458 96),Z6065,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2226,(R Z7194 u74 74),Z2226,Z2226⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7651 u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z617 u74 74),Z4498,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1643 96),Z6721,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2350 48),(R Z7295 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3566,Z7824,Z3566,Z3566⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4740,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6831 u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7414 u83 83),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3830⟩⟩,⟨⟨⟨Z187,Z4124,Z187,Z187⟩,⟨Z1316,Z5233,Z1316,Z1316⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7053,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3078 u52 52),(R Z7558 u82 82),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z395,Z4342,Z395,Z395⟩,⟨Z1519,Z6257,Z1519,Z1519⟩,⟨Z2242,(R (R Z7218 u74 74) u83 83),Z2242,Z2242⟩,⟨Z3393,(R Z7689 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z653,Z4556,Z653,Z653⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6755 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2408 48),(R (R Z7321 u83 83) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3658⟩,⟨⟨Z990,Z4906,Z990,Z990⟩,⟨Z1945,(R Z6887 u82 82),Z1945,Z1945⟩,⟨(R Z2781 u114 114),(R Z7439 u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3869⟩⟩,⟨⟨⟨Z267,(R Z4186 u127 127),Z267,Z267⟩,⟨Z1376,Z5433,Z1376,Z1376⟩,⟨Z2156,(R Z7085 u82 82),Z2156,Z2156⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7588 u83 83),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u2 Z479 2),Z4406,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1557 96),(R Z6370 u82 82),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),(R (R Z7238 u74 74) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3449,(R Z7724 u89 89),Z3449,Z3449⟩⟩,⟨⟨Z695,(R Z4618 u127 127),Z695,Z695⟩,⟨(R u51 Z1782 51),(R Z6779 u82 82),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2464 48),(R Z7345 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3699⟩,⟨⟨Z1105,Z4979,Z1105,Z1105⟩,⟨(R Z1975 u110 110),(R Z6934 u85 85),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7482,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z3976⟩⟩,⟨⟨⟨Z310,Z4228,Z310,Z310⟩,⟨(R u32 Z1420 32),Z5640,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2200,Z7156,Z2200,Z2200⟩,⟨Z3189,(R Z7617 u83 83),Z3189,Z3189⟩⟩,⟨⟨(R Z559 u67 67),Z4460,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1599 96),(R Z6525 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2332,(R Z7260 u74 74),Z2332,Z2332⟩,⟨Z3514,Z7760,Z3514,Z3514⟩⟩,⟨⟨Z762,Z4676,Z762,Z762⟩,⟨(R u116 Z1847 116),(R Z6805 u82 82),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z7381,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3756⟩,⟨⟨(R u119 Z1194 119),Z5071,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2017 119),(R Z6962 u83 83),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2959,(R (R Z7505 u82 82) u85 85),Z2959,Z2959⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4090,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u96 Z1245 96),Z5212,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),Z7007,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u51 Z3017 51),(R Z7531 u82 82),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z375,Z4302,Z375,Z375⟩,⟨Z1483,Z6133,Z1483,Z1483⟩,⟨Z2230,(R (R (R Z7204 u74 74) u82 82) u89 89),Z2230,Z2230⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7657 u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z628,Z4514,Z628,Z628⟩,⟨(R u96 Z1648 96),Z6733,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2360 48),Z7300,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3613,Z7852,Z3613,Z3613⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4769,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1905,(R Z6838 u89 89),Z1905,Z1905⟩,⟨Z2748,(R Z7421 u83 83),Z2748,Z2748⟩,Z3847⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4138,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5239,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2116,Z7058,Z2116,Z2116⟩,⟨(R u116 Z3087 116),(R Z7566 u82 82),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z405,Z4362,Z405,Z405⟩,⟨(R u32 Z1523 32),(R Z6293 u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2249 48),(R (R Z7224 u74 74) u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3399,(R Z7696 u89 89),Z3399,Z3399⟩⟩,⟨⟨Z658,Z4574,Z658,Z658⟩,⟨(R u2 Z1727 2),(R Z6763 u74 74),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u112 Z2428 112),(R Z7325 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3668⟩,⟨⟨(R u116 Z1034 116),Z4912,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1953,(R (R Z6904 u74 74) u83 83),Z1953,Z1953⟩,⟨(R Z2786 u114 114),Z7446,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3874⟩⟩,⟨⟨⟨Z287,Z4196,Z287,Z287⟩,⟨Z1396,Z5437,Z1396,Z1396⟩,⟨Z2164,(R Z7099 u83 83),Z2164,Z2164⟩,⟨(R Z3152 u127 127),(R Z7595 u83 83),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨Z522,Z4422,Z522,Z522⟩,⟨(R u96 Z1561 96),(R Z6394 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2286 112),(R (R Z7245 u74 74) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3455,(R Z7732 u89 89),Z3455,Z3455⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4638,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6784,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2473 112),(R Z7351 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3706⟩,⟨⟨Z1141,Z5057,Z1141,Z1141⟩,⟨(R Z1998 u55 55),(R (R Z6946 u82 82) u83 83),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 Z2870 119),(R (R Z7491 u82 82) u83 83),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z3986⟩⟩,⟨⟨⟨Z328,Z4242,Z328,Z328⟩,⟨(R u32 Z1430 32),(R Z5662 u127 127),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2206,(R (R Z7177 u74 74) u89 89),Z2206,Z2206⟩,⟨(R Z3205 u110 110),(R Z7632 u83 83),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z565,(R Z4468 u127 127),Z565,Z565⟩,⟨(R u96 Z1604 96),Z6557,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2336,(R Z7270 u74 74),Z2336,Z2336⟩,⟨Z3522,Z7774,Z3522,Z3522⟩⟩,⟨⟨Z766,(R Z4690 u127 127),Z766,Z766⟩,⟨(R u116 Z1854 116),(R Z6809 u83 83),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),Z7397,(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩,Z3761⟩,⟨⟨(R u32 Z1206 32),Z5121,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2021,(R (R Z6971 u85 85) u89 89),Z2021,Z2021⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7511 u82 82) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1218 32),Z5176,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),(R Z6981 u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2988,(R (R Z7517 u82 82) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z336,Z4258,Z336,Z336⟩,⟨(R u96 Z1445 96),(R Z5974 u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2214,(R Z7186 u74 74),Z2214,Z2214⟩,⟨Z3223,(R (R Z7638 u85 85) u89 89),Z3223,Z3223⟩⟩,⟨⟨Z599,Z4484,Z599,Z599⟩,⟨(R u32 Z1631 32),Z6609,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2341,(R Z7277 u74 74),Z2341,Z2341⟩,⟨Z3543,Z7794,Z3543,Z3543⟩⟩,⟨⟨Z772,Z4722,Z772,Z772⟩,⟨(R u116 Z1860 116),(R Z6816 u83 83),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7402 u82 82),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3810⟩⟩,⟨⟨⟨Z158,Z4104,Z158,Z158⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5217,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),(R (R Z7039 u74 74) u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3046 u115 115) u127 127),(R Z7538 u82 82),(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨Z382,Z4320,Z382,Z382⟩,⟨Z1490,(R (R Z6185 u74 74) u85 85),Z1490,Z1490⟩,⟨Z2235,(R (R Z7210 u74 74) u82 82),Z2235,Z2235⟩,⟨Z3333,(R Z7666 u85 85),Z3333,Z3333⟩⟩,⟨⟨Z645,Z4534,Z645,Z645⟩,⟨(R u96 Z1654 96),Z6741,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2401,(R Z7310 u82 82),Z2401,Z2401⟩,Z3618⟩,⟨⟨(R u2 Z900 2),Z4775,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨Z1923,Z6854,Z1923,Z1923⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7427 u85 85),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4158,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1362,Z5259,Z1362,Z1362⟩,⟨Z2135,Z7073,Z2135,Z2135⟩,⟨Z3101,(R (R Z7578 u83 83) u89 89),Z3101,Z3101⟩⟩,⟨⟨Z471,Z4382,Z471,Z471⟩,⟨(R u32 Z1534 32),(R (R Z6352 u82 82) u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2260 48),(R (R Z7229 u74 74) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3434,(R Z7703 u89 89),Z3434,Z3434⟩⟩,⟨⟨Z669,Z4594,Z669,Z669⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z6768 u89 89),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2436 112),(R (R Z7332 u85 85) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3677⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4922,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1962,(R Z6912 u74 74),Z1962,Z1962⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7456,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3881⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4210,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z5442 u127 127),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z7119 u89 89),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3158,(R Z7603 u83 83),Z3158,Z3158⟩⟩,⟨⟨Z539,Z4442,Z539,Z539⟩,⟨(R u32 Z1576 32),(R Z6413 u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2303,(R Z7250 u74 74),Z2303,Z2303⟩,⟨Z3463,Z7745,Z3463,Z3463⟩⟩,⟨⟨Z737,Z4660,Z737,Z737⟩,⟨Z1825,(R (R Z6794 u82 82) u85 85),Z1825,Z1825⟩,⟨(R u112 (R Z2487 u110 110) 112),Z7360,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,Z3719⟩,⟨⟨Z1148,Z5063,Z1148,Z1148⟩,⟨Z2007,(R Z6951 u82 82),Z2007,Z2007⟩,⟨(R u113 Z2924 113),(R (R Z7498 u82 82) u83 83),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4070,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u96 Z1232 96),Z5200,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2041 48),(R Z6990 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2996 u114 114),(R Z7522 u82 82),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z348 u67 67),Z4274,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1452 96),(R Z6045 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2223,(R (R Z7191 u74 74) u89 89),Z2223,Z2223⟩,⟨(R Z3236 u55 55),(R Z7644 u85 85),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z613 u74 74),Z4492,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1639 32),(R Z6717 u82 82),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R Z2345 u110 110),(R Z7291 u74 74),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3559,Z7810,Z3559,Z3559⟩⟩,⟨⟨Z777,Z4734,Z777,Z777⟩,⟨Z1871,(R Z6828 u85 85),Z1871,Z1871⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7410 u82 82),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3826⟩⟩,⟨⟨⟨Z184,Z4116,Z184,Z184⟩,⟨Z1313,Z5225,Z1313,Z1313⟩,⟨Z2083,(R Z7044 u74 74),Z2083,Z2083⟩,⟨Z3052,(R Z7549 u82 82),Z3052,Z3052⟩⟩,⟨⟨Z389,Z4330,Z389,Z389⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6221 u74 74),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2239,(R (R (R Z7215 u74 74) u83 83) u85 85),Z2239,Z2239⟩,⟨Z3341,(R Z7681 u85 85),Z3341,Z3341⟩⟩,⟨⟨Z650,Z4546,Z650,Z650⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6751 u74 74) u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2405 48),(R Z7317 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3635⟩,⟨⟨(R u51 Z945 51),Z4782,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1930,Z6881,Z1930,Z1930⟩,⟨Z2775,(R Z7435 u89 89),Z2775,Z2775⟩,Z3864⟩⟩,⟨⟨⟨Z261,Z4174,Z261,Z261⟩,⟨Z1371,Z5418,Z1371,Z1371⟩,⟨Z2144,Z7081,Z2144,Z2144⟩,⟨Z3115,(R (R Z7585 u83 83) u89 89),Z3115,Z3115⟩⟩,⟨⟨(R u2 Z476 2),Z4396,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨(R u96 Z1548 96),(R Z6364 u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),(R (R Z7235 u74 74) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3445,(R Z7711 u89 89),Z3445,Z3445⟩⟩,⟨⟨Z692,Z4606,Z692,Z692⟩,⟨Z1770,Z6776,Z1770,Z1770⟩,⟨(R u48 Z2460 48),(R Z7341 u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3683⟩,⟨⟨Z1100,Z4935,Z1100,Z1100⟩,⟨(R Z1971 u110 110),Z6923,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2861 u52 52) u55 55),Z7467,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩,Z3885⟩⟩,⟨⟨⟨Z300,Z4218,Z300,Z300⟩,⟨(R u32 Z1414 32),Z5606,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2189,Z7145,Z2189,Z2189⟩,⟨Z3181,(R Z7611 u83 83),Z3181,Z3181⟩⟩,⟨⟨Z548,Z4452,Z548,Z548⟩,⟨(R u32 Z1580 32),(R Z6493 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2315,(R Z7256 u74 74),Z2315,Z2315⟩,⟨Z3493,Z7751,Z3493,Z3493⟩⟩,⟨⟨Z748,Z4668,Z748,Z748⟩,⟨(R Z1844 u52 52),(R Z6798 u82 82),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2518 113),Z7375,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3735⟩,⟨⟨Z1160,Z5067,Z1160,Z1160⟩,⟨Z2014,(R Z6958 u82 82),Z2014,Z2014⟩,⟨(R u113 Z2936 113),(R (R Z7502 u82 82) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4082,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u96 Z1241 96),Z5208,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),Z6999,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3006,(R Z7528 u82 82),Z3006,Z3006⟩⟩,⟨⟨Z356,Z4290,Z356,Z356⟩,⟨Z1463,Z6081,Z1463,Z1463⟩,⟨Z2227,(R Z7201 u74 74),Z2227,Z2227⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7652 u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z618,Z4502,Z618,Z618⟩,⟨(R u96 Z1644 96),Z6726,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2351 48),Z7297,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3572,Z7830,Z3572,Z3572⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4751,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6832 u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7415 u83 83),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4126,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1317,Z5235,Z1317,Z1317⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7055 u83 83),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z3080 116),(R Z7560 u82 82),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z401,Z4346,Z401,Z401⟩,⟨(R u32 Z1520 32),Z6261,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2243 48),(R (R Z7219 u74 74) u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3394,(R Z7690 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z654,Z4562,Z654,Z654⟩,⟨Z1712,(R Z6757 u74 74),Z1712,Z1712⟩,⟨(R u48 Z2409 48),(R Z7322 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3660⟩,⟨⟨Z992,Z4907,Z992,Z992⟩,⟨Z1946,(R Z6889 u85 85),Z1946,Z1946⟩,⟨(R Z2782 u114 114),(R Z7441 u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3870⟩⟩,⟨⟨⟨Z275,Z4190,Z275,Z275⟩,⟨Z1378,Z5434,Z1378,Z1378⟩,⟨Z2158,(R Z7086 u82 82),Z2158,Z2158⟩,⟨Z3137,(R Z7589 u83 83),Z3137,Z3137⟩⟩,⟨⟨Z512,Z4410,Z512,Z512⟩,⟨(R u96 Z1558 96),(R Z6381 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),(R (R Z7239 u74 74) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3451,(R Z7725 u89 89),Z3451,Z3451⟩⟩,⟨⟨Z697,Z4626,Z697,Z697⟩,⟨Z1796,(R Z6780 u83 83),Z1796,Z1796⟩,⟨(R u48 Z2467 48),(R Z7346 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3701⟩,⟨⟨Z1114,Z4985,Z1114,Z1114⟩,⟨(R Z1976 u110 110),(R Z6935 u89 89),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2866 u52 52),Z7488,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3978⟩⟩,⟨⟨⟨Z320,Z4230,Z320,Z320⟩,⟨(R u32 Z1424 32),Z5641,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2203,Z7157,Z2203,Z2203⟩,⟨Z3191,(R Z7625 u83 83),Z3191,Z3191⟩⟩,⟨⟨(R Z560 u67 67),Z4462,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1600 96),Z6533,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2333,(R Z7262 u74 74),Z2333,Z2333⟩,⟨Z3515,Z7768,Z3515,Z3515⟩⟩,⟨⟨Z763,Z4678,Z763,Z763⟩,⟨(R u116 Z1850 116),(R (R Z6806 u83 83) u85 85),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7382,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3758⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z5072 u127 127),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2018,(R Z6964 u83 83),Z2018,Z2018⟩,⟨Z2962,(R (R Z7507 u82 82) u85 85),Z2962,Z2962⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4092,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u96 Z1247 96),Z5213,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),Z7008,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3018,(R Z7532 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z377,Z4306,Z377,Z377⟩,⟨Z1484,Z6137,Z1484,Z1484⟩,⟨Z2231,(R (R Z7205 u74 74) u82 82),Z2231,Z2231⟩,⟨Z3318,(R Z7658 u85 85),Z3318,Z3318⟩⟩,⟨⟨Z634,Z4518,Z634,Z634⟩,⟨(R u96 Z1649 96),(R Z6734 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2361 48),Z7305,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3614⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4770,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1911,Z6839,Z1911,Z1911⟩,⟨Z2749,(R Z7422 u83 83),Z2749,Z2749⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4142,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5241,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2130,Z7060,Z2130,Z2130⟩,⟨(R u116 Z3092 116),(R (R (R Z7567 u83 83) u85 85) u89 89),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4366 u127 127),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1530 32),Z6311,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2253 48),(R (R Z7225 u74 74) u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3424,(R Z7697 u89 89),Z3424,Z3424⟩⟩,⟨⟨Z659,Z4578,Z659,Z659⟩,⟨(R u2 Z1730 2),Z6764,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2429 112),(R Z7327 u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3670⟩,⟨⟨(R u116 Z1035 116),Z4913,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1954,(R (R Z6905 u74 74) u85 85),Z1954,Z1954⟩,⟨(R u119 Z2816 119),Z7451,(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z3875⟩⟩,⟨⟨⟨Z288,Z4198,Z288,Z288⟩,⟨Z1405,Z5438,Z1405,Z1405⟩,⟨Z2165,(R Z7105 u83 83),Z2165,Z2165⟩,⟨(R Z3153 u127 127),(R Z7596 u83 83),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z531,Z4426,Z531,Z531⟩,⟨Z1572,(R Z6397 u82 82),Z1572,Z1572⟩,⟨(R u112 Z2287 112),(R (R Z7246 u74 74) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3456,Z7734,Z3456,Z3456⟩⟩,⟨⟨(R Z721 u110 110),Z4642,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6786,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2474 112),Z7353,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3708⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5058,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z2001 u55 55),(R (R Z6947 u82 82) u85 85),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 (R u116 Z2872 116) 119),(R (R Z7492 u82 82) u83 83),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩,Z3990⟩⟩,⟨⟨⟨Z329,Z4246,Z329,Z329⟩,⟨(R u32 Z1431 32),Z5800,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2209,(R Z7178 u74 74),Z2209,Z2209⟩,⟨Z3206,(R (R Z7633 u85 85) u89 89),Z3206,Z3206⟩⟩,⟨⟨Z567,Z4470,Z567,Z567⟩,⟨(R u96 Z1606 96),Z6561,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2337,(R Z7271 u74 74),Z2337,Z2337⟩,⟨Z3524,Z7775,Z3524,Z3524⟩⟩,⟨⟨Z768,(R Z4706 u127 127),Z768,Z768⟩,⟨(R u116 Z1856 116),(R Z6810 u83 83),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2671 116),(R (R Z7398 u82 82) u83 83),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3762⟩,⟨⟨(R u32 Z1209 32),Z5122,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2022 119),(R Z6972 u85 85),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2975,(R (R Z7512 u82 82) u89 89),Z2975,Z2975⟩,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4064,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1219 32),Z5194,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2035 48),(R Z6984 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2991,(R (R Z7519 u82 82) u89 89),Z2991,Z2991⟩⟩,⟨⟨Z340,Z4262,Z340,Z340⟩,⟨(R u96 Z1446 96),Z5992,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2217,(R (R Z7188 u74 74) u82 82),Z2217,Z2217⟩,⟨(R Z3233 u55 55),(R (R Z7640 u85 85) u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z600,Z4486,Z600,Z600⟩,⟨(R u32 Z1634 32),Z6641,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R Z2342 u110 110),(R Z7284 u74 74),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3553,Z7795,Z3553,Z3553⟩⟩,⟨⟨Z773,(R Z4726 u127 127),Z773,Z773⟩,⟨(R u116 Z1863 116),(R Z6817 u83 83),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z7403 u82 82),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3813⟩⟩,⟨⟨⟨Z159,Z4106,Z159,Z159⟩,⟨Z1307,Z5218,Z1307,Z1307⟩,⟨(R u112 Z2073 112),(R (R Z7040 u74 74) u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3047 u115 115) u127 127),(R Z7539 u82 82),(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨Z383,Z4322,Z383,Z383⟩,⟨Z1502,(R Z6193 u74 74),Z1502,Z1502⟩,⟨Z2236,(R (R Z7212 u74 74) u82 82),Z2236,Z2236⟩,⟨Z3335,(R Z7670 u85 85),Z3335,Z3335⟩⟩,⟨⟨Z646,Z4536,Z646,Z646⟩,⟨(R u96 Z1655 96),Z6745,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2402 48),(R Z7311 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3619⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4777,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1924,Z6855,Z1924,Z1924⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7429 u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4162,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1363,Z5261,Z1363,Z1363⟩,⟨Z2136,Z7074,Z2136,Z2136⟩,⟨Z3105,(R (R Z7579 u83 83) u89 89),Z3105,Z3105⟩⟩,⟨⟨Z472,Z4386,Z472,Z472⟩,⟨(R u32 Z1535 32),(R (R Z6353 u82 82) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2261 48),(R (R Z7230 u74 74) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3436,(R Z7704 u89 89),Z3436,Z3436⟩⟩,⟨⟨Z670,Z4596,Z670,Z670⟩,⟨(R (R Z1762 u66 66) u114 114),Z6769,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2456 48),(R Z7333 u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3679⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4923,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1963,(R Z6914 u74 74),Z1963,Z1963⟩,⟨(R (R u119 (R Z2838 u115 115) 119) u127 127),Z7459,(R (R u119 (R Z2838 u115 115) 119) u127 127),(R (R u119 (R Z2838 u115 115) 119) u127 127)⟩,Z3882⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4212,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1411 u83 83),Z5492,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z7125 u89 89),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3163,(R Z7604 u83 83),Z3163,Z3163⟩⟩,⟨⟨Z541,Z4444,Z541,Z541⟩,⟨(R u32 Z1577 32),(R Z6417 u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2312,(R Z7252 u74 74),Z2312,Z2312⟩,⟨Z3464,Z7746,Z3464,Z3464⟩⟩,⟨⟨Z745,Z4662,Z745,Z745⟩,⟨Z1827,(R (R Z6795 u82 82) u89 89),Z1827,Z1827⟩,⟨(R u113 Z2515 113),Z7368,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3721⟩,⟨⟨Z1149,Z5064,Z1149,Z1149⟩,⟨(R u119 Z2009 119),(R Z6954 u82 82),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u113 Z2927 113),(R (R Z7499 u82 82) u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4074,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u96 Z1235 96),Z5202,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),(R Z6991 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2997 u114 114),(R Z7523 u82 82),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z349 u67 67),Z4278,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1456 96),(R Z6046 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2224,(R Z7192 u74 74),Z2224,Z2224⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7645 u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z614 u74 74),Z4494,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1640 32),(R Z6718 u83 83),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R Z2346 u110 110),(R Z7292 u74 74),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3560,Z7815,Z3560,Z3560⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4736,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1873,(R Z6829 u89 89),Z1873,Z1873⟩,⟨(R u113 Z2712 113),(R (R Z7412 u83 83) u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3828⟩⟩,⟨⟨⟨Z185,(R Z4118 u127 127),Z185,Z185⟩,⟨Z1314,Z5226,Z1314,Z1314⟩,⟨Z2084,(R Z7045 u74 74),Z2084,Z2084⟩,⟨Z3075,(R Z7550 u82 82),Z3075,Z3075⟩⟩,⟨⟨Z391,Z4334,Z391,Z391⟩,⟨(R (R Z1517 u85 85) u89 89),Z6253,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2240,(R (R (R Z7216 u74 74) u83 83) u89 89),Z2240,Z2240⟩,⟨Z3386,(R Z7685 u85 85),Z3386,Z3386⟩⟩,⟨⟨Z651,(R Z4550 u127 127),Z651,Z651⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6753 u74 74) u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2406 48),(R Z7318 u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3654⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4800,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1933,Z6882,Z1933,Z1933⟩,⟨Z2776,(R Z7436 u89 89),Z2776,Z2776⟩,Z3866⟩⟩,⟨⟨⟨Z262,Z4178,Z262,Z262⟩,⟨Z1374,Z5431,Z1374,Z1374⟩,⟨Z2145,(R (R Z7082 u82 82) u83 83),Z2145,Z2145⟩,⟨Z3121,(R (R Z7586 u83 83) u89 89),Z3121,Z3121⟩⟩,⟨⟨(R u2 Z477 2),Z4398,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u96 Z1549 96),(R Z6365 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2274 112),(R (R Z7236 u74 74) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3446,(R Z7716 u89 89),Z3446,Z3446⟩⟩,⟨⟨Z693,Z4610,Z693,Z693⟩,⟨(R u51 Z1771 51),Z6777,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2461 48),(R Z7342 u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3684⟩,⟨⟨Z1101,Z4953,Z1101,Z1101⟩,⟨(R Z1972 u110 110),Z6930,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2862 u52 52) u55 55),Z7472,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩,Z3886⟩⟩,⟨⟨⟨Z308,Z4222,Z308,Z308⟩,⟨(R u32 Z1418 32),Z5636,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2192,Z7150,Z2192,Z2192⟩,⟨Z3182,(R Z7615 u83 83),Z3182,Z3182⟩⟩,⟨⟨Z550,Z4454,Z550,Z550⟩,⟨(R u32 Z1581 32),(R Z6497 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2318,(R Z7257 u74 74),Z2318,Z2318⟩,⟨Z3503,Z7752,Z3503,Z3503⟩⟩,⟨⟨Z749,(R Z4670 u127 127),Z749,Z749⟩,⟨Z1845,(R Z6803 u82 82),Z1845,Z1845⟩,⟨(R u113 Z2519 113),Z7376,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3737⟩,⟨⟨(R Z1173 u55 55),Z5069,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2015 119),(R (R Z6960 u83 83) u89 89),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2946,(R (R Z7503 u82 82) u85 85),Z2946,Z2946⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4086,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u96 Z1242 96),Z5209,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),Z7000,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3009,(R Z7529 u82 82),Z3009,Z3009⟩⟩,⟨⟨Z365,Z4294,Z365,Z365⟩,⟨Z1466,Z6111,Z1466,Z1466⟩,⟨Z2228,(R (R (R Z7202 u74 74) u82 82) u83 83),Z2228,Z2228⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7653 u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z621,Z4506,Z621,Z621⟩,⟨(R u96 Z1645 96),Z6729,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2352 48),Z7298,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3589,Z7832,Z3589,Z3589⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4762,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6836 u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2724 113),(R Z7416 u83 83),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4130,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1327,Z5236,Z1327,Z1327⟩,⟨Z2110,(R Z7056 u85 85),Z2110,Z2110⟩,⟨Z3081,(R Z7564 u82 82),Z3081,Z3081⟩⟩,⟨⟨Z403,Z4354,Z403,Z403⟩,⟨(R u32 Z1521 32),Z6285,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2247 48),(R (R Z7220 u74 74) u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3395,(R Z7694 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z656,Z4566,Z656,Z656⟩,⟨Z1723,(R Z6761 u74 74),Z1723,Z1723⟩,⟨(R u48 Z2410 48),(R Z7323 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3665⟩,⟨⟨(R Z1011 u52 52),Z4910,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1950,Z6896,Z1950,Z1950⟩,⟨(R Z2783 u114 114),(R Z7442 u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3872⟩⟩,⟨⟨⟨Z276,Z4192,Z276,Z276⟩,⟨Z1380,Z5435,Z1380,Z1380⟩,⟨Z2159,(R Z7090 u82 82),Z2159,Z2159⟩,⟨Z3139,(R Z7590 u83 83),Z3139,Z3139⟩⟩,⟨⟨Z518,Z4414,Z518,Z518⟩,⟨(R u96 Z1559 96),(R Z6389 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),(R (R Z7241 u74 74) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3452,(R Z7726 u89 89),Z3452,Z3452⟩⟩,⟨⟨Z705,Z4630,Z705,Z705⟩,⟨(R Z1812 u115 115),(R Z6781 u85 85),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2469 48),(R Z7348 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3703⟩,⟨⟨Z1121,Z4996,Z1121,Z1121⟩,⟨Z1977,Z6944,Z1977,Z1977⟩,⟨(R u119 (R u116 Z2867 116) 119),(R (R (R Z7489 u82 82) u83 83) u85 85),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩,Z3982⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4234,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1425 32),Z5658,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2204,(R (R Z7174 u74 74) u82 82),Z2204,Z2204⟩,⟨Z3193,(R Z7630 u83 83),Z3193,Z3193⟩⟩,⟨⟨(R Z562 u67 67),Z4464,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1601 96),Z6536,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2334,(R Z7263 u74 74),Z2334,Z2334⟩,⟨Z3517,Z7769,Z3517,Z3517⟩⟩,⟨⟨Z764,Z4682,Z764,Z764⟩,⟨(R u116 Z1852 116),(R (R Z6807 u83 83) u89 89),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7390,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3759⟩,⟨⟨Z1201,Z5089,Z1201,Z1201⟩,⟨(R u119 Z2019 119),(R Z6966 u83 83),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2965,(R (R Z7509 u82 82) u85 85),Z2965,Z2965⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4094,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1255,Z5214,Z1255,Z1255⟩,⟨(R u112 Z2065 112),Z7014,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u51 Z3019 51),(R Z7534 u82 82),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z378,(R Z4310 u127 127),Z378,Z378⟩,⟨Z1485,(R (R Z6177 u74 74) u82 82),Z1485,Z1485⟩,⟨Z2232,(R (R Z7206 u74 74) u82 82),Z2232,Z2232⟩,⟨Z3324,(R Z7659 u85 85),Z3324,Z3324⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4522,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1650 96),(R Z6735 u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2362 48),Z7306,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3615⟩,⟨⟨Z894,Z4771,Z894,Z894⟩,⟨Z1919,Z6841,Z1919,Z1919⟩,⟨Z2750,(R Z7424 u85 85),Z2750,Z2750⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4146,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5242,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2131,Z7066,Z2131,Z2131⟩,⟨(R u116 Z3093 116),(R (R Z7569 u83 83) u85 85),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4370,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1531 32),Z6313,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2254 48),(R (R Z7226 u74 74) u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3427,(R Z7698 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z660,Z4582,Z660,Z660⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6765 u82 82),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R Z7329 u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3672⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4915,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1956,(R (R Z6906 u74 74) u89 89),Z1956,Z1956⟩,⟨(R u119 Z2823 119),Z7452,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3876⟩⟩,⟨⟨⟨Z289,Z4200,Z289,Z289⟩,⟨(R (R Z1407 u83 83) u89 89),Z5439,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2170,(R Z7113 u85 85),Z2170,Z2170⟩,⟨(R Z3155 u127 127),(R Z7597 u83 83),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4430,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),(R Z6409 u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2292,(R (R Z7247 u74 74) u89 89),Z2292,Z2292⟩,⟨Z3458,Z7739,Z3458,Z3458⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R Z4646 u127 127),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1818,Z6791,Z1818,Z1818⟩,⟨(R u112 Z2475 112),Z7354,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3710⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5059,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R Z2002 u55 55),(R (R Z6948 u82 82) u89 89),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R u116 Z2873 116) 119),(R (R Z7493 u82 82) u83 83),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩,Z3994⟩⟩,⟨⟨⟨Z330,Z4248,Z330,Z330⟩,⟨(R u32 Z1432 32),Z5955,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2210,(R Z7179 u74 74),Z2210,Z2210⟩,⟨(R Z3207 u110 110),(R (R Z7634 u85 85) u89 89),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z588,Z4474,Z588,Z588⟩,⟨(R Z1624 u127 127),Z6569,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨Z2338,(R Z7273 u74 74),Z2338,Z2338⟩,⟨Z3525,Z7780,Z3525,Z3525⟩⟩,⟨⟨Z769,(R Z4708 u127 127),Z769,Z769⟩,⟨Z1857,(R Z6811 u83 83),Z1857,Z1857⟩,⟨(R u116 Z2672 116),(R (R Z7399 u82 82) u85 85),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3763⟩,⟨⟨(R u32 Z1210 32),Z5127,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2023 119),(R Z6973 u85 85),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2978,(R (R Z7513 u82 82) u89 89),Z2978,Z2978⟩,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4066,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1221 32),Z5197,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),(R Z6987 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2993 u114 114),(R (R Z7520 u82 82) u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z346,Z4266,Z346,Z346⟩,⟨(R u96 Z1450 96),(R Z6035 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2218,(R (R Z7189 u74 74) u83 83),Z2218,Z2218⟩,⟨Z3234,(R (R Z7641 u85 85) u89 89),Z3234,Z3234⟩⟩,⟨⟨Z601,Z4488,Z601,Z601⟩,⟨(R u32 Z1636 32),Z6649,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2343 u110 110),(R Z7285 u74 74),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3555,Z7796,Z3555,Z3555⟩⟩,⟨⟨Z774,(R Z4730 u127 127),Z774,Z774⟩,⟨(R u116 Z1864 116),(R (R Z6818 u85 85) u89 89),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7404 u82 82),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3817⟩⟩,⟨⟨⟨Z160,Z4110,Z160,Z160⟩,⟨Z1309,Z5220,Z1309,Z1309⟩,⟨(R u112 Z2074 112),(R (R Z7042 u74 74) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3049 u115 115),(R Z7544 u82 82),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z385,Z4324,Z385,Z385⟩,⟨Z1508,(R Z6194 u74 74),Z1508,Z1508⟩,⟨Z2237,(R (R Z7213 u74 74) u82 82),Z2237,Z2237⟩,⟨Z3337,(R Z7671 u85 85),Z3337,Z3337⟩⟩,⟨⟨Z647,Z4538,Z647,Z647⟩,⟨(R u96 Z1656 96),(R Z6749 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2403 48),(R Z7312 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3620⟩,⟨⟨Z941,Z4778,Z941,Z941⟩,⟨Z1925,Z6860,Z1925,Z1925⟩,⟨Z2768,(R Z7433 u85 85),Z2768,Z2768⟩,Z3862⟩⟩,⟨⟨⟨Z247,Z4166,Z247,Z247⟩,⟨Z1368,Z5266,Z1368,Z1368⟩,⟨Z2141,Z7075,Z2141,Z2141⟩,⟨Z3108,(R (R Z7580 u83 83) u89 89),Z3108,Z3108⟩⟩,⟨⟨(R u2 Z473 2),Z4390,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u96 Z1546 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2266,(R (R Z7231 u74 74) u85 85),Z2266,Z2266⟩,⟨Z3437,(R Z7705 u89 89),Z3437,Z3437⟩⟩,⟨⟨Z671,Z4598,Z671,Z671⟩,⟨(R (R Z1763 u66 66) u114 114),Z6770,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2457 48),(R Z7334 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3680⟩,⟨⟨Z1095,Z4924,Z1095,Z1095⟩,⟨Z1966,(R Z6915 u74 74),Z1966,Z1966⟩,⟨(R (R u119 (R Z2839 u115 115) 119) u127 127),Z7460,(R (R u119 (R Z2839 u115 115) 119) u127 127),(R (R u119 (R Z2839 u115 115) 119) u127 127)⟩,Z3883⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4214,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1412 u83 83) u89 89),Z5592,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R (R Z2187 u74 74) u110 110),Z7129,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3165,(R Z7605 u83 83),Z3165,Z3165⟩⟩,⟨⟨Z544,Z4446,Z544,Z544⟩,⟨(R u32 Z1578 32),(R Z6422 u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2313,(R Z7254 u74 74),Z2313,Z2313⟩,⟨Z3465,Z7747,Z3465,Z3465⟩⟩,⟨⟨Z746,Z4664,Z746,Z746⟩,⟨Z1840,(R Z6796 u82 82),Z1840,Z1840⟩,⟨(R u113 Z2516 113),Z7369,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3725⟩,⟨⟨Z1151,Z5065,Z1151,Z1151⟩,⟨Z2010,(R Z6956 u82 82),Z2010,Z2010⟩,⟨(R u113 Z2930 113),(R (R Z7500 u82 82) u83 83),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4078,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u96 Z1236 96),Z5203,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),Z6992,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2999,(R Z7524 u82 82),Z2999,Z2999⟩⟩,⟨⟨(R Z352 u67 67),Z4282,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1457 96),Z6063,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2225,(R Z7193 u74 74),Z2225,Z2225⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7649 u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z616,Z4496,Z616,Z616⟩,⟨(R u32 Z1642 32),(R Z6720 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2349 48),(R Z7294 u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3561,Z7817,Z3561,Z3561⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4737,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6830 u89 89),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2713 113),(R Z7413 u83 83),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3829⟩⟩,⟨⟨⟨Z186,Z4122,Z186,Z186⟩,⟨Z1315,Z5228,Z1315,Z1315⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7050 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3077 u52 52),(R Z7551 u82 82),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z392,Z4338,Z392,Z392⟩,⟨(R (R Z1518 u85 85) u89 89),Z6255,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2241,(R (R Z7217 u74 74) u83 83),Z2241,Z2241⟩,⟨Z3388,(R Z7688 u89 89),Z3388,Z3388⟩⟩,⟨⟨Z652,Z4554,Z652,Z652⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6754 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2407 48),(R (R Z7320 u83 83) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3656⟩,⟨⟨Z989,Z4904,Z989,Z989⟩,⟨Z1934,Z6883,Z1934,Z1934⟩,⟨Z2780,(R Z7437 u89 89),Z2780,Z2780⟩,Z3868⟩⟩,⟨⟨⟨Z263,Z4182,Z263,Z263⟩,⟨Z1375,Z5432,Z1375,Z1375⟩,⟨Z2146,(R (R Z7083 u82 82) u85 85),Z2146,Z2146⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7587 u83 83) u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z478,Z4402,Z478,Z478⟩,⟨(R u96 Z1556 96),(R Z6368 u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),(R (R Z7237 u74 74) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3447,(R Z7717 u89 89),Z3447,Z3447⟩⟩,⟨⟨Z694,Z4614,Z694,Z694⟩,⟨(R u51 Z1773 51),Z6778,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2462 48),(R Z7344 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3697⟩,⟨⟨Z1102,Z4959,Z1102,Z1102⟩,⟨(R Z1974 u110 110),(R Z6932 u82 82),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2864 u55 55),Z7473,(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3974⟩⟩,⟨⟨⟨Z309,Z4226,Z309,Z309⟩,⟨(R u32 Z1419 32),Z5638,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2198,Z7151,Z2198,Z2198⟩,⟨Z3184,(R Z7616 u83 83),Z3184,Z3184⟩⟩,⟨⟨Z557,Z4458,Z557,Z557⟩,⟨(R u32 Z1582 32),(R Z6501 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2319,(R Z7258 u74 74),Z2319,Z2319⟩,⟨Z3510,Z7753,Z3510,Z3510⟩⟩,⟨⟨Z761,Z4674,Z761,Z761⟩,⟨Z1846,(R Z6804 u82 82),Z1846,Z1846⟩,⟨(R u113 Z2520 113),Z7380,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3739⟩,⟨⟨(R u119 Z1184 119),Z5070,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2016,(R Z6961 u83 83),Z2016,Z2016⟩,⟨Z2958,(R (R Z7504 u82 82) u85 85),Z2958,Z2958⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4088,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u96 Z1244 96),Z5211,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),Z7004,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z3016 51),(R Z7530 u82 82),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z366,Z4298,Z366,Z366⟩,⟨Z1477,Z6129,Z1477,Z1477⟩,⟨Z2229,(R (R (R Z7203 u74 74) u82 82) u85 85),Z2229,Z2229⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7655 u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z622,(R Z4510 u127 127),Z622,Z622⟩,⟨(R u96 Z1646 96),Z6732,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2359 48),Z7299,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3591,Z7846,Z3591,Z3591⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4768,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1899,(R Z6837 u89 89),Z1899,Z1899⟩,⟨Z2734,(R Z7418 u83 83),Z2734,Z2734⟩,Z3842⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4134,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1333,Z5237,Z1333,Z1333⟩,⟨Z2115,(R Z7057 u89 89),Z2115,Z2115⟩,⟨(R u116 Z3086 116),(R Z7565 u82 82),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z404,Z4358,Z404,Z404⟩,⟨(R u32 Z1522 32),Z6287,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2248 48),(R (R Z7222 u74 74) u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3397,(R Z7695 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z657,Z4570,Z657,Z657⟩,⟨(R u2 Z1725 2),(R Z6762 u74 74),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2411 48),(R Z7324 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3666⟩,⟨⟨(R Z1014 u52 52),Z4911,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1951,(R (R Z6903 u74 74) u82 82),Z1951,Z1951⟩,⟨(R Z2785 u114 114),Z7445,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3873⟩⟩,⟨⟨⟨Z277,Z4194,Z277,Z277⟩,⟨Z1385,Z5436,Z1385,Z1385⟩,⟨Z2162,(R Z7093 u82 82),Z2162,Z2162⟩,⟨Z3141,(R Z7594 u83 83),Z3141,Z3141⟩⟩,⟨⟨Z519,(R Z4418 u127 127),Z519,Z519⟩,⟨(R u96 Z1560 96),(R Z6393 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2285 112),(R (R Z7243 u74 74) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3454,(R Z7730 u89 89),Z3454,Z3454⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4634,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6783,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2471 48),(R Z7350 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3704⟩,⟨⟨Z1137,(R Z5055 u127 127),Z1137,Z1137⟩,⟨Z1990,Z6945,Z1990,Z1990⟩,⟨(R u119 Z2869 119),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z3984⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4238,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),Z5661,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2205,(R (R Z7175 u74 74) u83 83),Z2205,Z2205⟩,⟨Z3202,(R Z7631 u83 83),Z3202,Z3202⟩⟩,⟨⟨(R Z564 u67 67),(R Z4466 u127 127),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1603 96),Z6541,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2335,(R Z7264 u74 74),Z2335,Z2335⟩,⟨Z3521,Z7773,Z3521,Z3521⟩⟩,⟨⟨Z765,Z4686,Z765,Z765⟩,⟨Z1853,(R Z6808 u83 83),Z1853,Z1853⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7395,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3760⟩,⟨⟨(R u32 Z1203 32),Z5116,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2020 119),(R Z6969 u83 83),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7510 u82 82) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4098,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5215,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),Z7030,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3028,(R Z7536 u82 82),Z3028,Z3028⟩⟩,⟨⟨Z379,Z4314,Z379,Z379⟩,⟨Z1486,(R (R Z6178 u74 74) u82 82),Z1486,Z1486⟩,⟨Z2233,(R (R Z7207 u74 74) u82 82),Z2233,Z2233⟩,⟨Z3326,(R Z7660 u85 85),Z3326,Z3326⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4526,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1652 96),(R Z6737 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2363 48),(R (R Z7307 u82 82) u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3616⟩,⟨⟨(R u2 Z895 2),Z4773,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1920,Z6847,Z1920,Z1920⟩,⟨Z2754,(R Z7425 u85 85),Z2754,Z2754⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4150,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5247,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2133,Z7067,Z2133,Z2133⟩,⟨Z3094,(R (R Z7573 u83 83) u85 85),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z450 65),Z4374,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1532 32),Z6317,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2255 48),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3432,(R Z7700 u89 89),Z3432,Z3432⟩⟩,⟨⟨Z665,(R Z4586 u127 127),Z665,Z665⟩,⟨Z1749,(R Z6766 u83 83),Z1749,Z1749⟩,⟨(R u112 Z2432 112),(R Z7330 u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3674⟩,⟨⟨Z1044,Z4916,Z1044,Z1044⟩,⟨Z1957,(R Z6907 u74 74),Z1957,Z1957⟩,⟨(R (R u119 (R Z2834 u115 115) 119) u127 127),Z7453,(R (R u119 (R Z2834 u115 115) 119) u127 127),(R (R u119 (R Z2834 u115 115) 119) u127 127)⟩,Z3878⟩⟩,⟨⟨⟨Z293,Z4202,Z293,Z293⟩,⟨(R (R Z1408 u83 83) u89 89),Z5440,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2176,(R Z7117 u85 85),Z2176,Z2176⟩,⟨Z3156,(R Z7598 u83 83),Z3156,Z3156⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4434,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1574 32),(R Z6410 u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2295,(R Z7248 u74 74),Z2295,Z2295⟩,⟨Z3460,Z7740,Z3460,Z3460⟩⟩,⟨⟨Z724,Z4650,Z724,Z724⟩,⟨Z1820,Z6792,Z1820,Z1820⟩,⟨(R u112 Z2476 112),Z7355,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3715⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5060,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2004,(R Z6949 u82 82),Z2004,Z2004⟩,⟨(R u116 Z2879 116),(R (R Z7494 u82 82) u83 83),(R u116 Z2879 116),(R u116 Z2879 116)⟩,Z3998⟩⟩,⟨⟨⟨Z334,(R Z4250 u127 127),Z334,Z334⟩,⟨(R u96 Z1440 96),(R Z5962 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2211,(R Z7181 u74 74),Z2211,Z2211⟩,⟨(R Z3208 u110 110),(R (R Z7635 u85 85) u89 89),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z590,Z4478,Z590,Z590⟩,⟨(R u32 Z1629 32),Z6581,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2339,(R Z7275 u74 74),Z2339,Z2339⟩,⟨Z3533,Z7781,Z3533,Z3533⟩⟩,⟨⟨Z770,Z4714,Z770,Z770⟩,⟨(R u116 Z1858 116),(R Z6813 u83 83),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2673 116),(R (R Z7400 u82 82) u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3764⟩,⟨⟨(R u32 Z1212 32),Z5158,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2025,(R Z6974 u85 85),Z2025,Z2025⟩,⟨Z2984,(R (R Z7514 u82 82) u89 89),Z2984,Z2984⟩,Z4056⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33200 ok33200)
