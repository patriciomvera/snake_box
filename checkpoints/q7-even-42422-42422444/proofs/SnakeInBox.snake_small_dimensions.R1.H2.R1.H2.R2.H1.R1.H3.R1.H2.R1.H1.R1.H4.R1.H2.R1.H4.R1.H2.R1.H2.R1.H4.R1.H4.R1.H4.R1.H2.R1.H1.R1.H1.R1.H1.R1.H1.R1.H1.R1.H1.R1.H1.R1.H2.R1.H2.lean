import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s29948 : Store4 := (node (node (node (node (node (node (lf 17314627618) (lf 3539287) (lf 17314627618) (lf 17314627618)) (node (lf 64325524299813) (lf 9371765743541136310324) (lf 64325524299813) (lf 64325524299813)) (node (lf 120410953392339) (lf 9127362568) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329169461) (lf 84666959151130) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429036952849072140) (lf 3441023) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 137451705688218) (lf 9298140911126400680014) (lf 137451705688218) (lf 137451705688218)) (node (lf 8120901657) (lf 8559964868217642598414) (lf 8120901657) (lf 8120901657)) (node (lf 69827243630651) (lf 108862791794726) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 51129237069845) (lf 8043618169236979400728) (lf 51129237069845) (lf 51129237069845)) (node (lf 581699) (lf 10804936724) (lf 581699) (lf 581699)) (node (lf 6376087583) (lf 8781695092272004923406) (lf 6376087583) (lf 6376087583)) (node (lf 3350935) (lf 135254024044626) (lf 3350935) (lf 3350935))) (node (node (lf 89464347826477860678582280) (lf 7379508364282998194206) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12249052440094493458444) (lf 16509747233) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1080992018976014504) (lf 1108016358136594452) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3522857) (lf 9224471046013926146158) (lf 3522857) (lf 3522857)))) (node (node (node (lf 109962438246537) (lf 3342691) (lf 109962438246537) (lf 109962438246537)) (node (lf 65424633258007) (lf 9150548929844295155764) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400632852) (lf 9395404812) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298276040563618513076) (lf 11140382756) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1243039678521868309) (lf 1116979577060089886) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16980091053) (lf 9372063002007264231514) (lf 16980091053) (lf 16980091053)) (node (lf 52232909905947) (lf 945833992576598030) (lf 52232909905947) (lf 52232909905947)) (node (lf 1144052310303523002) (lf 1071947978161815590) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 86440483642843358226989070) (lf 9150296715071022415900) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 13826064583) (lf 1125988427595989014) (lf 13826064583) (lf 13826064583)) (node (lf 778333) (lf 84664811470868) (lf 778333) (lf 778333)) (node (lf 3375377) (lf 135247849619506) (lf 3375377) (lf 3375377))) (node (node (lf 12684992653) (lf 9150422816960100646942) (lf 12684992653) (lf 12684992653)) (node (lf 61029271330831) (lf 141303753916484) (lf 61029271330831) (lf 61029271330831)) (node (lf 16980222125) (lf 747680004871340054) (lf 16980222125) (lf 16980222125)) (lf 3359031))) (node (node (node (lf 1207006484530167821) (lf 3506545) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3825655849) (lf 9372062982216054931510) (lf 3825655849) (lf 3825655849)) (node (lf 47834326425623) (lf 108861046964236) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775538359) (lf 16509747236) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 100066162573463) (lf 1144050653250650179) (lf 100066162573463) (lf 100066162573463)) (node (lf 12819292335) (lf 891801246032773128) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356819) (lf 115458251046926) (lf 138003676356819) (lf 138003676356819)) (node (lf 69826975227999) (lf 13288128562) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1319069) (lf 7896026204447548293148) (lf 1319069) (lf 1319069)) (node (lf 128107132035271) (lf 141304022384676) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105565) (lf 91264028819476) (lf 2105565) (lf 2105565)) (node (lf 3375385) (lf 1126030756914511922) (lf 3375385) (lf 3375385))) (node (node (lf 1071961176731410574) (lf 8043618178033072422952) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405532684431) (lf 1157560358258262098) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503584177088541573166) (lf 1107967979624480790) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3260741))) (node (node (node (lf 1216014783430770703) (lf 3539321) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622809) (lf 9372026955618059157562) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068487) (lf 9529622542) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955258445950812216) (lf 1071965570347876388) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1269787) (lf 5829873772398985314328) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 141296773791758) (lf 1564857) (lf 1564857)) (node (lf 8389369941) (lf 1107963581578117134) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 111063962566726) (lf 1056881) (lf 1056881))) (node (node (lf 100617059377319) (lf 8855419025868775440412) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175256455500821782594) (lf 13556596769) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 66528037642281) (lf 108856349179924) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 1108016358136594500) (lf 3359007) (lf 3359007))) (node (node (lf 16174686381) (lf 8043618181331607306286) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 74769206771720) (lf 7583965201) (lf 7583965201)) (node (lf 16175194321) (lf 84666959036442) (lf 16175194321) (lf 16175194321)) (lf 3375437)))) (node (node (node (node (lf 40134926016521) (lf 3375457) (lf 40134926016521) (lf 40134926016521)) (node (lf 12617973941) (lf 7896044232040197341236) (lf 12617973941) (lf 12617973941)) (node (lf 119861130461395) (lf 127552476479496) (lf 119861130461395) (lf 119861130461395)) (node (lf 1675407238955171892) (lf 909811792090791962) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 114908697059465) (lf 837748700024881168) (lf 114908697059465) (lf 114908697059465)) (node (lf 8389107771) (lf 9372062995410194464846) (lf 8389107771) (lf 8389107771)) (node (lf 14564384921) (lf 84671925010446) (lf 14564384921) (lf 14564384921)) (node (lf 13946297033705294348346) (lf 130853024677926) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 85837127663781805736230924) (lf 6346391615862070296604) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953868503918762827842) (lf 141302814277652) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6375989279) (lf 9076870019049658892302) (lf 6375989279) (lf 6375989279)) (node (lf 3514795) (lf 135255500439656) (lf 3514795) (lf 3514795))) (node (node (lf 101716168335497) (lf 8043591150937750011934) (lf 101716168335497) (lf 101716168335497)) (node (lf 13758980237) (lf 16778272890) (lf 13758980237) (lf 13758980237)) (node (lf 8255299691) (lf 84672461881366) (lf 8255299691) (lf 8255299691)) (lf 3457325))) (node (node (node (lf 1269901) (lf 3309929) (lf 1269901) (lf 1269901)) (node (lf 101717107859607) (lf 9372026952319524274228) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269854716114) (lf 1107962482066096140) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9298276040562678857908) (lf 1044926379994693668) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 30238650343447) (lf 918836583665786938) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341791) (lf 88519813898248) (lf 4228341791) (lf 4228341791)) (node (lf 50033349713947) (lf 747675606824828942) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025499227619388) (lf 8781559997477323096102) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 87421577519247) (lf 8043537106642709839900) (lf 87421577519247) (lf 87421577519247)) (node (lf 44535120453701) (lf 909815645750247450) (lf 44535120453701) (lf 44535120453701)) (node (lf 761937) (lf 891797393312530452) (lf 761937) (lf 761937)) (node (lf 3490065) (lf 1107996566926999602) (lf 3490065) (lf 3490065))) (node (node (lf 11142328850567662002214) (lf 8043699237328807100446) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 100949364644900102929432590) (lf 1157540566243360838) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554572898476) (lf 8781397859094644441110) (lf 138554572898476) (lf 138554572898476)) (lf 3391803))) (node (node (node (lf 13758734477) (lf 3309941) (lf 13758734477) (lf 13758734477)) (node (lf 3825639449) (lf 9298059835337991585850) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215052822) (lf 130851279847436) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310421719) (lf 115454224252964) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117659959279767) (lf 6862891436130552741904) (lf 117659959279767) (lf 117659959279767)) (node (lf 17114325167) (lf 1157559253780561928) (lf 17114325167) (lf 17114325167)) (node (lf 138003407855771) (lf 135249460641806) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204578889967) (lf 15972810802) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 319523) (lf 7600896313666168111132) (lf 319523) (lf 319523)) (node (lf 128106595147913) (lf 17248337958) (lf 128106595147913) (lf 128106595147913)) (node (lf 1777825) (lf 1107976775717404692) (lf 1777825) (lf 1777825)) (node (lf 3490073) (lf 945866977925742660) (lf 3490073) (lf 3490073))) (node (node (lf 3288719401) (lf 9371846801737359360040) (lf 3288719401) (lf 3288719401)) (node (lf 8781587041621250719886) (lf 1157562558757945448) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507191861423) (lf 1098960780235669526) (lf 132507191861423) (lf 132507191861423)) (lf 3211591))) (node (node (node (lf 11745353871) (lf 3277179) (lf 11745353871) (lf 11745353871)) (node (lf 67624059232283) (lf 8855365006862502707272) (lf 67624059232283) (lf 67624059232283)) (node (lf 8191327264458147414166) (lf 909805195020632078) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775456473) (lf 1107996566926999588) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50031738740763) (lf 9150287705672744402968) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 10805690382) (lf 1548473) (lf 1548473)) (node (lf 8389369885) (lf 8781541969884674048014) (lf 8389369885) (lf 8389369885)) (node (lf 2105585) (lf 134153707094086) (lf 2105585) (lf 2105585))) (node (node (lf 12215238823) (lf 9372026939125384740892) (lf 12215238823) (lf 12215238823)) (node (lf 120410416455883) (lf 14093533217) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098088) (lf 134148203626516) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3178789) (lf 8781695123058330501190) (lf 3178789) (lf 3178789))) (node (node (lf 32439284441139) (lf 9150512897748741242926) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448465) (lf 1044909887320129544) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464106941382832) (lf 1125984577425539098) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3359055)))) (node (node (node (node (lf 1188989886728896521) (lf 3490145) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16376103093) (lf 7822338320538517733428) (lf 16376103093) (lf 16376103093)) (node (lf 1744981) (lf 137448081276936) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 1098962979258925082) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7674638256168252850316) (lf 711654507528044572) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094009373) (lf 9372026969911710318676) (lf 4094009373) (lf 4094009373)) (node (lf 16711885001) (lf 8781343811501069385742) (lf 16711885001) (lf 16711885001)) (node (lf 139105067229403) (lf 91264028917798) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1302559) (lf 6862900449926877265948) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 141297310793750) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 82465788182548) (lf 17114587355) (lf 17114587355)) (node (lf 3211529) (lf 137454926381166) (lf 3211529) (lf 3211529))) (node (node (lf 1044936280432255142) (lf 8043600158137004769310) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1695823) (lf 141303619682354) (lf 1695823) (lf 1695823)) (node (lf 16980517093) (lf 82466727821334) (lf 16980517093) (lf 16980517093)) (lf 3457327))) (node (node (node (lf 1663131) (lf 3244399) (lf 1663131) (lf 1663131)) (node (lf 135802505322663) (lf 9371783759039157452854) (lf 135802505322663) (lf 135802505322663)) (node (lf 134155184283858) (lf 76969169682444) (lf 134155184283858) (lf 134155184283858)) (node (lf 66528440148023) (lf 409636) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1252030385236410391) (lf 1080966172667043898) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8523341879) (lf 137449759055994) (lf 8523341879) (lf 8523341879)) (node (lf 104576584825608357357961242) (lf 8560036925811680657422) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599029) (lf 9076743931454231822374) (lf 16980599029) (lf 16980599029))) (node (node (lf 8191210140627843104910) (lf 9297933718055750565916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 48933166964745) (lf 294945) (lf 48933166964745) (lf 48933166964745)) (node (lf 106390194915959185433296928) (lf 3355738132) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293461) (lf 1098993765584617522) (lf 3293461) (lf 3293461))) (node (node (lf 131403519221927) (lf 8855419026968287068190) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858267791) (lf 1157562556476244038) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856929871) (lf 10066886678) (lf 62129856929871) (lf 62129856929871)) (lf 3408193))) (node (node (node (lf 1171471) (lf 3277175) (lf 1171471) (lf 1171471)) (node (lf 8120639513) (lf 9298086856935755857978) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415303) (lf 945832893065084940) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050661371822262) (lf 137447141163044) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 84628054252200188107210772) (lf 6862900443329807499280) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516145) (lf 1157507577001721868) (lf 516145) (lf 516145)) (node (lf 9224371956933029675162) (lf 1044913185855258638) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099734106334) (lf 13288128580) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1315075283132653602) (lf 9150422815860589019164) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 972891882211819656) (lf 557089) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 194620672196642) (lf 13556596756) (lf 194620672196642) (lf 194620672196642)) (node (lf 3277083) (lf 1098993765584617540) (lf 3277083) (lf 3277083))) (node (node (lf 3288670225) (lf 9372026945722454507560) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 5534662808028219293704) (lf 1712209) (lf 1712209)) (node (lf 131957436039342) (lf 8781559988681230073878) (lf 131957436039342) (lf 131957436039342)) (lf 3424585))) (node (node (node (lf 927837191354318991) (lf 3391869) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11585104751533025091610) (lf 9150539933640156676168) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973401673) (lf 1098956382188765198) (lf 5973401673) (lf 5973401673)) (node (lf 9445854496202495295672) (lf 1126015363751493668) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1270064576834289691) (lf 6641584554839210524696) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1515697) (lf 1157555955648282638) (lf 1515697) (lf 1515697)) (node (lf 14832853149) (lf 8560199055398266290190) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 127556905664586) (lf 3219847) (lf 3219847))) (node (node (lf 22542605918217) (lf 8043537107742221467678) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860593524939) (lf 15570108449) (lf 119860593524939) (lf 119860593524939)) (node (lf 136904835899561) (lf 1098987168514752532) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326245) (lf 9224416983027188301898) (lf 3326245) (lf 3326245))) (node (node (lf 1378133375436873762) (lf 9372026949020989390894) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027399313) (lf 9224047651573859532808) (lf 14027399313) (lf 14027399313)) (node (lf 16846348531) (lf 108861986488346) (lf 16846348531) (lf 16846348531)) (lf 3227987)))) (node (node (node (node (lf 110512261177481) (lf 3195235) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424767508531) (lf 8855392017465150701620) (lf 65424767508531) (lf 65424767508531)) (node (lf 46734814781461) (lf 78074720927756) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641205973) (lf 9002902905366661087258) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46731190542357) (lf 918821190502998046) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107357) (lf 9372081014206750490710) (lf 12685107357) (lf 12685107357)) (node (lf 51133398278171) (lf 9529753614) (lf 51133398278171) (lf 51133398278171)) (node (lf 1144052860663513306) (lf 1098969576328544294) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 34636696870927) (lf 7822131141761518780444) (lf 34636696870927) (lf 34636696870927)) (node (lf 1468220762355195970) (lf 82472029683734) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 14967038111) (lf 82467935666196) (lf 14967038111) (lf 14967038111)) (node (lf 3326221) (lf 115454224400434) (lf 3326221) (lf 3326221))) (node (node (lf 33538124849165) (lf 7822257243650597011486) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232104534031) (lf 111061479538756) (lf 52232104534031) (lf 52232104534031)) (node (lf 16980517037) (lf 1098960780235407382) (lf 16980517037) (lf 16980517037)) (lf 3309875))) (node (node (node (lf 42333143965709) (lf 3408241) (lf 42333143965709) (lf 42333143965709)) (node (lf 1107989974287310998) (lf 9150539923744552026166) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 48934106587159) (lf 7748380185467472363532) (lf 48934106587159) (lf 48934106587159)) (node (lf 1684412239320891446) (lf 14093533220) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 100615985504407) (lf 1144026463994478659) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325111) (lf 88519813136392) (lf 12819325111) (lf 12819325111)) (node (lf 121510733439131) (lf 9529868302) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980353213) (lf 9224443984833743274022) (lf 16980353213) (lf 16980353213))) (node (node (lf 270365) (lf 7822230220953321111580) (lf 270365) (lf 270365)) (node (lf 99135754527527676485877828) (lf 17247387684) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2105567) (lf 134148203511828) (lf 2105567) (lf 2105567)) (node (lf 3227927) (lf 1108013059601662002) (lf 3227927) (lf 3227927))) (node (node (lf 131403384938639) (lf 9372026940224896368670) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491851) (lf 1098989370558283850) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129856700463) (lf 130851950936086) (lf 62129856700463) (lf 62129856700463)) (lf 3522881))) (node (node (node (lf 43433863667727) (lf 3424633) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622761) (lf 9150566947541339553850) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631447) (lf 9076842996352382992396) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 134148203773988) (lf 2039929) (lf 2039929))) (node (node (lf 119307280507017) (lf 8043618164838932889616) (lf 119307280507017) (lf 119307280507017)) (node (lf 1056825) (lf 10805673996) (lf 1056825) (lf 1056825)) (node (lf 6241869901) (lf 945833992576860174) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 15972810820) (lf 2105473) (lf 2105473))) (node (node (lf 30239724216359) (lf 8043699236229295472668) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081294923) (lf 13288128545) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443580645) (lf 16375513108) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 1099005860212703300) (lf 3391773) (lf 3391773))) (node (node (lf 11879702697) (lf 9372080991117006307372) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 7453124191697502322696) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161132323012656) (lf 9224443976037650251798) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3162443))) (node (node (node (lf 26939175854089) (lf 3506557) (lf 26939175854089) (lf 26939175854089)) (node (lf 137451705696443) (lf 9372062992111659581512) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901717) (lf 82472901722126) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979451) (lf 1108019656671526948) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120409073901723) (lf 7600869289869380583448) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105521) (lf 17247272980) (lf 2105521) (lf 2105521)) (node (lf 16980353229) (lf 8560235084195285319694) (lf 16980353229) (lf 16980353229)) (node (lf 3285391) (lf 137452510462026) (lf 3285391) (lf 3285391))) (node (node (lf 57727112241161) (lf 6862972508620426952734) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 17248927854) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789159081) (lf 1108000964973576212) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260711) (lf 9224480033421971603530) (lf 3260711) (lf 3260711))) (node (node (lf 29140480991253) (lf 6863008549512073887796) (lf 29140480991253) (lf 29140480991253)) (node (lf 12470404365078758056002) (lf 1107960283042971656) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 2007157) (lf 130852219371546) (lf 2007157) (lf 2007157)) (lf 3391829))))) (node (node (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 64324987297813) (lf 7527109350565335220276) (lf 64324987297813) (lf 64324987297813)) (node (lf 133605092925651) (lf 108860778528776) (lf 133605092925651) (lf 133605092925651)) (node (lf 1675407239156768852) (lf 891797393312727066) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 82209907429036952849072136) (lf 3473791) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124085) (lf 9371927887421373104206) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 8781325797102559870990) (lf 14564384981) (lf 14564384981)) (node (lf 69827243499579) (lf 111061815083046) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 33537051025421) (lf 9372026936926361485336) (lf 33537051025421) (lf 33537051025421)) (node (lf 614467) (lf 17247387668) (lf 614467) (lf 614467)) (node (lf 8523604055) (lf 9003056021156922195982) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 137453047332946) (lf 3416479) (lf 3416479))) (node (node (lf 89464347826477860678565896) (lf 7600869293167915466782) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12249052440094493409292) (lf 17248993398) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1117020815994978472) (lf 1108019656671526932) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3375405) (lf 9224480056511715786868) (lf 3375405) (lf 3375405)))) (node (node (node (lf 109962438312073) (lf 3178857) (lf 109962438312073) (lf 109962438312073)) (node (lf 65424633159703) (lf 9150566944242804670516) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400518164) (lf 76969169551372) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298276040563618382004) (lf 91264028819492) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1243039680132481045) (lf 1144001175226966046) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 9298010295745849426076) (lf 9372063014101892137072) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 52232909840411) (lf 1071934784022020110) (lf 52232909840411) (lf 52232909840411)) (node (lf 2072701) (lf 1098969576328691750) (lf 2072701) (lf 2072701))) (node (node (lf 86441664234464075638292494) (lf 9297870667660967264284) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 14362935495) (lf 10335035418) (lf 14362935495) (lf 14362935495)) (node (lf 778329) (lf 10334978068) (lf 778329) (lf 778329)) (node (lf 3408145) (lf 137447141310514) (lf 3408145) (lf 3408145))) (node (node (lf 103365905588364) (lf 9297996769550045495326) (lf 103365905588364) (lf 103365905588364)) (node (lf 100949364644900102929465414) (lf 137449758998596) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 138554573095116) (lf 747680006079299606) (lf 138554573095116) (lf 138554573095116)) (lf 3424567))) (node (node (node (lf 11611021453) (lf 3539313) (lf 11611021453) (lf 11611021453)) (node (lf 3825655833) (lf 9372080996614564446262) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003799) (lf 111060070252556) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204444672215) (lf 16778215460) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 117658348617879) (lf 5829855753602429288464) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819292319) (lf 1157552656710696968) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356811) (lf 127552879132686) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186634747998) (lf 13556596786) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1319065) (lf 8043600157037493141532) (lf 1319065) (lf 1319065)) (node (lf 114912455614601) (lf 11140382753) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810593) (lf 945847186716147732) (lf 1810593) (lf 1810593)) (node (lf 3408153) (lf 1108019656671526962) (lf 3408153) (lf 3408153))) (node (node (lf 8781505959783715618958) (lf 9297996775047603634216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606491791) (lf 1126015366369067090) (lf 131406606491791) (lf 131406606491791)) (node (lf 13503584176538449985582) (lf 1125982378402398230) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3293509))) (node (node (node (lf 11745239183) (lf 3187075) (lf 11745239183) (lf 11745239183)) (node (lf 9150418326558640242840) (lf 9298276008120105762874) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 122609976533143) (lf 78068681179150) (lf 122609976533143) (lf 122609976533143)) (node (lf 113643749955258445145505848) (lf 945866977925742628) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 32437673631771) (lf 6641530511643681980440) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564849) (lf 1157509776159227918) (lf 1564849) (lf 1564849)) (node (lf 6241820701) (lf 1125977980356034574) (lf 6241820701) (lf 6241820701)) (node (lf 2105599) (lf 115462009143366) (lf 2105599) (lf 2105599))) (node (node (lf 100067236446375) (lf 9150566931048665137180) (lf 100067236446375) (lf 100067236446375)) (node (lf 12175328513094859710530) (lf 13557309514) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 62129453998121) (lf 111055640870932) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408159) (lf 1108019656671526980) (lf 3408159) (lf 3408159))) (node (node (lf 11879653521) (lf 7600959373956556062766) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 747672307484491784) (lf 14027448525) (lf 14027448525)) (node (lf 16175194289) (lf 909811792090529818) (lf 16175194289) (lf 16175194289)) (lf 3391821)))) (node (node (node (node (lf 40134926082057) (lf 3408225) (lf 40134926082057) (lf 40134926082057)) (node (lf 134153036562613) (lf 8043618184630142189620) (lf 134153036562613) (lf 134153036562613)) (node (lf 133055269994707) (lf 130851011411976) (lf 133055269994707) (lf 133055269994707)) (node (lf 139104933028083) (lf 945840589646626842) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 97316510998665) (lf 1143993478645571600) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094074925) (lf 9372081009808703979598) (lf 4094074925) (lf 4094074925)) (node (lf 14564368585) (lf 7305604285601620901902) (lf 14564368585) (lf 14564368585)) (node (lf 13946306040904549089338) (lf 134151559610406) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 990895282853224602) (lf 6420178592157042720796) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1459208065542299714) (lf 134149076582420) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 8523603999) (lf 9224443971639603740686) (lf 8523603999) (lf 8523603999)) (node (lf 3547567) (lf 137454523727976) (lf 3547567) (lf 3547567))) (node (node (lf 128105521160359) (lf 9150395795362336374814) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027432077) (lf 17249026170) (lf 14027432077) (lf 14027432077)) (node (lf 7449960523) (lf 693636809342795798) (lf 7449960523) (lf 7449960523)) (lf 3506477))) (node (node (node (lf 1663117) (lf 3342697) (lf 1663117) (lf 1663117)) (node (lf 135802102669479) (lf 9372080995515052818484) (lf 135802102669479) (lf 135802102669479)) (node (lf 120960776315090) (lf 6124994649384040972300) (lf 120960776315090) (lf 120960776315090)) (node (lf 2023543) (lf 1071947978161569828) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 954865381221621818) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341883) (lf 88520082333708) (lf 8523341883) (lf 8523341883)) (node (lf 67626072694811) (lf 747675608032788494) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658288700) (lf 9002920926362240368678) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606218043535) (lf 6862963500321660567580) (lf 122606218043535) (lf 122606218043535)) (node (lf 48933166964805) (lf 1157536165243994138) (lf 48933166964805) (lf 48933166964805)) (node (lf 729169) (lf 1044919782924828692) (lf 729169) (lf 729169)) (node (lf 3522833) (lf 1126010965704917042) (lf 3522833) (lf 3522833))) (node (node (lf 11142328850567662002190) (lf 8043708244528061857822) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 114912858300615) (lf 1157552660871446598) (lf 114912858300615) (lf 114912858300615)) (node (lf 138553767592108) (lf 9002758787979561713686) (lf 138553767592108) (lf 138553767592108)) (lf 3473723))) (node (node (node (lf 112710479126669) (lf 3342709) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639541) (lf 9371846811632964010042) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748167) (lf 134149814779916) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310421687) (lf 130849266090020) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1253401) (lf 7822122127965194256400) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 1107974028146950152) (lf 17114325151) (lf 17114325151)) (node (lf 138003407790235) (lf 137448483930126) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578824415) (lf 16375513138) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 417827) (lf 7822257242551085383708) (lf 417827) (lf 417827)) (node (lf 128107132035209) (lf 409633) (lf 128107132035209) (lf 128107132035209)) (node (lf 2105553) (lf 409620) (lf 2105553) (lf 2105553)) (node (lf 3522841) (lf 1126010965704917060) (lf 3522841) (lf 3522841))) (node (node (lf 3288719377) (lf 9150539916047970631720) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125297806) (lf 1157560360137310318) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773255855) (lf 1107967979624628246) (lf 140203773255855) (lf 140203773255855)) (lf 3260743))) (node (node (node (lf 13892837519) (lf 3309947) (lf 13892837519) (lf 13892837519)) (node (lf 34638576115739) (lf 9371873840927309676616) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076798002144061571222) (lf 945833992576466958) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812360920) (lf 1126010965704917028) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1270046982769180699) (lf 6641539518842936737816) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1548465) (lf 17248141326) (lf 1548465) (lf 1548465)) (node (lf 14832853205) (lf 9002902898769591320590) (lf 14832853205) (lf 14832853205)) (node (lf 3162371) (lf 135253218738246) (lf 3162371) (lf 3162371))) (node (node (lf 1384489) (lf 9372080982320913285148) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 14094180434) (lf 13893214411) (lf 13893214411)) (node (lf 1621357445551554600) (lf 135247849472020) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3195173) (lf 9003056051943247773766) (lf 3195173) (lf 3195173))) (node (node (lf 11289668611578937106466) (lf 9150539919346505515054) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 14027432137) (lf 1071931485487005704) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 91269800181786) (lf 16577896691) (lf 16577896691)) (lf 3457359)))) (node (node (node (node (lf 1188989886728962057) (lf 3514795) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 134153036562613) (lf 9371864822732938641460) (lf 134153036562613) (lf 134153036562613)) (node (lf 48933972369477) (lf 1107960283043233800) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028069) (lf 1107970178647883802) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7674638256168252850312) (lf 837755297094647836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107757) (lf 9372062998708729348180) (lf 8389107757) (lf 8389107757)) (node (lf 14564270233) (lf 9002704740385986658318) (lf 14564270233) (lf 14564270233)) (node (lf 139105067032763) (lf 909818389160411174) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 17044242358287) (lf 7379409283991684235292) (lf 17044242358287) (lf 17044242358287)) (node (lf 47834058006599) (lf 10066599958) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 747680004065902612) (lf 14967070879) (lf 14967070879)) (node (lf 3293449) (lf 135256305746036) (lf 3293449) (lf 3293449))) (node (node (lf 8560118009301034123400) (lf 7379535385880762466334) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 44535523106831) (lf 141303753916466) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175112397) (lf 909809593067274262) (lf 16175112397) (lf 16175112397)) (lf 3162419))) (node (node (node (lf 111061010333836) (lf 3285391) (lf 111061010333836) (lf 111061010333836)) (node (lf 135801968320663) (lf 7822320307239519846454) (lf 135801968320663) (lf 135801968320663)) (node (lf 134155184308437) (lf 945832893064970252) (lf 134155184308437) (lf 134155184308437)) (node (lf 69826975031351) (lf 557092) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1252047977422454807) (lf 1116994970222878778) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228243487) (lf 1157502079175065608) (lf 4228243487) (lf 4228243487)) (node (lf 104576584825608357357895706) (lf 8781397854696597929998) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599005) (lf 9003056034351061729318) (lf 16980599005) (lf 16980599005))) (node (node (lf 8191210140627843072142) (lf 6862972507520915324956) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259986953) (lf 1318948) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827037) (lf 4563697684) (lf 1827037) (lf 1827037)) (node (lf 3326229) (lf 1126015363751493682) (lf 3326229) (lf 3326229))) (node (node (lf 131403519221903) (lf 9150566932148176764958) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439695047) (lf 945866983227408458) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856929839) (lf 111060741341206) (lf 62129856929839) (lf 62129856929839)) (lf 3440961))) (node (node (node (lf 25840603766799) (lf 3309943) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639145) (lf 9371873833230728282170) (lf 12416639145) (lf 12416639145)) (node (lf 119311441649815) (lf 1044912086343630860) (lf 119311441649815) (lf 119311441649815)) (node (lf 1117028513516011702) (lf 111055641018404) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 84628054252200188107210760) (lf 7526983229984559317008) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 499769) (lf 747674506507853836) (lf 499769) (lf 499769)) (node (lf 9224371956933029609626) (lf 1071934784022134798) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099733975230) (lf 13556596804) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1315079681179164706) (lf 9297996768450533867548) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 8560262142083443769480) (lf 1318980) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1990885) (lf 14093533204) (lf 1990885) (lf 1990885)) (node (lf 3293467) (lf 1108000964973576260) (lf 3293467) (lf 3293467))) (node (node (lf 7583703081) (lf 9372080988917983051816) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 78074452492296) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788145326) (lf 9076707893861119770646) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3457353))) (node (node (node (lf 9346855575561) (lf 3416479) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001394393243) (lf 9371900862525073948744) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901719) (lf 1107963581577723918) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 1126027458379579428) (lf 2056315) (lf 2056315))) (node (node (lf 120407194837147) (lf 6715425574329711493144) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515681) (lf 1157559254183215118) (lf 1515681) (lf 1515681)) (node (lf 14832804045) (lf 9002920913168100835342) (lf 14832804045) (lf 14832804045)) (node (lf 3227907) (lf 130855440597066) (lf 3227907) (lf 3227907))) (node (node (lf 57727112241189) (lf 6862963501421172195358) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 15570575464) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 1107994367903711252) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162407) (lf 9076870052035007725642) (lf 3162407) (lf 3162407))) (node (node (lf 1482805) (lf 9298276001523035996206) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 84671522357256) (lf 16174948497) (lf 16174948497)) (node (lf 16577880275) (lf 111061009776666) (lf 16577880275) (lf 16577880275)) (lf 3277139)))) (node (node (node (node (lf 110512261243017) (lf 3228003) (lf 110512261243017) (lf 110512261243017)) (node (lf 34638307680295) (lf 9150539922645040398388) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135158293) (lf 7748272099076415275020) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641074869) (lf 9224263834251578359834) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46732801155093) (lf 927828389891956766) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091067) (lf 9298239996915272777818) (lf 16980091067) (lf 16980091067)) (node (lf 51133398212635) (lf 78068681310222) (lf 51133398212635) (lf 51133398212635)) (node (lf 1144052860663513274) (lf 1125991174495420454) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 52228882915343) (lf 7895918118056491204636) (lf 52228882915343) (lf 52228882915343)) (node (lf 1468220762757849154) (lf 1157533965952270358) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 17114587343) (lf 891795194289242132) (lf 17114587343) (lf 17114587343)) (node (lf 3162383) (lf 127550328700978) (lf 3162383) (lf 3162383))) (node (node (lf 1351112876781576204) (lf 7896044219945569435678) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 61028197556239) (lf 134151224066116) (lf 61028197556239) (lf 61028197556239)) (node (lf 16174915757) (lf 1107967979624366102) (lf 16174915757) (lf 16174915757)) (lf 3326259))) (node (node (node (lf 42334217707533) (lf 3441009) (lf 42334217707533) (lf 42334217707533)) (node (lf 1107986675685179542) (lf 9371900852629469298742) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 52232641470535) (lf 9076545758776975998988) (lf 52232641470535) (lf 52232641470535)) (node (lf 1684415537855774774) (lf 15570108452) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 118208171548823) (lf 1144027563506122819) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325103) (lf 9127075848) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139083) (lf 9530015758) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345000124) (lf 9076897053841562697766) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270361) (lf 7896017197248293535772) (lf 270361) (lf 270361)) (node (lf 99135164195684672269221896) (lf 141302814277668) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1826977) (lf 137447141048340) (lf 1826977) (lf 1826977)) (node (lf 3277079) (lf 1126027458379579442) (lf 3277079) (lf 3277079))) (node (node (lf 855780697969049742) (lf 9372080983420424912926) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405532717199) (lf 1157552661676752978) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438324303) (lf 134150485868566) (lf 69826438324303) (lf 69826438324303)) (lf 3547567))) (node (node (node (lf 1215997190170869775) (lf 3449251) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16711622837) (lf 9298140900131284402234) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164807) (lf 675618010907705358) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393833) (lf 135247849619492) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 972878685320454294) (lf 8043681215233716191248) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1056817) (lf 9396297740) (lf 1056817) (lf 1056817)) (node (lf 8389369947) (lf 1044913185855406094) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 16375513156) (lf 1056895) (lf 1056895))) (node (node (lf 1324083581899038754) (lf 8043708243428550230044) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 58829174317131) (lf 13288874054) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007269) (lf 16509747220) (lf 2007269) (lf 2007269)) (node (lf 3440925) (lf 1108013059601662020) (lf 3440925) (lf 3440925))) (node (node (lf 11879702673) (lf 7822230230848925761582) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 8559928836122088685576) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991730552880) (lf 9076897045045469675542) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3244363))) (node (node (node (lf 44531361882121) (lf 3539325) (lf 44531361882121) (lf 44531361882121)) (node (lf 1126004373065261210) (lf 9372081006510169096264) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385241) (lf 675618012786769934) (lf 5973385241) (lf 5973385241)) (node (lf 68727732002907) (lf 1126035154961088548) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 981886983952629915) (lf 7822230218754297856024) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105505) (lf 270356) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 8781596013080202592270) (lf 6376087639) (lf 6376087639)) (node (lf 3293443) (lf 127557442535506) (lf 3293443) (lf 3293443))) (node (node (lf 57727649128485) (lf 8043564129339985739806) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 16375513121) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835670185) (lf 1071984262045827092) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309863) (lf 9076897078030818508882) (lf 3309863) (lf 3309863))) (node (node (lf 64324987412517) (lf 7600878312461798129716) (lf 64324987412517) (lf 64324987412517)) (node (lf 1522263958689046594) (lf 91268592222216) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 68727597867093) (lf 134150754304026) (lf 68727597867093) (lf 68727597867093)) (lf 3424597))))) (node (node (node (node (node (lf 22541666230281) (lf 3391835) (lf 22541666230281) (lf 22541666230281)) (node (lf 93091568025198314593337364) (lf 7600896326860307644468) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 133605361377491) (lf 111059801817096) (lf 133605361377491) (lf 133605361377491)) (node (lf 1675407239156768820) (lf 1044919782925025306) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 82209907429036952849055752) (lf 3506559) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124077) (lf 9150666037728258162766) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 9002686725987477143566) (lf 14564384969) (lf 14564384969)) (node (lf 13946306041455445885018) (lf 115459861659686) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 51129237069837) (lf 9372080980121890029592) (lf 51129237069837) (lf 51129237069837)) (node (lf 680003) (lf 111061479538708) (lf 680003) (lf 680003)) (node (lf 6376054815) (lf 9076842997451894620174) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 130857453863016) (lf 3449251) (lf 3449251))) (node (node (lf 97318121824393) (lf 7822230222052832739358) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027432139) (lf 16778215457) (lf 14027432139) (lf 14027432139)) (node (lf 1117024664621220008) (lf 1126034055449444372) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3391789))) (node (node (node (lf 900812294652559497) (lf 3211625) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 93694038668630720082395158) (lf 9298140896832749518900) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771155) (lf 891789696731086860) (lf 134704738771155) (lf 134704738771155)) (node (lf 9150688575524852891828) (lf 909818389160312868) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1243039680132513813) (lf 837765192699297838) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228341815) (lf 9372081028500401651824) (lf 4228341815) (lf 4228341815)) (node (lf 67626341195803) (lf 1098956382188896270) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732084829) (lf 1107976775717650470) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 86441664369572614550798358) (lf 9371657643955939688476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14362984647) (lf 10805788698) (lf 14362984647) (lf 14362984647)) (node (lf 778321) (lf 84665750994964) (lf 778321) (lf 778321)) (node (lf 3440913) (lf 1071967769371164722) (lf 3440913) (lf 3440913))) (node (node (lf 1433647) (lf 9371783745845017919518) (lf 1433647) (lf 1433647)) (node (lf 100948774286038799349235726) (lf 141304022384708) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 138554573095084) (lf 7748380190965030502422) (lf 138554573095084) (lf 138554573095084)) (lf 3522871))) (node (node (node (lf 11611119757) (lf 3178869) (lf 11611119757) (lf 11611119757)) (node (lf 8120639543) (lf 8043681238323460374586) (lf 8120639543) (lf 8120639543)) (node (lf 65426780905495) (lf 115458116829196) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672183) (lf 4563812388) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 117659959230615) (lf 9150269686876188377104) (lf 117659959230615) (lf 117659959230615)) (node (lf 17114325175) (lf 1071945231127920648) (lf 17114325175) (lf 17114325175)) (node (lf 138003407855819) (lf 130851414065166) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711704186634616894) (lf 14093533234) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319057) (lf 7379535384781250838556) (lf 1319057) (lf 1319057)) (node (lf 128107668906183) (lf 11141390374) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777873) (lf 1044926379994693652) (lf 1777873) (lf 1777873)) (node (lf 3424537) (lf 1126034055449444402) (lf 3424537) (lf 3424537))) (node (node (lf 1071961176664227982) (lf 9371783751342576058408) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092566125297862) (lf 1157559260223012968) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 1044917583901917206) (lf 140203907735759) (lf 140203907735759)) (lf 3342661))) (node (node (node (lf 113810124972175) (lf 3219847) (lf 113810124972175) (lf 113810124972175)) (node (lf 1531963) (lf 9372062984415078187066) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 78069889138702) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955257345633878072) (lf 1071967769371164708) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 50029859676187) (lf 6862891440528599253016) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564833) (lf 141296773922830) (lf 1564833) (lf 1564833)) (node (lf 8389369933) (lf 7453376396575170412558) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 127556637229126) (lf 2105597) (lf 2105597))) (node (node (lf 11678318759) (lf 9298140883638609985564) (lf 11678318759) (lf 11678318759)) (node (lf 12175328519691929477186) (lf 13557047370) (lf 12175328519691929477186) (lf 12175328519691929477186)) (node (lf 66527500509225) (lf 115454224252948) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473695) (lf 1126034055449444420) (lf 3473695) (lf 3473695))) (node (node (lf 16174686377) (lf 8855337970971087274030) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 9126969352) (lf 14027448521) (lf 14027448521)) (node (lf 16175145169) (lf 945840589646364698) (lf 16175145169) (lf 16175145169)) (lf 3457357)))) (node (node (node (node (lf 1188972293469110281) (lf 3440993) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 134153036562613) (lf 7822320306140008218676) (lf 134153036562613) (lf 134153036562613)) (node (lf 133055538430163) (lf 134149546344456) (lf 133055538430163) (lf 133055538430163)) (node (lf 139104664576213) (lf 1044919782925172762) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114908697043081) (lf 837753098071392280) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094074909) (lf 9150548947436481200212) (lf 4094074909) (lf 4094074909)) (node (lf 16711885013) (lf 7453178238191565750286) (lf 16711885013) (lf 16711885013)) (node (lf 140204713140467) (lf 135251071254566) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 8117414157133615939724) (lf 6641539521041959993372) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459212463588810818) (lf 141303619682324) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 14967070935) (lf 9076897040647423164430) (lf 14967070935) (lf 14967070935)) (node (lf 3383707) (lf 134156391448686) (lf 3383707) (lf 3383707))) (node (node (lf 128104447402121) (lf 6863008537417445982238) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832738445) (lf 141300532297778) (lf 14832738445) (lf 14832738445)) (node (lf 8255266891) (lf 7305604289999667413014) (lf 8255266891) (lf 8255266891)) (lf 3522861))) (node (node (node (lf 1269903) (lf 3457387) (lf 1269903) (lf 1269903)) (node (lf 135802102669463) (lf 8043618185729653817398) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269854716114) (lf 82472767504396) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827109511255) (lf 1107976775717404708) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47832447000599) (lf 963872580610580538) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309039) (lf 111061479989322) (lf 4228309039) (lf 4228309039)) (node (lf 67626072629275) (lf 7453232281387094294542) (lf 67626072629275) (lf 67626072629275)) (node (lf 14020102025499227422780) (lf 9224281855247157641254) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8191075032088930599054) (lf 7822194192156302082076) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259987013) (lf 1157540563290570778) (lf 57729259987013) (lf 57729259987013)) (node (lf 1056857) (lf 1125984577425457172) (lf 1056857) (lf 1056857)) (node (lf 3178773) (lf 1044950569250865202) (lf 3178773) (lf 3178773))) (node (node (lf 91277957943850287122137102) (lf 8043735266125826129950) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967755) (lf 1157555959406379078) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 9076545764274534137878) (lf 1957999) (lf 1957999)) (lf 3350935))) (node (node (node (lf 112711552868493) (lf 3211639) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825541145) (lf 8043699252721969889338) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415315) (lf 137448349712396) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310192311) (lf 134148203626532) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 13745439023113) (lf 8043483056850111528976) (lf 13745439023113) (lf 13745439023113)) (node (lf 516157) (lf 1125988426656464904) (lf 516157) (lf 516157)) (node (lf 9224371956933029675210) (lf 78069889384462) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578824383) (lf 16509747250) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 29140078370853) (lf 8043618171436002656284) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906121) (lf 1318962) (lf 128107668906121) (lf 128107668906121)) (node (lf 1712289) (lf 557076) (lf 1712289) (lf 1712289)) (node (lf 3162395) (lf 1044950569250865220) (lf 3162395) (lf 3162395))) (node (node (lf 3288703017) (lf 9298140890235679752232) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125265038) (lf 1126035157578367094) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139654084813006) (lf 1125982378402545686) (lf 139654084813006) (lf 139654084813006)) (lf 3293511))) (node (node (node (lf 13892968591) (lf 3342715) (lf 13892968591) (lf 13892968591)) (node (lf 67624193450011) (lf 7896161336625625464904) (lf 67624193450011) (lf 67624193450011)) (node (lf 9076798002144061472918) (lf 1044913185855012878) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812229816) (lf 1098993765584617508) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1270064574955225115) (lf 6862900447727854010392) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1548449) (lf 1044923633766301710) (lf 1548449) (lf 1548449)) (node (lf 14832853197) (lf 9076689875064563744782) (lf 14832853197) (lf 14832853197)) (node (lf 3187075) (lf 137452242026566) (lf 3187075) (lf 3187075))) (node (node (lf 26940786663461) (lf 6641584558137745408030) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698520779) (lf 14093918290) (lf 14698520779) (lf 14698520779)) (node (lf 1621361843598065704) (lf 137447141163028) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3260709) (lf 9076843028238220197958) (lf 3260709) (lf 3260709))) (node (node (lf 1378131176279400482) (lf 9298140893534214635566) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027432081) (lf 1107960283042840584) (lf 14027432081) (lf 14027432081)) (node (lf 16846332147) (lf 10335174682) (lf 16846332147) (lf 16846332147)) (lf 3162451)))) (node (node (node (node (lf 92919001391241) (lf 3539297) (lf 92919001391241) (lf 92919001391241)) (node (lf 1499191) (lf 7822347327737772490804) (lf 1499191) (lf 1499191)) (node (lf 51132995625029) (lf 1125974681821151240) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028053) (lf 1125984577425801242) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252833928) (lf 981870486714081308) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107741) (lf 9372081013107238862932) (lf 8389107741) (lf 8389107741)) (node (lf 16711884953) (lf 9076491716680959082510) (lf 16711884953) (lf 16711884953)) (node (lf 140204578857179) (lf 1044926379994791974) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 34636696870935) (lf 7526983236581629083676) (lf 34636696870935) (lf 34636696870935)) (node (lf 12027664488512367419458) (lf 10805755926) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 14967038159) (lf 10066509844) (lf 14967038159) (lf 14967038159)) (node (lf 3178765) (lf 137455329034356) (lf 3178765) (lf 3178765))) (node (node (lf 1044936280432255112) (lf 7527109338470707314718) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 61028197556295) (lf 141304022384690) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175112365) (lf 945838390623109142) (lf 16175112365) (lf 16175112365)) (lf 3195187))) (node (node (node (lf 1155085) (lf 3342703) (lf 1155085) (lf 1155085)) (node (lf 855785096552431766) (lf 7822347328837284118582) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1761367) (lf 91268860657676) (lf 1761367) (lf 1761367)) (node (lf 1684415537923154006) (lf 13288128548) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1252047979033067543) (lf 1144016568389754938) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341871) (lf 141296371138568) (lf 8523341871) (lf 8523341871)) (node (lf 121510733439179) (lf 9002758783581515202574) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598973) (lf 9076843010646034153510) (lf 16980598973) (lf 16980598973))) (node (node (lf 1318945) (lf 8043564128240474112028) (lf 1318945) (lf 1318945)) (node (lf 57729796874309) (lf 1056804) (lf 57729796874309) (lf 57729796874309)) (node (lf 1827033) (lf 111055640756244) (lf 1827033) (lf 1827033)) (node (lf 3162391) (lf 1071984262045827122) (lf 3162391) (lf 3162391))) (node (node (lf 105015105872015) (lf 9298140884738121613342) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532717255) (lf 1157540566511796298) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826572574799) (lf 115458787917846) (lf 69826572574799) (lf 69826572574799)) (lf 3473729))) (node (node (node (lf 43432789811215) (lf 3342711) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639129) (lf 8043735281518988918842) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631495) (lf 1125976880844259340) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371592886) (lf 115454224400420) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 84628054252200188107194376) (lf 8043492064049366286352) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 499761) (lf 747674512614801420) (lf 499761) (lf 499761)) (node (lf 1810525) (lf 1098956382189010958) (lf 1810525) (lf 1810525)) (node (lf 9445881521099197104318) (lf 14093533252) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1315079681447600162) (lf 9371783744745506291740) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1044953874766045320) (lf 1056836) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1982692) (lf 15570108436) (lf 1982692) (lf 1982692)) (node (lf 3326235) (lf 1126015363751493700) (lf 3326235) (lf 3326235))) (node (node (lf 7583703057) (lf 8043618180232095678508) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 639585917232857096) (lf 5436465169) (lf 5436465169)) (node (lf 139654017433774) (lf 9224281846451064619030) (lf 139654017433774) (lf 139654017433774)) (lf 3490121))) (node (node (node (lf 26939175854093) (lf 3441021) (lf 26939175854093) (lf 26939175854093)) (node (lf 138001528610971) (lf 9372026963314640552008) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401625) (lf 675618011847245838) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979499) (lf 1108016358136594468) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 12550660251) (lf 6862999526919656341528) (lf 12550660251) (lf 12550660251)) (node (lf 2105529) (lf 141297310679060) (lf 2105529) (lf 2105529)) (node (lf 16980353237) (lf 9076707889463073259534) (lf 16980353237) (lf 16980353237)) (node (lf 3252619) (lf 134153975529546) (lf 3252619) (lf 3252619))) (node (node (lf 57727649128487) (lf 7527046288075924013086) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921925) (lf 17248878696) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803273) (lf 1098989367538040852) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211559) (lf 9076897073632771997770) (lf 3211559) (lf 3211559))) (node (node (lf 31339638579237) (lf 9372062977818008420398) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 9127100424) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 115459056353306) (lf 16846315731) (lf 16846315731)) (lf 3293523)))) (node (node (node (node (lf 92369178460297) (lf 3260771) (lf 92369178460297) (lf 92369178460297)) (node (lf 30239992635415) (lf 9298113875234985246772) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045589) (lf 8559928838321111941132) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664461525) (lf 9003056027753991962650) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46732801187861) (lf 954849988058832926) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 9372026973210245202010) (lf 12685058221) (lf 12685058221)) (node (lf 67626206978075) (lf 78069889269774) (lf 67626206978075) (lf 67626206978075)) (node (lf 1144052860663316666) (lf 945847186716393510) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 52231030431771) (lf 8043492070646436053020) (lf 52231030431771) (lf 52231030431771)) (node (lf 118211393167559) (lf 1157540563022135318) (lf 118211393167559) (lf 118211393167559)) (node (lf 14966972575) (lf 1098960780235292692) (lf 14966972575) (lf 14966972575)) (node (lf 3211535) (lf 130849266237490) (lf 3211535) (lf 3211535))) (node (node (lf 11068316686594672459788) (lf 8043618172535514284062) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 52232104501263) (lf 141303619682372) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980418765) (lf 1125982378402283542) (lf 16980418765) (lf 16980418765)) (lf 3391797))) (node (node (node (lf 42334217805837) (lf 3457393) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989974220062870) (lf 9298140897932261146678) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232641470487) (lf 9395650572) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204444672243) (lf 15972810788) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118209782161559) (lf 1144034160575987779) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325087) (lf 9127862280) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139035) (lf 108861181181966) (lf 138003542139035) (lf 138003542139035)) (node (lf 2089087) (lf 9224471006431507546150) (lf 2089087) (lf 2089087))) (node (node (lf 270353) (lf 8043591149838238384156) (lf 270353) (lf 270353)) (node (lf 99135754527527676485877768) (lf 134151224066084) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1810649) (lf 11140382740) (lf 1810649) (lf 1810649)) (node (lf 3293463) (lf 1099009158747635762) (lf 3293463) (lf 3293463))) (node (node (lf 1071961176731410598) (lf 7822230227550390878248) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131406606491847) (lf 1157555960211685458) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826438324271) (lf 135249997512726) (lf 69826438324271) (lf 69826438324271)) (lf 3178821))) (node (node (node (lf 1216014782356914191) (lf 3473785) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416524441) (lf 9371927876426256826426) (lf 12416524441) (lf 12416524441)) (node (lf 118211661586583) (lf 78067741655054) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393817) (lf 909835981346619428) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 7969822190145161576584) (lf 9372026932528314974224) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 96718788214909369626001440) (lf 1157552656979132428) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869853) (lf 1071934784022282254) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 16509747268) (lf 1056893) (lf 1056893))) (node (node (lf 1324087979945549858) (lf 8043735265026314502172) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 58829979623499) (lf 13288611910) (lf 58829979623499) (lf 58829979623499)) (node (lf 1908841) (lf 16778215444) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 1126027458379579460) (lf 3473693) (lf 3473693))) (node (node (lf 16174686383) (lf 9150395804158429397038) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 9076437670186895654920) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161131920359472) (lf 9224470997635414523926) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3293515))) (node (node (node (lf 44533509398537) (lf 3359103) (lf 44533509398537) (lf 44533509398537)) (node (lf 1126004373065261210) (lf 9372062994310682837068) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901705) (lf 7305586271203111387150) (lf 8120901705) (lf 8120901705)) (node (lf 68727732002875) (lf 11140481062) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 15944730714125) (lf 7896017195049270280216) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445588753034933305504) (lf 1318932) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 9002956941965119864846) (lf 6376087631) (lf 6376087631)) (node (lf 3318163) (lf 130855977467986) (lf 3318163) (lf 3318163))) (node (node (lf 57728185999397) (lf 6715425577628246376478) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132458639373) (lf 16375881844) (lf 51132458639373) (lf 51132458639373)) (node (lf 1117024664621449416) (lf 1099005860212703252) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3326247) (lf 9224471042715391262824) (lf 3326247) (lf 3326247))) (node (node (lf 64324987412501) (lf 7822239241346715402292) (lf 64324987412501) (lf 64324987412501)) (node (lf 1522266157712302146) (lf 747672309497905160) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 68727597867061) (lf 135250265948186) (lf 68727597867061) (lf 68727597867061)) (lf 3539285))))) (node (node (node (node (node (lf 40133852274697) (lf 3318163) (lf 40133852274697) (lf 40133852274697)) (node (lf 93091568025198314593222676) (lf 7822257255745224917044) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1089990970954121427) (lf 115457848393736) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1675405039931916340) (lf 1125984577425653786) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 79724190736521) (lf 3539327) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124061) (lf 9372026966613175435342) (lf 4094124061) (lf 4094124061)) (node (lf 16711885015) (lf 9076473702282449567758) (lf 16711885015) (lf 16711885015)) (node (lf 13946306041455445884986) (lf 127554489745446) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 85837127663781805736280076) (lf 6198817663272125448220) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 46734412161093) (lf 141301337702420) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604047) (lf 9003083042754686468110) (lf 8523604047) (lf 8523604047)) (node (lf 3482023) (lf 134155988795496) (lf 3482023) (lf 3482023))) (node (node (lf 128104984289447) (lf 7896017198347805163550) (lf 128104984289447) (lf 128104984289447)) (node (lf 14832738507) (lf 16778535034) (lf 14832738507) (lf 14832738507)) (node (lf 9150666052578913616040) (lf 1126035154961088532) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3440941))) (node (node (node (lf 1171597) (lf 3260777) (lf 1171597) (lf 1171597)) (node (lf 93696104730989123407757334) (lf 9371927873127721943092) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206611) (lf 945832893064839180) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298262528114529304756) (lf 945847186716147748) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1237015) (lf 900822184887869498) (lf 1237015) (lf 1237015)) (node (lf 4228341807) (lf 9372081032898448162936) (lf 4228341807) (lf 4228341807)) (node (lf 67626072694859) (lf 91268994875406) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025499227619420) (lf 1125991174495567910) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 86441664369572614550765582) (lf 6862945485923151052828) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646665) (lf 17248239642) (lf 1646665) (lf 1646665)) (node (lf 761945) (lf 84666958954516) (lf 761945) (lf 761945)) (node (lf 3457297) (lf 1098989367538040882) (lf 3457297) (lf 3457297))) (node (node (lf 61026049777679) (lf 8043681222930297585694) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 1157536168196784198) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131956697825452) (lf 8560036930209727168534) (lf 131956697825452) (lf 131956697825452)) (lf 3359035))) (node (node (node (lf 13758603405) (lf 3277173) (lf 13758603405) (lf 13758603405)) (node (lf 3825639465) (lf 9150485882748046737466) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215151126) (lf 127552744914956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775308983) (lf 111055640870948) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963870386419859607) (lf 5829873768000938803216) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819226783) (lf 1098966828892192776) (lf 12819226783) (lf 12819226783)) (node (lf 120410684874907) (lf 134149948997646) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138711704186097745982) (lf 15570108466) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 303139) (lf 7527109337371195686940) (lf 303139) (lf 303139)) (node (lf 119310502125705) (lf 11141128230) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105561) (lf 1098969576328445972) (lf 2105561) (lf 2105561)) (node (lf 3473689) (lf 1126035154961088562) (lf 3473689) (lf 3473689))) (node (node (lf 3288719405) (lf 7822320299542938452008) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 1157560359734657128) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735727) (lf 1071939182068793366) (lf 140203907735727) (lf 140203907735727)) (lf 3162439))) (node (node (node (lf 113811198713999) (lf 3244411) (lf 113811198713999) (lf 113811198713999)) (node (lf 33539064487963) (lf 7896134315027861192776) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076798002144061571270) (lf 891790796242714638) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554793) (lf 1098989367538040868) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 50031738724379) (lf 8043483061248158040088) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105535) (lf 9529729038) (lf 2105535) (lf 2105535)) (node (lf 6241755165) (lf 8560181040999756775438) (lf 6241755165) (lf 6241755165)) (node (lf 2105593) (lf 130855172161606) (lf 2105593) (lf 2105593))) (node (node (lf 12215189671) (lf 9371927859933582409756) (lf 12215189671) (lf 12215189671)) (node (lf 12175328519692063694914) (lf 17248632906) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1621361844068098120) (lf 127550328553492) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3490079) (lf 1126035154961088580) (lf 3490079) (lf 3490079))) (node (node (lf 16174686353) (lf 9371846805035894243374) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 891787497707831304) (lf 16174948559) (lf 16174948559)) (node (lf 16175145137) (lf 1098962979258662938) (lf 16175145137) (lf 16175145137)) (lf 3490125)))) (node (node (node (node (lf 1188989885655154697) (lf 3473761) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 16376070325) (lf 7896107282434980642868) (lf 16376070325) (lf 16376070325)) (node (lf 133055538446547) (lf 135249057988616) (lf 133055538446547) (lf 133055538446547)) (node (lf 139104664576181) (lf 1071941381092048922) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7674566190327676371080) (lf 1143997876692082712) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107765) (lf 9150666041026793046100) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 8559982882616152113166) (lf 14564368537) (lf 14564368537)) (node (lf 140204713140443) (lf 137450094542886) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 990895282853224588) (lf 6715326497336932417564) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1459212463857246274) (lf 137449758998548) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 14967070927) (lf 693636807732150292) (lf 14967070927) (lf 14967070927)) (node (lf 3178761) (lf 135255903092846) (lf 3178761) (lf 3178761))) (node (node (lf 128105521160329) (lf 7896026205547059920926) (lf 128105521160329) (lf 128105521160329)) (node (lf 990906280989769868) (lf 141301337702450) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1630370142700265546) (lf 10066624534) (lf 1630370142700265546) (lf 1630370142700265546)) (lf 3359023))) (node (node (node (lf 1663119) (lf 3211631) (lf 1663119) (lf 1663119)) (node (lf 105015642742935) (lf 9297996782744185028662) (lf 105015642742935) (lf 105015642742935)) (node (lf 134154915848402) (lf 9395535884) (lf 134154915848402) (lf 134154915848402)) (node (lf 69827109511223) (lf 1125991174495322148) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47832447049751) (lf 981886979388497978) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 134151224172660) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608357357961290) (lf 7748380186566983991310) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14020102025498824769596) (lf 9002956955159259398182) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 8191210140627843104918) (lf 8043555121041219354652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 40136939708425) (lf 1157562553523453978) (lf 40136939708425) (lf 40136939708425)) (node (lf 1056849) (lf 294932) (lf 1056849) (lf 1056849)) (node (lf 3277077) (lf 1071972167417741362) (lf 3277077) (lf 3277077))) (node (node (lf 97318524477583) (lf 8043744273325080887326) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967751) (lf 1157560357452955718) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574827) (lf 10066739222) (lf 69826572574827) (lf 69826572574827)) (lf 3375425))) (node (node (node (lf 918828892453732493) (lf 3252619) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639529) (lf 8043708259921224646714) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748119) (lf 76970377756684) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144050661371822294) (lf 135247849472036) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 84626873552489231146975240) (lf 6346391609265000529936) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516153) (lf 88520081440780) (lf 516153) (lf 516153)) (node (lf 8191345281055680184474) (lf 891790796242960398) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204310388927) (lf 16778215474) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10773132750418941878306) (lf 8855274910680699322396) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1044953874766045382) (lf 2105394) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9445732885817342951584) (lf 13288128532) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3244315) (lf 1071972167417741380) (lf 3244315) (lf 3244315))) (node (node (lf 3288702993) (lf 9371927866530652176424) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092016033906830) (lf 639585915219591176) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139654084812974) (lf 8560181045397803286550) (lf 139654084812974) (lf 139654084812974)) (lf 3342663))) (node (node (node (lf 113811198828687) (lf 3375485) (lf 113811198828687) (lf 113811198828687)) (node (lf 67623924949019) (lf 8855392028460266979400) (lf 67623924949019) (lf 67623924949019)) (node (lf 1777753) (lf 1071934784021889038) (lf 1777753) (lf 1777753)) (node (lf 9445854497302006923448) (lf 1108000964973576228) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1270064576834273307) (lf 8043492068447412797464) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 2105533) (lf 1157552657113350158) (lf 2105533) (lf 2105533)) (node (lf 16980353243) (lf 7748542316153569624078) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 115462277578826) (lf 3195139) (lf 3195139))) (node (node (lf 31338833174565) (lf 6862945487022662680606) (lf 31338833174565) (lf 31338833174565)) (node (lf 14698537163) (lf 17248698450) (lf 14698537163) (lf 14698537163)) (node (lf 136904835899593) (lf 135247849619476) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309861) (lf 9224471024023693590598) (lf 3309861) (lf 3309861))) (node (node (lf 1378133375302656034) (lf 9150666020136072118318) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 16174948553) (lf 82472499068936) (lf 16174948553) (lf 16174948553)) (node (lf 16443662547) (lf 10335322138) (lf 16443662547) (lf 16443662547)) (lf 3195219)))) (node (node (node (node (lf 110511187435657) (lf 3162467) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339772796967) (lf 7896134304032744914996) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158341) (lf 9224281838754483224584) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028021) (lf 8560181047596826542106) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 29139004497941) (lf 837756396606275614) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107373) (lf 9372026971011221946454) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 747675606019506190) (lf 1794139) (lf 1794139)) (node (lf 140204578660539) (lf 1071947978161668134) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52228882915351) (lf 7600770212876601507868) (lf 52228882915351) (lf 52228882915351)) (node (lf 1468216364308684866) (lf 17248206870) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 17114587351) (lf 82466727706644) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 137455463252086) (lf 3244301) (lf 3244301))) (node (node (lf 1417261) (lf 7600896314765679738910) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 141300532297796) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980517069) (lf 1071939182068531222) (lf 16980517069) (lf 16980517069)) (lf 3277107))) (node (node (node (lf 24740957921293) (lf 3375473) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107989974287311014) (lf 8855392018564662329398) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 48934106587207) (lf 7305658327697637818380) (lf 48934106587207) (lf 48934106587207)) (node (lf 1684415537923153974) (lf 13556596772) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1252047979033116695) (lf 1144024264971190339) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341855) (lf 725162012505718792) (lf 8523341855) (lf 8523341855)) (node (lf 138003542139091) (lf 9076545759876487626766) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980549821) (lf 9003083055948826001446) (lf 16980549821) (lf 16980549821))) (node (node (lf 270367) (lf 6862999529118679597084) (lf 270367) (lf 270367)) (node (lf 57729259970569) (lf 2105380) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827025) (lf 115454224138260) (lf 1827025) (lf 1827025)) (node (lf 3211543) (lf 1099005860212703282) (lf 3211543) (lf 3211543))) (node (node (lf 131404458746023) (lf 9371927861033094037534) (lf 131404458746023) (lf 131404458746023)) (node (lf 113813078204559) (lf 1044946175029739594) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574767) (lf 127553416003606) (lf 69826572574767) (lf 69826572574767)) (lf 3506497))) (node (node (node (lf 43433863553039) (lf 3408249) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622839) (lf 8855419042361449857082) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068499) (lf 9076743917160580661260) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144050111280234678) (lf 127550328700964) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 101715094462601) (lf 7822230214356251344912) (lf 101715094462601) (lf 101715094462601)) (node (lf 466993) (lf 9395511308) (lf 466993) (lf 466993)) (node (lf 6241869909) (lf 1107963581577969678) (lf 6241869909) (lf 6241869909)) (node (lf 9445881518900173848766) (lf 15570108484) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1368103) (lf 8043681221830785957916) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 2105412) (lf 1663051) (lf 1663051)) (node (lf 1908965) (lf 15972810772) (lf 1908965) (lf 1908965)) (node (lf 3375389) (lf 1071984262045827140) (lf 3375389) (lf 3375389))) (node (node (lf 11879702701) (lf 9372026947921477763116) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 7305550239107557474312) (lf 5436448841) (lf 5436448841)) (node (lf 1974385) (lf 9076843001849941131286) (lf 1974385) (lf 1974385)) (lf 3539273))) (node (node (node (lf 44531361898509) (lf 3473789) (lf 44531361898509) (lf 44531361898509)) (node (lf 104466222637210) (lf 9298276015816687157320) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973385289) (lf 6124994650483552600078) (lf 5973385289) (lf 5973385289)) (node (lf 69827377979483) (lf 1126030756914511908) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14698143899) (lf 7379508360984463310872) (lf 14698143899) (lf 14698143899)) (node (lf 1450145) (lf 141297579147284) (lf 1450145) (lf 1450145)) (node (lf 14832803997) (lf 9224281842053018107918) (lf 14832803997) (lf 14832803997)) (node (lf 3260675) (lf 135253487173706) (lf 3260675) (lf 3260675))) (node (node (lf 57728185999399) (lf 8043555122140730982430) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132458688581) (lf 15972810785) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803241) (lf 1126010965704917012) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227943) (lf 9224471026222716846154) (lf 3227943) (lf 3227943))) (node (node (lf 33538661834789) (lf 9372080992216517935150) (lf 33538661834789) (lf 33538661834789)) (node (lf 50033618231379) (lf 1098953083654012936) (lf 50033618231379) (lf 50033618231379)) (node (lf 1126035163149394130) (lf 127553684439066) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3342675)))) (node (node (node (node (lf 109961364504713) (lf 3309923) (lf 109961364504713) (lf 109961364504713)) (node (lf 65424633258023) (lf 9371900851529957670964) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135043605) (lf 747674506507747340) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 9224470999834437779482) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1243022086335823893) (lf 981871586225709086) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16980091061) (lf 9298276025712291807322) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905995) (lf 909805195020763150) (lf 52232909905995) (lf 52232909905995)) (node (lf 1135045111048782010) (lf 1044926379994939430) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 52228882882575) (lf 8855148809891132719132) (lf 52228882882575) (lf 52228882882575)) (node (lf 117661570236615) (lf 1157560354231730198) (lf 117661570236615) (lf 117661570236615)) (node (lf 17114587295) (lf 1107967979624251412) (lf 17114587295) (lf 17114587295)) (node (lf 3244303) (lf 134148203774002) (lf 3244303) (lf 3244303))) (node (node (lf 11879686285) (lf 8855274911780210950174) (lf 11879686285) (lf 11879686285)) (node (lf 61028197523471) (lf 135247849619489) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980418733) (lf 91269531746326) (lf 16980418733) (lf 16980418733)) (lf 3424565))) (node (node (node (lf 1207006483456327693) (lf 3482023) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 3825655861) (lf 9150666024534118629430) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003847) (lf 9395798028) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775538391) (lf 16375513124) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 118209782210711) (lf 1144050653250650147) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325179) (lf 88519813251080) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066955) (lf 111060204470286) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827243729007) (lf 557106) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1319071) (lf 6863008536317934354460) (lf 1319071) (lf 1319071)) (node (lf 99135754527527676485861384) (lf 141303619682340) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1810641) (lf 91262820859924) (lf 1810641) (lf 1810641)) (node (lf 3326231) (lf 1108016358136594482) (lf 3326231) (lf 3326231))) (node (node (lf 1071953480082833550) (lf 7896017203845363302440) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609439662223) (lf 1157559258746617938) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826438094895) (lf 137449020801046) (lf 69826438094895) (lf 69826438094895)) (lf 3195205))) (node (node (node (lf 1216014783430656015) (lf 3506553) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622825) (lf 9298239979323086733370) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164759) (lf 747675606019375118) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528306077753) (lf 945864778902454308) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 972878685320454280) (lf 9372080975723843518480) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564861) (lf 1098966829160628236) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 1098956382189158414) (lf 6241820749) (lf 6241820749)) (node (lf 1056889) (lf 16778215492) (lf 1056889) (lf 1056889))) (node (node (lf 1324087980348203042) (lf 8043744272225569259548) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 58829979639883) (lf 17248600134) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642313) (lf 4563812372) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 1099009158747635780) (lf 3490077) (lf 3490077))) (node (node (lf 11879686313) (lf 7822239238048180518958) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 675614712372822024) (lf 5436416017) (lf 5436416017)) (node (lf 16175194345) (lf 10335059994) (lf 16175194345) (lf 16175194345)) (lf 3342667))) (node (node (node (lf 82208726765350394861289480) (lf 3383707) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 137451571470490) (lf 9372081008709192351820) (lf 137451571470490) (lf 137451571470490)) (node (lf 5973286937) (lf 7453160223793056235534) (lf 5973286937) (lf 5973286937)) (node (lf 68727731871803) (lf 11140628518) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 33537051025429) (lf 9150395792063801491480) (lf 33537051025429) (lf 33537051025429)) (node (lf 565315) (lf 2105364) (lf 565315) (lf 565315)) (node (lf 8523604059) (lf 9076743918260092289038) (lf 8523604059) (lf 8523604059)) (node (lf 3326211) (lf 134154512400466) (lf 3326211) (lf 3326211))) (node (node (lf 57727112224777) (lf 6862999530218191224862) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249052440094493458500) (lf 17248977012) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1117024664621449384) (lf 1108013059601661972) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3506473) (lf 9224480049914646020200) (lf 3506473) (lf 3506473))) (node (node (lf 33538661720085) (lf 7896026217641687826484) (lf 33538661720085) (lf 33538661720085)) (node (lf 1522266157846519874) (lf 9127215112) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 66528305913909) (lf 137449289236506) (lf 66528305913909) (lf 66528305913909)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p29948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x216c40647078e0e1c9a829c0d520760422828c63b209f1e54426c86510992ce60a3814b167141360149018958715944e849c98ac22722004c0091585412e2988665200a20321a8c6e90dce152c2a383510af941261878b9102a5411e385872aa08b3e742a84a3f8dce1b942a385410c42188c2f7842a8f0b28fc3c2410b8052042a821c54b05f60be400c8094a0832174332503f846e087c51d4817902e154281ec6e50dd240dc2d44a1394262dfc37486e50ab6168a53ec2f505de0822509c6e70dc629f43728a7f05ea0bbc2fc85fd0426284a81dc75910e61d0a81cc707107940de17c82ef03451f4e37386e30ca118a641f87d28c4718a42a98622a06b155c2be47818e161e02819c55d06a940c67d787c6976b12b45da502f83aa0f842ee428f851e1aba816c29509d219943578bbf90ae2e76439887097231dbc3e1c8070f8528ee51d8b911487156c520c5ef0aa928ee81686e30dce29043728a430a8e15042148a3b0bf62efc8178b9c8e971c2c3a5502f88322c32816c55b0a8e150421586e70dca0bd417782090c512e4637186e714821b9452182f505de084c50085fd167e2c340fc8b90a0570c2c3dec5510f7a40a64318816a04f150417d82ef021d07b62fa81ec86c70c0c1b150258dd21fce37285a28efb0ffc37bc0010fe620cc37b470f90c61c3a0f6c6e50dc61a6426481ec8de31df43788318a047117419250218406055280fc6e30a36153a07ac2bd01ea04c2498c5770ce10a4e1498289050a24c2149c92b0526254a80ec6df08e613ec298501b87d60d42801d0030211406617385390261405e0a0810a9fff14c47ff8422a02b14c4362887d1011404e80484cea02317b42aa500f8be208e2806c4f3071d402e3d882dca013102420585f509a53ff67fe82dc9a9308746a450078e16205211ac161046940163828858a00714c43ac88731015400643987849fff202c3fcc8730ff1204638488110a611f9e40987e69ffb1ebc43ec87f10f93fee1b484ce8e6f219439b4ff99ce212a4735479d90e61e727fbc4910cdd3fd60788ff38fe21d3e427874e9fe315ec33841df83be0a740d1479f90b61e7a7f7c5f10aa93fb614e820a9fcf155c2aa4fe3969e2d3417e4fe1968a2d2417e4fd9857209da57fcafd15fe0bf206ec14301b92e863ed87f090d7201c43547778eee2e4e427871e971f1b2432b47a790fe1e9a5c6c8730eb12c1e16e883d107e1ed251fc873107128de4278866946b14c4401887f10111fa643f87e893bf3f740ad4819903215423e6c7790e7720cc39d47c9834e2baa3cbc8070f991dd637385470a8217e4219841f14e11c76379874e8e031c043be46f18e021f3a0f6c9df02ae052437486e70dca1b8c2a0853903da17c434c869b146e17343278651092e09942678391086a08541da871d03e23f5c3ca8ba90de20c043e4831a8e3b2e3c5c683051fcd07b637286e305de0b9c0f685531fb11bf6432871c8b0f117406441ed93be1ba437181ed0b99057e0a48a3502bd07b617386e50dc60bbc7f083911726055c17382f5046e277c0a486e90dce3f8c26283b516be0c040f686ef0de21f2418b83270b0e15f45e34587865a2e820f6c30102921ba437286e3043e161c378879503e207b4132869b0bda173c0d2815f0ef61bf43e6831b087e2efc0fe8b068b0f0c040a486e90dce1dd43e4815d06360c5c0b5843f064e28fc2c38bba8df31e5c37c8fe98dee00027f1c2e70dca1b8c2a0853905de3f8c2674a3f8dd21b9c2b18565147d2e4e37286e305de0b9c5c98b8f1fc717d47ec4b939726277c7f58fe307ea150429c84971fd2133a7f5c6e90dc617327f4c30507220ed45c6843f1fcf0c6c1ff8fe58f9221943f74fe38dca1b8c17782e71fc11f6e42787da93bf1b9437182ef05ce277c7f0c2770d393f7e18786ed8f7a1bb4375c6eb00013f260a48fc88ee31c043b849df93be2d3a1fec30507f93e967d787ec8e9b00047d2815481df03f407780a50e9a1cb6431872c9fb703f40774fd382923f4a7e8c3050bfa17ec0f78fd507f91fd640387f4903b15441fe881d1f7320cc3f949df9fa23ee42f685f116de2dfc2a08539099e3f6c0ab82e705ea08dc5bc855302ae1ba437285470a820be417381bd0b460da42148b57082e277a7eec5510eea219440c4fdb843e2e0a7dcc6e50dc63ee27ecc2770d353f5e18283ff03e23f563fa88070f313f4e0d3815e9fa31b9437185f51f733ee434d4fcf8292087c7dec5511f7a07c251bc6e70dc60bd4173864f0ca2117c11a4a358eea1bc43ca81f093bf28d44ef85b9146d3f3607e80a49f973e443ca4fc9843e07c27e3c81d0aa13f163c98fc390c61da27e0cfbf1f7a15427dfc1fb03dd1c5643187149f7b20747ddc8330f2d1bce42786f29f673ecc1b34fb985de0b9c13b4fb7900e1f7237ac3650fb61bd47dac6f300013ece7cc87da9f631f647d7c8630f793eb637386e308b6193a7d5c3030aa13e7e7cf87749f53154440f86fb8dfa1bec0004fa780023e963b488630dd53e8e18d8fa18f923e7e37886ef8dde00027cec8191f3721943e44f998dea3e5e40d85509f2b11742074f93909e206a7c8c8650ee92e9e1808303174d3e3e0a48b489f1b05240af41eb829607aa7c5c14b03d90fe618283f89f130f740e985630bb53e1e17c82f502c206427c2c31d069d) (ReplayFast.packedGroup 6 0x11ce0ea83e1010109f637286e304fa29f45154423849e09444e9801b120909f62ad81f3147d077e2f581258ab21552004c0690dca1b8c2a5854705f20bd40ca835313a6002453d412189d2415c09086ae82471174061412190f2043e409875e821b17ac2aa407980f2259c4aa80e9124901e603c89a501ca2972085c5ef1f2903de5938b8b04de2d3a07ac6e50dc61a7206ec6e50dc6150429c84d3099e17d434d40bb8dd21b9481b855b0b4902e658385dc812b01a437386e314ca15844e2407981ce038c4db40778a9615041c7903c80d31ba4371854105f60bbc0858069021e25a2034c0690216152c2a08077071e284a03bc10b06e640f2034c03100d101d60d185a480d301a405386e90dca1b8c29c82fb05ea0b9c09789b900ea2a7407280b9120602a451d8077165e403c34c40778dca1b8c3748aa505de0b9c339867f20c901d603480a70dc61ba42a382fb05ea01e437186e900ea01dc548809915ed01d637186e905ce14e403480a705f604bc4dc82ef022e038c5308095152202e4481809900ea19cc13e40b980d2029c57140958dc61ba403480a705f6151c17a807700f3036c48140778dc61ba4173853900d2029c17d812f13721b9455286e715461b642a38541090209440558a97080211ac268862b0ce601dc2fc842880ef0a5427486ab177e198203ac6e50dc61ba4552829509d204e408586e715461b642a582fb05f217ec23c86ab10e221d443c87030e0a1c243a1880b0ff61d7c298842320ae0dec5098369150e0f541e988dd14ea0254821801700062744481824f01a901a637486e30dca2a943738aa3052a01a4381887109d21b6482e86ae80d31b8c374813902161b9c55186d90a96151c2a082fb05f21d0c42b80691206120412880d301a2000c04c8095152223740038a7506aa10cc2fc855d0cc901a62a382fb05ea036c42b810b0dc61b9c3748aa30db2152c17d82f900f22a5c239806911ba02543ac8015002e27442c2824f15ba2c2433180fd00ed01a637186e70dd22a8c03c8a9700ea28a406e8069049e02ec4e840698dc61ba403a8a2900f22a5c3d881390dca1b8c3748aa5052a1b6406e82dd10161b8c37386e9154611cc3728aa509d204e408586d900d226e4282810d0a6101a637486e30a720bec05c8a3b054a0ab453089f100d203d205dc2fb05ea151c06f80030dc61b9c3748aa308e6202c39186e5154a13a409c86d9003629d41ef8531203a020c2828a9d00a226e407b901880f31b8c37487b10dca2a9414a81390dce2a8c36c80bb017a26e451d8245055e0b7437186e900ea28a43b1813902161b9c551854b0a8e0bec17c82f501be01e406e88dd002a02443ac858500a22c2456e80fd0241037608586e90dc607440e789d103be275a03cc6e90dc6005c00d88dd03a2274203ac7b10ec61d0c37286e30dd22a9414a813902161b9c55186d90a960bec17c824b024a240c091852308e611f454b8a7515c602ec05e89b914760abc16e812700a2024446e80790dd21b8c2a382f505a2074403a89d1024e006c4dc80bb01b901e637186e90dce2a8c091847d14ea11cc54b85230e860494481824b0f621d8c3728aa5052a04e408586d915a202ec05e89b914760abc16e812703a201e44e8801b1565048e37186e90dce2a8c3a181251206092c3728aa50bfa215c39181390db2151c17d82f50cca037c00181230eb223744e4876101092726085810d87b60434509476182161ba437182f905de073c0d189d68eb3005400b89c882470bec17a86e30dd21b9c5518743024a240c2a3875901b6092c3728aa50bfa1b6442b86610f621d8c14a81390216152c17c80fd00ee2a5c05d80bd137228ec157812105ba014403a876080ef202c3b186e50dc61ba455284e90272042c3738aa30db2152c17d82f90c6228ec05c89b90a0a14c4091805100ee1d8604888dc8eb31b8c37386e915461b9455285fd03e62c342ad8a3e824b092c09c8481012e0342085c6e50dc61ba455286e7154600d40928903027612041288a7d14521d64085903a8eb31b9437186e9154a1b9c5518a7d145217f43b089b9024a240c1288481006a1b6417a82e7014e02a451d82390c56198442b87030eb2414c0858968a0a704ec274809720ad413609d90528f670b7406987b30e8b216c3a24209841228fa81dc96909d2025c82b903b01a11e963d982dc8ec30bec013904c8eaf04ec06a80850e1b1d1442d87248e172184113870b0f49049657180a7006a1ba437182fb05de0b9c01380290056042c80c89691372417c8318a3b017a2a5c28290610dca1b8c3748aa5052a13a409c86d905de0b9c08387570ebe1c34384876110f2049435582a90ce6419613e8a60a0c71b9437186e9154a0a5427481390db2150429c82af20c6041c3ab875f0e1a1c243b08879024a1aac280867309a62a72831c6e30dd20bbc173906181c609dc53047a190fe1e8282fc6e30dd21b9455286e71546417617a82ef0bf217f41068a288217150417d82ef02152b8e17d82f50a8e036a086c6e90dc6152c2a082fb05f20bbc1c7836d005e00c41b58a9d0122043480c8a8711ba25a44dc805501ca2b8a82dc8130e9141665ab8b5f065a2dd2004c5630011415e14a8108851f17f41474ac3849619924e4c6e90dc627242af8ac293931ba437189c914e9415629887278e8a)) (q (ReplayFast.packedGroup 6 0x1bfe3da82dc80031bfc00043fb860a0fea1ffc30507fd020e09e808293a7052c7df41ef829607ba0aec14902b9056e0a4815a86370c0418d4127826e049a295c6e30a5527463738ff6883b051420e404b8286012a239c13d08e5273e370902e9393051c81049c58916406a4ddc3eb2019096612c8fec811f05140474093828a024a048c145012104ce09f8132825f04fc09745e98dd217a206fc14301bd036e0a180da8ce31b9c33846d78dc61b5a337c6e70cdd19b6373866c8cd71b9c335412d827e04b2098c13f02611b5637186d48da71b8c36946d18dc61b4235dc6e50d75079e0a281e68677050c19d49b98bae0e442e847b985ba14c480387b88f5f1ebc16e486b85ba1eec3dc483187820c921e7c5511f2620c21e4c1a71d0107161e78537079106fe0df82e303891d262c4874881eb0c0407a478f90fe1e3a2d8cf9b0ed503d60a480f480d316ec2d880689037052c7eb47dd8d1621ac3ee471d8b121afc40d409d8dca1b8c04e45bf8b7e1c7c37286e30e39132e37286e3099617c434c496b9f361e5218bcfa1062d1da60a3876892d3111418d41ed83da2d224b3c65b0c71255637286e3098a1a62492c301063618e43e58851906621420aac14702a921a6419886891bf237c5e5490392062e0a482cbab178e10fc5dd490396de10fc5af48df975a10fc5de41f1829607c246ec301062d21c618082ff172d1da60aa855120521da2433c1472091217642e8bb51659217625584a71655216637386e300d22a842b089ce8e4f1c9c38f86e514761c9c33c8a3c90af1ba43728069153619e452b46d98dd21b8c36c483d909e20c2417cf910f7d206e3458f9910cd1fee0a58fbc8faf1f5c40d8bae8faf1fec3eb4821951227a42db8a8490372ea42218b1a8ff710fc2228b1c8faf2f042208b1e8f630c047d147618cfa1a04004475f9fba05723accb8305f20b9c17a82ef1fc240fc7f147498d7e170a395c865105d1ca641085508e4f1b9451d8a2d0cee28ba38fc6830cfe002238ec5bf150619e454045bf8dca1b8c5278a530cee29422dcc5bf0b7201a2384c81b1f551c160a489de8de7015402b897a8de315447ce83168db3278c53585b714d1176e089806100021bcc38f45d38272026412680d48b83001c0e780370ead1616306861d0aa914ae28886d687e717042b0863683cf0fcc0f3809288471b842ed441d87e202421eec6e504b6185c3364351852a1ab219dc0bd04aa012a17dc30707ae0e0a13ec477060e0cea127c139052200dc084424b83f6080c6b040eb80021c7407541d384a21204298872701a1012e24480da8013012c013800880971b943719027009625aa04ec5f10d35012e13e86e50dc6151c2a082f505de10cc54a804b013a092a07ac6f102b9005606e80f4801309f4004841d15e50026004801503a60d2413e86e50dc60bec2a3854105ea0bbc10980df083a10cc5158905049e2c320e9c01504fa1b9437186e7154e01a42a3854105f20bd4177821303a628ac2b089d3032a006c0258433120a093e04d8a94802b005412741d384fa2f1459d86e50dc60bd417781d2849f01a437286e314f60f743738aa708fa0024188855f067a1f54409885f04fa1b6417a82ef042610745618a2a802b1b943718a7b05f6152c17c80030126237c039801484970834515411f8be63eb200ac6e30dca0bec17a854701be241413e86e7154e01a4003811f1592161455a40098dc61b942a582f905f6005404988df0012155c1a8411f89020f840ea813d0abe001c042833f0e561eec3eb40158dca1b8c3738aa700d2152c2a380150aba157c1a78a7a809709f437286e305ea0bbc586821315f228ac0fd8b02802b1b9437186e7154e00542118015023e092c02586e30dca14ac41e883f10ba1b9c55386d9049e274c00d890509021c22295c0690db21772127c16b0dd21b9c2ab857e809b0264271904c8097000c13e86e50dc61b9c553806905f6152c2a3854105f214ac29483e107b2237c53f80910032005c026804b006a274c48289d912d6093c148904d01321c12125c0150a96151c1a741d39612084c1018a2a823f01a437286e303a607544e9801911bd0056001827d0dca1b8c3738aa700d21b6453d83dd08fa047c482824b178a2bbc5d58b090b0a0cfc3ea88131082174c2ed8f8903aa274c00a88de8ba71b94371854b0a7216b41cf83cd1515161613e86e50dc6151c2a0841f0e09092e37186e5023e24143738aa714f611f403483dd04fa1ba436c82f505de16140c680150426237c51581d50496174c2d685db107a20fc20e90408ba7152c29c82f905ce174a08fc11f014e1b9437186e7154e29ec23e80030db204ec12880d30e92204c42f87098cca107613e86e50dc61b9c55385470a820bd41778213086628ac2ff8a94823f1b8c3728ae3120a29ec001811f0dca1b8c13e85470a820bd4177821314561074586809b0e09047e37186e515c6241429c82e705f604cc4dd8a7b000609f459f8b11023e2b9220ec6e50dc614e417382fb026626ec1018af515c2047e08f81370dca1b8c3738aa708fa01a42af83dd04fa1b642a385410a7209440558a9908da18ac331885910be216c409880d0e9214c406a841d0e0b10cc54a45d3879a070c37286e3151601a44fb85b90dca1b8c54586e913ee174c02b8af08e072104330c8130e51) (ReplayFast.packedGroup 6 0x3f8c5b3867304f201d436c86e70dca1b8c2a08539023e1f4c32784cd16de085421a84a710ae206c1ff87f70f363e2c0f985b915422dfc2ad86208b7316dc4f640098a9614e417a82e704720024811802707950026004867305de0b9c13c86e70dc6152c2a385410a7210a426689db0b7216fc1e5802d01ee217452e42098ab608224f3c14b0aa120864f386e90dce1b8c410502d894e0ffa4eec8511f8d276e4ee89db13d527762fd860113b927b633c89ec978b2eec20b8bc49fc32dfc20b8b6e80eb154c37286e90b4640b41c4807493b717f44ed47c985f20bd417782e70f923f8281ecb8b0d7e2e0a816c5530dca1ba42d1854b0a820e3c02485a4802b09dc00a420985ea0bbc1044fd58b5e1542550c6e70dc6002455085fd0bf63e2c5e0cfd507f9201e33c8806974f1dac7c8815c8db340a436c8b7893cb3e7c0ae46f19f222f0236cc6d90aae1ba4373857d064e27945d3902d16be0e542c58b37028e1bc2816c9e516cd220e81c888293df1ba4372807585f20bbc03a49e78b721ba437386e313de16d44fa46d993ce151c2a5834f205214e44f283c50db12e965d88ba5065a2f224f3d02916f1279681d902d0a8e152c1a7902916f21b6682c86e90dc61b642dc89e50b6a279a81dc6e90dca0be417785570b4a168c1c481a2a06f40c446e502f865a40aa816c5390a9640a401783cca0531ba437185cea04f172c36b502184ae19ba80ec1db0052024280dc091011e078c011501989d6134a807c18b02cd06fe0df81c103b2059a806c2c70261401e00d825d01bd400e2fa84c908193ff632d85689fef0c9c2c04ff18cb218e27f6c7f507fd294e0d28a529fbb10fc18d4fd192d63e2a7e2c0cb00453efe19383229f7b2e748054fb18822125c2064fad842a059a7d5c21f02b93e8e111815c9f4310d47cec4110815101e20884069f3313245094f93844207c27c4cfe90ea203b2432c30310c9396632d856c9ac3087c7c54d398cb61812699c16b02b52f2e20b8d468ef321443bc4bc78bae15aa5e0c21502b92efe21f8318976b3ff43634bad94a220fa5cbc43506492d3e1fd8b49864e10d41914b3f886a0c6a59dc45d20460c8c1f2832314260d1457c48659f6a2bcc3ed8864965f17d4206840b08962be2596c2c103812cae26b830e963f095c3364b1d875e0d041904b1b861608f65c88150847708f4170823a96230cb41854b0d81d20182584c5f506820d1457c8a13081a1154213854e94d706945354b0782f20572432c32710c92c0e24b84351425063e0c7866c8c5318a44054af9896e13042a74af789ea1a7a509c5f5081d1fc61fd87f10fda1f6c7d7836314260c2257ac32706412bce376830a95e3062c11481668e130d8c3ed870895df1af431d4ae58362061c0b24ae388360fea570c5ed02492b761108a9c8e331c643e24ad184a21ee2564c17102a12b0e8228ab5872a0c6a559c2231f192a9e3b382dc90c7218c4294aa58b0215f412f84870cd91ea63d4900a954707ec0aa4a9d83f63e2a54dc6390aca057254cc32d0631275e31c86350db60ac44eb86c6810f021c0104a9786660c6254ac215152305ac0b34a8b8cb6181a544c8630aa12a1e7f283fa950b02d439d8fe895071bec3cc8f8a94ff09cc53f4a8183fa3e2a53fc27505f929f634685548d971b2c2e64a7b872e1ec253ac32f063129ae35e85d490cb21941904a69882e106c6994a659cb2106469c4a6182fe0542529c21502d1294621a8391064928fe254832106460e4421a8367174220fa51ec16b02c928ee3fa876e945f06e40b249b9834a26e2515c3fb14533f547c54a13864e0e4419049f79f1627c67e2815493d33ec418549e39032277e426863893b3105c1fd49d790222212498c22112cd21fe3c886fe90e70c14000486587220d8a431c7f507f5216e7cd8318909f0fec7d2830e908f0d8c7d88308908b1af431a483f89520ffa419c397063520b62ec8825a072202a411c139200517061ef85c083a704ec0e9412182720482409c6dd2059201e0a58fd0809b11ec02645d388f6174a13ec3d704f90bee26f82fa86a31b741a8428f8dbe0a3a3eac6e7126108d612982348f771b9c7f8430f85fe0c3a332c6df0cc9198e36f8662820f04e4083410982720422362c6db0d891b1e36d86c68d871b6c361407f827a01fa184c2ff06110c3617f830c86170bfc18546a98dba1aa20a8c14702a10c56180831486330c0418c4153828e054a0a7c147029d021609e8084810304f404045dd8dc2177206ac13b01a9034609d80d0819f04ec06740d38276034a355c6dd0d551abe36e86ae8d4f1b7435346ad8dba1ab21b2c30306c90d86181836086cf0c0c1b345d98dc217623c6c7bb0f191eb640987d48ecf204c3b340018f5a00023cdc7ad0f351d563d687548e7f1eb439f47338f5a1cca38cc7ad0e311d4e40387528e7b201c39e4731900e1cc2389c8070e25163e41f858e8fd720fc3f547e5907e1f923c8c83f0f211e2641f87888fff216c3ff47d190b61f423d1c85b0f45201643988048fc721cc3f147a990e61ea2401c87f1005207e41988468ea320cc3a8472f90661cba38bc84f0e2d205643288248e232194388480f90c62112406c8631045163e416858e8aa3207c2a84531902a14c2405c80f0a61202640685308f6f202c29847b5901214c216ec7b705b9))) (q (q (ReplayFast.packedGroup 6 0x1c1c3ae4563828e1ef22a0c1490ebd14e610e8f8a880f296c071896480bf1bf402f43cf89520ff217cc3cf0e910bd620b830c802b277400a42ef9f8e0b9e7dd8f8a847b08f4186412f86023ea207bc02d025d03764cd898d015a23b204ec677134901de11089e280eb18ac36240698be6155200ac6bf0c6900260348b67013a03741c880091716163400a8553204a0dcc203401580122e2c2c6809d01ba0e4418186e90dca0be417a82ef05ce15542ad8b3716fe051c39487090ee20dcc2d4819713922bfa004c09d002a0c9c004832301ba03dc1e08aeb07220c0c03481a50dca1b8c2a0853900ee2cdc0a380750d3200a459384cf0bb6117458b454b82e6056a07bc009013a03742a580690a7201b41e540dd95ea005204ec09d20b2005204ec015064e1ba43739034812b080c0a94015802a2dd404a83730aae1ba4373857f02d61b942d2819716ae2c6c59b40958dd2155c3f9401580d22d9c00a85630b5e02742ae800901ba03dc3008b8b1f0e0252300c5af013a151c37486e70dca1b8c32885530be616945c5809504b22dfc5b786e70dca129c3008a590bfa296a07bc0dd002a158c2d7809d0a8e1ba437386e50dc62dfc07b86510aa617cc2d28b8b0e3e1c9c5b781e90c02096404a46018dce1b943718a23144a201c51340f78ac600542d7809d01ee002417c82e70c02058401681ba8c03158c00a85af013a037404a8b8a81bb00542b185af00d2037401480768b5f052c37386e50dc60bbc173826504f209dc2f886990c9e194424b84c9086a08547eb8b6e8ac70be417a82ef05ce3f8a2a3c5eb041102ee5e081ee802b02ec03482ef05ce01dc014801489971c0441540bb81762e2a1ddc3030de908262ad8554812b082404a871f10b1082637486e70dca082438f867714be298c2b089c284131b9442b82090ac2273433c89c084131b9c3728a9f0cf2296205dc20900120be41738b8307762dfc26581c1004e02ea265c55b204a0dcc37186e90b9a0e440348b670b1a101e18182f905ea0bbc17383630fb63f8c0a58f96877701a45b3858d0606002437486e30a9614e432d83bb0d7e2de42e68391099606e41e3831d167201a45b3858d06061ba43728f971f8e1c243ed881f06e60d9c2d184970cee129c2a98603080e2dba265c39105f20b9c0dd8f8f078215443e48b5e8777196c0348b670606002437486e70dc60be417388bf1f8e154440c88510f2e205431b856d042a05ac1dd85cd0722059c0dd83c111ba2d7a1ddc2f905ce059c0de407780d201da113c6d90b510826113820916fd0e260a381ec844f2e0c32d82f905ea0bbc1738b570eea2bfa034c6e70dca1b8c2a5854707121f4c81d834f099601a4300905916ea2e0c32d8a770cea29e2034c4cb16ae151c2a587d320760d3c1c485f90a8214e40348227179225542148467120a2f145364227844e25545c542b191061762113c0690c02132c00487d30776055c2a3854b20760d3c1c485f90dd21b9c37185410a7210a4233856314da29cc5388a6f0fae140c32d865f0b5e158405386c3138e22040b087a314660ac41134563871217e47f08b5680d3132c00487d316ae40ec1c485f90dd21b9c37185470a8214e45d289550852119c0348bab17522ebc20b865b151e2a4c54685630c66272c7c38a3880d30e243e9903b16ae132c3008069174a25542fc8391065a24145dd8bc50ec32a1c18d40698a8e152c1a790591fd617e42a385410a722e2c4aa842908ce01a45de88df10e101a629c854708ce01a44818a6689971f4c81d905909963fac4f944cb8fa60bbc17384cb04f218042a3854b20760d3c37286e30f8e1d84525867514911f1e1c887d309962d5c5ca8bb111ba1f1c7e18faf023e0e2437486e50b52065c5518b4093e718044f9858916f127ce2658b8a87771ba437182f905ce06f40dd83bb0b99132e17782e7099521c620b8a6c8997027426582768c032d5c3e9903b0dd21b944f985a906e621c459b90590c0127ce17c82ef0056068a4f7c65b0c6925562fa895493db044c03049eb8866102a3e9c0090fa60be417389db805e0702410c3fb03f628a23e9c6e90dc60ed42e647c98f2e237236cc19702a118060a3902a8b7b08e40b343898dd21b945bf855b0b460e2405d411f86e60c2a004c9db0012156c5bf4009a0522de42de800900ea1b9437182ef023e16245c18b8b0fa61a6c2658fd8823f1b6403a85bd166e2d5c17f81470dce1b8c2a887f51706047c3278b6f086a27622decb5720522de42fc89db0aae002403a86e70dca1b8c2a385410c0216245c58b750d32131432d842916de105c54985bd13d5180617f8b37028e002436c88171f8e2034428860113da196c41083b70f9205a40b2821502d618dc2db8ffc93db276c2ab8b748c03276c2ab8b750c561b9c371865b104227d481e86e50dce27cc59b82ff0bf2002403a86e90dc6151c2a08699098a0da421485a913d6065c300876893b7002437486e50b460e244f7485d90d21a2a3acc1a702b516fe5a4830c8b73105c1fc41ed8f7a0c32004c6e30dca01d400486990a8214e40f684cf005201da0f6c5b903da00222dcc6e30dca002403a869b00ee0bbc0b480291fb100265c5902900122de2105cb9d0f6d002633986d920520bd417785b9207a1d64104816916fe01dc10580088b730b9c17782f505f2) (ReplayFast.packedGroup 6 0x2b2c35f8ac494b314ec17285470da5263607d898d14b1101e07d813f0282101a216c2ab0d8908362a482f305da150c04c8097041a10b4503507f9f960572516cfcd0e5a1baa4d9c0e31279263609f8141136524fe07d813f028228b44c680e5127d41f634f86a10b3b167453e507b8d3e1a742f88a28a0f3155c2ef8fe720ea1a342d150778722220a83ac5df0b9d41ce2f9845b081d41c60ea85d8905b07541f0882c95a31204568506f8d7e18ea4eec5590cce15f24dbc5590cce15fa33fc9dd06c9027604e867f0cf226da04ec09d133903ee09f814101f62c92836c141027e050c47084750902246c5e68920a0d7084c48650618e96411c8304bb7827e0c741da89930abe2eda1e2c53b0a9a0f1422d8bb2a0d30bcc17682128cbf142c32f411d823a0f840ea87b905ba0404082866120b611cc08980d0823b075408e496383aa1204128829520d2047608e811b022e0b74330905b12c541a614a84e907c2075424082510f7214c408c8115208e11cc07e81d2a0cf04fc4ce8141056e0abc03c86451459419682d866108fe418a82fc549027e093412489711312186c3dd502b8a920bcc09f888710f61b14315866d0bf218548324bcd8a9214ec17982e50c8619bc815866c975304fc0a082a505562644360c64500f11aae12681d1000a0b745d4866120bd108e09f814101c6191403c814511aa0f84143854905e604d41ee866f163e410c4da869d0aba17e45e686ab10ee21e481c88110d82108a322c5490a760bcc17286450cde40ac58f50658d5626d2831c00707be418606a905f81fa02125d4c00503a22ea406a505d80060d4a82cc5f10d3d1ffe30d895c888f20243ff8446a0af04fc0a080e901ce19fc4915049828a04fc46881d5133d411609f8141134203944a846f5827e050437a4965828a04fc46883e107aa267c2e2899691cb04fc0a0814311ca0394476496388e603f40684269828a04d40a08143129a25944b188cd11ce2584134826d0dba09440ea83e110d6210c2ec49b392c6038c4d9504381c613a44da48ef827e05040a188ef01c6239a553c0a904862a9c0935041827e05043418679080d268e09f81410cee1bd637a89a295c710fc57147dd8b1609bc25688bf0d7e1f7281fd0270f9e237281ec817101e07f4303863105dd29a65a0828094cb29a4532503b8dee0ff2549d02115253e2609c81371f1140d624780dea0572b8436940938046024a814c25b0c3619c2813c149000140961198a5e9f67162c7d9502186460f9419250158542075e0eb81a2a00f17c43504ff5970612ac7fa4feb8bda1ac434f4fe3902a1daa7d9c30307363eca7f0c7df06cd147e28f86d29faf105c5454fa586160d6c46e4f8f88320ff27c3c45b06492f26397876c8ac70bfc2b1481d860a20725e2c6c90b992f060a28143003d16e620b8b1b0b712ef617682e504f12eee193816b0b052ec6193801e975f102c30c864e975707e40f74123827e050c0914ba98e8a1e925d2c2f305da0bdc1728afe8df31be40f84ba19f5e3f0c186809b02a52e5604c80970db12b0619b832d15810a7e0c48a9f004902461f48090853b154c14e829f0b552e2e17f86fa970712ac1ff4b7f86920c825bcc39f065a2372211c1d507c2108a386c2510902034c386808296eb0f6c26f880896df094c0ec816103252d9e0a38fa702a52d7e28f813296af12ac1fe4b418916120c1914b3b88aa0c9259cc6570ca211443384b378a6614fc1e54b2f882e2c9e1fd8b1b9f4a0c3258bc7c310512c26358869a95f3121c3354af58e1e0042575c44107f52a8e39987c4954308bc0b44a9f84aa059a549c35506452a3e165851f026102460ed8067012125de20b89768d2f144434b86d2951b0b245144a7f8a3629e616286d294ef0de41854a738a324032538c7110f7e0c32372c3fd0dca2a2a38dc7150e3529be19b830a94db1d543ef4a6787de17a2531c4910ce1297e0dc816894bb0c3420f8d4a949711940624a49828e052c7184a398ca2195c24386709467146c36a4a298a36409a513c25d0181289606680129447124c8034a13865a0c324fac4c5142527ce0c6816493c70e6c1b349dd97420ffa4e6c257204219c432082088f071e3c3c149cb883e0c324e3c14b1699270e18e83c692ef25dc18749a586e60c3a4bbcfa507f913e627c86ba92e70f9c2e481dd0bd12556196856b11ba1e5c41449538a3204b2482c0b706361cfc3e749038d92193a46fc215018922fe2c684ad06cd220e1818fb291033e447cd83190c620572438c149043a279242cc257163e19c43208fe690af191c58f4807890e19ba3f9c45f0be6102a3ddc25f0f751f5e800819a81ef145c3eb40bf80e2146405f82c301ed1f5e162864d0da51f4e24a826101bd132e0bc856d099605722b9c5730aa91f2623283248f8f125433847bd898a17d420647a38bbe17423bac4ed09e610323afc5df0b4d062e0c5822b02cd00260048b088e4f002459d471f80122cba2a7c00915f10bf60048a7e850300242a7427f80120bf2108c27f05be0a02107c21105d2083a203c40713691bd607289528dd31f0c42446e78c120ff4372c7f510911b8e3cd81ee8db30c345c881528d870bfc7d446758a160adc80a465f856e1b1a2b1c563061d18d643e86c68c6725644d480e314991806484897701ce25ca2d7c10708e6)) (q (ReplayFast.packedGroup 6 0x153417285ad074226ac1e583cd06ae0c744d7850300f21b5436b85f10d3e16744d480390701040e09a8099050e402c07f886b10f61bfc81c8707028a04fc07d80e311aa14ec0a082e5020a020429080370072180431985a10b36101c46d86ad20e219cc04e85ad0da903fe0a2813f01f6026407188d5050e05041ed83e10c66236c2cd8601006e1f5a04cc0fb05e6051409f81350282153417b82e50286267448088d901fe042404c8121131a1b7c24081030ab63fac4128079056e142c08e8a57029e15742f485ad051a293c4b989e10a8e072c02986ff154e1e4449f81ad02ae08da146c13501f604fc4ce814511b2050c4808121131a1b7c240809901fe0504081855b1fd6209403c82b7023a295c285810907aa015408281cf13aa166420384e9102221e435741058dfe1ee438381050101040e0a189010242263424086df013203fc0a288d9027e267407d813502820bb42a1810314ae258c0ea83e1023a296c15b8119022a0acc15786bb00f21c344f0893f0d1a000c0028007138229142b98b6e820704fc4ce80fb0a7605042a682f705ca040c15b82b300f227842e385e904b31b5436b820b8be23f9a081c143120204844c684810dbe026408480ff028a236409a81410a9a0bdc0a7855d0bd2040c435825910f6275401b8adf009e165c20384e90d5d040e0a189010242263424086df021203fc0a288d9027e267407d81350282073c0e589d513c2040c2cd85c7080e293403c84e90d5e0f6c285820a829f1b7c409866514b621842cc886b039e2752090c099021203fc0a288d90286240407d854905e604d48338121155e19c42ae80b914ae1f542ba89c1004a0014563412181f6419c04c810901fe051446c8143120204fc4ce81350282156c7f5882500f21b6c0908a5703aa0474435852708f621ec52a86af0c2a296a090c13f028203ec2ad8feb104a420c03c4099821203fc0a288d90286240409f899d01f604d40a082d904860944124893f131a282c32280790a16053c30b861b080e2954274847b01321abc0908879006e00e440889d50c660f842cd8a56829f050c4808251131a090c49f854910b104260a189010a9217e4084824304a224fc42c898c8213150c2fc81431202152408480990519043e2fa85548213051446c814f13aa073c07f8143120203ec09a81090a5a149c240824f131a043c83382dc82130bb42a185f90212296c35d814511b2053c4ea8037039e050c48085490a9a170452284730a52138c3ab8a55000600144e08355085217d42b94473828a23640a18901029e27542e08a45006e073c2fc80ff027e267407d8549026a093c826875b021e00143a289c101a21eec08a898d0dbe0b72084c10908e626322fdc5490a8610ca084c5f9028a23640a789d5039e042452b86dd01fe050c48080fb0a920bcc09a867120ce1f542ba89c1148a093483282dc88e717e42a485430bf60a362198a54829f17e40a288d90a920bcc1768103080e09640e881d51382295c3ea898d0bfa053a12cc103080e13a40a288d9027e267429d854d0212295c2cd8a4d07b600e412c87070fca02041c0805100a601541ab89e1149e17241e54259828a236408184070212295c2cd8a4d0072050c48082f305da1d74829814f8426282a084c4e90dba03fc0a288d90286240409f899d01f6152417981350282258c1f0898d0ce2419c2ae89cf1082210c81c866110d6421412189c1127e1eec3228a4500f211fc285880a820703fc0a288d9028624042cc85a114ae293401c84e702061d740849069012e282a081c14511b20f840ea853b0a9a1c1c3f2903908e60e042ec805107360d5c2d683cb149d03fe07d814511b2050c48082d305aa0a44081828d01fe0a544ea8a0b14b6166452b860f000a053c4e085f904b1183e0a288d907c2050c4808549010a1d5c330847b0902210452a898d0bba1574814414f9416051446c8143120222bc4e382f305ee000c00280071382291437d876f032a053c2b9860f16792b3635783db041502e60ea83e1017118360a08145119a253407d81cf03aa24bc2cc88da8137050c0a088e70c1a183c4ae893d01362c02412c53b05ca043436947fd8b2e268a3fcc3e1104a273a353c3db00721edc3f1838080f704fc0a080fb1fd626c421080e514b201e427f86db028a234426e88e50bf204d430a8617133225fc23d8099049201ea210c0fb136223947f585f9028a04fc09a81411192244452c850100f21b6c35386150c2e252c49b84d708f6092404d807b961e12b42558b05084200ac3fe87f9159e1d2c3db807b01a91a9e09f814112220adc2808145119223942a482f302861bd44d184db0d4e21bc43b887d20721b14363862b0b5a19bc2ae89cf129e15dc2ba9081124d26c67f585f901f615241798145027e05040a180e701d2231c4708a5900f21a0c27f82ab1362248c14486a910de21dc43e90390d8a1b1c31585ad0cde15744e7891f0aee15d48408906936304fc0a1814111c2185430b8919121a258604d8b0e91b704fc0a0896101c626c2005c13f028203ec29d82e50da601e42a482f30cde23bc0a281430bbe15dc2ba8025210e2b34002800b11b5421e09f81411252038c4b85083821a420a842c005049a0214081886aa1071524179866f028a23640a189010bbe15dc2ba89c1210300940028acd959a) (ReplayFast.packedGroup 6 0x156c41280790d023ea2084c141001625340a188e7028a233444a89c70212001437d876f022e0a140a88b32822f050c0a0800b11ce01d40a288cd02120014494800712ae04744c682510dbe253409f891d138e225437d800305520bcc09a82f705ba1ebc3d2876710fa40140a78117033b1a342b98194822f0504005894d027e2474154814311ce03ec179813505ca01e4803850b024e2a9c0538116829f050c0a0800b11ce24a44ab811d131a09442408829129a04fc48e82a9112a03ec4e382ed0a861aec2fc855b104a199403c850b0d8e3f542b5411d8286050400588e70a921eec7f586170c2a24f44b0895c821301d407f81410016253409f891d05520514466854905e604d40418661021204744c6866d020a0f747f5893d15620a0c16e411d8282051400588cd01fe04fc48e814311ce0bcc172870d014e02a408bc239128504260a081450016233407f80830e4221f4330894d027e2474154814311ce03ec3158109131a1c3405480ab022e250c4af86c50c9a01e2084c0750282002c4a6813f123a0aa409a810502120b741428283125e24f42cf81010c7a1552084c1410016253407d813f0dc21b6c55888db00f21a342c88554820b050c0a0800b11ce090c1248943127a1914080407581fe0504005894d01f604fc48e82a9028a233420381050a421394084811d00f21a740a781bd01061c840ce887d00e906f60a1814111ce05144668895138e001c0d6caf31745067608281090282002c4a6840705121b7409f891d0552050c473854905e604d43918661173a0b7435482510bf219b44c6414f823a1a7409f814101f60414084800b080e13844ae891d028a23342a4853b0a9a150c028811300aa2c844ad814f079a048c215414f8016050409f891d028a233402a895b00a624d407d811d00f2041408480ff129a16b42e4865f0562236a08ec141027e03ec203810509ca18cc005891d028a233429d82e5023a256c0a78053126a172c51486d50be241f20a7c00b028204744ad8407020a13844ae813f01f613943198521129a0a2436e80ff123a0aa40a188e7028a233409a8aa7128619144c682510dfe0b7438387670106049c00180070156255c4af831d138904760a0800b080e0414270895d027e03ec27286330a42253414486dd01fe2474154814311ce0514466813500aa2a9c4a18645131a094437f87070fd6020c0408003000e00d44ab89bb138a0d5c18883a48213101c09f81410016253407d853b05ca19cc33c86a500f21b4c2a38b7c820b0504005894d080e0a2436e80ff027e2474154814311ce051446680fb026a041433c80790132256c02a8509154e2b444a1864513190266339853b05ca04fc0a080fb080e002c4a6867900f21b4c36a85ad0a920bcc04c854704d219c431e8fe6820b0504005894d05121b7407f813f123a0aa40a188e701f6152417981350d5a21bc43c887b10fa21ac12182510492250c4c6893d0c8a01e428586c5102218ac23d87ff0cd903fe0a0800b129a04fc48e82a90286239c0a288cd01f6152409a852f0a520f6c1f083d50c66236c4ad859b0b2e101c14980990d5a21ec435824d048609444948943131a15dc4e6409981f614ec09f814105ca19cc33c807f80f2171436a400b81f6271c0a2813f013223bc07188d5113e03fc082800b059e09b41538ba9131a1204084840720860d4443a887710f61d14383811d01aa418406980fd07aa176c03f411d81f60264071813f028a235447780ff020a002c167826d0212410c203835110f241944d3887720720a9c4bd82a51322000c002897116de15742bc89cf11b5042607d809911de038c07f810500162ea44c68481027e05041558079054e25ec1528991028a2354143853b026a153408488db07c2047430085a1135200e4273814f108219843f3881101020e041cc805106ae26ac2e583ca829f051409f88d507c20bdc17285dd20e215842d68971024305840de411d87c200dc0cd878b2002198441c80850bba000c002855d16de25c2084c13f028a23540a085970b3226a4027803915b104160a2813f01f6026407188d502821b8436e88db136a165c2cc89a9009e00e455540ff828a04fc07d809901c6235429d814105ca073c0e581d50c0225ec46d859901fe171c081c6d520b21b5a07fc145027e03ec04c80e311aa075446d8141039e18042cc84070d3a02745c3400b827e03ec04c80e3050e23bc09a814105da150c00585230a4e11d423d848108fe26bc4d6898d134e2f3482f807910d640ac33990410c2a1aea005c13f01f6026407188ef028203fc1218251049226444c689890c8a01e4080840720861a74820835110f221bc43e81030a0626bc323800b0846236a081c145027e03ec04c80e311aa04d440883e10d8a236c315800a82031524176854307ba185c80386ba81ff051409f80fb0132038c46a828711de152409a81410a9a1bfc435900b05ba1e243f2903910f62e3482d9065134e03fc3558103020a1ee482184e7020218cc06a85970006236c1aa855d0171041607d809901c604fc4b889a7028a2354143854d05ee148408285d911b615e42f48109080e1ab404e85c50b8e1bcc4d54109828a04fc07d809901c6235414388ef028216642cb8601135200dc0ce824f172a0e0a082c52100a204fc07d809901c6051446a853b0282)))) (q (q (q (ReplayFast.packedGroup 6 0x5144688549026a153417b8099133e17a403d85ad12ca171c4cb87b50a6225e43f490470e96418402b83a920c6000c188835313250266179813505ee0f84298906100060652029c13f01f6002c47280410a760bcc17b82e50a4a128c25084fd09f6265c4cd805300f6267c04c86d7078a19340c8802f029e05a204cc13f028224440a288d104a212042a4854d0b5a2edc838884110864194830905d132501ee2a682f70b8a17a2029c13f09f6266c292853b05ca157402985dd133e177c36b86491fcd014e2ae813f09fa265c2528141122213744728251090214ec176854305ca20e441d8b9d200a0d4433186f50c561aec2ce8a2920f21b5a020c00b01f615241798145027e04d40a081430082039426e80e711a223b44d0809d00f61eec33887d513261574029899f209211fc37089cf10824194408824309fe1b0449f407b813a002c07d804101ca04fc07389a109ba05042a682f70bf2156c7f5882500f601e437a84ff13460a54357886f10fa026416890490d8e15dc2d685e8813317e402080fb0016039c072813f134201ec37a829509ba1abc43b903910de21f40a0855b1fd6209403c89a309fe02740a288d10a920bcc04c82cf0d8a18ac337855d0aee014c2ee899e813317e402080fb0016039c072813f134201ec37a829509ba1abc43c809d0ab604fc0a188ed028a23442a482f320ca264c2bd8098813b002c07d804101ca04fc07389a1028623b40a288d109ba05044b78005013a17e42ad8feb104a01ec03c86f513460a5435788750e8a174c4cc861b12fe025c587409d81f6002c02080e7028604fc07288ed028a234400281d11342152417981410cda19c402980cf010a00dc01c8601132a16847f386f50c7a190431f85f1013a03740638b20819f04fc0a288d10a92050c47680050a861c943a285d300eb10cc4cc405387c20f7c4cf85751325010600580fb0a920bcc0a2814101fe108403a867100a6010447288c9019e03541f083df129e15d44a240d5828a05044648927000a074406a8082819f05140a088c9124e00140e8824d027e244417985490ce2157409a82ed00a2044c02a8119129204144a786e1139e02e4420884320b61e04067818303fe04261098936820b14ec0a2854d028615d42ef8025079a2adc080c465064503560a281411192249c00281d1027e244428082f30a9219c42ae81350a86050c3309047108217744a78575004a2514554847f0a62135c219894a80830bcc2a4800b084219c42ae80750c5603ec0a2813f02820bb40a180e9118e23840808907049a07440028041123e15d42ef802512262b14563847f07be04143bf81830302042404187250e8a0354101906a8213055c09f814105ee0b9402881a70386242a082c141028a04fc46383df0286238423f853b0a9a19843d68083067a0144188839f079a245a020c13f0286050407d800b01d223840a288c7000a07441268891138e04d437083e1139e20dc420884310fa19843c0808503063fa47da872f0e2e010483680790d0610b2020d05b049a204406a84d909ae3f340a6804080a703ec00580ff05e6152421086710aba014c3dd8105138e051409f81350282239446488931222253c4a285010dc20f844e7847f000e21043d68811067e136426b8fde820b0bcc2a4800b084219c42ae80fb138e051409f81350282050c07488c71122238448f89130dc20f844e7847f000e210481c87ad067e00043e28101101613645954101801603ec09f814109fe13ec03c8bcd123503fe09f8141208a03a449040758016152417984210cd9014e005854905e60504029895108421f52029c00b01f61524179813f028203a449089b10fa9002e07d854905e605140a0800b129a233402981cf03a20754497892911b6165403a898d0faa15dc04cc10d0cdd01d6005805301f605044a68145119a075446d807503a224a40e5893505ae04fc48e814311ce0b94240809901a6029c05482351285026600580530c1a101c0a08145119a073c49780fb129a075446d859b12b213941ed82d505b604fc48e81350e861d145ce88090d5a142404c895a8137044c08d905501a501d60a08145119a0744494814311ce0bcc17b8003000e255c2bc819480a704fc0a0800b123a050c4738145119a253407d82f305da0bdc03a810900a2044c0298055126a256c0a7810505a6099c141893d0202263424080ff01a6000c00280071252255c0ca8213013615ca07fc141001601d40848051027e24740a288cd00a624d402a895b029e25340828283127a04044c680fb050a24bc2cc88db00f2045c08d80ff05521d043a3887d207206f42ee8561210d041609f814101f6002c03a810900a224740a288cd00a624d402a895b029e01e436d81170236044c4a682a90286239c2a482f3026a04740ce898d020a1ebc3d2887d0e8a1b14069862b08f619b430a895c833b120412887b2829f0bdc17285cb0381047608b8141001604fc48e8145119a0424029893501f6046c0288075129a0aa40a188e7112a271c179813505ee000c00280071252255c37d811d131a1b7c12887af0f4a21f4802814f037a067403c41bd82820bdc17286c50d8e18bc2d6894302c2070a08bc141001604fc07d8075129a22544e382ed0a86045a084c0750282002c4a680fb027e22544e382ed0a86042408bc6730d76) (ReplayFast.packedGroup 6 0x3a44708251028a231c36f8549026a153402684d9122a165c2d0891f0c02075414280b910d615742af888712261b1c36285b50c5a0d3c48b831d1235013607d800b000a039c0748053055613fc3418041027e050c0a088e10902224436f89c7026a013448987b510fa200c36386c50c5618b448d807507ea12bc03dc58b1f5101d609f81411122271c2a4853b08ce0c7448b85bb1f51014e0a08145027e231c1ed83e1122a165c48f404d800a0aac00584ff0d06010407d80e7027e050c0a080e911c209442408145118e1b7c179813505ca001c1ef87b50a6221f43a586c501a618ac31780a70472243a002c0410dbe002c07d8145027e04d40a088e50902094402985f90ab63fac03a80e509ba2344412807909fe001400383df01aa01ec40882d5039e21e435786010b321bd2002c00b027e050407d80530ab63fac03a80e5104a01e427f814511a2137402088e509021b7c09a80050d4e12b42548a411785001600580fb00ea039409f814100a6156c7f5882500f213fc0a288d109ba0104472825109021b7c4ca800500f6166c3008291006e413404b897f009a1554308899880f704fc0a288d1026a267c82483e10131001609f8993028a234424086df0a921534001800512de033c1aa407580a63fac07d800b11ca271c0a281411192224c03a800700f6136424e81ac80f7002c07d813f028224444e381451192239403a88930df6001c00280530ab63fac4128079056e14042fc804104a2120436f813500f601f442f8861102221ac1ed83e1128e253c2cd8597052501f6414825109021b7c4e381350cca15ac7ea882c80f705040a288c901f6002c4728075000e25140028927027e2444029855b1fd6209403c82b70a02010424086df026a07540e781cb00fa253c49589330f6a20442bc85990f4221e437a828f010901d609f814101f6014c2ad8feb104a01e400589110a02051446485f90082239412884810dbe04d403d807f129e01d416a81cf1256166c2cc8947159a1bd203ac141026a23940a288c9027e2444280807f129e0adc06e83db00ea1ff44a3407f83aa0f8406e407b81f6014c7f5800b093a2e1a029c04101f6002c472825109021b7c0a281350282014c28080e5119201ec4a781d507c201fc495808301ba136c26c86f50b42251a041c141001603ec02980e500fe24ac0a288c900f6253c280804111ca120436f8549026a15340018007128a020c37a85a1128e136481987f88107002c07d805301ca0504472814511920014493800300f6253c280804109021b7c179813505ee136c3fc855d032901fe07d800b00fe014c072814109ae17ec4a5407f828a050400580fb00a60394464807b129e0f840ea88930a020104472825109021b7c4e38135020a20b43fc87b50a622044493855d0f42411c03f82dd0516020c04289330b663ea2041c09b010502160a0800b01f60394449804111ca09444e382f305ee000c0c98b6f0df6055c49f8799015207bc112407f808203ec00588e5090205140a0805301ca232403d894f07c21b7c28081350a62411c3fc855d04a2041449381d502320acc1578083126624fc0018b6e80f705140a0800b01f6014c07288c90a020104472825109021b7c29d813f026a0b9408b807f124e01ec2988811208e21e4084892b039e02144a3859701fe1bd414986730cee1ee403c82b30daa171c4994109822e050417982ed0b321bd41478108810b05140a088c90a9215340e7803b010a000c00389450af20d5207fc1170282166c2cb82930d5a1bd203dc00b01f6014c072814100fe249c0a288c90082239412886df027e0f6c1ea83df128e25244a2859b0af224ac03d81cf00f20adc07f807480ff03ec00580e5022e05140a088c90a020104472825109021b7c29d813f026a0b9408283db07aa251c4a485970dea0454339867700fd04560728141028a232409a88e50a02045c08283db128e165c37a859b052600140e880750d5a045443a874501a5045e0a084db09b21bd42cb8946820b00140e880dd813614c4823808280eb05140a088c9026a14a41ed89470b36165c14986f510d621ec3564053808203ec00588e504a215240a2813f0282150c468891100a625bc002810501ba0f6c1f08995133e166c3008291006e013403a4105827e014c4b7814511a2010400580fb0a760b9408283db07c225944ca899f0dae1b542cb9058820b239409f814511a200140e881411222137412884810dbe04d4176854320c221ec4218531094a13f41a889970dea1aec346809d133e3f9c03d409d8ac2273a029c13f028a234407d81410a9a0bdc0299049039e072c30089790b3626541ed80dd013a171c2f44053801604fc0a0891109ba0514468804101f6239412884810dbe04d4029807909fe03544c980cf01fe03741ed83e107aa26544cf89970b36165c4b986010dea25e414886ad056a3ef206ec0fb001604fc0a0807901fe13fc48884dd0082239424086df0a9214ec179813505da150c1728143102221e41a886f50d76401c35085f5041a074c053823908d6037207fc2ed0a8619cc35d89a2819f04fc0a288d1026a15742bc80ce81ab001c1ef8099a0c214c2029c00b027e050448884dd028a234402080fb11ca094424086df026a014c04c855d013a033e3fc899e813b14ec17285df04b1026609f81411222)) (q (ReplayFast.packedGroup 6 0x3312134c04d00560d4c1a8833f009a00ac1a98cbd0aae051c134435d8992103a1a8c35119650d4e17f8c971946327c0a4858b0e52052419ec2ff00010896197830c83270134653814900560cf40c98cfb19fa33bc2c5822483270d4c662833f02920bfc2a881930f8616fa1a9c351067e0ada1a8cd0719d2155c680824d03f6334a19fc58b197d0cf60a482ff1946328464f858b05df21cc39442b5868a114c19142518ede054a112c2ff1f8e1544394881f0f861dc418682250c0e054c2b2855719f108961018c6a809b331c64c82510aa60ad402682d9044a0bbc0d68411083e0cf4205845d18b50cf62a9840b086a155c661830982e6070a166c0010fee20fa128ccc7056a3264015804d197a09446648ca7044e0b3422e8c78844f0bfc111855706121f14415884b061e0dcc66181730cb605747fe86030ee6175c3518fc3044d0c260a380008563051c17f8fc71f762b74654425184a233241588cc7086a0b362ab8323064e0c343df8815198605cc72c42b1886a32d41918327061a1f0440f82cd1516155c658425186120cf466382b10aae33e40b98c6b040602541288a8a8563051c0c9855707f61fb440782b119e231a41018fd6867b32d465783fb0fda203c2ab8cb1059a3f5a184ccf519fe051c15881928387088c0ae877912cd06b60e181ad19f9070e20b81c285df33ac20f8c6685bb0ed419242db83f6358216ccd0d083e31ca16bc32d061a40c45df42d5856233c2169d03706190b46186903106310ac60a382ff05620fea166c20318bd0ad6015804d19320abc15a4225844a32d215ac2b50aae32f465f82cd059e16346658105020627342488322859f051c17f85510f860aca166c45b19810b2e2758280856b06b42ab8ca7197e0ad46618173028e0bfc15b858d04b2332c18781050de21efa15bc1470d850ad60a382ff086a0fec3f68faf061e09640c942b39f7e0c32158c7ed1f5e096418742af98c2107c663429586920c8a149c7df06c909260fd8538840310c429e842e809b331c2ab802b0b5a329c64c82490099020e0b981fb02a5013665f8cc302e60cb4149824d010608f410082ad00990a4e196854b105e0c32148c2510c110a3e08b8728851b080c630426d8b1a332a134c2ff0aa21f0c106830c84b30d7481d4251903e1db2127c4a70b1a2072126c173065a1b62124c41f18c1090e21a82150cb2194a11ac41f18b9089620f8c5e84270a6c2d4420d865a330a0ffc44103ab09bc255881a83a7134400241d183f6073e13784ab0175070e20f8c6a837b1fdc5ab41ad882e1064638404d838e01320cec14b05dd01de0a5807683270c1454440158b1200520c8c2ff15e5060e0a5877c8303051c7e04161826e19d204cc1cf0131053e0a58000824304f45ba411d85fe3ed208dc1470df5046617f886680ff075403f41178602409a08ac30112d104261f09070820b17c45c741038be2240a07fc2cb0a3d03ee1658b5e81bb09843e340d5890e215a069c2bf0d2d033e440856c8173105c04ecbbf087e2a1a04dc497086a103a04bc3370619020e0a482ff065a05743bd8f910f2e1f0c40c88dd06b60c22040c5df0afd01fe1f080810e0641c203ec41b103901e6222831880eb08cc0b4405389de1aea026c1ab0f06066a020cce71a020e54678400b83b20b040b081ba800b14ec09f814105ca03ec005800501ce03a4026807900ea0104290852509fa245c029892305121ab443b9039020605040a2813f118e16b42e29071123d014e09f814101f6013403c800b000a03a40738145118e014c346859d0aaa24542cf8601009e00ec56c405385da150c029407585da150c339905700a7296435d4041827e050407d804d00f20104005800501ce050c07488e10902051446386df0a7604d41728075059a0a9c485809700a6248c356887910220f841ea891f122e171c83d86d480a7010436f80fb0016001407380e9027e050c0a088e1090201d4166804d00f20a9448782a71216025c03f878d05a20514463813505ee0b94029880b2072020c48a80990c02166448f882d013a01f204cc03b0335020e029813f0282165c041891e812f04fc0a082ed0a86136c26c84d71246245448c859d010b161435d40838282051409f88c705ee0b9404e85d900fb241c2d6812080eb04fc0a080fb009a01e4020800b000a039c0a180e911c212040a288c70dbe14ec1728075108601f43008285039e01fc29484db09b2248c48a8597123e17642d6859d0da901fe43d813f026a050429886ad00a6248a03ec141028a04fc463813500fa14c41ed83e1122a166c48f407d827e050403f4075808203ec005800501ce04fc0a1814101d223841288145118e1b7c09a807d0c0201d403fc4db09b2248c2d0891480eb03ec0a0813f00160014074813500821b7c0738145118e050c470825100fa18040268079090214ec1728075124616642cf891f105a16b453e86d480fb0a140e7886a80eb010407d800b000a039c09f8143028203a447082510902051446386df026a0a24356886b10f207540e78811123e18041ed859b1229013602080fb00160014073813f0286050407488e104a212040a288c70dbe04d434184ff0556013449184db05121ab443c887b102221ac1ed83e1039e245448f859b0c01013600282ab001613fc341804101f6039c09f81430282) (ReplayFast.packedGroup 6 0x38c2d740fb868e0c8a069c771034a28f40a940ad88962d04205408b88ba0e0203fccbf0b163312020c20d009a154c64c804100fe022c205838104c6123c06180c5045e00a4098408b851a29242ab82ff0aa6113c0158407026610cc3ba84f709ea022c2f485a9032e055465e876f1f861f0c40b830d065a33c42c58d0080ff0834020804d0aa601fc207840b070204cc131848f01860314119822f02620d7426380f30da60f1c2ea85cd203a03ea03fc04d041a01040538c99051a154c22f844f08b200ac03f8401026610cc1e385430eea13dc27a802907a610a409880a904fe06841d485a904ca084404985c702d2059410a816b02a61db47dd81eb197102a61148a2702cd01fe2ab8553081a01fc1e980a9200612e436983c50bc21732054c553081a01fc2ab8131130a02a406982110b9a12dc2f083c48153154c206807f142a142450382a9024e1d8c3b28b9d171a1fac05484d509de13c450e89390512038c08340a9940e28542a9840d0b5a155c16c83c50ce60f6c1e8838b0d1e0e9c5088a1d06ee0a243564041841a32642a9802b008202b4054840e838b3f6413b819f857605a2054c28d0aae154c2038483026610cc3ba84f709ea022c2f485a9032e05543b7876d0e623eec65c81ef04ca00a44a981c5042631e463080a5014632e40658f8b042a02a41d2898901ce0f7a045c19f009e16a404581e6815b01041068553015a103a1e9c1b702d20b142ea42638a6614d421941338a7e151421940ad809a0834020802b19320a342a98133090610cc299853f0a861dd427b84f508da0f1c056802904c608441acc6c90d31098e2148a4918f231841ac864d0d9e190c1d4827f04c609740b3426385fe0e94131816b0312054c08c876f1f861cc440b80a306b603345ec43a983420a8a1d2c9fb130602a447c4359885217542e681b70b2a0a8c027827f03ce08ac14cc18902cd084e502897f141624dc50180e506b23232099c20d0082154c20640938aa617342c88698808300ac026820d0aae32641468a4905fe154c1098093038a01040998381091612341d2829907ba0ea46758c6719da33a41e98ce487bb321462d8c87190631fc1e9c58b20790a6666783a918f504ce0e2828d07c101060e2828d0802143450a846d197a0104242832d1419024e146855307a6108c1c085450a6a122c247848d0052024a07dc5930b2a013a056c13301f60b1c2ea4093878e10a4275828d203210bc056826501a617542e681b70b26165413b8299009e024c0b581530eda3eec0f78cb8815b155c1ed86cd18f210b4056843107ba27fc4be80ab11e50f7611c82e904a6405c23383dd12da26044c585650626339a1eec0ab11c623fc47b83dd11e1119e5078987144226fc1ee893a886328244bf80ab11e910be289812c87a71004286807f08da14f42378485090e12245068a1b11f600a409d86df080228541e985ad0aa6254c16c89850ce6142421780d30d26287c2e68a1d0cbe164c4428a1109ca2042217c557140e31e405489fd07b61b3411c82e904a6405c4de893907bb15940718c8e87b7154c2e685910d35084e015820d19320a342a98213084613ac1c085450a6a123c24683c70c9e03ec1ed8c7907ba10b650b8983015623e21edc10307b510a62f181b10ba1108e2a9840a8843195c4e6864e80ff143c03f4213805608342ab8c99051a10041098407838a0f861ee8a1487bf3234648839519150f7665f8cbd072a3312109c44d0a1a100403f83dd04260f1425c84b70421084e1c585e10b9a2f1436782790342084a1eec44d0a1a100450383dd0a7e12e4278834f025a24e4506898501c6323c1968c8a87bb01fc1e285e1178a0f6e01484d280ff16b41e385e107d2286403f88d6815b02b44c380a911f90f161a78281178228345608aec875311146828cf51a120cb41ca82d2874b283c5108a1700820cb4675865b19d90e8612a80da815b02bc05688ea8703102c1c0840e87330b240e04383858e04ca146c28d18e207e466a438189d610ca1a9c44b068a0c8a1a8c7c5061d0cfe0a982e785ce1db216cc4d30a6a14344f542b38342067c13f420d809a083466082b3198d0b563e282cf8ee21e6c03d42b399320a342ab82b30f8a1dc43cd815302d6059c10a8f8b19710ace146830f061a0dcc1938323064210d415987ed07f50ace7e1880f02a60554304816b032e1a8c0b282b192e616a2113c1fb00f508366608cc7009a32640158cbd0aae089c1468c79041a0c3436c87c50f8205ac3cd8fb902ce08541198f8b18c62b8c66b422788822bac15b822705a908d67e18faf101e054c18685650c0d089e1968b1a83871b2432841938ede1e6403dc15302d63eb47c5404d85fe01340c9802b035a070c0a382271a0e01ec6794227883e08d4113841f028e104417f85531f8e3eec205845b08ba0b6462d8add18c509a61a18320844f107c113823598de162c6344227883e051c20882ff0aa631bc2a88797081610d46338ab518d1070e11a8ca4832700ac1a8833f198e064c015804d06a609a41a882b105fe051c3948771044e05cc0a981fb059e10d422d845d18f605cc0e18cc8844f064c015804d06a609a41a882b105fe051c2a887c30aae0c34193832308b61174682822719010ac60a382ff196a32b42c585510f860acc22d845d196e0ac463b4351809a))) (q (q (ReplayFast.packedGroup 6 0x3e2c3cd8744902316bc7c548099e06162477e48079cc6163473848039dde16347814767882e1d3e0a587668df33be42c48ef28c4b052c37c411d82960bfc08e8fe9030602be3a78fbb015d13de0f984f70c49084e20b82128fcf052c3f341d1882e07423ffc1f90832073a3fec43520ee0c9213dc4171039074e172854305da09ec0e947f98b1236fa04bc7c3012d1fc63f8858d0b1237423f8cdd50b1637623f5c1ef1f1609bc6df821d1d1d188633387a10c4213d421542e785ce148a3f3c2cf0e511ed608987b51fd11f5e77c85ed1de91f562f68d5c8f7710443dd47c7895609bc33bc1130cee3fa2162c2c50c9d1eee32c86248f73105420987b88f6b1cec05b47b39f8e21448374665882e19923d6cfb917051d4e23287528f4b17ac3d0c6670c491e36333864e8daf0f045bf42bf857e1b5a3c5c3c1037217423b2c6270c3e096c40347478e8e01d43b287c90a3a40323c1c6a30ef91e06193811e8eff09bc721477d83e6189a3bcc5571dc91dd63c9880f15151d9e17f83da8ecb1f243a3806f00e91d8e23288308ebb1dc43a246d5828e05cc36a475b8aa611943294753951e195a114c22905311d1e11984650202059c51180c68e8b1064326474385fe05247ef4741843a2a0a392c1a700c11be610e86f88e4707f40ce47218406107c1e9c37907a51c5e3b8879b044d1c3620f8fcc8e0f162c3944703883e028e06680a28deb156c76546f3866e2892378c58b1e191bb60bf85228dc3116c08245d985fe1762272c1470df6139236acf9f0eb10ec61df83b10501118623083bf06491b363b785228bb307e42ec46c78ab63bfa362c0951a951b0665383c11d111a3e20b814705fe07ec34746af89de133a299c53303e1191e32384e48d5b292400046ab88c21aa61de83248d4f162c2a846a58aa61b240498699077a0ebc359828085f3162417c46978ab63ba2349c1fb04691a3e11a86ea83c70bfc7ef40bf90620f040dc8a5f145e19e40f180be8cf320c41e081b914be28bc05f8019064102be07880af03e119de3a880f08ceb1fc421a8323064a0c9c1c888468ccb110c110886312cd19863fa88528cbf114407d464d8fee1f141094647883208ba322c21d1fa5190e1378eec8c7f3a1c2ac8e8a858b194c1628a328c670884837412f949204ba308c6f70c2118be20d83fc8c370e5c26e8fe08c2f095c33846158406358a309c7e5101517660a58729033a1dc42ec45698dc21b7c2b44611888220fa307c1390276027a15cc32d057118362ad8e3e8c07155c2ad8f068c03155c77845fd8ab6155c6be45fb9c76156471f43cf882e0f3a1b1c301029e0e5c3ef83628bd30c0481745dd865a3bc21e9c3d31f99176654a85228ba7105c20f8d528b9307e46a845c7883e08d22e2c55b1ea117061c88b3e8b7f136c0b987731f86148a2dec55b189516ee36486a089c3138432b45b5828e080c516434782960c041a345b385723f9457545af8e5a1e4a2d0c01d083a008a2cfc4191aa916762ad8d468b3307ec0c945858ab63b6a2bbc1fb03f235622b9c417142511ee0fd847a8ac309242afcfcb09b514e637e805c8a6703c4298c7530f3114be3cc81ee8a5b111411089048a57155c6fb45298aae3bea293cba70a4514963bd8f8c8a4707e40a9452183f2087428fc1710a132e9c0a9450182d63f1227ec4db1a4913de32c856c89d30c0437d44e782e6054a272c1f90325136e0b984da89c705a4129816483c7078c25144e18d7a170a26ec3010001136e10e815c898f087c07a447f888211fc15c44af8196028a251c16502d2094c0ca449d882e3562245c22120a11206119816688ff3f941ff447b8ede055223ac41903f20462217c203083610ba239c1fd014511a63cd886c88cf05fc5b3443194760252217c0a317920252216c32f139510a63b880948847106418642cd88820c041664407865e105c16c43e1865e106416c43df865e23721eec41707b712a481d43d395460c3a1e2c1471f4e27221d4c32f05a50e9e255858910390e9620c8d4e871705ac5174377882e10646ac435d8dda025a1a3c6f715d50b6618690310573110418c42b18c261a6a157c5330a7a11a2144c6d902320c9c1b982b106410a1e2879018845f1f0c3fa8213969e0c32106c45d064507b60b9817117b5079e3748606838b162c56141a1866e06820e1c26d197d06860bf86d8833f05ac0a94187865a0bfc0f641338aa6070a020c20f0081049e19786d880830abc020410784422b74073d04f12cd03963e78318815b0b8c17881870b79022e2a9864d0d421a6414d8fd8809b0ecc59d4047831a059a021c343003d01060268041041a154c64c828d008a022c1c0804308b6011c05682e903420a6c11c816902ce06fc0b586d902320c9c1b983210b9216a2056c0290389011e15c819e8087154c1068041009a00ac64c804501160a3402140458aa602b2021c0290aae154c1c0845b12a619ac0218045080213dc0238c888093196c03b4047808e012448680e71311012607489b2808f24dc50580e512fd01162068a071436261427880468087155c2a9838108b619ac014895308aa10cc2068a07143626142698043008a011e49c80e31926323c32d8c94808b00a42a98047202e0b7c17486b504721a6c2d481690b8e14aa021c0490b2a01140218a11143224e446b828709ce) (ReplayFast.packedGroup 6 0x52c4208f10840f0bfc0a7877882ef1ee477a417585fe0d740ba868906ba0ac40bac2ff015e09bc13284a9029605d474785f10e9e105c74581771f660dd474441778be22d140a58ca708c2210474486c110621b241908bc508a21a8434d83ef09de0a020bac2ff015e099c135826f095204740a5874107b61bbc7c481f30822106420b8f9107aa136c438817702ea081c3ce8b3520150f567858f070c0617c441c435d86ba3a0a14bc29704ed0d7608e8ef11c6e16fc6a84335823a0bfc19a835d015e09941378ee51dd63bb422182210cca20fc77487ef0d6217b446d43a58d621a6219ac33506ba38d417f80af04de3bb42f8811d1dca09940a5868f1dd20e94773870710b2156c35887710f3610443be807a874b17c41bac6c916110d760998ee0866b04cc08e814b05fe3b8425480af04d6099c7408ee516ba2d643a08871066a0f6c457824702ea0dd421e40af8952052c4578fb5015e3fa2099c13306ba0bfc0a7874510ae356a0e5c55b202104ce099835d074a0bfc0e5814f0c9a105c306810c874b0bfc0a78745093a19320e5c3a508fe072c2a382ff02961bac7e18fb51726104c20a814f0e8a044c3dc855f042a05a40b381a502d6176c02d815102a60f540fb81e90cee03ac2508b0b006e208a2afc14b1fd23eec2bb8f8a88ff1ee40178547198d0e9608e82ff029e1d146aa435d9c6a0474099802f1dca32f41d281cb82960bfc37787370dd63f0c7da8b93029e1f143fb811306ba3f7c1b983fd07f60c3424b843907ae0dc41c885db00ba06940e5816502d205ac10a852302a2054c058803b03ea1d5a099c1330f4204cc158c11d05fe215c7848e410b7e356a099c13305623882099c47f0562047417f8611005e157c099814b0dde3e4464c86451c7918467f782ff0562157e3bf862488ff38d4158c2ff08fe0ac40a787f71096154c0a582ff1fd23eec121855b1d1504ce017855302650ac63b3855e82670ed43648bc50baa07740dd82e105820aec59c82b10265157e17f86110c0511fe7f7811d05fe11fc2af8e8f05fe04743ff855f8abe3c2c308c17310e1157e10e826f0f8e07540f884350f2a23bc7c884db198511fe08e8eed04de3a0410e81f10abe3b9216cc3490b05047623f82ff023a215c16c8c0f07c2356a16cc61105b22b8423f82ff023a215c2208047042a075478b42d988fe0bfc08e885705b23c4c2038c0e85b311fc17f811d10ae1844053818d02ca011c2ab82c10472095c2c1832705b21064478447f8aae04747f788f303be23d4606832f1e2a12ac23f48f38c223fbc08e8441008e08540ea88f503be3c52308c611023a03a43d0c2ff0d13215c74640e985fe03a2308c2ff023a18442f58559068e10443d081f31fde1a22074c21d0882052c7f4818301d21892308c2ff023a052c30888f311ea3bd2479c8f311eb105c1a348f385fe3a2c220802f029608743da8cc6823b047417f885688d3155c47e411d88d2047447988f515c223e247ecb7f052a0d240c685150b06121c23548f591e6047423482ff15c200bc47a8cc891e711a408e82ff11e523ee0a582ff1e260f7477b48f985fe23de78b88611ded23d60a787c70e8a361a3e3c14b0f8d23ce0a7864d0e8a23c620b8d828fd71cdc3f783fe8ecf07ec17f874088d3047417f88571dd50476105811c83a30bfc234411d83a2047417f88610ece077c3f5874e90c3052c43047eb88323612234c17110e104760e884a906ae0bfc3b3811d112a1fac2088eed0ab209bc234411d9ede09bc08e474182961d023f5c14b07b51de63a28d508def0b3c32641d18dee0742121c41703f6181c1fd82431f151bde37b8fef0aba0bfc0a7864d082e180a37bc55d0ef23fba0e8c8f103a23be40ef8eed0dee105c78a46f782960bfc37b83b5172e0fea0e8c55703a10e9e20c84171ae907461d38f11074e38f408681d11e190e9e1d3841911e23572344c0a702963fa47dd87ea88d317ac3d0866703e61a8c0f784690d1123c613784ab02390e9e1d382ff1dda053c32648ef876e0c921d3c14b074d071617f81c491db1ac42d548eb8bbe15f2473c1fd10cd239606580c690db3e6c7c888dd10da056a471c6a311c3065c2d5435f8882052c3d8835f03050bbe17f82ee91b71a6c4268aee81d31cec07480b691b31b7c82548d7a09e18e246ac7a704e1028609c813b01411b7611881b502d11a1e36d86dd0d0d1c5e38b87f691a310fc1fd48cd9a16162c67b48c9860e0c4c1b048af8952060a3ffc7ff1a79227e0fe8d2e8ccf17ac333861e8f073eec43481ef0f061a2244aceed1127163477048919dda162477348879cd6162473248858b1a3e02440c58b0b1a3d0243ec4a906cd21ee28b86d090f312a43fb87df175a0d9a43bc58b1b7121d62c58ec890830bfc42048738b1a36fa437c5df0b011a2e234868a90db05ac7fb4867883e2a2a431c58b1df921862c687fc90bf16346ae48598952162c40e4857888608840a58fe903061cec7dd80b701d23e4a3d9c5890f65211e05f878b8bbe1e2a421c1fd1fad21062c587fc8f73105c38b864c866b052c17f88710c4a3f7c0c8818302ea05dc1358267066a10f621e87b890773fcc7ed48398d62189a41bc21f1fa520be7cf8fd2905b033405a47fd8aa21fd441f84a90ff9209674785891d11206e2c48c108c4317ac310481383f2)) (q (ReplayFast.packedGroup 6 0xbfc1b986ad0f8a2c445b9403d865a064201dcb53007600dc1b988388077150c2a68037071e00a436581cb16f900e65a986e9006f2d4c48682ed05ee00ec01a803d0072044c0d18036807300e40188b24807b246401c403b95b200ac01cc04f01fa0bfc11f8673121a152409a854300760de41bd837d155a2ca458283c5006e23b4356843317721fdc801841f17660fec7c78505087212ca01bc037007100ee57e823f10220f144768b7c806f051409f81410076245401b88d28077051409f8141007a00ec46340fd847e0f1447683c5009e03f41bc8b7d1073204457e40fd8a92150c219814502822c145dc883901fa107c48788ca91db156c476404f828a05040278ad8921312b433b48cf888623d201cc145027e05044ba89090072233a42bc32f04d51f6e08986bf11450a4e1c887da847f0bb41728279000a14ec2a1891b006208fc56c8857000a125c5a98b8716c60de42c6829292370bb41728279169a1b2c0028497121a2d4c5c38b2505fe09bc33b8919805e2ba248bc3270321244e3b8872892230c9c36c490f807624b2486c1231629242e2f88652920f07ec19f490586061b02481c70f0dd5240620c8b2691ff05c40a948fd886a23d247dc30111f6056a43ec39b0b1621f247dc6c10ef523e624b88f5860a23d2292c6c10a4923de7cd874e8247048c5a648f591060ffa266c1f91f99048e266812316b60c0409f8143018208545998ba503f223aa027c3c5009d216e42d879485cf07e417348f386020392478c17116cd049e20b812690cb21644e941d39fde074a266c86503961332432cafd16d604fc0a188f103fa03040618215086a21941fd87f70f3607c41328005092e060a478cb6b060a04fc0a180c1042a23ae42c8f8a91b70c141fe88838d5a1fda432c4191735218617f88598d821e62266c1d3006213320e9c53b03a5039635680e490af0bfc1818b9885271ab4149484186f2204241ccbb9160a20445cc47db8fb60d9a265c65b099520be4b3882390a21de240ec8dd0d5a1f3a3edc7db0f39133629d82ed0a860b9413c84cd00091aee24b87b0878b0bdc17681a3078a00a42aa86cb0a76150c2fa84cf0d750f1617b82ed0ab62d4c17f819705e60b945998b7d078a2bfa40cc39711b91b2e29d854309a61b2a408c2ff083e204240bca4913c9167e524859e862f292418b41c594920712177ca4905dd0cf6524833c8f6729243d9428f94920a3a3feca490ff9093e524824e8d87292436142b994920ae213dca4904f51ed652487b485632924158461b9492186a2f4ca490bd11d36524874c89bb292426e481194923f7a274ca4909d100065248000859b2924166407d949201f212cca4904b120165248fa88fff292453d47eb94923eca3e3ca4910391ec6524888285f3292417c4015949200521ddca4907751c76524871c8f432924432470994921c22377ca490ddd1bae52486ea8f3b29247da477d94923fa2394ca490e511de65248fc68ecf292440b475794923e5a2a8ca490aa11d3e52488188bb729242ed470b94921ec2075ca4901d51c1e5248b8a8cef292433b46fb865e06421acc5f106b11ba61b9819194920642365cbbd00091b0652486fa83c729240f146bb85da0b94002802904ed198e38586628cfb29243e287c10f861e6c40f855103de19f430446af8dd22a2a353c3230642145423542d1865a0b42350c09100491a3e2488b1e8d13123420541d982ce07640b441af830a06bc0b244898912123c2054685890a3e12333c5470ce10b0e24184f5050108fe014802b09a504b616180c50259081611f81e9040912ce3db88050965199625480ec813f027c5a58afb03f22cc204fc21516962bec09d81391022027a1eec42707b91846196826a8b3f0c1437d455f909a3e447cd843f043e2a6c5df41b7836e2a82263c43f098d1406280855f095212ac7a5455f9eaa12b47a445019c2a382c2538e08893b12746f48de5094e378a24ecff9095a12ac731447f94d20f32230c4430fd602da228c4511d3a3a8c20d8d4088a311445e58d4288a3107c20c8eae887b0a0c12387ae882b1c3c0b88ba100250f762f7840c83bb0b040ee827e87b70ef436541878aae23aa0a3c147030d0f562ab85df0b4e168c15084f50d750c5e199831682f705ec0a9436586f20d921bac4a70b1a1a1219ac26f1d1d0746287828082933b640d38e7e823b052441740f585fe03d4057887102e6052a07ac157023a07440578441043a0bfc0a480f5204e1f3c18c8031064e21c4542850117e503d6197817101e9010601a804085730c0c38342b186061a9a000c3030001060e182818284d70c0481f41618db60582133c5590ccd02062ab8080840f00c46f5411d823a0746057814b8062377a08ec1d1023904ce074833e823b02bc018802f1bd6052c17f86ef1f2202bc6f88c891bee2fcc3228b7f076a37e2074c1f91a9d02be057814b026602bc074811d1c76081c3fb859f15d5081e3b8879b00f605d60fc8d5481d302bc0a580e902670ae419e87ce81d3047405780e91d0d02be0998335015e05d40e582ff10ae23ea0bac0af02ea081c17f8861023a052c47b82670886088405f87b5199502be0ba820705fe02bc13282b10be203840a583f5108209ac1aec6c90d56401c357869a85630bfc430814b0a8e0f7478a426b8a8e3c343dc8e3c84cf) (ReplayFast.packedGroup 6 0xe0e1968900853b05cc284409f8206151c2aa809f020904ee182876682731adc30f829d0c4503ce2f683a4809b11942f9804d0fe503b6180855081ab206c60540b1865a01e204fc5570aa6035434489cc80df154c032c32d123a2a6202ec087007e2d640508b69027604e409e85392046408402e87f3081610245c085ef05fa2dec03786a503c20ad42498b710186196c47488c501e60194096406f81422da401f8b59010e408402e827f170a102424b9023072204e409b84b509722d84591858d06ce29b4076405d8a720c9c5a88019157604ec09e8411124901365a08a932042408c1408f9505ba23bc02684b505950066043803f16b20c94043809f00322d4406482ff027a04dc1c8806b1285006601f8b59013e021c09d813d026e2c4c02e8b4306460c940b381690032006c461851d00de0e0a02ec3b715ce2d2c043803f16b204ec09e8137043a02c439c8b93064a0e4402e43b7807e2d640438325007e2d64043883116ee0edc5b0858b0c1e08745a5460f96a20bfc09d813701621cec3bc4539807e2d641918087807e2d640508b6908ba2c4c21a813b026e02cc39a872d15f62cc430781f9169500fe38a803f0a722b9a01fc71915762374193803f15ae0c04043816b16621b0457d86cd169523764a28f9b11ba1c5638a8b61007e2b5c1cb802715cd251618086ee862b0cbc7d2831506ce10d424b830d0e371044204471996a20c0409d813d065e251238ac03f00562b5a075c44f01b2031201fcb51060204e409e80eb15ce1bac38a803f06f200bc5b040eb81d62d4429c8391128e104438d8b6101422da409c813d08021c641b840eb86022d4438d8b6112922c8c0508b6913ea2e140758b4a8a730c0409e81370a7125265a8871b00622d8238cc373007e1c64187494796a21c6c5b0830100622c8c5a580a116d203ac3de8b848e3704e409e813706f20e5c01f871b00b92516481800e81d704e409b826f01d5250e29c8ae68ccb04e409b8664858716341614941818a1f4c32940a181422d421d7c3bd075d2496538800e81432bec050872f060a1df2050c419014117fe21f892506361d842ff8fd0927f119416e493d8442044c4b380b70e7f1cfc42a46cf8d9e08c451c454d865a153249dc233020924e61968bbe8313088c0c440e586020cb407249378b16278a230c22108c124d603985398a721bba499c111086a0322497c45b125b103c495c40b064a408428784eb16820782494c5890aa1249e248866c91070c14377477583f201ea34ac88307f516be25488da85d707f43ba8d6081473e2c2d780a285bf0c0c44141bb85be0bac0dd4115822a25ac7c944bb822611047fa43f189761a540f083ef0b990d3e011801d07e20d3a491c173043e1422265c337099524862e8890d0b99132e10f84ca923f079c187491d886a3e74186491b8b1a3c5207dc45301f524661c88954922f3e844b341438aa6117c0a187f2922b1174022c553008a103a11fc325204208fa129c1e504a6074a487c6c90b9d1a0e36d82830d062ed21e6c545090e0c8c1e641c185be0bac0e0467f8a1e0f2a2a7c54f0cfe344a486c2c90da5169e2d190150b4d23de256858d0f61234e10f852691970ed41b88555070e0e142c9832506420f6c24281e085370a6c0e9457983ca15e453347d18aea274213ec5130261048609087d104f9231e1f581e090df1254130866c8d23115408585130185014e7f3869100a5217625383ba9073177c2e64727963a0d4c0f084550d51122e2458f928e3f21743bc46cb8aae21ba352c49107ca078233fc2211a9119c609480c08ba737046cd81fb1bb516ee0fc821f17d915c60b98be2840b0a0c102454f843a087c68f454d91ee237220ac32f082915261968f08875f0ebc0f0454386062012096c12d026114ee5328e551cda107c69b442b88fe10ac77f45058406352a247cebf1dbe09bc6f7447f8ba63b5421cc41b1a9910ae1bb8eda878b35d40fc8f2687630ec40fc82031e6d0ec66be81fb1acd0e3e6b681fb1b090da617181a285fb143c192411f81860324247811e85ef04a40614281a0463e5422e8281056a143c1439021097207820c4cf8d0f9a02da0c2c1850312074a179c5f10b750a1e2058287081d0bb62fa8fe685cb0d2401042c3894e1ec2002c0050585077600281dc8597001423f42c1800a0ec2159c0050d490a4e00282b2801300140044281800a1c9a13fc0050e3d097e002854e84ab001417e423f800a407a0f0c0050501074e002827e83a317cc22d840f08b617cc022c005064a143c810840b008a0b2a0a2c619091a0374338822d0189050e11981670ca615c412f8619091a19c20a0c00507660ed414084f50b4616ac0f08a66827f1634253867e826b0014275842b08b640840e883248247030c08fc25501bd03f62c587b080e30b04038404f8d821e647c9403b88b63e6201cc303052500de48b8320800b00ec018804f007200ec01b82ed05ca09dc1908369000900e601c8b5a809f2d4c01b8373122d00e65a982ff028a050c35687c500722ec45a9811f006d00e6592804f01fa077c2a4890d16a60bfc3608799024614ec179813f02820b942368039065e2b2c2228239157e08847c9898f01c6250207ec90d16a60bfc360879901fa00e41978acb158e2ae456e8abe81fb013c2ab8fe70be6074a027c03716a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa241ed803105ba143402584d1027214fc1da8321090a194c1aa801d005e24fc07b81b7030a059409880a881ef38e477d842b1dfe3c046a984291d090076025803105120f6c16e850d09a214fc1da8321090a194c1aa813909de13c400e8211041e0a8a06dcf031b6a33046fa8ec504de19da00ec13905120f6c02582dd076a0c84193802f032e00742aa85950ba217340dd80f7047a059a00ec04b05120f6c16e819705d204e401583b50642121419385f7127e192406d85d5003a08f60b58e39085608f209cc04b00620a241ed82dd0a1a134427784eb076a0c84242836d0056156c2d185ab0bc6068c2ba813887b70fac1da83250642112c1ed838487d70ed401bc37106e600da1edc53700960ed41f785d10b9a0c9422d890c870f115422582ba870b12fc46a42899daa012c1da832105ba121422d845505760dc425a828903c10aee1c3838503c10a261f7892084ef10640f1404b8ca6012a0c1c84d102a196c4f785670d7a175c2e6404b8096154c1da832105ba10d419388cb092e13143e8818280970ed419082dd090a10d40158031005e155408783f106e20fac1c383f903c20d541ed87e50a2e178c2cb859b0d3a0aec13b82e9009616840b587d10c523b5471c8ec51aa607e414443f1876a0c8416e848509860fc2054c1b10152074a346c14f1d890fe6190832508c6231a0c1c18305fe0c343e287c11f72053c1fc8ec483073afc0c18ed48ca70ed42ab87a31072177c329875b121a155434685a3070a0e1c190834503c11d6e1da88390aae0b7432485548ca70ed42a783248b7b10fc419456d8ade298a210c5530841079e10181e7139505f632d817d0ad916c62c68728883b3e8c482877a846b20742d88a9683b7154c3cb87c3123a0c62031c063187905f62a98829104e1f0c4288917061905ee2c682b680c730fc03185bc81bb0e5c39a4063985e155c62381fb01ba018c54e87950f26213411a85c70822105c6138553081610d44b38c2503a230a2031c557188e30bc0bd817302d607ec10a816700c6171c60f406381ba155c6238c2f02f605cc0b5821502ce30dc2a987930fda018c1108c3b03a230e438a88490485018e06e8557188e30bc0bd817302d6059c61b8c2b122a30e4031821282f730bc0fd81530e0e1dba06ecc2f03f6155c623832d00c60bd41d2830d082205f40bd821501ba05cc60f417b83f6154c54e833f0f2a05cc7cd817b187105f66178557188e0cb4031830d08220e9417a855302fa076c21a840b184d076e42d8a9c82fb30bc2ab8c47065a018c186841105ea07ec10a8a9101bb054c3b58f9b102a15b432c865b01ba154c329840b18ad05ee20580dd886a2a62031cc2f03f6155c62387c50f861dc43cd815302aa05ec4e98a9d02e605f414282a5033640040c98ad515a6402a011ca4b01ba1d6a00ec023003a018c0ed841c929316346214777887e03b43fa8b828313044c0c44663834e19143bb89ec8127027c3648bc5089a024c2f0825e8c0f0cbc17a42458c0e0a941228662928f0e5c4a2c32f0af51d7e1fb83608ebb1d7429143ed8576070413b429b85760a6a047c3ed011d189e2ad86270b5610444d2473b8aae1d7a292c18502c901661808059016e1cec3be40598602045c3e7831b00b21492411c65b104618da481c1fd1c7d0ee61dc81e08027240c00949098b1a201212ec25d153d0b8e0b484e309460b8c11c48d78cb6110c11088d715b91b8e43c826f0dc5139618184e488c3044c23044bd82e62422159c4bd05652426484852292871ff476c4925897a0782485ca5f145e08540b582e68c5f244c2914431886218ba3fec3050b161ff2484c11b0edd23a618186c105610d762a9835c89c3085427048dd843e05cc83f8a9c8a3f087c28f4001800221e20a4c1491975235625a81e08fa3072c215466783f62072067c33302f22054067457585d21f442ba8666918b14544e140878d2a021c19248c384660322457c5e10b4520760bf81528e6b0c0440e46218ab21882248c5f90e690f3624883cc85d7106c175485d8b1a217241dc3031211206e18188ae8273156c09c478d8bd61e32342c3e50d091e962ac87a4901f0f0419040a181422da200cc01915751a5601f8b5880bb0174589425986060962147c301051d182e2aa860b0b4518a61828694803f00bc00f802b20350ce618384df0c520ce23f2c5150a2e175239cc0c108d9153e28a85170b990c262a78d6b1ace34c468b83091a7d048623b81208e6b147420d841f1e311cce0fd81268cab1ad434d46239be210fc6fa461f91aa1eba289c3050b3e279a15ec039064903e628982bd01f204c215fc517057d144634f85110d3515c62b8861f1a5d143e276850f1ff5172e4f889d28af70bfc40e42c789521faa118c1010f9211941198075090203242bd82c70caa172c311422b846208ac0e9468b8d163e4a38cc4c506e11a9622d83b30d4a0c8a38ac7c30fea084a384c4ab10762d5a366c2ff065e0e5440e468986f21c2231ac42d17220252311c7c908ca242c5198654862f0c0418b461f82e205fc6a2460f9b3236440fe8d108ae32fa42b88be0892b1254130866e85f7137c23b880b0fca0bea302c17102e6302229cc1fb0ece203c302451d9aca35a420b8d5e887b1b6c1558635087910a61018a8b02e610a442543b78e66212a1d2c32d1395) (ReplayFast.packedGroup 6 0x137e26f84ed1bd513be4b38435008913b60e58ddf1bf637b446e8df689bf37f45708ddf1bd6001c42c84de89d70de40f144df9bf60b6c6f644d582e211ba062c0c114e60312269c0070e521d9c0d18771101a104427b815289a30634261c3490d9512d60a881970e75094620b81fb045e0942252c00702ca059c0d2821505f229443d9448d887e29d2242c6cb0d1e02021f9c16b02ca059c0d2821507e511f62218223105a1f347d14479962e3962237c0070a8111ae19780b8828717cc0a18554888f001c3f34409800e0672202ce591fc6054a1f8c5ef0eca10340e583f088073e6c7c883191776057208ec007023910062f7892b02150b0616083208147107c05140d3800e162417c80d30e510fc627784d287df17cc49743eb88220f6e24b838887b308cc02343d1830e20e432c8844879b001c48443c9886a104416843b9896e0f72134c1e1075e09a21dac6c90206123406443a394a223d21c4c45d08110db6334834d0af90c7610f8cc8860b087c10e8dd286070e5434442ff800e1c12160c44b05810b1628d86d0854707e4691428985a23b1a0d1c007071104b609680c28283001c402413786860782092ce391b1e3e5471a400786060bfc0038ed281ef0f2c33f81848193193c30b86568157065417081be810b11940644007860a0bfc0038ed4806f16ac15185a8800f00bc01b800713e900de055830505fe03dc144812509ea00dc0e08084806f00c401b41258062049401bc03705fe123c1ed412581ee001c192800701560c1417f80f705120c741d581c1064601145a081410b56168c01585e7034502ae07b836d00621ef417f848f0f7a0e8c25f830505fe03dc14484b507560e1422581250da200c4017844b08de00dc18e8305042222ac45288a9115a22d426f900d0a061b6c44b8353079a0c8c09b89731166124c162862d111a0f6405584468747001c204437f86e20eb41dc43018d46168a151c55712e504e613781ee811f00bc1e48cbc806f0bfc1808ed10546023c2d682ff006e00bc0a44037806e023c2d681a502ca001c2bc8322806f0a8c04780370b6e03dc09c8007008a043c01882c585fe0b1201bc3a301ee0a8c04785ad034a0bfc017836d029204e41d981690bea00c401b848f06fd0e8e07b8007125a04e21bfc2111169023e18182ff011e3b4a1b6c0070649023e04782ff1db1048e09180c8867313b42798408863b0c0c17f8ed306d6001c19280f685bb1afc34542c5891e084445840db81b63b020c2c40f081217bc13141258be61a9416241218bde049206dc6431be102d611080e6811f0bfc180801d1da101560b988d2800f001c04781cb00a9023e00380f70546007406d8517057604e422d87190bea13143de82bf0756001434f405581b603dc15182ff060a015415d84551da9015602a82a3047a001c07b82010e3217d426283ab000a1a6202ac2a3000e0bfc18287bd1da9001e06d80f7054600c400e80070272117422a845b057621ec0178953016a0dc4200838507a204842ad80550aba19ac04781848243036c15180f70272115415d80b506e210142aa408f8aba0bfc3358121011e371c0898cdc811f0bfc76e82ff0d7e0b740478dc882430c0c17f83011132228c450889b113a1b6c283847909be0dfc3f087e30fd21edc1d186bf173d02d606d80f7054600c409c845508ba0aec0178953003a116c43d80070aba0bfc1d5831d06de078426a83dd0cd601540c280b51ec2371c66e81211ebd061617f8f671eca373467181218cb6044c45040b585fe02d435f8edc816b0c0c17f88b9114622dc45e88c107ae04dc25286df08fa0ed202ac2ff1c263854707836d1c21001e09c8a4301ee0a8c00e82ff067218ac02a887b016a0fbc1f580cb054600ac07b80db08aa0aec0178371063a0eac80d845d0062254c17f83010806123c1088185114e22ac45a88a91112142c36d800702410fbe05a82ff080a0fae7f38ed6816b0ce431582ff060a02d219cc0f705fe0c1419c845b1da90ce615180f7005e0bfc1828f531eb6338422e80311b96254c7f38e130806044c0c2405585fe0c143158055016b3d342ab85f70aa9015602a80f705460074315887b05fe117458c8dc51b9a37246e386bf005e00c41f589531fce197419c405581ee0a8c00e862b10f60bfc21a80a7005e00c44a9808f00aa02d411083eb1e461afc78e43eb911e21bc4604055814e015436f865d07d5023e17f8e111ebe3d943ed8cde80ab03dc151801d0c5621ec06d82ff060a3d3c7aa8f4d08d61afc1d98519047a228c017802b16fe22ec0478cd900aa222a1f5c0a701ee0a8c00e862b10f60bfc017803112a60ce47f38f571eba336c3ed8e0c86730a8c06d80f708aa0aec01882ff0602100c2028371063a06142478211026e229c45588b511520f5c285833887b7084445243b58c260dfa1b6c6bf05b90d562ab85e515490b762ae865b0cd62302151c30305fe3b4a11ec50d0a2a0dc20c2c2ff0f7a0844247889681cf039c54040b5816a1cfc31c40db81b603da09cc30505fe3b5207bc2ff06023b4206dc2ff060a112c76a40a98bea078412f8459081d012e1378d5c803b0ed400e804b05ba0c8419380a90dd20dc2025c01d00963b7c0188def095623f416e40a9886a23e201bc64b14f1007614483b5006e0a241ed804b0062125c17f802f01b6)) (q (ReplayFast.packedGroup 6 0x7ec3ad438d8c861f3c3528faf065a3e940a0406f80de37ba1c5c3a30f610b0e1c683f883d707ec0cfc11b03250676161855107221fd42cd832481b70de43d0406f80de37cc2d48d2280df01bc6fa407989be1e62037c07900de37cc29b8ddf1bda1704691407980f2036c6f741478e162c0c3d84101865a0adc39a835b0321036e0588df300de377c06d8fef0a8e17cc0a38101013e024c21a83910e15051e2a8857d065a076a06dc3ef1be102c62f98fe680f337d46fe8def033e0e2c6ef819d1be614dc3298fbb0aa21e5c6fb81470162036c19680791b11036e6c680db1f25051e6f9806f0a6e194c7dd865d0ee237dc6f681470aa617bc6fd865b03f614e431c81530d46065c0b585ab02ce0dcc10a85e901b607aa0a3cdf30a6e194c7dd8df7028e14ba2dbc65d0ee2194c7dd8226828f37cc29b83f10822051c69485b181b62eaa1f8c55b081611641f8419d871637cc6ef85370ca63eec2d885b7033917060fc84468b6f17bc6c48ded15ba37ea2d8c5370aa21f0c276820d0bde0c9c6fd89cb1a45010e046804287170e2c6fe459783f61cfa2cac1fb0a1724140c9438b9bde072c0cf806f1be6142c2ca81011bbe37dc6f88dfb1bda0cb40fd80dd080a0e2c64440b19c0602c46c54595839614bc6ef457d8cba1dc43298fbb1c3a089c702452f8cba1dc43298fbb1bf6089c6f6450b8bea072c6ef8dfb0a1615b46f6419f833e37d2278c391064e0f420cfcdef033e13c46ef806f0a5e37f22b6c1fb06e914be6f98dff0a6e37c407680070c921e5c3b8872b1bda14bc6fc8a431bf607ec0a9816b090a059a297c3950e920f7c0d289f317e5067e0cf8df487f30ebc1fc419f833e37f216cc18d05b113ce7c9811b0f31067e6ef806f09e237cc297819f1bf637e46f681fb0e4e13cc1ba8d88833f14dc32e87711bfe37ec6f684a503f6067a297cdf30bde067629b850b033a08846f6450193be192227ec58b0d8513ce57285df0aae2bc40db845d03a60ce435c85a286eb088439f42a390c23e4a0f0c1e106820b02145c4df0edd099e117855080df01bc6f5422d8816186408142059f223e6c364815d02b608540d281050b82175208cc4df0a5d01f620887f280df0a8c6f9806f0eca01f4102828b1be6099c1ba822d0232163432e811709e504660b98e071c3e386c20b81fb0ada04621bac3750ee50816037807d1be60814145cde11c2a3834700858d02e616c2102c2a30eca01bc03e8df30b2a37fc2c684a70276194c7e18fb91f1e37dc0b984e702a240b421a828b02e616342a88fb706ca19247c885eb0bf2152c23781c7042a066c32b87870d7a1e7c102871e86eb129c2c686490ca63e447dc8f8f06ea34ac27e8d0e86eb1f241c882c284cf0fd46f98de9093a15f46f3407d80de1d941fa82a31be60dd42808e150b1a099c03e8e1084cf099c70a407d80fa349a1bac06f0eca0a8c6f983750ee637cc253858d0b2d0dd62db82678b1a154432587f5146e093c8168411086a099c3c686a30d7a0dd205dc1fb082e02ea3b9c5071c3d1d963b28dee8ed707e47c547699f5e193a3b2c06f0546377c3b287691bea37cc29b85f300d208242798df7065a076c2a8476987de37d23b3c4df0ef51d96151855700d237d2314c6430f8901be0378dee8b6318bc693406f8c5201ba2b6c32d0ada0d6c169456d828e13ca116c5071c3904062c58df8804711940808023020608b42b64007800e16c2346c0070d191536003854c8027001c00944bd800e12f23adc00716cd1d5e00388228c5f001c3174467800e119a024c00700911d3e003882e8a73001c29c474d800e24a23a0c0071269013e003804e8e3f001c38f473f800e23aa394c00710c919f6003867c8e47001c40b4677800e19da1afc00706bd1c7600387408e0b001c3d94625800e189236ac0070da91bbe00387b48dd7001c39146db800e1d322dac0070b69053e003814e8da3001c4384077800e01da17cc00705f1005600380148d83001c38e411b800e046a356c0070ddd1a9600386ea8d1f001c3ce468b800e1df232ec0070e51194e00387788c9f001c3b3464b800e1d5a2a8c0070aa11926003874e8c87001c35645db800e176a31cc0070ed118de00387fa8c5b001c7e746299be60bbc309c417039637ea2c8c3790e8501be6fa8def054613c46ef86130be215542a386290d92027c226809307ce243c0d28df700de152a1f3c59107ce097c34c40938be2024a279c007122613ca314c6291be501be3bd87730f2e1f0c7e1806f09e518a64748df88adf1194080856f0205185e295810e8c270a8c2fbc5f1125d179e21f88f48bcb001c478418f8d96063c0c34403909a100a2dbcd2d0b53106417745a18f4629fc83a459b886a40b22cbc27b1bf516561fa8df3093a001c6f4858d0ef23ee47c78d208afb163413d42a3854637f22bcc1970aeb1b2c3c0873a898705ac261453f834a14fa26fc0070d810a8e26f82a31bd5060600381808acf3e340ae8541834a05ac29fd07501021af432c8636854737cc6ef82a3033a14de2c68dfe8547087c6f6419d800e37b4151819c8a331174200450b8a1637d21ddc37907763ec42b1450b89da3622283c41705dd100e7f8840285830b0419142ef85de09640f144f7882e2082279ce171c32020c70144f185da37d226fc4df1bf913b622e892b1f29) (ReplayFast.packedGroup 6 0x12a443e82e5086a0d8412c83071dba072c3d98083040a04140b98215153a3d62041cf5701063d7a3d9cf1d0d723c6a16dc03f05b61ab436a8ef30ee71ecc10242db8ce6028477b82db1d85199601f87590d161d4426e87df0f9e090c3ff83970b7a0374254887d0cca0b9421d836104b20c1c1eb83731dba2d5476c82fb0bbe155c01a85a7121d0dde429877b06ed185e10a893285b713a442987990ef610fc2f384a10c2d090e26e87f709d221243cc8ec303963bd416d85f104863b4a172c4a90c3502365bf829505ca145404683ca8eb31dcc3ac8ec51df605cc3ad87e583f6072c77f47598aae2b847f787588fc707ec2f28c008f9b1a2c7dc86a51f5e3b4c57082131de91dce01f87730f9a1f863e885ae8f9b167c3b78ef11d86139c0fd87b783963bd23b9c7b70aae3fbc570868b1f72167c3cc877b0f9a20fc21a82950fb61dcc0b88fab1dba0f3c78947db9d960f3c75f47cd8b3e1e6416dcec31dee0b6c77a47b78d163ee47708ed1079e1ed60e58ee88f6705cc778475989be1e643ac47a1886a3efc72c479f82e63eaa36ac6d51de1185e10f88371f563f246b0863b02da10f2092c58b056d00fe0178125007e052a092c125007e185c3138e328a5708743774125807e38d430b85f5098a00fc295840f20e6326409284350f0f0a2c7204617807e14ac71c417980e60ccc0bc82d195ea1a9201fc02f00620b4401f8dee85a300c401f852b05a2185c01f879f1b1218e43c08c888c2f00c43c3803f0a560b466fa84c50bea103c206843508220b4430b4787806214ac01f8df50f0e37c23cfc03f1bd91e1e26285f51f291d964fa8719089e116415d46399be200746fc4613882e078a295c52b0c72052a295c02f00621d9431c8def0c861f143fb861311a20c346fe832d0a551e0610e811c8ecb1d9431c8031191237c426f801d0ef637e441b86d51bfa14ae2958fee8ecb18e40188dec8c730fd40178639007e045c3fb8e330f023f9c57085f10a76234472046398eca1e1c057803f0f3a038431c479d9c6a007471e4639993238d46c7811d042a087c72085f10c711e1e01f8e308f0338ec19e832d0f8a0c343bec1cb0a751d96719803f805600fa063c111018d1bfe0fc82ad843e1cfa0d6c1570ae235fc1028d7a8333072c625403f805e00fa0a4c4bd1a9900fe3b2803f1972330c25e8c60807f1d940d681490ce60d5c01f8ebf187e2d5476b84df0daa05cc3b7872302a223ec0a082ad042e071c0cc858f0dfd1de61028edc8ecb06b43b24773981e0b6c60647659d7e137c3cc8fe70be217b476e82db1db506b63b281ad02921de431387728ef3189c7628f011df6087c0b987228ee7330477d81730d5a1b541028efc8ecb06b40a487651fde157431385288ecb06b40a484e90f322b8431387599d8a3c0416d8efe8c4f27d43de843508221c2c0f1839106e61c622a4cec51e0220dc77e445387221c620d6c149035a114c2a485f10b3e1dbc66181730c4e139a2a4c1170f9e332449c8cc288a7114c2f881ad0292045c3e287f70b3e21243cc86ad0396152412185731d8d152678385490d7305cc10245499e0e1b547864453835a052408b86ad0f8a1fdc0a48453082e072c7838ecb0abe3c4a229c8d10a920c320d6c149022e1fdc2cf88490f3206b457084530be2159e65c8243198d114e570859f0f32332465c82db198d0dde10f8566835b2b847f385f107ea05240d686b906e60c763e881e2835b1ab437e81170f8a1fdc2cf87990ef606b420b89d905ea23441fe83131d9a3c3c4e981a7161906b67868f13106e3b2a0c4c45301b204b20a4c1ad005e00740a4818918023b643958cba831306240d6802f02921a2c7dc8643003a0c740e58c0d198e1cac786431d8f8a084a0a4c189035a0ddc017801d0b3e1dec2a581730c861f143458fb90eb6055c18e81490be2084c31386d503963c32313c62705190dde1bb8ed70c861f143458fb9042611fe0e58f0686ef0a54570868b1f7210d41fa83771db611fc1fd4377886a0ddc1fd431d8b3e1dec0ae8759063a32e2313c59f0c861d6c3b787c503e605440cb86b10c4d1d660b986d50b3e3c3c764877b1f551d4e6aa8d570daa31821a8c1fb0bc906b60d68ec11dca12f46a741ad805606b457081891dce1ae41b98ed11d823ba420b814f06a11ae62ef85570b4e41e20d6c02f041606b21c3cdcf0daa31f2125c38713e906b67608cbd0e923baa0c4c24b03121ae43a981ac8e93087c08e41ad805e3fbc570802b0e921d6467e8cff183607ec10f8a9d0f321cc466c8c6b035a3f323acc4df0ef620dc62b8f7b1ea635e42dac41f0b691d4e2ab81888e93314479884910b6a359235cc2ed0313092c0c4802f0d723302395c1710ece1d6235cc1a71df61d9c2a546398ea602120c4c4c5005e27d421a863907f241cc0c48cc318f232e432bc1730da106260d386d51b6e06247844639805e32f436a8ee48497092c2cbcee3003a3bf22c9c21f0b2d092e176824b003a3bf4017801d098a0fe44fa9073086a33147878db90517088c377424b8b263b8c087828b02e6054c12586968b2718e4772454f8576164c2a74639803a3c1230cc2850c3d166e2c5859a80fb01f412645e982e6234c69140cf819e1ab22cdc395028d15f612e81948a730a6451c4537844218da297cfed01d90fe62fa84ec8747))) (q (q (ReplayFast.packedGroup 6 0xfc037806102c22b8413d8ed11db61b5c3f1427b895209ec4188435103509ee77481fb082e25dc2ab85df0dce0dcc180416195c205844a18ed082c305840928c0b06a23c320b0c4a90762162c13d81611dd10ec6786802712ee0de46244243807e090c1d843d783f6172a1d8c03f07610f26321864c87631f34770438788321f1a183c02718590b7e0f9891084fb105c2d741ad807e01bc6a581451d7e12a416f8f8e814b1f0c112406184fa02941838cbb007e018403781ad070e33046618f990792400a1c3c2ef082e072c66341ad835a00fc030806f070e32f46608cc30bea13240b986d11f2a31e21c3c03f00c201bc01481ad1832330c1bc817308ea3182183c0a504fa32ec18382ed19810c1e2d48c60814b029413ec03f00c201bc014827c82df07e420c83290ede1e64291815502de05b41834381807e3542194c7c30fea0c3c18683fb06520ff2183cf8b03de086c30c42e596ca1ea213ec1ad04fa0c1c25e803f00c201bc1c38ed707020b921c3c1ad007e0184172803f00c201bc13e81ad03f20c1c1c082ad04163b721c0c37903c6104480187d0860f06b413e803f03f2137c183876f09ce3bc2194c4fb09b211c41eb84b2860f15743008fef0acd0bee1cb82ef0c8603743ff87df060e1d7a172cc3f18860b9462381730eb607ec0cc42e585ca0bb462242e595ae2b6c33983f5070231043ff80dd05de10ec19482fb05c90e0632187c50fee2b841098c4a829b05cc0a683618e3a36da172c0a108ee190c3ef83970ffe0ca41b084fb07ee135c2588b6d146909f6610803f1aa206b401f806100de09f41c38d4f07620b9401d8380870f1ffc21a8f99070335346a983638fa20bba13ec6430f8a35341bc8ae105da10ac18741ad997205140d6803f00c201bc0a38ec706c63b1401d827c86c73b1476690030822072c76584291a9509f675f85491d81098e2c5839b0d7507b62d48d54835b155c0878ec5028f051475f85a91a9503ce7f582bf01e5051601f8ec28017002c2424135895203f61ca80fc815315a43d74083865e190c47987c5086a3e74112406180c2020c1b184df0f321dbc0e5828d09ce320409a8cd0814b00fc65f408380c200fc04180a506c632fc2cd80a9028a040c66e414598ca333437f8ce08153029403086430f8a020c2cd85f501521fcc22f8411013e0c341968d008153020c03080a509be1dbc2cd80e1007e0514054828d09ce31b426f88490ede03840548d03083e1c8410188111392182460e83730082238a054c5f50772156c1f886b1082210940f180a906e622ba0a2cd0918de1bfc66940a580c2020c0528cbd02e2000c07082ed028a137c3b7877b028e148c0b886ad0e2231ec66886f31999051e62d8c6309b631b20a2c5f51f2a1174260840b025a047c81a82e104f902960308083014a2f5c5e78bd505da07b45ed85bf17a201344698bdc826b092468140a580c2020c1b185f5197a04d465c8cc318c201546644061828a0d8c05280830bea055c32186ad09be1f3c7c8876f07020e1c1cb8263106620640a384350b16102c20880610ae206b40ae8153066608542dd810517d50e1e26f876f0d5a3e442fa83b1070e05c4244866709b612f425784ed03963472257cd710a8e35ca244c4df0ede17d42aa852302a607ec2fe438787621ab47c88c0909b612f45f38bdf009a2fb21c0c083007e14b43568f9106c6020c1c08171070e122458382151d821b842fa84ed0d5a3e440b8849b9d9a3e8c6d7448989be1dbc6b380950c06043a1c3c72b1d910e060528bfe81c70e6c33140a5828a126c04185f50d5a3e441768387072e1ffc0a384350b16102c208826305ca0e0403084890a92136c68c406189be1dbc35686fd0d163eec39781f90a46029439f81ef01c6056403044898bea027c6bd43878d5a3e442fa83b1070212241c38135095e136c25e8d1a895f1a2c7dd85f51b9e3da429582490d923fbc21a8baf1ed50e1e3568f91029e1f7c3228937070e125c83944898d5a3e4424484db097a347a244cf6d1bae14ac21a892c87631ab47c8821f1f561cfc0b981cb07610e06345872f0bea038413182e508be1fcc081840f08221d4c26081f9095e04b2172cf09097a356a131c6ad1f22087c7d5873f02e605d20a2c49b010600fc17286ad04c61b5477987730acd040e7f7845f0fe60514081426381c2159c1318ae10d163eec6d982491de9098e2fa845f03be1fcc1c08263091204b22b3cd510dfe3bda266cd51099a310a172c0830bea00fc2b38ee105ca24b22b3c3f91dc115261cb86108a5b17d476183971fce3b1c3088ebe89370d8c6a584df0ede3b1c0b9809506ef072c7654135a0e6116c32f813508150d8e176808285cb10d422d8db305163bda16dc1130a5905861a48a3e8107020c66082db0eb200fc0418eef05ca1ab431586731d8a3bec35c816085cb3bbc3ff84350d163eec31586731d8a058436481050f1a085454e8efe82c303743ff84710d5a1bf408b8835072e218c77e861b06c6069c0b042db81061ab47c882db1df63b143cf8f0082c301842e183d70936058216dc4df05b63b141bb8f0085b71ab47c8854884b305ac2bc40838eb200fc04182590be2167c3cc811710961fdc0e585671975096665f84a90bce3322041c75909d21374356876f0f321f3c3ef866505b61ffc1cb85bd01ba) (ReplayFast.packedGroup 6 0x43c63c8045086a332464c8107198d05d643b8dbb0b6e363a098c10f02620fe40ba8d8e8263011421a8357120a214c1f9806f02623b6c2cc89311cb50fce37782211e2616647204131a00600a420884eb00c503de1da81cb01ee3b1c1da83f901ee04c200ac64b107a196c35f801507e61e82200c6bf0ead0fae2048cc703f632621f3c58d06cd0f962c68f0a876b0c2452183b502820f762c68ece876b24143cc876f0282163478a83b500f6390a1dac1fb03fa34ea1bac5f3076a102a184c3ef0612388c1ee81cb01ee0f741848e9f1d223a942fa89050f32212475181fb13a62a7456e8a8b1a72099420886a30d36368c10a9003151e161a184ce210612072c1ee430986ea0c2474c86a505fa34fa184c37507ba03dc1f2843508ba3a2c48286a50f320bf41848a9c87cb17d4352840b08221a4c745437587ba03dc7148e951d6a072c07b8eb303f60dd41fc8da687bb05041edc58d1d1d0d9e2a88fb70f8611741919023064e0e4418683eb06cd03de17680f6877317d41f342bd8ab6182a155c2ab0579062629a8188804715bc01143b58be20ed21aac34106a90e062ab842085fb080c2e3414d829a19aa17cc50d05f90b761f288c4857b13fc34142a385c21b3a04fc5f3013d06ae74781ab06ae1634016806f095a09bc15182bd00723e1a15ec2bd0bde156413784ad0b1a1ec41c8832503c2109c3c1868a857b09bc25682bd1c561b0471642bd84de12b42c681811d761b0475b42a387823e1c6cf8e8d09e63882118c5ef028e24b40f0c44b03c107b6710822115ba07ec19f89f70f3205ac0cb87c30ae905461ab8150835703dc0d5845d08023a1c7838ec703d638ea0d5c0f7148607b422d81aa83db011403481ab9d8e04c671d8db71e1215b478340f786ae07b422e8325204203dc0f6845d064a0e44200813104623a6c748858d0f6206ac1ed423183da11741928391080204c41ab823100de23dc7538e2f1d7a07ec12c423188ba0ad419283af0672100425c83d5071107b61f7813103da367c7468e2104421cfc0fd8a431d1507b60988e7c835710440f1837307a9068e3f58e96829316342c58eb882630d5c0a4813100dd06462c68161895a0b72098c14902c211741928391026223dc721413188ba0c8c1938325052a08c48108353032206dc3548131024506461c883570cfe0e2420881911e223b7c2c581a2832322fc3ec8faf061a3afc76e87dd1db105861a982a31fce17cc2f7814d02c207b40c38081064e05ac0c8890506e61dbc25a416182c216340d542a39c621dfc7218c991076363a0b0c161035610d425682bc850309bc151416182c206aa0a4c1490e4e051c01482811c6638fc61788411a5d0a060f682810aee142a140cd4b1d96210461e41759b5e07ac6dd414987de05d47188e3d1c863264720839b029217bc71f82f9000e06943cd8169042a2a04697414986ae0a044968d8f086a05221b0c5c118c105d61ab8151035616340ba85ef056e07b675f81eb1db506ae78881251dbd05d6496843507de05862c682b71d7e3b7476c8db1044241bc08d885282bb3c2c78287051e11054622e902101ee408a0a6c66d163e403a0a4c2210e09051e25c83dc828b137c3a640ad815a011c59689f28207198441f40a9807e38da02ec0351c6500f671c803582c200fc02e8ef1006a02a402e803d02c2137c356876f0b3605d41568f091e0a08140aa8103029902a6030802d006a17d402e803d02c2018401f806f0d4a1cb46aa81f9055a0d847728f9508ba24bc25b84c1202610447e68146806b00d402ec05d02920e0202ec145007a0184028805d0151052625e803c828b195c01e4093812601a201ec489007a352c0b980a70eb6137c101877b1d96151c24d403d8292122401e816f00c100f675f814506f200f201ac03502c23bea0a4c1491d820fe46d74149806a3b120a3c02718b102a60b9875b09be07d40fb876f0ef620a415881510a9605740e3821b03561e3c0544035806a07b40a48146806b0ee401a80610b520afa0f6c1611dae07b41dcc03500c200fc0138c42863b07e420c81a0806b051c0b0803511063e4426d871d03f611fa01ac035028e0ee408b86ad063a05cc08082b90abe1de476c431d806a0fd40b0831d1dad0ee60a3803508ee05cc03083b91b623b4423a8ed90ec63b744698d4c88eb23a401a43b980c200d401f837908ea0ee44078831064e10d418587c11f7220fc257c02d00dd0ee61dc874288eb051c01a847702e60de423a8d5706f20fd42c587d10ac511de0b08ed703db05840f640a191a6354201ac47702e600d40a383f5007e19cc0508d510fa2148c5e484cc892310fc297448982c23b1a23bc161007e3bc2238c87f035510ee2c58ed888730e5425487b0885315dc204442589d21e621fbc51d0922106479841e188aa07821f8c1fb1b750f4e6038d5303f217921dcc4170f690586030802d02c105be0138c3c814302847698ec31dde2d940b78d50863b0de418e4301804e311215fc0271841058617681611daa00fc0b08eef1d8a0afc3f28258857f218c15b42598c861f1436d82590eb500261dc800905810a3e27a827b8d320afc34f424383f20f4a0d6c6430fbe0de41b28fb103c505860d6803f00de090c0b085af103609ec0e584391db509ee08b87c50fbe1f3c254828f11923e920b0c243035a)) (q (ReplayFast.packedGroup 6 0x140c8837502ba0494720415d800a05d40c8837506de05843298851044216b401985ef028e156c49682c1086a04dc193863302ba0c240d88e42873317bc0a38137125905d60258033005e01ba09bc455089600cc09b82c0800b16b4002804b095e00ca025c19102ea012c1ba8db31b5e36f46df826f0d7e12b438f41758322012c6d98daf0b5a072c0ba4191805e00ca0b0c2210cba10243cd85771a5e2a0471f40b59df2036c626404b816a0dd40258e411d9a04962e08d5a809706440258ec3024a38c2025c37500961dfc72181611c6d012e29b85c100950e261bc89e906c9019e033802486eb16b42c586f8832303842478edf1d7e0644769436f9c6635342e08ebe816b072c05a8e411d9a0d0e2bb819e816b0bb42fa892d086a072c1a180b50d850d0e4748ed2816b162c7618ef51de202d46a84341864e0d0c186841104fd098e131858b1da5098e1318ebe850716247438e8d08023a2a03cc26f00f101366ea804d1ef106fe32e879b1dea2a046a841819eee1bac6bb41458b1200ee1378180806700ec0198145003a3b0a0a2c033003a00ec0a281bf1b26394c22e832307f214641938e6b1cce0a0c69a41bf80660d041f7851900760dbc00e81be868300cc0a2803b06810dbe019814500760d0428c803b003a07ac77a4341803a36ca03cc0791f9106fe7418ef50b263bda0a2c033003a00ec0a28e36834f007471b41458066007401d8145043a172439f4145806600ec00e8e83003a137c3b787990b9201ea089c589199502ce2e08d50806702cc76480b30066051476740b3822602cc0198311037e1e7464c8e431c42069c0a5826f02be087c1f78e4085c709bc02741bf822602cc01981bf1e223a2401882e31bf209bc3458fbb13a636e428c8f0c85c70c4431c82cb84de1892153c1f9027106fe08980b3006606fc665858900620fbc6538c8901c63322147c589056d06fe0a28113006606fc14785f309da36fa147cf170e923a3a0dfc7811d1d044e01981131c6206fc764424b924e15fa0dfcecf0b120adc75f411381660c44089824b0f39044e0df80b30066044c18880311e2218e41378db908ba245481090230a320ecc1b5836f1e1a0e241eb82cb09ea2382089c033022616240a7865c850707f44e5827b883e19f20dfc0b3006606fc13d83ef029609bc0278e4084f700cc05981bf04960c441f780310d4a1a2c7e18fbb00f607e431c826f1f26360208cc1f904de0462125c033028a06fa0e8c7c30b3106fe72181138d163eec3528fc300f607ec5218f14816700cc01d86f9028102ae2c485c080c309bc29b404383860502019c033000b13142fa855503a227d43de845504f6001412583ab06e100ce2fa892d07de010c01990030992112c2fa81cb051e10ca021c03b0056010c71b80611d05010e015803b0052010c65f806f0bea24b422a844b086a13b41f7803b015636cc37780b3042a0e440b481bf06420fb41648341050502ce3778a530bb502ae21a803b05c636cc377821503b202ac0b34043805600a403785f509da00ec6d98cbf0bea24b422a844b086a00a408986ef0d5a085439b81d902d202cc1f683990196010c141c27f04be001434e42639dae3b6c0248edc823b09bc31b40f78b1a18da071c26f0c59014e089826f095a14ca022c769061900ee07b8053006a326407b804500a600d42fa826308b60fe401d8d911b2e053c2c5839b034e047441a84e080770d5c01d806f006a044c3478b930506038c725428387361c92071c357007601bc01a80e31c79098e07b804500a600d42fa8283054e366c73a82631f290a9e01a8e31043e0a9a141c0f7008a014c01a828304460a9e08e8e3c8507393c3c08e74808b014c07b8045006a3262123c1c9054e08b6141824708e1011607b83af00a608b4022805c845b043c2fa845b045a0dd2022c0f700a60fe401a80451b22366c15681cb0c1d011607b8053006a0d5c0228435077a1e1c03743bd81ee014c0879003082200a42c88062808b011408743af85da014a1c7c58d1dbd0d162c5858d1e210cf62c68f1686730cf4003429d886a1c12029ca4300a5083630185548163162c2c68e76812f025c2a8405387de014c05880f7053a083472883e71c89083619c820d064e05cc1a2858d1e8e3d142028203071d0d1610683270c9e0d9c4068f211cb23c7a19ccf3b07ce3c6a14ec29d079a394214ec29d02e605042c68dc3083a3d1a14ec3cd1e7502c602980f7016205040a8c58d1c8502c605881fb028216340a884bd053a087c6c34151855a3dfa058c1410b1a3df47c184bd071e248a029c0b1068a054481182b508ba155c2ef83af06721cec1ea85a30542014c1c4434586ae0d141de87f102810ef61a283bd110205021dec34501ee0d5c1f583bd0b1a23321dec3bd01ed0fae10e811d0e3a38f40fd888502810d161a28daf068a03dc1f5821f07e616346ce8ddd03f6147c28484c317e10fce32e864908de1c04426816b0a7e3e321f5cd9b0ba609646e54345868a03dc0a0858d1e8e24143bd885304462acc2a08fa2877b08741f5434581ee24143bd821d0da23e340b581a50d96020483a87a3068a19b41de82e10da50ed626a8e308613302c3828c10836305fc269410783a606c429240f7876a17dc18483b501ee072c08386a51d9638c475f813185fa352a083c13107f2) (ReplayFast.packedGroup 6 0x1654752403b833e3a7a019ccdf08c23d8a00bc0051da9002620b81fb0dc90016002845d006623bc08e806d1be6002403680171d8600cc00283ef08ba20c4036811f00ee029c01d8e691ee63dd40a2804c807700ec02580e31cd500ee37c821f0c5a13541378c16802f00cc00283ef00ee002408f806d08ba20c400b9023072200ec7958e931e52391c7938f250c2a034a01dc11f00da01dc019800508ba20c40358ead0092389401d8eaa80d701dc019800508ba20c403686f915e20ad406f88df037d005e07b800980da00cc01681911be600cc00283ef00ee005c035806d08ba20c40c88e831d861be477b821f001218b200bc1910066001422e83ef00d600b400b406d8066001403b845d106201b4058401780ee17bc085840b050e406418f812b0d22161c06b801700e208da058cebf006600b4019800508ba20c41f780b100ee0d14247862d1db902c6058800508ba00cc03b883100db0d141b3406b800a11741918325006601ac03680c30036059208fc077000a117401985ef0216102c17c90190252047a07bc00508ba00cc192832315260efc29e8b4109260bdc80440b19cfe001422e803300ee20c41a2836e8147162c744408780ba39fa03bc3f9000b0fbc002406792923132030c18d13e60cec033404b8162221a024c1491d521624756400984de0602002c00500923b32002c0491b5e012400480050066012c03083c11062115405b406180923b2400280090092012c0c88ec307ba3b3c030822300ee0ed45ff4077853a0a52030c04900ed012e05f8e7c8093018402580090066012441884550782028c05b4061801200cc024804b010e0f04418845500c202da043c04b00660124418845500120f0405b80331062078421a8b1d07820d4c2fa825f010e09fc1328af68097001474680050096367a05bc7a3121a20e2025c009009200140c8855d1d0639fc025810f0355012e2ae81ed0c7d012602481911dee012c78740a3806a3902024c04900120644002823b023a087c17680a3042203dc7798ef91be61afc05b40f785da0d142a14049800a3a340028d9f0442002400282ed104a01240a38e8a816f09bc51840a390f60b14192404985da3a3c1188deb050239fa004c0491b5e01240198009106210d400e80051cfa3b1c7668ec3044602fc1ee874f14863b2a024c11d0091021e10e848b14d6057a024c033001220c421a801d000a028c5218049010e36cc6dd8dbd1b6e21cc10f874e810f0014004801d006620c421a80a3148601241e0821d010e37f478b8ef704de03da043c087086a16b402880b7024a04de1f28ef0824b021c21a85ad00a202dc073856101e7054471b40e792363bd2024ce831d16367c7438e8d07b6012205bc21d0c5a140423785510812192436f873d1f2202dc7c682a9039208b2051c033106210d440783270782028c07980e71b6236ec6de8db70996060c5f787bf0681039e01a8e3b1c82087401a8033106210d471f80e71a5d03ce7458d9f1d0e3a340c182210f2a2a7471040a38bea0822004c0a300123afc0c88ec3017e0ce476740bf806a38c2051c00900ef001473e4009801236e40048dbd00ee002405f80f3043e36c46db8dbb014604dc3758d1481e700cc2f780311b6236cc2c583070776363a05fc009000a367a03bc0091b7a001403b8d9e814700cc2fa81911b66162c158874f1f6e10d42078307092e0d9203bc191043e36246d9858b0c6e09bc6df8061806a363a004c00500123a2478280611e1a158471e40619d12087403080311de603cc1a28399017d01860c88125006a38f2004c0a3000a00247468f091e2615847204009800a0024051806100ee04dc0b040779f32064401a843504c601dc2c58e3680ef400c2088f99086a00d41108077008a11bc2b28e3a80c308847458e8702ea3e640c884351d06162c0244009814600140ae80611d1a37f478b858900110186051800502ba23a40c883751df201846f9417585063a3a0aec19102ba3bdc7468f130b1608743758d5a82bb06440ae803511d238da0aec1911d163a0c110858b028f1bac69e413780620dd2079cf99099203ca08ec02d006502fe324846f1f2218145fa8b071c75028e0c880a303960dd2051c0050a863a0c778830508de05cc71b404b89fa3b72004c21d02390016019804b0f16001476480051b72012c00280091db20d4c0a680bf1e1e3c3460582211c7a355c2bb80a2817f155c16c40098096001476c8f0f046237e400482811e2100260048032809700cc0178033017e012c0028ec88097001409b8033017e3bcc76c8f0f1b720884025834502ba3c343758d56809700cc05f804b1b7104de01980bf000a36e401980bf000a012c092cef31bf23c44787834500c1012e0e585f5006602fc7878f051e1a38f41108add0f2a155442684ee802b169c27c85a4800b00140258033005a3622002c00502ea0644092801504623b3c7668ec31d961294003816b0ee21b147184015824a00140ba819106ea3b3c7638ebf1d9a3b0c32982b1094a1924428871302d6205400a8ecb0bde051c496813717fe1bcc6a54125800a05d409283530aae08c40a682d903220dd40d881611c82303c78981fb0b321cc43818d5a846308c401941b183220dd41b7415d844210240f985510f8600cc2f781470ab624b41608435064e01dc3dd830c824b)))) (q (q (q (ReplayFast.packedGroup 6 0x36c617406d8c8e01b42c685550faa030a036c00900de00a403680b500ee1704610406d80521ee40364077894e0de41c48b49027d01b606d819880cf00ec0338e3301be16347f78ede80cf005c01d80331c660dbc2aa80051dba0e3c76b85ed1db607ec32d88d700d9005e004803b00de005c03b80b1000a00a4033808c816300142c68fef1e0501de03b8017001201bc03380050066200c7808efb03963bfc0fd8d5310ce0b3c4254067800a00a42e080db184d00ee0048067007602c40378e7f0176162c32f8e890d5609a415983da81630024071806f0052018c06b83790162184c30640d781ae38ca071c00901c602ec03740e3801238cc03780df017700a405d40df8b82353206bc5950b0902ee06d80628077019c0a0803b1cfe38842a983db1d1a3f9c0e58e871d161c540fd88491fad00ee019803b017600cc3068715109218347208e3b108634ba05dc033007602c62c6800501621d1432687d11ab902c6167855b0aed00ee7198005071e161476e8ed7039600ec0fd865b00db36c407d814d00d9019e0048067016201bc00288630d56197c002880310c60acc13440b180de00a400280b101b63b52058c0051889019e0338076811b036c6194087801201ba033c009000a01bc014806300ce0c9c76a8e850d8e074453b4067801201bc03385570646001440186c71e0214a40e581fb0cb62be403640678052021c1c88321064e001403185510f86019a043c029000a018c32e86890ee21e6c74e82270b89019e53b8e9d0b6e1712004c00900ce3b0a042c41904de1c22033c087010a002404680671da6155401a8ef904de12ac05d8ef50bd63bdc053c21f00e3204c6a8406780e202340048ed31c6e021400480af1d0636cc2aa822901f61ee477a87d70bda09bc25586f9036e041c35b80a700ce354420c81f901dd01c60588086806700cc03840b1856e02c2046c08d001202147698e37006a155c2ad8ef5082e09440fd8173039e3dc2069c417079102360048e83010e021405887b90012156c04640b180123b4a046c3c5074e1bda043c0091c6d02160048023800a3bba004c02309520024042880f106219e41938435107e1fb47d78087004e00042dc830b06f2066403340878002021c1c740858046002404284a90002162c1a281cb076102164a1802380120014011867900c3150c4018039807a3a12011c0090046005a019c29506922dfc030804680470014431800501b60c02004c009004600cc1ee8000806700147624023804600240428039006601ae2d48d5c80a7106469d403981c20014035849d1c4e3284738880700a6365403c80391cdd02160048023011a02c42548e430b1a09bc51f88790eaa1e6c07881f1022208540b3801b01820212058c033015e00046df80e1031208a43dc834501ce06dc2ad81070d6e029c6ae84190486019a053c293058616aa046c07700d705ec0354071800a0a541a48b7f09a211a4023818d13e602f404686a080d70014781403980721f22029c21d00a5008e0048023071e0002019c58d0001008e00283cd1ea90026004803300463fbc32f86c9095223f41c0402380d6008c01980090cbe17c47f385f101a601c2042c0af1b1d01c625480b1015e365c1638c7480d738cc011c0090be23f9c0358035006612a4004865f01c200140118ca903463fbc364835d04ca19dc0388da08047008c019806b006a12a4004865f01c2001405780a71fde1aac134835d0d6609941ac80bb01f2035c04282151026167206bc5471b55029e05780350cbe17c405380d388ca1f2459b823f03960322053c7fd1b51008e0358033001200d465584a901c200141638ea11fde0d7413286771b46072c011406b806612a400480e1000a1d1c03580a71fde0d7413280d31b5e19dc65c40d381c21d1c05787b90a8e36ea053c0a70ffa16bc20b81cb1e79029e07087470ffa02bc6dc406b801203843a38033095200140358fef06ba09946d88677197501ae03587fd19b901ae1638ed8806701dc004865f01c2001401a80331fde1aac364835d04d209943598359092e01ac65786771b4a01c6232838080d703843a38265000a330433b8db48067001434682b91df900260048b7f00660a542318349056a01ac570818e80d70f2c0e58354801300cc035800900e2029c0e580d304fa3932069ce411c4238fc71d82eb1a5d01c60708189045200140e58e310cde390471f8e3b113e01c2004c06b0066034c01a80a70952072c73e8e8d1d0e002474540d3806601ac05381cb01861f6c7638ecb02621fb2061c005085615dc37b40b19c961fac64d40a79d7e38cc2548005006a029c74f8ea503963a8c0fd84510dc9029e11480fb0cde00140538edb03f63b740388ed6814f17e42f685850aa901ae0028ec5000a01ac71c4077800a38e2035c0330396038400281890cd63c040028efb000a01ac0fd80718cb601b6100842b041e286a035c0051dfd01360028e8480931abc1874033800a00cc14a8b7f06921a9c2a285150796121c0c34033839600cc024804d1b5e12a413e88cf1e85013605784a91b1e00d46dd84170f7207ec6d386e51b5901260e580051d8a00146da8005009238e2025c1c908790126002803500923ac42ca8f7a809315b477f403383963afc00b8db1095200cc01d8e5b1cae3274221893c807700d40fd803b11ae) (ReplayFast.packedGroup 6 0x10fc081863a8293241c7894147805e00cc03881b9145e05ac0a38e3b0292243c36485d70baa24647194149828e00cc0388e3b1c6e297c10a8e41087e00b4037883f0fde21340e589671c7d051e0388a5f042a06e401990750f461b241c881cb1c8217fc71f414581f6398204bc417012d02ce09580b2815702ac6a6413f9d8a00ec777413d80e2397a09dc3dd1d8504d62c48ece82570d1437c4033806604ac098cec5007600bc777412b825600cc423802f005a01bc09a81311aa104d60378847026a01bc423864703f23b4c76f83450dc504d67618131868a0002095c033023f211c06f40b5854e14c47ed403380663b8c019802f1dc2353c77680b51da100ce017802d00de00cc71c8d531e063b1421282a6806700b4017803300de047c0958a5f145e409410a816b0262110409a84ab11e904d61668ef8825704d4255812b027603f46ab413b8b3e1e6415382b11d9104d677c81351e21047e0388e431c62297c812821503fe363a019c02f006600b4017813b00de04f40a281b913e6051c09f8d5b1e2e163408f41479dee3544778843f07063b4a0a2c1451dee3be437c8776827b00bc016806f027604f40a28a5f042a04fc6ad84df0f321dac7664145868a04fc21c8f0e827f12a42f3413d9dee3be46f98c05087e2e0c3f78f9b091a3b4a09dc02d00e2377c7208e4314be10fc10a81d51c6104c66d782e71a2904ae37c8d510b823b0a092cdf71bda348c3768bf2823f1704766411d84961602085ced507be301a068c5c11a9d02264f981b5008e06341a680d10b0619a411c40258a8a0d2c04483a1004904262c48dfe81f716b406f40ef8c8606f206fc07101de38c406f8e391a5e38cc0a7874481f300fc71040f780e203be0028e3481c708bc3a640df80e238d2009c32f002500f601e8e2680eb08cc03a848103b215f4062407180e238f2022c32d008902ee3e787df0f8a0c52038c0710176037c71b858b072a17d4719854d1fce38ea06fc02f13ea326421a80d681b734bc3758e3e808b19247cd83191f42011205dc099028101c671e8e3900e238cc7188d8f088202bc06d80bb1bbd03460238257031a155c2c140719c72034403840db838a38ca068ce330b5234ba038c0711c6e38c405d8ddf01a239042898099007e17c47108fef046601d41ec855b0532076451c82c913b503460158c2f1c66050404c80d11a5d035e1cf870a81a310fc20c83fb05ae1fb471d872d15c2240c7e640719c7a38cc5fa86cd1c662fd41978e3700e200bc64c40bb806238da04dc5f30f62026c38540b18be608cc22f894080bf01cc02f86ac814f0e7c7ee40999c86162471e40878956179a038c39f0e6901b619988f280d7005c73f80870075005e00b803b01be191c22386490c9e07dc38888151f863ebc6aa88e900d9005e1ab803b002e01c41ab80170b822f92033c067006a00ec188806b0132029c2d48d8705de104c2d481710b1a129c09d84d50aa2194c17f870f1f86086c10e82170fea21a447f8ac9205a07dc0f481c70e3e1a1c281844910021d2c43580d1027a0032053c357002e16a45f64099813205c43b38faa8133087c01d881306ae005c5f2408d8b1a3042035c067006a01ac7b3858d06ae005c60981710c5e35ba035c06706ae005c10f8035071e1354600406780ce00ec03580878b5234f2035ce7f00cf00ec03586470a8616346ae8067007601ac57080c280ef072c76d407197fa16a45f140678076019c0388e7f1d0e0c7469e407180ce046c0f5876f0f3220a4035807b03ee1a9438786430f8a05042c6858b00da3c1c0e58f0a80db05fc19b8a6114de00442b580990f0a0422035c1eb02363b6c2a881cb071d019e01d8357002e2fec1ab801700ce191c5f2406786ae005c600403b800a38e4002803b1d0a00141ab801707a500ee0ab8357007501860fc819e8077001474280051c7200140f58eff039600ce4018140804717046a9400980463b0c0118033001201bc030803b00ce0de442e837900d600d413b8d3080d70de413b8d6c80cf391401a83cd1e45018601d8029189e30c401a8c550b1a129c1c38c228077001478c8029000a392401a8f330b1a036c6284033801201bc014803b004638c475f8e7d187a0de401981e3082e151c76540338052008c61e837900663b34763885d1d9e072c76584170cb6141448f403b800a3b14011c0171c6e005c01d802300c2029c0338ef71de201c414a821d08ca36ca033c1730eba3542030c0171da500ee00b803b1da63a0c71b80538c8e354201dc023002f005c01d808700a601842c6806a80c300a42a88fb70b52357461084a706c9005e00b800502ae0182029c0170076001401e804d806a1df4177403b80760e3c2a1403b80ba005e0298017007601b40338029009a30d47f783db00ee3a3a036c053002e01b4014808d009a30d469e8e8706f2106414a8435109d0236014804d011a30d4747837910b9023602680291d1a30d469e837908320c3c3e0881f0396239c745406d802e019e0048dea80a739fc00bc03b0012005c033806d00de02340148fef185e05441bc807700a619d2046c06f0c8e1ee47f7808d0b1a04346c2408d81b6191c0148c2080db00cc0368e3b00da002403780290162023205ac419049d02360a8808c816301b400285550bda14ec11788491c8234bc4738e3e811b)) (q (ReplayFast.packedGroup 6 0x3eec02940b5895609bc05a406b8042008c0358895028101ae0158023018601ac08d8ed10e9a3b9c074825880d7008c0358ee31dca030c76880311be2353c153879305fa290c77440c380460084776408590ce0edc386406b804600847768c411da200c46f880851a9d008e0118005004201ac061813b1d86067476240c380460014762801d00d6008c7648ebf1a961064071406b8046008476740539f7202aa011c021004601ac06180530076019c283811b0c861dbc3cc864d00f610440f987a501663c52029c00500a604fa055c26f09562e0c05581f08187008c002802102923b7c76980b3894e16341c5406b8046001409f8023004202cc32387b9018601ac6a840c39df23c542a3806680670cdc0bf803281673b7c769806b82ae01aa055c61701e1008e00e8005004202ac40480228157007401080b301560a3c3238d5c815702ac76f40b39db2191c6ab406b8b1a01aa04dc01d025102460c68485008d01de1398106806701cc168402180423b040108377000a3b140698ebe8043008471a80051c7238cc32187f70f8a084c0e58e3e804b03ec3ce4021804200946a784e51dc10096002813f0066191c2728ed2804301dc0108ae103d63ba2010ced11a9e07e41ab8ee50136300c0158c4101661ef44fa80250822120c7e6872f0eda1f040a9830f061a05ac1b98327069e1c64010833b0122058a059cd4f1da200ac62081f916ba1a541ab86731dc610640c987311f9a0ca204dc1f903420c7420887bd1dc501de03080051aa600ce6a681cb018500960028ee1006237c2003c007002e000403b802f004a3b24761858b006501de003802f027605bc0008017000e00bc76185f3035a3afa019cec9072a026a003c001002e001c01280710066000401284e90ede1e642cd87751aad00ce00b8001000e00bc0128071005a01bc6a88ed3004e310c2da87b6804b06e47f7890f0d92175404f844d0771005e0008005004a3b040128001002e00cc76680b30372297c517810f13e608540b58ebf1d8e0cb40be86f48067009400080170bea3b345ff803314be28bc087821502d63afc19786f51fce05f4763402580020094517816b14be085403b80050205009603b8001002e17d40128005028a3b9c2c58ed10776009c6204145800200140a240778002005c2fa8025016606e452f8a2f042a05ac0a6802702a20cfc0fd820d071a01da0a8c9f3021e390471d8c2f0c1a38cc196847914ed053600080170166043c517816b14be08540dc85f5004a034419f81fb029a128c0f285d10722083418b8a43181905362ae860281a33f9c71d838d1c6502ce00b8025000202cc2a182ed1e0a0e3421d40b38b360002019c001002e17d401280330a86302c041843a80670094000859b002f00941ab80070276150a003c017145e05ac52f8215000e00940008a4305ce217c2144017804a0d140038001000a03440128007068a17046ab8d4d06060afa003c02506ae005c52f8215005a01bc3bf81f10f36001c7214025805e3b0c000802f00660bb4012802d00de00147708ef103963bd40fd802718863b4c6a883a515461c32019c02f1d8600bc0198a5f0002290c10a8a2f02d638dc4838ef480670004002802f016600ca09ec7f91b7104c609a8ec8823f3c5c2c48f0e81ef3c542c48f0c812f357409c8d22806701c472e4025805e38da00bc0f7000304c401980250396211c0178009023e00040a685f11fce04f400b88751d962ffc04b8ec6802f055c3dc86f1002d053601288470066072c08f8001029a019c43a83f704cd05360e5802f027b05dc7614001823e00cc012884702ae04f400085f108763f9c00b8ebe800304f408f8025005e211c0338875000212ba0a4cf4900763c620a3c0611a9904f60178ed2826304c4012412981f6392a08fc11f004903f607d8e64819318ec4268648817310ec7694025804a3b1405c80251c7228bc0b58a5f042a051c4838efe817300947628025027a00bc77e8eef0b16008a012c02f0066009407e8147019202e476040c9945e297c0dc85f10dba409448786c90252177c12985d50d6a0f0c34c84cf0a7a0abc06440b9828e06e475f8ecb1d9a02e4235832d17fe27cc7634147839600ca07ec025005e3b0c016806f1d8212a407e8ec8826705ac2404025806600940998a5f145e08540b581cb1c6a241c77441298372138c5178a5f0be21b7448786c9025104ce012802f1dc20514773858b01a1040e0998e34804b00bc0198147004a00b403781030be21b740a481b914be28bc812890f0d9208540b582530baa1ad41ac869b0a1e0a5c166833f11da0fc20a4c1cb095203f476c8f0d0e2e0f3a081c03300de12a40a681b914be28bc10a816b0396040c3e883fd0fee1e6c54e8f131db60b5c7834103a0ea1af40818148829b01bc25480fd0bce3c3a094c5e304a6095432a408984e609541158298804b051c0178033029a3b4c0a8802500de02bc6d9848102d6072c77a81fb024e1b64602832d07b23bc2012ced302a2022409480250bb9054620b87b682532c9c2d98435025236ca044ced3180a0cbc0e58ef503f60b5417a4025835e1b742f885570316063402383d904aa074c04486b5004a1a7c2888924825304a4461414d828e00bc0198ef7087e3b4c0a68c0503963bd40fd841714560b5c10a80471de1053623587b68207) (ReplayFast.packedGroup 6 0x3f9c2a7871906fe08f41d6868509ea11b400f8699017a2a340b4407f8052029403f8543197d029601080290136189c65d409b805232e404d807b0052029401881c3016901de13a8076816b1764630409b805232e401480a5198202d40e1809a816b32240158ccb183202d463040ad82263312052c07b0052008c0108cc1039602940238557042a3fbc6648cc7087e13da052ccc3198e07ec16a857280f732ec014c023004201ec05280d9005200c406e80e9015a290c048813b1d860e5c344854d18a503761768f99200610d420882891d7d0366052807b004600840568a43012203a406c80ed021e17d40788ec70c861f1419683a501ba358a06cc0e900460294056807b0042290c0488ec701f6190c3e2832d16221cd4479830d06e60e4421a841106e2102c25f85f3020636bc0db812d0da603642e685e10709040e2228ecc81f717d4262810f081e103421a84830e16153c22940ad81d2029403d8021015a190c3e782ed01f503b609d82b6814b01ec01180a5004203a476281030c861f1407685471d8e0cb41fb830c8207046404840ed8c861f3c76389391d9903a603d8ebe814b01ec01080231d7e0294056c131056d029632187cf014a3fbc2ab80fa814b190c3e780e9014a063402389f30aae2b8405682290382077408e40e98c861f3c1968b7911e63cbc21f8f3e80f7008403d8a4301d102460488fe680f7051c081802109d2190c3b7879910a61f3c113807b03f2042c0764119831a177c3658081064e1ba415e4091831a011c0488641010103b66a980ed01c63552085c76f0f3201ec0fc82270c861f3c6a98d591272151c6ad41038042051c0858d570c861f3c5bc8103051e15dc6ae8ae11aa9042e0fc810281f73b245bc8ec681e3190c3e28603065a247447940ed9ab635640ef8d54814f21d4761409b8b3e1542030cef70a8e3bd2011c0611972029c0108023072e018404d40a780c23afa011c02300c200c476140a59e6a3ce40538f2c80c303b403080a5039609b40a040ed80c2008c0188cbe8167043c30e835880c30294521802101660d5c48280ed00c2050417d838e81db1ab47cd8397021605043568f9b0b7a0d7c3ff82fb086a10ec76e893b1b61038e21f8fdd09e22efa061cc4d0b123122059c021004600c47778c051da60cbc6a881f905aa108a052c0a50166030c0118021198e32fc2db81fb0b1a2f4c6658f99086a0bb411a8cc2814b008405280230166038c0fd80e1062204bc48286db0eb61cfc2c687990d2a073412087ff13a610d414282a51f3203c2071c021014a02cc1cb8643181a02ec76d40a5804602cc061802101c6301476980a51df235440fd827b08590296188900301f6104405240e381863bd2059c0b3198200840598cc702ae03b45e940b38042030c01180e10622055c0718397120a1e6405981fb0282274c54e86db0eb623a42c68695054a0734142824104e21eac3d387890f221ebc0cd81a900be2af2059c0b31db5038e77a8eef02ae3b4c0718c0481f719cc0fd80e10ede1e640aa815313a62a740e682a5050a0904138869505c903c65c4861e81db32ec071c32f03f6049c3038417080e11ac597817f0f8a1f0421b879b103e274c1228a9c818700c40114075865e01d204dc94517fd008e010802317fe026c75f80c301e23b12061cebf09ba1f3c24685471d99026e0118bff00423afc765832f09ba1f1452e40758c520bd2011c023191201d45218075004600846608bd3197602bc63c80c31996026c664848d087e1eb43e540c397a632ec5708cc3063a318203ac021004601d45e98cc703f632ec0618ccb02721e643e1842d18c1030e3ad817f05da330a03accc117a6331c0fd8cbb015e11ac0938c7902663322011c343004201d40114061900603b2011c06f029e1f7c0e580c3004601846ae40c39df204646a840b39dea251c6064075816601d401080c31bde2fcc19785ef024215540ed876f0249030e0598bf3004237bc6fd81fb059e1f142168d228167008403a80b30186038c078c5ef0105038e059814f0f8a089420887bd09d21e643b782271e2a04646ac40c3804203a4274876f02423b5c3768d4c8167290c60684e90b3101d603a8df500ea00846f78bf3065e02cc6c480c31bfa120404d816b0e6637ea061c3110c46240469140b387c2348a03ac02100ea030c274876f01c602ca061c68b0ea213a43cc814f0fee1f3c1a185f90ab6043407d8129018607e40e580f1091a02ac78b40f186221a545aa80f11db904a61cf80a707be3b7207dc14f0f9e067c0f981f901f602bc2468dbc820713a40c940fb8bf20c4434a814f0fee1f3c6d88b5501e211041a38edd152e10443d28ed680eb301c01084e90f321dbc0a787f70f9e1a2c3a88c01015e2fbc0558c11044e30345708c0900ea24e460740f18bce3f745df88d1093212841c983311ffd038e6a986ed01c5030e18886950bf213a43cc84670e7e04e407880c3021a3c5a078c14f10aa1f3c7ee843f0bce2efc10c839d0726126419888d913ad03a627487990ede15dc03d40e39aa63bec08c8ae11e05030e5708fef1e1102ce0f58efe8137077c03a406b86b615ea011c397117d00860118e35004600140358e490042394404d80b31c8d026e011809b00d701ac01d80b30042008c721406b8046069c06f4023804601ac76040538ea2))) (q (q (ReplayFast.packedGroup 6 0x3b7c0188d4d1c6637bc3458fbb054e3afa00ac02f0bbe155c01e802b0029009e025802700df00bc00940519e0a1624785404b804e0144025858b0026001c71a8ee71d82242c6a740518052009a025c005000100a60008005000e3b82013c027003201440378e85003a3a041ab8e7f168e16b40158207186a13742cf868b0fee1f143cc87510052367c02580ef03c60c3446d858f06fa0dec19584a11015012e0258e8f015639f2014c02915d6012c747406f803a3a0473f80311bd613a43cc84dd00ce17bc2fa8e8b1d1e39f409c81fd1a79019e7f380651d0d014674180511d0a0f6c73f805d80960bba028ce8307b617d47f38e87000a3a0473f81011c41009e73f8e890b163a0c41280271d0a0014740802f194e035c21a89f48097105c0e58e8a804f0fd4744858b1d0620943e8802f194e009c740839f05a61d84196843f1d0e082c746402787ea1f441e44017809a005c01a80271c7201c459a83110d2a16b400780510ce60d5c32486531f363ee40258e410be21b24102805d042a087408286511b1e10d418d883f07fe0e4403784970baa19c417983590366098414d405d8c923e4431b805d0811012e3298fbb0c923e4410f8491087e18b47d58d611f1a127c02580c880bb091c7c640278bea013401a800f1c6606b40138c2e802f19cc054803506ae005a026c3570b1a019c01a804d0152005e00b81cb1c7e141c719404d809a019c01a8e390bea0342026c04d00ba019a026c06707ea0132033c38f068a16341ab80f300ce3c2c6ae81f904b1019e1c7835701e6019c2c681011dd902ce01e86d320e9019e01d858d1c86019c1ab80090a8e02cc60a83511ec902ce2a3858d0b52141c6c240af806a38ea054ce35006a3bb2052cdeb1b3e02bc73f409d8f2e1f0c18c830d086a1c6a04dc43f11a202743b087ef064e0e4442683d08123129c048409388220e5c1d44091895637ca046c839016e03fc28b8535024501de62680770d15022e76a87e11bdd02263e9818714460202042cd4f003a355a03fcd5d0b1a354203dc49706e60dc203bc72f1f9901d61c78ed280e71c1c13787991f91017e20b80ee804b0094760405b8a2e2a3c39c40498d96249c04040458ae6045c3e240439dae32ec61f8179180100f63d1851b20e900560dd81d700290096761801d1d91005e002813e800f001c0094011802e004a000c0010025003e64c80451c72004c710800f1c6a037c00881cb003a38dc00e80f3033a390a008c011007e38dc71980450a760bba008c01101e60502008c025001f011471c8045001e00440388643006e3902008ce410c861f3c021400f8a8e0114009800f007a012400882fb1c650046054800f808a38e4718800f01e6144a007c04500fd003621a82150d4a1c3c3478b9300e600341898011001e056406580c700b5003610a86a50e1e01cc02f874102b20444472800c80c713a43bd8063072220e43d1863d034a34cc04040638d5a177c39a832710da061c0d2863d20e901160028e350026011407c8e331c6201142fa8e371fce38ec1968819029e1f3a022ce33008a17cc7f3804f80ea38c2022ce41008a0124718804f01e5016610f844500b1013e0a580791c8501160248e311c82087c02285ef01b501167198fe7008a38ea024c0131c41011e76c85891dbd01060848df8806f1f3c42a80e2804721cc6d94021867a3bda00dc08d1809002e00585a08027004c0118e308027008c64c802300c6004c0798041004238cc71b83970a9a38ec321839700e202ec5fa8a430121004e01880210046010403180131bbe17cc2aa84e90f321dfc0a78e3300ca07bc44f85fa8027008c719801b1bbe008c031802109d21dfc3cc81f1042a05a40b3804702d600dc06280cb00262fd201bc77f006e36740278e7a8037008c6ef80210046018c719821109d2053c3bf87990f9e07c410a81d902d2059c02480c504ba12540ca801b1c8238ec19683190c62291a024c77f009200de01b8e40809339cc6ce8e7b065a01ea020c0230082012401080771c710106010802300c6010471c407f8062390c6ef853b01dd010601884e90c861a2c3cc87f70ea2390c02080ab1bbd01ee222885b1f25018e03182ed00c6008401180490bea01d60a78e3b00cb1f143e7806480c7008401180631c6638e457080710aae02447f7814f00f62fe403a8e7880f71fdc3e7848d087e27645fb407785f638da031c0210046072c32187c5009238e471d85731c7d01260118e32808738cc71c89391c7501067218e391bbe363c13784ba806f0b8c6c7402988822e0a011c029197200a401b8043004200a404d80230be632ec2a38555008200c42ab8063198e07ec16781930f8a1cc463083a50e1a323a011c023013601ec0248a43012200ac01880291912332460c8cc3198e07ec0428c60809300dc01480ad06c100de0148cb90136008c03f8049006e1324179808905e201da01bc023013601fc02486c90116043c2fa802106223f9c104809f01260a8c226845705ba0f1c1dc83e307d2243c14f81070d6a1a6c14b803681171b2408785f5006213143de89f50166022c0238538809301ec04d807f021e17d40148023004202947f382090082018c05a9003082232fc6648cc3198e0de40fd8048816b00a4037828d18c2064c398870d198d029608785f5062213143de89f50906) (ReplayFast.packedGroup 6 0x147608a43001205c475f86351d950036006800f002a005c01e8e82802f0064006800f1be6354476980091c6e00d477c80171126001477780910832236a00bce37006a3be420a8793054e3b0a007c58d003a0014007801f002202a47404011802e0022007c01d000a002400a800d00ea3b442fa8fe71dae01b421a809f001e004473f401d801a006400e800d004201c41b18021801a200c01c801f807a005200ec08b00e900560068015006e00a4006812b0b1600540068009006e02e400080050bea020c7734015801a055c00a801d009a220200ec00d01fa00d409540118002050c0084015806e00d406f400f806a002471a8e41019e02ba006c02f003e0064004800d000a00744048041015a011c009800f104a1cac788805f010d00360178013005e003c0068e7f003e2094017802b003200240018e811bd630d469e8ca7065e16d439a8e8b00660e442ad810d011a3a1a006c02f001e002400f8357003205c400686ad09be1a947c88799002a056c6a7808f0b62009200ac171002a1054630400d805e003c00481710056007c00c800d004212fc22c8184804300bc013801f008e00ac00c800900060aec01085570bbe01a404485a70b9e04b42d0805a804300bc015800900060082013c01f008e00ac01780190012000c29a844f025a0224010c0431da1003665d8edf187e3b446f78ed5095623d40068722803f01bc00f803f004e0e441b588ed1d1600b474280050f7a1044010402d9cfe105c0698020804f00fc3b28e851cfe00fc0e58e8b082e236c03d81e28043002473f83a91d01007e0178013007e00bc0cb800f0db6072c73e81fb1d1500660048003003e01240188027005a006403a804d02e20084401803b112a09440508060807700240b8804d00ea0cbc263873300c100860048171009a00ec20887f30142008201dc009000a22541978171009a172436c402d8012007c01880030092002c73f8e83005a329c022803b1d0a3a040499002809300040588010808b002c02e4027801e03cc71b800b0b1638840138e3c803f00c400f403d804e004a00fc01f014d00de0518e82803f04ec00f8e31006a39f4013d0250021007e09d8013001e00d473e401987b63a0a00bc32f00d61bea00ac32f10ae0b4402b88fa8013009c00480bf004e0024005c035007e005c71b4009804e00f40048005001604ac0798895002a04dc09d8019004201a42f98050803303cc02a807e802b001444a80f30256155c090806901ce008409d81fb003e013410f850900463be40b58081090a012443782e105d2096c060827913f203fc3408a008017002401380190016005200fc21f088a09242018794802b155c034811f0262006c15681f90129002e013800900320d5c00281570b5a04840178557002a01a405b800b072200dc00f80451822303c03c8bfe808b155c03485df005603ac15d873b0b4e168c05982a106d1007e00f80451e2e0b2c6de4045808a01e40544045808a332c63c826f0229011603c82db1b7d007e0128ecd003e36ba01bc019004e055c0048121002a155c03480b7075a00bc00585ad007a006c0228037006218e46fe8c891b1201646f640378aae01a42d680eb031e0aec1c28031064e1cec6fd86391bda02740cb847a80330024002803d003217cc01b804f1c6900de00c8009007a00dc0348603006237dc0158c470b6a355201bc03d00320024013803700d216b42f9800500a21a5c26f83570ede139c0fd802480a305cc196806503b61c04414854b0ad626e4308403780a200dc52180f6806f00144488099026215840fd807d027900660048005007a009c00c80991122014408f832d02e6290c07b840503f604c200cc009007a009c00d8031003237dc6fe85e91bd9006600c8ec71e1201cc7854019800a16b400c8173065a23ec1358117034a0e444158bc70ba100661ab8e351dca3bac012805501090026013800910063c0c0188df500323c0403c8ec48033200c78185890b2e202400c855700c6155200cc5471dfe38e477d817307463b12004c0090032006e017800e8033002401e8019004e006c01b404580622fca01bc357006200bc015808700a6106401b8077012e151c022409781de3c5203bc1f900ed00de6fd8547006d01de20c81cf00ed021e07b8041026202b42a384df023e1dec03c88371e21014e01883570b5a35642a38045006e03d40294037803a16b431c8dfd022e00dc31180e51bed014e042868b010e36f40298f16810f137c3cc877b022e215410f8d61087e3eac7e485e70c7607d40b682aa808b16b46f68ecd004a021c767401f888a0a2c65c401b801200f4013801b003e07ec5ff401f81aa00746018027007a105c12682591811006e00d809b008a105c08b84df0d16236c0f187c50f321cbc24b837305ea00c41b88327075a007c06580971d8e352c1018258812f07ec2398096813700c402084170056030c2da88db0956357200dc01b01a6224204acd570b12357200dc01d015216b420b80ef006218e2004c03d004e006c04a80091129025607980711df202540108d510832026c09b824d03f204ea04dc4190256155c2ef836d013605ac02580e70c420b7c4ee409b8256177c2ab80810b0226dc32c832703ce039a04ac07f087e04ac20c8383013604da038c5a900fd012e1018431012a19ec148403d80ea)) (q (ReplayFast.packedGroup 3 0x5e0058e7d001600346cf800b002e0cd4710811b0f321ca47c9800b1d16151c746401781c2190c005800d1cfe029474285f500cd00560058e7e801f3a0c005c00f001600d403f800f001a34540058035001e35746a582cb0062348a007c00f0017006c079800b1c61003e007800d002a00d400481711b6a36fc00b8dbb0ab604346de88d31b5d005600c8009002a0d5c0078035026a009476283e11d7d00662908008802f106c0254015801e00d4401801500ea16a477c4015806a003c401800902e200342c6802308fa03342178060801f003c0048171006a00342938523043a1db47dd8dbf00460a9c0188d88801f) (q (ReplayFast.packedGroup 2 0x1444a8ee705da290c0878ee51dd23b440098e35066e297c0dc817f042a128c0be85e3121e3baa000c0010017001c006800b07b63a0400281cb1d0a3a2c73f85070019001e0068011000e0052006c00f00de0032007c029001b003c018800b002e0014742800d014a39f200bc00b1d02005c018800b1bd5) (ReplayFast.packedGroup 0 0x282001c006858b06ae0024001800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29948 : (runProg 6 (evenMask 217) (s29948,get4 s29948 0) p29948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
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
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h69 h74 h82 h85 h89 h98 h115 h117 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s29948 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3724,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,⟨Z1325,Z5597,Z1325,Z1325⟩,⟨Z2110,(R (R (R Z6819 u21 21) u85 85) u98 98),Z2110,Z2110⟩,⟨Z2965,(R (R Z7434 u89 89) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z377,Z3883,Z377,Z377⟩,⟨(R (R Z1518 u85 85) u89 89),Z5830,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),Z7062,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3120,(R (R Z7569 u21 21) u85 85),Z3120,Z3120⟩⟩,⟨⟨Z678,Z5007,Z678,Z678⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6190 u74 74) u89 89),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2405 48),Z7159,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3328,(R (R Z7671 u21 21) u85 85),Z3328,Z3328⟩⟩,⟨⟨Z1014,Z5237,Z1014,Z1014⟩,⟨(R Z1948 u54 54),(R (R Z6485 u21 21) u85 85),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2677 u115 115),(R Z7288 u74 74),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3515,Z7850,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3774,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1376,Z5640,Z1376,Z1376⟩,⟨Z2159,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2159,Z2159⟩,⟨Z2994,(R (R (R Z7489 u21 21) u82 82) u85 85),Z2994,Z2994⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4243,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1560 96),Z5867,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2308,(R Z7088 u82 82),Z2308,Z2308⟩,⟨(R Z3157 u117 117),(R Z7593 u98 98),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z745,Z5070,Z745,Z745⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6290,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2456 48),(R (R Z7188 u74 74) u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3392,(R (R Z7695 u89 89) u98 98),Z3392,Z3392⟩⟩,⟨⟨(R u118 Z1141 118),Z5265,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1997,(R Z6564 u98 98),Z1997,Z1997⟩,⟨(R u118 Z2780 118),(R Z7321 u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3831,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1418 32),Z5706,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2204,(R (R Z6973 u21 21) u85 85),Z2204,Z2204⟩,⟨Z3029,(R (R (R Z7510 u21 21) u82 82) u85 85),Z3029,Z3029⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4727,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1603 96),Z5994,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2333,(R (R Z7111 u21 21) u85 85),Z2333,Z2333⟩,⟨Z3228,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3228,Z3228⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5132,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1850,(R Z6400 u82 82),Z1850,Z1850⟩,⟨(R u112 Z2479 112),(R (R Z7217 u74 74) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3432,(R Z7729 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R Z1198 u85 85),Z5368,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2022,Z6648,Z2022,Z2022⟩,⟨(R Z2809 u51 51),(R Z7351 u89 89),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3637⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3864,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1458 96),Z5749,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2232,(R (R (R Z7041 u21 21) u74 74) u85 85),Z2232,Z2232⟩,⟨Z3075,(R Z7535 u82 82),Z3075,Z3075⟩⟩,⟨⟨Z618,Z4904,Z618,Z618⟩,⟨(R u96 Z1644 96),(R Z6104 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2360 48),(R Z7135 u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7652 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z967,Z5183,Z967,Z967⟩,⟨(R Z1893 u5 5),(R (R Z6461 u21 21) u85 85),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2646,(R (R Z7239 u74 74) u89 89),Z2646,Z2646⟩,⟨Z3460,(R Z7764 u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u96 Z1242 96),Z5537,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),(R (R Z6750 u74 74) u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u118 Z2869 118),(R (R Z7401 u82 82) u98 98),(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨Z160,Z3758,Z160,Z160⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5602,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6823 u21 21) u85 85),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7445 u98 98),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z386,Z4007,Z386,Z386⟩,⟨(R u32 Z1523 32),Z5836,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2275 112),(R (R Z7070 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3130 u57 57),(R (R Z7574 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z697,Z5058,Z697,Z697⟩,⟨(R Z1734 u2 2),(R Z6212 u74 74),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2410 48),Z7168,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3337,(R (R Z7676 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨Z1023,Z5242,Z1023,Z1023⟩,⟨(R u118 Z1960 118),(R (R Z6491 u21 21) u85 85),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u49 Z2692 49),(R (R Z7295 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z3799,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨Z1394,Z5649,Z1394,Z1394⟩,⟨(R Z2183 u98 98),(R Z6915 u74 74),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2998,(R Z7495 u82 82),Z2998,Z2998⟩⟩,⟨⟨Z518,Z4519,Z518,Z518⟩,⟨(R u32 Z1575 32),Z5875,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2313,(R Z7096 u89 89),Z2313,Z2313⟩,⟨(R Z3180 u54 54),Z7608,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z761,Z5083,Z761,Z761⟩,⟨Z1819,Z6318,Z1819,Z1819⟩,⟨(R u48 Z2462 48),(R Z7193 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3397,(R Z7710 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R Z1170 u21 21),Z5280,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2002,Z6576,Z2002,Z2002⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7328,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3591⟩⟩,⟨⟨⟨(R u69 Z283 69),Z3848,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨(R u32 Z1425 32),Z5715,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2214,(R (R Z6978 u21 21) u85 85),Z2214,Z2214⟩,⟨Z3037,(R (R Z7515 u82 82) u89 89),Z3037,Z3037⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4757,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1607 96),Z6020,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2340,(R (R Z7116 u21 21) u85 85),Z2340,Z2340⟩,⟨Z3248,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3248,Z3248⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5140,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1854,(R (R Z6404 u21 21) u85 85),Z1854,Z1854⟩,⟨(R u112 Z2483 112),(R Z7225 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3437,(R Z7741 u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u32 Z1206 32),Z5381,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2026,Z6672,Z2026,Z2026⟩,⟨Z2823,(R Z7359 u98 98),Z2823,Z2823⟩,Z3644⟩⟩,⟨⟨⟨(R u69 Z340 69),Z3870,(R u69 Z340 69),(R u69 Z340 69)⟩,⟨Z1476,Z5764,Z1476,Z1476⟩,⟨Z2237,(R Z7045 u74 74),Z2237,Z2237⟩,⟨Z3086,(R Z7544 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z634,Z4918,Z634,Z634⟩,⟨(R u96 Z1648 96),(R (R Z6122 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2364 48),Z7141,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7657 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5189,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1899,(R (R Z6465 u21 21) u85 85),Z1899,Z1899⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7245 u74 74) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3488,Z7783,Z3488,Z3488⟩⟩,⟨⟨Z1255,Z5563,Z1255,Z1255⟩,⟨(R u112 Z2065 112),(R Z6758 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2891,(R Z7410 u82 82),Z2891,Z2891⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3762,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5618,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2136,(R (R Z6828 u21 21) u85 85),Z2136,Z2136⟩,⟨Z2982,(R Z7450 u98 98),Z2982,Z2982⟩⟩,⟨⟨Z403,Z4123,Z403,Z403⟩,⟨(R u32 Z1533 32),Z5849,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2285 112),Z7078,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3137,(R (R Z7578 u89 89) u98 98),Z3137,Z3137⟩⟩,⟨⟨Z724,Z5062,Z724,Z724⟩,⟨Z1765,(R Z6240 u82 82),Z1765,Z1765⟩,⟨(R u112 Z2430 112),(R (R Z7174 u74 74) u82 82),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3352,(R (R Z7684 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨(R Z1037 u82 82),Z5253,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1977,(R Z6524 u89 89),Z1977,Z1977⟩,⟨(R u118 Z2771 118),(R (R Z7309 u82 82) u89 89),(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3540⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z3821,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨Z1404,Z5662,Z1404,Z1404⟩,⟨(R (R Z2187 u74 74) u98 98),(R (R Z6948 u82 82) u89 89),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3009,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z3009,Z3009⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4539,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),Z5951,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2318,Z7101,Z2318,Z2318⟩,⟨(R u118 Z3189 118),Z7616,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z774,Z5100,Z774,Z774⟩,⟨Z1827,(R (R (R Z6353 u21 21) u82 82) u85 85),Z1827,Z1827⟩,⟨(R u48 Z2471 48),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3418,(R Z7715 u89 89),Z3418,Z3418⟩⟩,⟨⟨Z1181,Z5303,Z1181,Z1181⟩,⟨Z2010,Z6600,Z2010,Z2010⟩,⟨Z2790,(R (R (R Z7333 u21 21) u85 85) u98 98),Z2790,Z2790⟩,Z3615⟩⟩,⟨⟨⟨Z300,Z3855,Z300,Z300⟩,⟨(R u32 Z1432 32),Z5730,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2223,(R Z6985 u89 89),Z2223,Z2223⟩,⟨(R Z3047 u115 115),(R (R Z7521 u82 82) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z588,Z4773,Z588,Z588⟩,⟨(R u32 Z1629 32),Z6040,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2344,(R Z7122 u89 89),Z2344,Z2344⟩,⟨Z3258,(R (R (R Z7643 u21 21) u85 85) u98 98),Z3258,Z3258⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5145,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R Z1866 u98 98),(R (R (R Z6453 u21 21) u85 85) u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R Z7230 u21 21) u74 74) u85 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3446,(R Z7751 u98 98),Z3446,Z3446⟩⟩,⟨⟨(R u32 Z1218 32),Z5414,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2030,Z6732,Z2030,Z2030⟩,⟨(R (R Z2836 u115 115) u117 117),Z7373,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3654⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3874,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R Z1490 u21 21),Z5771,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2247 48),(R Z7050 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3104,(R Z7551 u82 82),Z3104,Z3104⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4939,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1652 96),Z6156,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2378 112),Z7146,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3320,(R (R Z7661 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨Z992,Z5203,Z992,Z992⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6469 u21 21) u85 85),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2669,(R Z7262 u74 74),Z2669,Z2669⟩,⟨Z3496,Z7807,Z3496,Z3496⟩⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5583,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2074 112),Z6778,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2930 113),(R (R Z7425 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨Z186,Z3767,Z186,Z186⟩,⟨Z1364,Z5634,Z1364,Z1364⟩,⟨Z2145,(R (R Z6889 u21 21) u85 85),Z2145,Z2145⟩,⟨Z2986,Z7458,Z2986,Z2986⟩⟩,⟨⟨Z472,Z4219,Z472,Z472⟩,⟨(R u96 Z1548 96),Z5862,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2302,(R (R (R Z7083 u21 21) u82 82) u85 85),Z2302,Z2302⟩,⟨(R Z3152 u117 117),(R Z7585 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z738,Z5066,Z738,Z738⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6255 u98 98),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2434 112),(R (R Z7178 u74 74) u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3380,(R (R Z7690 u89 89) u98 98),Z3380,Z3380⟩⟩,⟨⟨Z1112,Z5261,Z1112,Z1112⟩,⟨Z1992,(R Z6538 u98 98),Z1992,Z1992⟩,⟨(R u118 Z2775 118),(R Z7317 u82 82),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3560⟩⟩,⟨⟨⟨Z262,Z3827,Z262,Z262⟩,⟨(R Z1409 u89 89),Z5690,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2193,Z6964,Z2193,Z2193⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7505 u21 21) u82 82) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z544,Z4619,Z544,Z544⟩,⟨(R u96 Z1599 96),(R Z5974 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2328,(R (R (R Z7107 u21 21) u85 85) u89 89),Z2328,Z2328⟩,⟨(R u118 Z3204 118),Z7629,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5120,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1839,(R (R Z6360 u82 82) u89 89),Z1839,Z1839⟩,⟨(R u112 Z2475 112),(R (R Z7212 u74 74) u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3425,(R Z7721 u89 89),Z3425,Z3425⟩⟩,⟨⟨Z1193,Z5309,Z1193,Z1193⟩,⟨Z2017,Z6618,Z2017,Z2017⟩,⟨Z2797,(R (R Z7339 u21 21) u85 85),Z2797,Z2797⟩,Z3619⟩⟩,⟨⟨⟨Z320,Z3860,Z320,Z320⟩,⟨(R u96 Z1450 96),Z5744,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2228,Z7025,Z2228,Z2228⟩,⟨Z3052,(R (R Z7528 u82 82) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z600,Z4854,Z600,Z600⟩,⟨(R u32 Z1638 32),(R (R Z6054 u21 21) u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2350 48),(R Z7130 u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,(R (R (R Z7648 u21 21) u85 85) u98 98),Z3264,Z3264⟩⟩,⟨⟨Z941,Z5160,Z941,Z941⟩,⟨Z1873,(R (R Z6457 u21 21) u85 85),Z1873,Z1873⟩,⟨(R u113 Z2550 113),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3452,(R Z7756 u98 98),Z3452,Z3452⟩⟩,⟨⟨(R u96 Z1232 96),Z5508,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),Z6740,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2864 u54 54),Z7394,(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3661⟩⟩,⟨⟨⟨Z359,Z3878,Z359,Z359⟩,⟨(R (R Z1514 u85 85) u89 89),Z5787,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2254 48),(R (R Z7056 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3109,(R Z7564 u82 82),Z3109,Z3109⟩⟩,⟨⟨Z660,Z4983,Z660,Z660⟩,⟨(R u96 Z1656 96),(R (R Z6180 u74 74) u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2388 112),Z7152,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3324,(R (R Z7666 u21 21) u85 85),Z3324,Z3324⟩⟩,⟨⟨Z999,Z5224,Z999,Z999⟩,⟨Z1931,(R (R Z6480 u21 21) u85 85),Z1931,Z1931⟩,⟨Z2673,(R Z7276 u74 74),Z2673,Z2673⟩,⟨Z3503,Z7817,Z3503,Z3503⟩⟩,⟨⟨Z1315,Z5587,Z1315,Z1315⟩,⟨(R Z2105 u9 9),(R Z6804 u82 82),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2946,(R (R Z7430 u21 21) u85 85),Z2946,Z2946⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨Z1327,Z5599,Z1327,Z1327⟩,⟨Z2112,(R (R Z6820 u21 21) u85 85),Z2112,Z2112⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7435 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z378,Z3884,Z378,Z378⟩,⟨(R u32 Z1520 32),Z5831,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2269 112),Z7064,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3121,(R (R Z7570 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z679,Z5053,Z679,Z679⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6192 u74 74) u89 89),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2407 48),Z7160,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3331,(R (R Z7672 u21 21) u85 85),Z3331,Z3331⟩⟩,⟨⟨Z1015,Z5239,Z1015,Z1015⟩,⟨(R Z1950 u54 54),(R (R Z6488 u21 21) u85 85),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z2678 u115 115),(R Z7290 u74 74),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3527,Z7852,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3793,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1380,Z5644,Z1380,Z1380⟩,⟨Z2162,(R (R Z6906 u74 74) u89 89),Z2162,Z2162⟩,⟨Z2995,(R (R Z7491 u82 82) u98 98),Z2995,Z2995⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4251,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1570,Z5870,Z1570,Z1570⟩,⟨Z2310,(R Z7091 u82 82),Z2310,Z2310⟩,⟨Z3158,(R Z7594 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z746,Z5071,Z746,Z746⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6301 u21 21) u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2457 48),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3393,(R (R Z7696 u89 89) u98 98),Z3393,Z3393⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5266,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1998,(R Z6566 u98 98),Z1998,Z1998⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z7322 u98 98),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3575⟩⟩,⟨⟨⟨(R u69 Z276 69),Z3832,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u32 Z1419 32),Z5707,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2205,(R (R Z6974 u21 21) u85 85),Z2205,Z2205⟩,⟨Z3031,(R (R (R Z7511 u21 21) u82 82) u85 85),Z3031,Z3031⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4734,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1604 96),Z6008,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2335,(R (R Z7112 u21 21) u85 85),Z2335,Z2335⟩,⟨Z3232,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3232,Z3232⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5133,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1851,(R (R Z6401 u21 21) u85 85),Z1851,Z1851⟩,⟨(R u112 Z2480 112),(R Z7220 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3433,(R Z7730 u89 89),Z3433,Z3433⟩⟩,⟨⟨Z1199,Z5371,Z1199,Z1199⟩,⟨Z2023,Z6650,Z2023,Z2023⟩,⟨(R Z2813 u51 51),(R Z7352 u89 89),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3639⟩⟩,⟨⟨⟨(R u69 Z329 69),Z3866,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨Z1463,Z5750,Z1463,Z1463⟩,⟨Z2233,(R (R Z7042 u74 74) u89 89),Z2233,Z2233⟩,⟨Z3077,(R Z7539 u82 82),Z3077,Z3077⟩⟩,⟨⟨Z621,Z4908,Z621,Z621⟩,⟨(R u96 Z1645 96),Z6112,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2361 48),(R Z7136 u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7653 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5184,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1894 u5 5),(R (R Z6462 u21 21) u85 85),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2647,(R (R Z7240 u74 74) u89 89),Z2647,Z2647⟩,⟨Z3462,(R Z7766 u98 98),Z3462,Z3462⟩⟩,⟨⟨(R u96 Z1244 96),Z5543,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),(R Z6751 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u118 Z2870 118),(R Z7403 u82 82),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨Z161,Z3759,Z161,Z161⟩,⟨(R (R Z1355 u82 82) u89 89),Z5603,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6825 u21 21) u85 85),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2973,(R Z7446 u98 98),Z2973,Z2973⟩⟩,⟨⟨Z391,Z4047,Z391,Z391⟩,⟨(R u32 Z1530 32),Z5837,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2279 112),Z7073,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3131 u57 57),(R (R Z7575 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z720 u74 74),Z5059,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z6223 u74 74),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2411 48),Z7169,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3339,(R (R Z7677 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z1024,Z5244,Z1024,Z1024⟩,⟨(R u118 Z1966 118),(R (R Z6492 u21 21) u85 85),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u49 Z2693 49),(R Z7296 u89 89),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z3800,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨Z1395,Z5652,Z1395,Z1395⟩,⟨(R (R Z2184 u74 74) u98 98),Z6919,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z2999,(R Z7497 u82 82),Z2999,Z2999⟩⟩,⟨⟨Z519,Z4527,Z519,Z519⟩,⟨(R u32 Z1576 32),Z5879,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2314,(R Z7097 u98 98),Z2314,Z2314⟩,⟨Z3181,Z7609,Z3181,Z3181⟩⟩,⟨⟨Z768,Z5091,Z768,Z768⟩,⟨Z1820,Z6320,Z1820,Z1820⟩,⟨(R u48 Z2465 48),(R Z7196 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3399,(R Z7711 u89 89),Z3399,Z3399⟩⟩,⟨⟨(R Z1172 u21 21),Z5287,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2004,Z6580,Z2004,Z2004⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7329,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3594⟩⟩,⟨⟨⟨Z288,Z3849,Z288,Z288⟩,⟨(R u32 Z1426 32),Z5716,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2217,(R (R Z6979 u21 21) u85 85),Z2217,Z2217⟩,⟨Z3038,(R (R Z7518 u82 82) u89 89),Z3038,Z3038⟩⟩,⟨⟨Z565,Z4761,Z565,Z565⟩,⟨(R u96 Z1608 96),Z6022,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2341,(R (R Z7117 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3251,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3251,Z3251⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5141,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,(R (R (R Z6449 u21 21) u85 85) u89 89),Z1863,Z1863⟩,⟨(R u112 Z2484 112),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3439,(R Z7747 u98 98),Z3439,Z3439⟩⟩,⟨⟨(R u32 Z1209 32),Z5400,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2027,Z6696,Z2027,Z2027⟩,⟨Z2833,(R Z7360 u98 98),Z2833,Z2833⟩,Z3647⟩⟩,⟨⟨⟨(R u69 Z341 69),Z3871,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨Z1478,Z5767,Z1478,Z1478⟩,⟨Z2238,(R Z7046 u74 74),Z2238,Z2238⟩,⟨Z3099,(R Z7545 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4924,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1649 96),(R (R Z6124 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2375 112),Z7142,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3317,(R (R Z7658 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z989,Z5192,Z989,Z989⟩,⟨(R u69 Z1901 69),(R (R Z6466 u21 21) u85 85),(R u69 Z1901 69),(R u69 Z1901 69)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7246 u74 74) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3489,Z7784,Z3489,Z3489⟩⟩,⟨⟨(R Z1275 u9 9),Z5569,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u112 Z2067 112),(R Z6760 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2921 113),(R (R Z7411 u21 21) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3763,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1359 u74 74) u82 82),Z5624,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2138,(R Z6846 u98 98),Z2138,Z2138⟩,⟨Z2983,(R Z7451 u98 98),Z2983,Z2983⟩⟩,⟨⟨Z404,Z4147,Z404,Z404⟩,⟨(R u32 Z1534 32),Z5851,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2286 112),Z7079,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3141,(R Z7580 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z735,Z5063,Z735,Z735⟩,⟨Z1770,(R (R Z6245 u21 21) u85 85),Z1770,Z1770⟩,⟨(R u112 Z2431 112),(R Z7175 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3357,(R (R Z7685 u21 21) u85 85),Z3357,Z3357⟩⟩,⟨⟨Z1040,Z5258,Z1040,Z1040⟩,⟨Z1984,(R Z6528 u89 89),Z1984,Z1984⟩,⟨(R u118 Z2772 118),(R Z7312 u82 82),(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3553⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u85 85),Z3823,(R (R u69 Z244 69) u85 85),(R (R u69 Z244 69) u85 85)⟩,⟨Z1406,Z5665,Z1406,Z1406⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6952 u82 82),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3018,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4543,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),Z5956,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2319,Z7103,Z2319,Z2319⟩,⟨(R u118 Z3192 118),Z7620,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z775,Z5104,Z775,Z775⟩,⟨Z1828,(R (R (R Z6354 u21 21) u82 82) u85 85),Z1828,Z1828⟩,⟨(R u112 Z2472 112),(R (R (R Z7205 u74 74) u82 82) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3420,(R Z7717 u89 89),Z3420,Z3420⟩⟩,⟨⟨Z1184,Z5304,Z1184,Z1184⟩,⟨Z2014,Z6602,Z2014,Z2014⟩,⟨Z2791,(R (R Z7335 u21 21) u85 85),Z2791,Z2791⟩,Z3616⟩⟩,⟨⟨⟨Z308,Z3856,Z308,Z308⟩,⟨(R u96 Z1444 96),Z5731,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2224,(R Z6986 u89 89),Z2224,Z2224⟩,⟨(R Z3049 u115 115),(R (R Z7523 u82 82) u98 98),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z590,Z4775,Z590,Z590⟩,⟨(R u32 Z1632 32),Z6049,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2345,(R Z7124 u89 89),Z2345,Z2345⟩,⟨Z3260,(R (R (R Z7644 u21 21) u85 85) u98 98),Z3260,Z3260⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5146,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1869,(R (R (R Z6454 u21 21) u85 85) u98 98),Z1869,Z1869⟩,⟨(R u113 Z2508 113),(R (R (R Z7231 u21 21) u74 74) u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3447,(R Z7752 u98 98),Z3447,Z3447⟩⟩,⟨⟨(R u32 Z1219 32),Z5417,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2035 48),(R (R Z6736 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2838 u115 115),Z7375,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3656⟩⟩,⟨⟨⟨Z354,Z3875,Z354,Z354⟩,⟨Z1502,Z5773,Z1502,Z1502⟩,⟨(R u48 Z2248 48),(R Z7051 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3105,(R Z7556 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z648,Z4979,Z648,Z648⟩,⟨(R u96 Z1653 96),Z6160,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2385 112),Z7149,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3321,(R (R Z7663 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z993,Z5211,Z993,Z993⟩,⟨Z1924,(R (R Z6470 u21 21) u85 85),Z1924,Z1924⟩,⟨Z2670,(R Z7263 u74 74),Z2670,Z2670⟩,⟨Z3498,Z7813,Z3498,Z3498⟩⟩,⟨⟨Z1307,Z5584,Z1307,Z1307⟩,⟨(R u112 Z2076 112),(R (R Z6781 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2933 113),(R (R Z7426 u21 21) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨Z187,Z3769,Z187,Z187⟩,⟨Z1371,Z5635,Z1371,Z1371⟩,⟨Z2146,Z6894,Z2146,Z2146⟩,⟨Z2988,Z7460,Z2988,Z2988⟩⟩,⟨⟨Z475,Z4223,Z475,Z475⟩,⟨(R u96 Z1549 96),Z5864,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2304,(R (R Z7084 u82 82) u89 89),Z2304,Z2304⟩,⟨(R Z3153 u117 117),(R Z7587 u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z739,Z5067,Z739,Z739⟩,⟨(R (R Z1791 u3 3) u51 51),Z6260,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2435 112),(R Z7179 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3382,(R (R Z7691 u89 89) u98 98),Z3382,Z3382⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5262,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1993,(R Z6558 u98 98),Z1993,Z1993⟩,⟨(R u118 Z2776 118),(R Z7318 u82 82),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3561⟩⟩,⟨⟨⟨Z263,Z3828,Z263,Z263⟩,⟨(R Z1410 u89 89),Z5692,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2200,Z6969,Z2200,Z2200⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7506 u21 21) u82 82) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z545,Z4647,Z545,Z545⟩,⟨(R u96 Z1600 96),(R (R Z5981 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2329,(R (R (R Z7108 u21 21) u85 85) u98 98),Z2329,Z2329⟩,⟨Z3207,Z7630,Z3207,Z3207⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5121,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1840,(R Z6380 u82 82),Z1840,Z1840⟩,⟨(R u112 Z2476 112),(R (R Z7214 u74 74) u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3427,(R Z7722 u89 89),Z3427,Z3427⟩⟩,⟨⟨(R Z1195 u85 85),Z5312,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2019,Z6632,Z2019,Z2019⟩,⟨Z2801,(R (R Z7340 u21 21) u85 85),Z2801,Z2801⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3861,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1452 96),Z5745,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2229,(R Z7037 u74 74),Z2229,Z2229⟩,⟨Z3054,(R (R Z7529 u82 82) u98 98),Z3054,Z3054⟩⟩,⟨⟨(R Z614 u74 74),Z4863,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1640 32),(R (R Z6055 u21 21) u85 85),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2351 48),(R Z7131 u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7649 u21 21) u85 85) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5167,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1874,(R (R Z6458 u21 21) u85 85),Z1874,Z1874⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R (R Z7236 u21 21) u74 74) u85 85),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3454,(R Z7757 u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u96 Z1235 96),Z5514,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),Z6742,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2865,Z7395,Z2865,Z2865⟩,Z3665⟩⟩,⟨⟨⟨Z366,Z3879,Z366,Z366⟩,⟨(R Z1515 u89 89),Z5788,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2255 48),(R Z7057 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3113,(R Z7566 u82 82),Z3113,Z3113⟩⟩,⟨⟨(R Z667 u73 73),Z4984,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1657 96),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),Z7154,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3325,(R (R Z7667 u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨Z1002,Z5230,Z1002,Z1002⟩,⟨Z1937,(R (R Z6481 u21 21) u85 85),Z1937,Z1937⟩,⟨Z2674,(R Z7279 u74 74),Z2674,Z2674⟩,⟨Z3505,Z7830,Z3505,Z3505⟩⟩,⟨⟨Z1316,Z5590,Z1316,Z1316⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6806 u21 21) u85 85),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2958,(R (R Z7431 u21 21) u85 85),Z2958,Z2958⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3735,Z158,Z158⟩,⟨Z1330,Z5600,Z1330,Z1330⟩,⟨Z2121,(R (R Z6821 u21 21) u85 85),Z2121,Z2121⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7438 u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z379,Z3885,Z379,Z379⟩,⟨(R u32 Z1521 32),Z5832,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2273 112),Z7065,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3126 u57 57),(R (R Z7571 u21 21) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z680,Z5056,Z680,Z680⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6202 u74 74),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2408 48),Z7161,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3333,(R (R Z7674 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z1021,Z5240,Z1021,Z1021⟩,⟨(R u118 Z1953 118),(R (R Z6489 u21 21) u85 85),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R Z2679 u115 115),(R Z7291 u74 74),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3528⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3794,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1381,Z5645,Z1381,Z1381⟩,⟨Z2165,(R Z6908 u74 74),Z2165,Z2165⟩,⟨Z2996,(R Z7493 u82 82),Z2996,Z2996⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4379,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1573 32),Z5871,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2311,(R Z7092 u82 82),Z2311,Z2311⟩,⟨Z3164,(R Z7595 u98 98),Z3164,Z3164⟩⟩,⟨⟨Z747,Z5072,Z747,Z747⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6302 u21 21) u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2458 48),(R (R Z7191 u74 74) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3394,(R Z7708 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z1148,Z5267,Z1148,Z1148⟩,⟨Z1999,(R Z6568 u98 98),Z1999,Z1999⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7325,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3579⟩⟩,⟨⟨⟨(R u69 Z281 69),Z3842,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨(R u32 Z1420 32),Z5712,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2209,(R (R Z6975 u21 21) u85 85),Z2209,Z2209⟩,⟨Z3032,(R (R (R Z7512 u82 82) u89 89) u98 98),Z3032,Z3032⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4748,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1605 96),Z6014,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2338,(R (R Z7114 u21 21) u85 85),Z2338,Z2338⟩,⟨Z3234,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5138,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1852,(R (R Z6402 u21 21) u85 85),Z1852,Z1852⟩,⟨(R u112 Z2481 112),(R Z7221 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3434,(R Z7731 u89 89),Z3434,Z3434⟩⟩,⟨⟨(R Z1200 u85 85),Z5372,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2024,Z6664,Z2024,Z2024⟩,⟨Z2821,(R Z7356 u98 98),Z2821,Z2821⟩,Z3641⟩⟩,⟨⟨⟨Z335,Z3868,Z335,Z335⟩,⟨Z1466,Z5751,Z1466,Z1466⟩,⟨Z2235,(R (R Z7043 u74 74) u98 98),Z2235,Z2235⟩,⟨Z3078,(R Z7542 u82 82),Z3078,Z3078⟩⟩,⟨⟨Z622,Z4910,Z622,Z622⟩,⟨(R u96 Z1646 96),(R Z6116 u82 82),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2362 48),Z7137,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7654 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5185,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1896 u5 5),(R (R Z6463 u21 21) u85 85),(R Z1896 u5 5),(R Z1896 u5 5)⟩,⟨Z2648,(R (R Z7241 u74 74) u89 89),Z2648,Z2648⟩,⟨Z3464,(R Z7767 u98 98),Z3464,Z3464⟩⟩,⟨⟨(R u96 Z1245 96),Z5547,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u118 Z2878 118),(R Z7404 u82 82),(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3760,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5610,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6826 u21 21) u85 85),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2978,(R Z7447 u98 98),Z2978,Z2978⟩⟩,⟨⟨Z392,Z4079,Z392,Z392⟩,⟨(R u32 Z1531 32),Z5840,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2280 112),Z7074,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3132,(R (R Z7576 u21 21) u85 85),Z3132,Z3132⟩⟩,⟨⟨Z721,Z5060,Z721,Z721⟩,⟨(R (R Z1736 u2 2) u50 50),(R Z6224 u74 74),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2428 112),Z7170,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3341,(R (R Z7682 u21 21) u85 85),Z3341,Z3341⟩⟩,⟨⟨Z1025,Z5247,Z1025,Z1025⟩,⟨(R u118 Z1970 118),(R Z6500 u89 89),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u49 Z2698 49),Z7298,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3534⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z3806,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨Z1396,Z5658,Z1396,Z1396⟩,⟨(R Z2185 u74 74),(R (R Z6920 u21 21) u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3005,(R Z7499 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z522,Z4531,Z522,Z522⟩,⟨(R u32 Z1577 32),Z5923,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2315,Z7099,Z2315,Z2315⟩,⟨(R Z3182 u54 54),Z7611,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z772,Z5095,Z772,Z772⟩,⟨Z1821,Z6324,Z1821,Z1821⟩,⟨(R u48 Z2466 48),(R Z7201 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3412,(R Z7712 u89 89),Z3412,Z3412⟩⟩,⟨⟨Z1173,Z5293,Z1173,Z1173⟩,⟨Z2006,Z6588,Z2006,Z2006⟩,⟨Z2787,Z7330,Z2787,Z2787⟩,Z3613⟩⟩,⟨⟨⟨Z289,Z3852,Z289,Z289⟩,⟨(R u32 Z1430 32),Z5720,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2218,(R (R Z6981 u21 21) u85 85),Z2218,Z2218⟩,⟨Z3044,(R (R Z7519 u82 82) u89 89),Z3044,Z3044⟩⟩,⟨⟨Z567,Z4763,Z567,Z567⟩,⟨(R u32 Z1627 32),Z6026,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2342,(R (R Z7118 u89 89) u98 98),Z2342,Z2342⟩,⟨Z3252,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3252,Z3252⟩⟩,⟨⟨Z894,Z5143,Z894,Z894⟩,⟨Z1864,(R (R (R Z6450 u21 21) u85 85) u89 89),Z1864,Z1864⟩,⟨(R u112 Z2485 112),(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3441,(R Z7748 u98 98),Z3441,Z3441⟩⟩,⟨⟨(R u32 Z1212 32),Z5410,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2028,Z6710,Z2028,Z2028⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7361 u98 98),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3649⟩⟩,⟨⟨⟨(R u69 Z342 69),Z3872,(R u69 Z342 69),(R u69 Z342 69)⟩,⟨Z1482,Z5768,Z1482,Z1482⟩,⟨Z2240,(R Z7047 u74 74),Z2240,Z2240⟩,⟨Z3101,(R Z7549 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4926,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1650 96),Z6146,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2376 112),Z7143,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3318,(R (R Z7659 u21 21) u85 85),Z3318,Z3318⟩⟩,⟨⟨Z990,Z5195,Z990,Z990⟩,⟨(R u69 Z1906 69),(R (R Z6467 u21 21) u85 85),(R u69 Z1906 69),(R u69 Z1906 69)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7247 u74 74) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3493,Z7785,Z3493,Z3493⟩⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5579,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2071 112),(R Z6762 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2924 113),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨Z184,Z3764,Z184,Z184⟩,⟨Z1360,Z5625,Z1360,Z1360⟩,⟨Z2141,(R Z6847 u98 98),Z2141,Z2141⟩,⟨Z2984,(R Z7452 u98 98),Z2984,Z2984⟩⟩,⟨⟨Z405,Z4171,Z405,Z405⟩,⟨(R u32 Z1535 32),Z5852,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2287 112),Z7080,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3143,(R Z7582 u89 89),Z3143,Z3143⟩⟩,⟨⟨Z736,Z5064,Z736,Z736⟩,⟨(R Z1787 u3 3),(R (R Z6246 u21 21) u85 85),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2432 112),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3372,(R (R Z7686 u21 21) u85 85),Z3372,Z3372⟩⟩,⟨⟨(R Z1041 u82 82),Z5259,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1989,(R Z6532 u89 89),Z1989,Z1989⟩,⟨(R u118 Z2773 118),(R Z7313 u82 82),(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3555⟩⟩,⟨⟨⟨Z247,Z3825,Z247,Z247⟩,⟨(R Z1407 u89 89),Z5680,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2189,(R (R Z6959 u21 21) u85 85),Z2189,Z2189⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7503 u21 21) u82 82) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4551,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1581 32),(R Z5964 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2326,Z7104,Z2326,Z2326⟩,⟨(R u118 Z3193 118),Z7621,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z777,Z5110,Z777,Z777⟩,⟨Z1830,(R (R (R Z6355 u21 21) u82 82) u85 85),Z1830,Z1830⟩,⟨(R u112 Z2473 112),(R (R Z7207 u74 74) u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3422,(R Z7719 u89 89),Z3422,Z3422⟩⟩,⟨⟨Z1191,Z5305,Z1191,Z1191⟩,⟨Z2015,Z6604,Z2015,Z2015⟩,⟨Z2795,(R (R Z7336 u21 21) u85 85),Z2795,Z2795⟩,Z3617⟩⟩,⟨⟨⟨Z309,Z3857,Z309,Z309⟩,⟨(R u96 Z1445 96),Z5733,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2226,(R Z6991 u89 89),Z2226,Z2226⟩,⟨(R Z3050 u115 115),(R (R Z7524 u82 82) u98 98),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z591,Z4779,Z591,Z591⟩,⟨(R u32 Z1633 32),Z6051,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2348,(R Z7125 u89 89),Z2348,Z2348⟩,⟨Z3261,(R (R (R Z7645 u21 21) u85 85) u98 98),Z3261,Z3261⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5147,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R Z1870 u98 98),(R (R (R Z6455 u21 21) u85 85) u98 98),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R Z7232 u21 21) u74 74) u85 85),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3449,(R Z7753 u98 98),Z3449,Z3449⟩⟩,⟨⟨(R u32 Z1221 32),Z5459,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),(R Z6737 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2839 u115 115) u117 117),Z7376,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3658⟩⟩,⟨⟨⟨Z356,Z3876,Z356,Z356⟩,⟨Z1508,Z5785,Z1508,Z1508⟩,⟨(R u48 Z2249 48),(R Z7054 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3107,(R Z7562 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u69 Z658 69),Z4980,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨(R u96 Z1654 96),(R Z6172 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2386 112),Z7150,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3322,(R (R Z7664 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨Z996,Z5213,Z996,Z996⟩,⟨Z1925,(R (R Z6472 u21 21) u85 85),Z1925,Z1925⟩,⟨Z2671,(R Z7269 u74 74),Z2671,Z2671⟩,⟨Z3500,Z7815,Z3500,Z3500⟩⟩,⟨⟨Z1309,Z5585,Z1309,Z1309⟩,⟨Z2083,(R (R (R Z6794 u21 21) u82 82) u85 85),Z2083,Z2083⟩,⟨(R u113 Z2936 113),(R (R Z7427 u21 21) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3771,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1374,Z5636,Z1374,Z1374⟩,⟨Z2155,Z6895,Z2155,Z2155⟩,⟨Z2989,Z7476,Z2989,Z2989⟩⟩,⟨⟨Z478,Z4227,Z478,Z478⟩,⟨(R u96 Z1556 96),Z5865,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2305,(R (R Z7085 u82 82) u98 98),Z2305,Z2305⟩,⟨(R Z3155 u117 117),(R Z7590 u98 98),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z740,Z5068,Z740,Z740⟩,⟨Z1796,Z6268,Z1796,Z1796⟩,⟨(R u112 Z2436 112),(R Z7185 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3384,(R (R Z7693 u89 89) u98 98),Z3384,Z3384⟩⟩,⟨⟨(R Z1121 u54 54),Z5263,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1995,(R Z6560 u98 98),Z1995,Z1995⟩,⟨(R u118 Z2777 118),(R Z7319 u82 82),(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3564⟩⟩,⟨⟨⟨Z267,Z3829,Z267,Z267⟩,⟨(R Z1412 u89 89),Z5700,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2202,(R (R (R Z6971 u21 21) u85 85) u89 89),Z2202,Z2202⟩,⟨Z3026,(R (R (R Z7508 u21 21) u82 82) u85 85),Z3026,Z3026⟩⟩,⟨⟨Z548,Z4707,Z548,Z548⟩,⟨(R u96 Z1601 96),(R (R Z5983 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2331,(R (R Z7109 u21 21) u85 85),Z2331,Z2331⟩,⟨Z3211,Z7631,Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5122,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1843,(R Z6390 u82 82),Z1843,Z1843⟩,⟨(R u112 Z2477 112),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3428,(R Z7727 u89 89),Z3428,Z3428⟩⟩,⟨⟨(R Z1196 u85 85),Z5345,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2020,Z6640,Z2020,Z2020⟩,⟨Z2802,(R (R Z7341 u21 21) u85 85),Z2802,Z2802⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3862,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1456 96),Z5746,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2230,(R (R Z7039 u74 74) u82 82),Z2230,Z2230⟩,⟨Z3055,(R Z7531 u82 82),Z3055,Z3055⟩⟩,⟨⟨Z616,Z4900,Z616,Z616⟩,⟨(R u32 Z1642 32),Z6080,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2352 48),(R Z7133 u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7650 u21 21) u85 85) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5173,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1879,(R (R Z6459 u21 21) u85 85),Z1879,Z1879⟩,⟨Z2628,(R (R (R Z7237 u21 21) u74 74) u85 85),Z2628,Z2628⟩,⟨Z3455,(R Z7758 u98 98),Z3455,Z3455⟩⟩,⟨⟨(R u96 Z1236 96),Z5518,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),Z6746,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2866 u54 54),Z7396,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3668⟩⟩,⟨⟨⟨Z372,Z3880,Z372,Z372⟩,⟨(R Z1516 u85 85),Z5815,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2259 48),Z7059,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3114,(R (R (R Z7567 u21 21) u85 85) u89 89),Z3114,Z3114⟩⟩,⟨⟨Z676,Z4985,Z676,Z676⟩,⟨(R u96 Z1658 96),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),Z7155,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3326,(R (R Z7669 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z1004,Z5235,Z1004,Z1004⟩,⟨Z1942,(R (R Z6482 u21 21) u85 85),Z1942,Z1942⟩,⟨(R Z2675 u115 115),(R Z7280 u74 74),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3506,Z7841,Z3506,Z3506⟩⟩,⟨⟨Z1317,Z5591,Z1317,Z1317⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6808 u98 98),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2959,(R (R Z7432 u21 21) u85 85),Z2959,Z2959⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3756,Z159,Z159⟩,⟨Z1333,Z5601,Z1333,Z1333⟩,⟨(R Z2130 u97 97),(R (R Z6822 u21 21) u85 85),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7443 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z380,Z3886,Z380,Z380⟩,⟨(R u32 Z1522 32),Z5834,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2274 112),Z7066,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3127 u57 57),(R (R Z7572 u21 21) u85 85),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z695,Z5057,Z695,Z695⟩,⟨Z1723,(R Z6208 u74 74),Z1723,Z1723⟩,⟨(R u48 Z2409 48),Z7167,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3335,(R (R Z7675 u21 21) u85 85),Z3335,Z3335⟩⟩,⟨⟨Z1022,Z5241,Z1022,Z1022⟩,⟨(R u118 Z1958 118),(R (R Z6490 u21 21) u85 85),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2680,(R Z7292 u74 74),Z2680,Z2680⟩,Z3530⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z3797,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨Z1385,Z5646,Z1385,Z1385⟩,⟨Z2168,(R Z6910 u74 74),Z2168,Z2168⟩,⟨Z2997,(R Z7494 u82 82),Z2997,Z2997⟩⟩,⟨⟨Z512,Z4515,Z512,Z512⟩,⟨(R u32 Z1574 32),Z5872,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2312,(R (R Z7095 u21 21) u85 85),Z2312,Z2312⟩,⟨(R Z3179 u54 54),(R Z7596 u98 98),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z749,Z5077,Z749,Z749⟩,⟨Z1818,(R (R Z6304 u21 21) u85 85),Z1818,Z1818⟩,⟨(R u48 Z2461 48),(R (R Z7192 u74 74) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3395,(R Z7709 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z1167,Z5272,Z1167,Z1167⟩,⟨Z2001,Z6572,Z2001,Z2001⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7326,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3589⟩⟩,⟨⟨⟨(R u69 Z282 69),Z3847,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨(R u32 Z1424 32),Z5714,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2212,(R (R Z6976 u21 21) u85 85),Z2212,Z2212⟩,⟨Z3035,(R (R Z7514 u82 82) u89 89),Z3035,Z3035⟩⟩,⟨⟨(R Z563 u67 67),Z4751,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1606 96),Z6018,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2339,(R (R Z7115 u21 21) u85 85),Z2339,Z2339⟩,⟨Z3235,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3235,Z3235⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5139,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1853,(R (R Z6403 u21 21) u85 85),Z1853,Z1853⟩,⟨(R u112 Z2482 112),(R Z7224 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3436,(R Z7732 u89 89),Z3436,Z3436⟩⟩,⟨⟨(R u32 Z1203 32),Z5375,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2025,Z6668,Z2025,Z2025⟩,⟨Z2822,(R Z7358 u98 98),Z2822,Z2822⟩,Z3642⟩⟩,⟨⟨⟨Z336,Z3869,Z336,Z336⟩,⟨Z1472,Z5762,Z1472,Z1472⟩,⟨Z2236,(R Z7044 u74 74),Z2236,Z2236⟩,⟨Z3080,(R Z7543 u82 82),Z3080,Z3080⟩⟩,⟨⟨Z628,Z4916,Z628,Z628⟩,⟨(R u96 Z1647 96),(R (R Z6121 u21 21) u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2363 48),Z7139,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7656 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5186,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1897 u5 5),(R (R Z6464 u21 21) u85 85),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7242 u74 74) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3465,(R Z7768 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u96 Z1247 96),Z5550,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),(R Z6755 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u118 Z2879 118),(R Z7408 u82 82),(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3761,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5611,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6827 u21 21) u85 85),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2979,(R Z7449 u98 98),Z2979,Z2979⟩⟩,⟨⟨Z401,Z4119,Z401,Z401⟩,⟨(R u32 Z1532 32),Z5847,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),Z7076,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3134,(R (R Z7577 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨(R Z723 u74 74),Z5061,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1737 u2 2) u50 50),(R Z6230 u74 74),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2429 112),(R Z7173 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3351,(R (R Z7683 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨Z1035,Z5252,Z1035,Z1035⟩,⟨(R Z1972 u98 98),(R Z6508 u89 89),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2705 u21 21) u54 54),(R (R (R Z7308 u21 21) u82 82) u85 85),(R (R Z2705 u21 21) u54 54),(R (R Z2705 u21 21) u54 54)⟩,Z3536⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z3820,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨Z1403,Z5661,Z1403,Z1403⟩,⟨(R (R Z2186 u74 74) u98 98),(R (R (R Z6947 u21 21) u82 82) u85 85),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3006,(R Z7500 u82 82),Z3006,Z3006⟩⟩,⟨⟨Z531,Z4535,Z531,Z531⟩,⟨(R u32 Z1578 32),Z5943,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2316,Z7100,Z2316,Z2316⟩,⟨(R Z3184 u54 54),Z7615,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z773,Z5097,Z773,Z773⟩,⟨Z1822,Z6348,Z1822,Z1822⟩,⟨(R u48 Z2468 48),(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3417,(R Z7714 u89 89),Z3417,Z3417⟩⟩,⟨⟨Z1180,Z5298,Z1180,Z1180⟩,⟨Z2009,Z6596,Z2009,Z2009⟩,⟨Z2789,(R (R (R Z7332 u21 21) u85 85) u89 89),Z2789,Z2789⟩,Z3614⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3854,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1431 32),Z5727,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2219,(R (R Z6982 u89 89) u98 98),Z2219,Z2219⟩,⟨(R Z3046 u115 115),(R (R Z7520 u82 82) u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z586,Z4769,Z586,Z586⟩,⟨(R u32 Z1628 32),(R Z6034 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2343,(R Z7119 u89 89),Z2343,Z2343⟩,⟨Z3255,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3255,Z3255⟩⟩,⟨⟨(R Z905 u50 50),Z5144,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R Z1865 u98 98),(R (R (R Z6452 u21 21) u85 85) u89 89),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u112 Z2487 112),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3445,(R Z7750 u98 98),Z3445,Z3445⟩⟩,⟨⟨(R u32 Z1215 32),Z5411,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2029,(R Z6731 u74 74),Z2029,Z2029⟩,⟨(R (R Z2835 u115 115) u117 117),Z7364,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3651⟩⟩,⟨⟨⟨Z346,Z3873,Z346,Z346⟩,⟨Z1485,Z5770,Z1485,Z1485⟩,⟨Z2242,(R Z7049 u74 74),Z2242,Z2242⟩,⟨Z3103,(R Z7550 u82 82),Z3103,Z3103⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4932,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1651 96),Z6148,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2377 112),Z7145,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3319,(R (R Z7660 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z991,Z5197,Z991,Z991⟩,⟨(R u69 Z1912 69),(R (R Z6468 u21 21) u85 85),(R u69 Z1912 69),(R u69 Z1912 69)⟩,⟨Z2668,(R (R Z7255 u74 74) u98 98),Z2668,Z2668⟩,⟨Z3495,Z7795,Z3495,Z3495⟩⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5581,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2073 112),(R (R Z6767 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2927 113),(R (R (R Z7424 u21 21) u85 85) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨Z185,Z3765,Z185,Z185⟩,⟨Z1362,Z5626,Z1362,Z1362⟩,⟨Z2144,Z6862,Z2144,Z2144⟩,⟨Z2985,Z7455,Z2985,Z2985⟩⟩,⟨⟨Z471,Z4211,Z471,Z471⟩,⟨(R u96 Z1547 96),Z5859,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2295,(R Z7082 u82 82),Z2295,Z2295⟩,⟨Z3147,(R Z7584 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z737,Z5065,Z737,Z737⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z6248 u21 21) u85 85),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2433 112),(R (R Z7177 u74 74) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3375,(R (R Z7687 u21 21) u85 85),Z3375,Z3375⟩⟩,⟨⟨Z1095,Z5260,Z1095,Z1095⟩,⟨Z1990,(R Z6536 u98 98),Z1990,Z1990⟩,⟨(R u118 Z2774 118),(R Z7316 u82 82),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3559⟩⟩,⟨⟨⟨Z261,Z3826,Z261,Z261⟩,⟨(R Z1408 u89 89),Z5689,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2191,Z6962,Z2191,Z2191⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z7504 u21 21) u82 82) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4587,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1582 32),Z5966,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2327,Z7105,Z2327,Z2327⟩,⟨(R u118 Z3202 118),Z7627,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5116,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1834,(R (R (R Z6356 u21 21) u82 82) u85 85),Z1834,Z1834⟩,⟨(R u112 Z2474 112),(R (R Z7208 u74 74) u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3424,(R Z7720 u89 89),Z3424,Z3424⟩⟩,⟨⟨Z1192,Z5306,Z1192,Z1192⟩,⟨Z2016,Z6606,Z2016,Z2016⟩,⟨Z2796,(R (R Z7337 u21 21) u85 85),Z2796,Z2796⟩,Z3618⟩⟩,⟨⟨⟨Z310,Z3859,Z310,Z310⟩,⟨(R u96 Z1446 96),Z5743,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2227,Z7020,Z2227,Z2227⟩,⟨(R Z3051 u115 115),(R (R Z7525 u82 82) u98 98),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z599,Z4831,Z599,Z599⟩,⟨(R u32 Z1636 32),(R (R Z6053 u21 21) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2349 48),(R Z7126 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3262,(R (R (R Z7646 u21 21) u85 85) u98 98),Z3262,Z3262⟩⟩,⟨⟨Z936,Z5152,Z936,Z936⟩,⟨Z1871,(R (R (R Z6456 u21 21) u85 85) u98 98),Z1871,Z1871⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R (R Z7234 u21 21) u74 74) u85 85),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3451,(R Z7755 u98 98),Z3451,Z3451⟩⟩,⟨⟨(R u96 Z1229 96),Z5505,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z6739,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2840,Z7386,Z2840,Z2840⟩,Z3660⟩⟩,⟨⟨⟨Z357,Z3877,Z357,Z357⟩,⟨(R (R Z1513 u85 85) u89 89),Z5786,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2253 48),Z7055,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3108,(R Z7563 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u69 Z659 69),Z4981,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R u96 Z1655 96),(R Z6176 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2387 112),Z7151,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3323,(R (R Z7665 u21 21) u85 85),Z3323,Z3323⟩⟩,⟨⟨Z998,Z5217,Z998,Z998⟩,⟨Z1929,(R (R Z6477 u21 21) u85 85),Z1929,Z1929⟩,⟨Z2672,(R Z7271 u74 74),Z2672,Z2672⟩,⟨Z3501,Z7816,Z3501,Z3501⟩⟩,⟨⟨Z1312,Z5586,Z1312,Z1312⟩,⟨Z2084,(R Z6803 u82 82),Z2084,Z2084⟩,⟨(R Z2942 u89 89),(R (R Z7428 u21 21) u85 85),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3773,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1375,Z5637,Z1375,Z1375⟩,⟨Z2156,(R Z6904 u74 74),Z2156,Z2156⟩,⟨Z2993,Z7487,Z2993,Z2993⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4235,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1558 96),Z5866,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2306,(R Z7087 u82 82),Z2306,Z2306⟩,⟨(R Z3156 u117 117),(R Z7591 u98 98),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z742,Z5069,Z742,Z742⟩,⟨(R (R Z1812 u97 97) u115 115),Z6288,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2437 112),(R Z7186 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3385,(R (R Z7694 u89 89) u98 98),Z3385,Z3385⟩⟩,⟨⟨(R u118 Z1137 118),Z5264,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1996,(R Z6561 u98 98),Z1996,Z1996⟩,⟨(R u118 Z2778 118),(R (R Z7320 u21 21) u85 85),(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3830,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1414 32),Z5702,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2203,(R (R (R Z6972 u21 21) u85 85) u98 98),Z2203,Z2203⟩,⟨Z3028,(R (R (R Z7509 u21 21) u82 82) u85 85),Z3028,Z3028⟩⟩,⟨⟨Z557,Z4725,Z557,Z557⟩,⟨(R u96 Z1602 96),(R Z5986 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2332,(R (R Z7110 u21 21) u85 85),Z2332,Z2332⟩,⟨Z3222,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),Z3222,Z3222⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5127,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1844,(R Z6392 u82 82),Z1844,Z1844⟩,⟨(R u112 Z2478 112),(R (R Z7216 u74 74) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3430,(R Z7728 u89 89),Z3430,Z3430⟩⟩,⟨⟨(R Z1197 u85 85),Z5346,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2021,Z6644,Z2021,Z2021⟩,⟨Z2807,(R (R Z7342 u21 21) u85 85),Z2807,Z2807⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3863,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1457 96),Z5748,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2231,(R Z7040 u74 74),Z2231,Z2231⟩,⟨Z3067,(R Z7532 u82 82),Z3067,Z3067⟩⟩,⟨⟨(R Z617 u74 74),Z4903,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1643 96),Z6090,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2359 48),(R Z7134 u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7651 u21 21) u85 85) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5178,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1885,(R (R Z6460 u21 21) u85 85),Z1885,Z1885⟩,⟨Z2645,(R (R (R Z7238 u74 74) u89 89) u98 98),Z2645,Z2645⟩,⟨Z3456,(R Z7763 u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u96 Z1238 96),Z5525,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),(R Z6748 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u118 Z2867 118),(R (R (R Z7399 u21 21) u82 82) u85 85),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3670⟩⟩,⟨⟨⟨Z374,Z3881,Z374,Z374⟩,⟨(R (R Z1517 u85 85) u89 89),Z5816,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),Z7060,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3115,(R (R (R Z7568 u21 21) u85 85) u98 98),Z3115,Z3115⟩⟩,⟨⟨Z677,Z4988,Z677,Z677⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2404 48),Z7156,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3327,(R (R Z7670 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨Z1005,Z5236,Z1005,Z1005⟩,⟨(R Z1945 u54 54),(R (R Z6484 u21 21) u85 85),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R Z2676 u115 115),(R Z7281 u74 74),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3514,Z7842,Z3514,Z3514⟩⟩,⟨⟨Z1324,Z5592,Z1324,Z1324⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R (R Z6818 u21 21) u85 85) u89 89),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2962,(R (R Z7433 u21 21) u85 85),Z2962,Z2962⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29948 ok29948)
