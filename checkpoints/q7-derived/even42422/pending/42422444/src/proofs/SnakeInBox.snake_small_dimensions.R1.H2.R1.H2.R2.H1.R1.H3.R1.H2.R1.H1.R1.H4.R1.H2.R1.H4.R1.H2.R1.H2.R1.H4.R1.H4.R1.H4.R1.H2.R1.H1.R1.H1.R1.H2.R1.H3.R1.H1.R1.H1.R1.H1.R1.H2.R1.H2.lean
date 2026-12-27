import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s21954 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080977167783411779) (lf 90117) (lf 90117)) (node (lf 12416622757) (lf 8855419042361449857082) (lf 12416622757) (lf 12416622757)) (node (lf 8120901719) (lf 1098989367538040840) (lf 8120901719) (lf 8120901719)) (lf 1056881)) (node (node (lf 82209907429036952849072136) (lf 6862900447727854010392) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094074909) (lf 17247862792) (lf 4094074909) (lf 4094074909)) (node (lf 14967070935) (lf 8560199055398266290190) (lf 14967070935) (lf 14967070935)) (lf 3359023)) (node (node (lf 52231030431767) (lf 8043564129339985739806) (lf 52231030431767) (lf 52231030431767)) (node (lf 15302492360) (lf 135250735710230) (lf 15302492360) (lf 15302492360)) (node (lf 9150666052579048063176) (lf 8560235090792355086362) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3441009)) (node (node (lf 1044936280432255142) (lf 9150566937645734903848) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 999912930287337614) (lf 17248698450) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140204310323415) (lf 127556637229126) (lf 140204310323415) (lf 140204310323415)) (lf 963857187447529502))) (node (node (node (lf 40133852274697) (lf 1144034160575987747) (lf 40133852274697) (lf 40133852274697)) (node (lf 11437512784544570728486) (lf 9372026963314640552008) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1794139) (lf 1107962482066112524) (lf 1794139) (lf 1794139)) (lf 3416479)) (node (node (lf 30238650343447) (lf 6641539521041959993372) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341807) (lf 909815644810723340) (lf 4228341807) (lf 4228341807)) (node (lf 1827037) (lf 891797393312530454) (lf 1827037) (lf 1827037)) (lf 3440961)) (node (node (lf 303139) (lf 9150422816960100646942) (lf 303139) (lf 303139)) (node (lf 1035945575865450695) (lf 1157559254988521498) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 13429788191944845393964) (lf 7305658340891777351716) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3187075)) (node (node (lf 846773498580074636) (lf 9298140892434703007788) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027399313) (lf 137449758998636) (lf 14027399313) (lf 14027399313)) (node (lf 136905775456441) (lf 9076843030437243453514) (lf 136905775456441) (lf 136905775456441)) (lf 1080956277062393896))) (node (node (node (lf 81000834017446539126980612) (lf 6641539514444890226704) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8120639513) (lf 9150666037728258162766) (lf 8120639513) (lf 8120639513)) (node (lf 138003407790235) (lf 9224263826554996965388) (lf 138003407790235) (lf 138003407790235)) (lf 3277079)) (node (node (lf 50031738724379) (lf 6863008536317934354460) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819226783) (lf 747675612126429198) (lf 12819226783) (lf 12819226783)) (node (lf 876579) (lf 945866977925742614) (lf 876579) (lf 876579)) (lf 3359055)) (node (node (lf 1368103) (lf 9298140884738121613342) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 891803996489564198) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846315731) (lf 9076743930354720194596) (lf 16846315731) (lf 16846315731)) (lf 3473791)) (node (node (lf 7583703087) (lf 9372062977818008420398) (lf 7583703087) (lf 7583703087)) (node (lf 1531287651155116117) (lf 9529573384) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 1144052860663513274) (lf 16509747308) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 981880382318559267))) (node (node (node (lf 25840603750411) (lf 9150404794865009737744) (lf 25840603750411) (lf 25840603750411)) (node (lf 12685107355) (lf 141303619682337) (lf 12685107355) (lf 12685107355)) (node (lf 16980353243) (lf 6051225688587089690638) (lf 16980353243) (lf 16980353243)) (lf 3178789)) (node (node (lf 10478164998020239958042) (lf 8043744272225569259548) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1515697) (lf 90170758299670) (lf 1515697) (lf 1515697)) (node (lf 16577781927) (lf 90170288537626) (lf 16577781927) (lf 16577781927)) (lf 3490145)) (node (node (lf 57727112241189) (lf 8043618178033072422952) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523106831) (lf 141300532609094) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298276040563618513076) (lf 127554489745446) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 1080943082922598416)) (node (node (lf 16174686353) (lf 8043744286519220420662) (lf 16174686353) (lf 16174686353)) (node (lf 65426780905495) (lf 1107970178647539720) (lf 65426780905495) (lf 65426780905495)) (lf 1153060609606779068) (lf 1080973869248479299)))) (node (node (node (node (lf 1161964990027087876) (lf 1144027563506122819) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 1548469) (lf 9372026955618059157562) (lf 1548469) (lf 1548469)) (node (lf 8120901705) (lf 15570108424) (lf 8120901705) (lf 8120901705)) (lf 2105585)) (node (node (lf 7674638256168252850316) (lf 6715371531134182948888) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107741) (lf 135250735710216) (lf 8389107741) (lf 8389107741)) (node (lf 14967038159) (lf 9076707889463073259534) (lf 14967038159) (lf 14967038159)) (lf 3506479)) (node (node (lf 999903581619609754) (lf 6863008537417445982238) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12027664488512367419458) (lf 738675009941438490) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 9150666052579047833768) (lf 9076743924857162055706) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3539313)) (node (node (lf 1425580) (lf 9298275998224501112872) (lf 1425580) (lf 1425580)) (node (lf 7583965261) (lf 1126015366369067090) (lf 7583965261) (lf 7583965261)) (node (lf 9372063017957968363734) (lf 134153707094086) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 1080950779504255006))) (node (node (node (lf 1006739467) (lf 1144046255204073507) (lf 1006739467) (lf 1006739467)) (node (lf 16577388711) (lf 8855419052257054507084) (lf 16577388711) (lf 16577388711)) (node (lf 67626072694811) (lf 7748326142271943819276) (lf 67626072694811) (lf 67626072694811)) (lf 3547567)) (node (node (lf 1252047977422454807) (lf 7895918118056491204636) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228309023) (lf 141296640294924) (lf 4228309023) (lf 4228309023)) (node (lf 1826977) (lf 1125984577425457174) (lf 1826977) (lf 1826977)) (lf 3547567)) (node (node (lf 10773096719422698307588) (lf 8043681222930297585694) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14027399367) (lf 747687708901818404) (lf 14027399367) (lf 14027399367)) (node (lf 111225898279994892218925104) (lf 9076545771971115532324) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3309947)) (node (node (lf 11142112670088899641358) (lf 7896026214343152943150) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12470404365078758056002) (lf 17249026170) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9445854496202495295672) (lf 134153975529546) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 819749694678155308))) (node (node (node (lf 112711552966797) (lf 7895918111459421437968) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622839) (lf 9150566962934502342742) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 111060070252556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3408153)) (node (node (lf 10404368998033204142090) (lf 7822257242551085383708) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 516145) (lf 1157552657113350158) (lf 516145) (lf 516145)) (node (lf 1990887) (lf 1107996566926999574) (lf 1990887) (lf 1990887)) (lf 3227987)) (node (node (lf 1324087980348203042) (lf 7379481348182792060968) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14631420107) (lf 1157552658723962918) (lf 14631420107) (lf 14631420107)) (node (lf 68727597867093) (lf 134151425392676) (lf 68727597867093) (lf 68727597867093)) (lf 711647910458277904)) (node (node (lf 3288670225) (lf 9372026952319524274228) (lf 3288670225) (lf 3288670225)) (node (lf 16443416787) (lf 90162369576968) (lf 16443416787) (lf 16443416787)) (lf 2072701) (lf 1116991671687995444))) (node (node (node (lf 11745239183) (lf 9371864802941729341456) (lf 11745239183) (lf 11745239183)) (node (lf 12819325083) (lf 10804707336) (lf 12819325083) (lf 12819325083)) (node (lf 14832803997) (lf 9076491716680959082510) (lf 14832803997) (lf 14832803997)) (lf 3326245)) (node (node (lf 12684861595) (lf 9371927859933582409756) (lf 12684861595) (lf 12684861595)) (node (lf 2105521) (lf 108862456250390) (lf 2105521) (lf 2105521)) (node (lf 66528037642313) (lf 7748380193164053757978) (lf 66528037642313) (lf 66528037642313)) (lf 3195235)) (node (node (lf 89464347826477860678582308) (lf 9371846801737359360040) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 100948774286038799349235726) (lf 1107994370789785670) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2023543) (lf 137450094542886) (lf 2023543) (lf 2023543)) (lf 1134986279256612880)) (node (node (lf 16308986039) (lf 9371909859828724056118) (lf 16308986039) (lf 16308986039)) (node (lf 135804250415303) (lf 11006148616) (lf 135804250415303) (lf 135804250415303)) (lf 115457138711704186634616894) (lf 963882476215304227)))) (node (node (node (node (lf 1368207) (lf 981902372551442467) (lf 1368207) (lf 1368207)) (node (lf 12416622757) (lf 8043744296414825070664) (lf 12416622757) (lf 12416622757)) (node (lf 14564384969) (lf 16509747208) (lf 14564384969) (lf 14564384969)) (lf 3227907)) (node (node (lf 14295474329) (lf 7896026202248525037592) (lf 14295474329) (lf 14295474329)) (node (lf 16980091067) (lf 1157503178955145228) (lf 16980091067) (lf 16980091067)) (node (lf 14966972575) (lf 9002956941965119864846) (lf 14966972575) (lf 14966972575)) (lf 3408183)) (node (node (lf 270367) (lf 9150404802561591132190) (lf 270367) (lf 270367)) (node (lf 118211393167559) (lf 1157536165243994138) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255266891) (lf 9076843004048964386842) (lf 8255266891) (lf 8255266891)) (lf 3342711)) (node (node (lf 59926403915789) (lf 9297969755648862617644) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965201) (lf 1157559260223012968) (lf 7583965201) (lf 7583965201)) (node (lf 9372063017957162926262) (lf 945866979670638666) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 1134993975838007326))) (node (node (node (lf 5033287691) (lf 1144052852273938499) (lf 5033287691) (lf 5033287691)) (node (lf 3825655849) (lf 9372081008709192351820) (lf 3825655849) (lf 3825655849)) (node (lf 138003542139083) (lf 9076536751577721241612) (lf 138003542139083) (lf 138003542139083)) (lf 3244301)) (node (node (lf 84628054252200188107210760) (lf 9297870667660967264284) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341855) (lf 1107974028415385612) (lf 8523341855) (lf 8523341855)) (node (lf 1810593) (lf 945846087204503574) (lf 1810593) (lf 1810593)) (lf 3342663)) (node (node (lf 125905692598437) (lf 8043708244528061857822) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638143177) (lf 945846092506480676) (lf 15638143177) (lf 15638143177)) (node (lf 1153054011328954544) (lf 108862657576996) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3416479)) (node (node (lf 11879702671) (lf 9150485876150976970798) (lf 11879702671) (lf 11879702671)) (node (lf 120410953392339) (lf 747674506507681800) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827377979451) (lf 14093746258) (lf 69827377979451) (lf 69827377979451)) (lf 963864884028997667))) (node (node (node (lf 918828892453732493) (lf 9297870661063897497616) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416524441) (lf 9372062999808240975958) (lf 12416524441) (lf 12416524441)) (node (lf 8389369947) (lf 9076842996352382992396) (lf 8389369947) (lf 8389369947)) (lf 3522841)) (node (node (lf 102265185861787) (lf 9150422815860589019164) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564857) (lf 17248141326) (lf 1564857) (lf 1564857)) (node (lf 15638241445) (lf 16375513110) (lf 15638241445) (lf 15638241445)) (lf 3391829)) (node (node (lf 12282306727) (lf 9297942731852075089960) (lf 12282306727) (lf 12282306727)) (node (lf 14027432139) (lf 1107976778603741222) (lf 14027432139) (lf 14027432139)) (node (lf 139104664576213) (lf 108862791794726) (lf 139104664576213) (lf 139104664576213)) (lf 900799095143686160)) (node (node (lf 11879702697) (lf 9150485880549023481910) (lf 11879702697) (lf 11879702697)) (node (lf 1777877) (lf 180232) (lf 1777877) (lf 1777877)) (lf 68727329235005) (lf 981884780365135907))) (node (node (node (lf 13892968591) (lf 9298122862643030704144) (lf 13892968591) (lf 13892968591)) (node (lf 16845856923) (lf 91270269943816) (lf 16845856923) (lf 16845856923)) (node (lf 1826911) (lf 9076536752677232869390) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 17044242358287) (lf 7379454321087469649950) (lf 17044242358287) (lf 17044242358287)) (node (lf 614467) (lf 141301337702422) (lf 614467) (lf 614467)) (node (lf 1621361844068098088) (lf 9224119719063502241818) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3342691)) (node (node (lf 101716168335525) (lf 8855364989270316662824) (lf 101716168335525) (lf 101716168335525)) (node (lf 122609439695047) (lf 945866983227408458) (lf 122609439695047) (lf 122609439695047)) (node (lf 69826975031351) (lf 111063962566726) (lf 69826975031351) (lf 69826975031351)) (lf 981870486713819164)) (node (node (lf 16241868980) (lf 9372080996614564446262) (lf 16241868980) (lf 16241868980)) (node (lf 135804653068487) (lf 909835981346619400) (lf 135804653068487) (lf 135804653068487)) (lf 1153061709118619838) (lf 1135019264605519907)))) (node (node (node (node (lf 13745036271621) (lf 1080983764853276707) (lf 13745036271621) (lf 13745036271621)) (node (lf 34638307581975) (lf 9371909869724328706120) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 7748272099076415275020) (lf 16711885013) (lf 16711885013)) (lf 3293443)) (node (node (lf 14228357272) (lf 9371864807339775852568) (lf 14228357272) (lf 14228357272)) (node (lf 12684992669) (lf 738678858970333196) (lf 12684992669) (lf 12684992669)) (node (lf 761937) (lf 1125977980356362254) (lf 761937) (lf 761937)) (lf 3391803)) (node (node (lf 1319071) (lf 7822257243650597011486) (lf 1319071) (lf 1319071)) (node (lf 14430052551) (lf 1157552657918656538) (lf 14430052551) (lf 14430052551)) (node (lf 62129722466349) (lf 137449289236506) (lf 62129722466349) (lf 62129722466349)) (lf 3449251)) (node (node (lf 11879686285) (lf 9371864818334892130348) (lf 11879686285) (lf 11879686285)) (node (lf 14027448465) (lf 2105452) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445950812216) (lf 9224317903835385970762) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 819747495654899752))) (node (node (node (lf 24740957921293) (lf 6198808649475800924176) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825639449) (lf 9298122896727891165262) (lf 3825639449) (lf 3825639449)) (node (lf 122610245001371) (lf 7453376395475658784780) (lf 122610245001371) (lf 122610245001371)) (lf 3440913)) (node (node (lf 17044376608779) (lf 8043537106642709839900) (lf 17044376608779) (lf 17044376608779)) (node (lf 17114325179) (lf 738668406630522894) (lf 17114325179) (lf 17114325179)) (node (lf 2105553) (lf 11140382742) (lf 2105553) (lf 2105553)) (lf 3244363)) (node (node (lf 1026919682631073957) (lf 8043735266125826129950) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 99740291233317385855918146) (lf 11006148641) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2007283) (lf 111061680865316) (lf 2007283) (lf 2007283)) (lf 3539325)) (node (node (lf 855780697969049742) (lf 8855401021365870575662) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 133055538446547) (lf 1107962482066030600) (lf 133055538446547) (lf 133055538446547)) (node (lf 13946297033705294348346) (lf 15570141288) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 1116987273641484332))) (node (node (node (lf 43431850270731) (lf 9150341744470226436112) (lf 43431850270731) (lf 43431850270731)) (node (lf 1414164371881811994) (lf 9372063014101892137072) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 8389369933) (lf 9224479999337111142412) (lf 8389369933) (lf 8389369933)) (lf 3391773)) (node (node (lf 119859250970779) (lf 8043681221830785957916) (lf 119859250970779) (lf 119859250970779)) (node (lf 1548473) (lf 1157560353694859278) (lf 1548473) (lf 1548473)) (node (lf 16577798375) (lf 7305649328194964455450) (lf 16577798375) (lf 16577798375)) (lf 3375457)) (node (node (lf 15503646887) (lf 7896026211044618059816) (lf 15503646887) (lf 15503646887)) (node (lf 14832738445) (lf 1157540566243360838) (lf 14832738445) (lf 14832738445)) (node (lf 139104664461525) (lf 111061815083046) (lf 139104664461525) (lf 139104664461525)) (lf 963849490866135056)) (node (node (lf 11879686289) (lf 7896134305132256542774) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 1044919782924828680) (lf 1761367) (lf 1761367)) (lf 114852675792886373586534460) (lf 981886979388497978))) (node (node (node (lf 9346855575561) (lf 6862891440528599253016) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094124077) (lf 141301337702408) (lf 4094124077) (lf 4094124077)) (node (lf 6376087583) (lf 9224119712466432475150) (lf 6376087583) (lf 6376087583)) (lf 3457321)) (node (node (lf 52228882915343) (lf 9150341752166807830558) (lf 52228882915343) (lf 52228882915343)) (node (lf 15369674953) (lf 17247862806) (lf 15369674953) (lf 15369674953)) (node (lf 136905372803273) (lf 9076689881661633511450) (lf 136905372803273) (lf 136905372803273)) (lf 3244397)) (node (node (lf 828759099802173604) (lf 9150548923247225389096) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8191291231262545068174) (lf 1044950573076250706) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140204444672183) (lf 8560235114981610897478) (lf 140204444672183) (lf 140204444672183)) (lf 819741997224189982)) (node (node (lf 11363716799950966136868) (lf 8043708259921224646714) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1108004270019068102) (lf 945866977925742600) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2105473) (lf 963883575726948387))))) (node (node (node (node (node (lf 548869) (lf 1117005965339246659) (lf 548869) (lf 548869)) (node (lf 1515701) (lf 9150566947541339553850) (lf 1515701) (lf 1515701)) (node (lf 5973401625) (lf 1107996566926999560) (lf 5973401625) (lf 5973401625)) (lf 2105599)) (node (node (lf 82209907429036952849055752) (lf 7379409281792660979736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107765) (lf 1318920) (lf 8389107765) (lf 8389107765)) (node (lf 14967070927) (lf 909805197302775822) (lf 14967070927) (lf 14967070927)) (lf 3408175)) (node (node (lf 86441664369572614550765582) (lf 9297942726354516951070) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 15302557896) (lf 141303753916438) (lf 15302557896) (lf 15302557896)) (node (lf 9150666052579048063144) (lf 945840591391571994) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457393)) (node (node (lf 1044936280432255140) (lf 9150666016837537234984) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1712209) (lf 1157559258746617938) (lf 1712209) (lf 1712209)) (node (lf 140204310323383) (lf 9224416980828165046342) (lf 140204310323383) (lf 140204310323383)) (lf 963857187447791646))) (node (node (node (lf 40134926016521) (lf 1117024657037197379) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416639143) (lf 9298276015816687157320) (lf 12416639143) (lf 12416639143)) (node (lf 52232909905947) (lf 6051225687487578062860) (lf 52232909905947) (lf 52232909905947)) (lf 3449251)) (node (node (lf 47830836387863) (lf 6715326497336932417564) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341791) (lf 945844441829752844) (lf 4228341791) (lf 4228341791)) (node (lf 1827033) (lf 945840589646282774) (lf 1827033) (lf 1827033)) (lf 3473729)) (node (node (lf 319523) (lf 9297996769550045495326) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 1107974029354909722) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 7453232293481722200100) (lf 1974385) (lf 1974385)) (lf 3219847)) (node (node (lf 1433647) (lf 9372026947921477763116) (lf 1433647) (lf 1433647)) (node (lf 16174948497) (lf 17248977012) (lf 16174948497) (lf 16174948497)) (node (lf 9445854497302812360920) (lf 9224416983027188301898) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1116985074618007587))) (node (node (node (lf 95118293082253) (lf 6715326490739862650896) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639157) (lf 9372026966613175435342) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675210) (lf 7748542315054057996300) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293463)) (node (node (lf 50029859659787) (lf 7896026204447548293148) (lf 50029859659787) (lf 50029859659787)) (node (lf 17114325167) (lf 891801246435426318) (lf 17114325167) (lf 17114325167)) (node (lf 194620672196642) (lf 1044946171204288534) (lf 194620672196642) (lf 194620672196642)) (lf 3457359)) (node (node (lf 30239724216359) (lf 9371927861033094037534) (lf 30239724216359) (lf 30239724216359)) (node (lf 119860593524939) (lf 909818394999078950) (lf 119860593524939) (lf 119860593524939)) (node (lf 2056435) (lf 9224317882944665042980) (lf 2056435) (lf 2056435)) (lf 3506559)) (node (node (lf 3288703017) (lf 9371765743541136310324) (lf 3288703017) (lf 3288703017)) (node (lf 14564368595) (lf 1107963581577674760) (lf 14564368595) (lf 14564368595)) (node (lf 1144052860663316666) (lf 16778215532) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 1135002771931029550))) (node (node (node (lf 43433863667727) (lf 9371765723749927010320) (lf 43433863667727) (lf 43433863667727)) (node (lf 16845873339) (lf 88520081375240) (lf 16845873339) (lf 16845873339)) (node (lf 14832853149) (lf 6125012664882062114830) (lf 14832853149) (lf 14832853149)) (lf 3195173)) (node (node (lf 85837127663781805736280076) (lf 8855419025868775440412) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515681) (lf 90168610816022) (lf 1515681) (lf 1515681)) (node (lf 15503777959) (lf 9076536759274302636058) (lf 15503777959) (lf 15503777959)) (lf 3514795)) (node (node (lf 57727112241161) (lf 7600959370658021179432) (lf 57727112241161) (lf 57727112241161)) (node (lf 43435743043599) (lf 13288874054) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298276040563618382004) (lf 11140956198) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 1080943082922860560)) (node (node (lf 12550856885) (lf 8855401025763917086774) (lf 12550856885) (lf 12550856885)) (node (lf 103367511432038939215151174) (lf 1125984577425457160) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1153060609204125884) (lf 1117002666804314179)))) (node (node (node (node (lf 872488965) (lf 1117009263874179139) (lf 872488965) (lf 872488965)) (node (lf 1482917) (lf 9371864833728054919240) (lf 1482917) (lf 1482917)) (node (lf 5973286937) (lf 1126027458379579400) (lf 5973286937) (lf 5973286937)) (lf 3162371)) (node (node (lf 936845490254913678) (lf 7379454317788934766616) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12685107381) (lf 141303753916424) (lf 12685107381) (lf 12685107381)) (node (lf 17114587351) (lf 9224281842053018107918) (lf 17114587351) (lf 17114587351)) (lf 3391797)) (node (node (lf 8191210140627843104910) (lf 7379517371482252951582) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1468216364308684866) (lf 747686059164614682) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 9150666052578913616040) (lf 9224317877447106904090) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3228023)) (node (node (lf 1523884) (lf 9372062974519473537064) (lf 1523884) (lf 1523884)) (node (lf 5436448785) (lf 1157562557281550418) (lf 5436448785) (lf 5436448785)) (node (lf 9372063017957968363702) (lf 135253218738246) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1116979577059827742))) (node (node (node (lf 1812045835) (lf 1144046255204073539) (lf 1812045835) (lf 1812045835)) (node (lf 1107989974287311014) (lf 9298140910026889052236) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 67626072629275) (lf 6125057699778824273932) (lf 67626072629275) (lf 67626072629275)) (lf 3383707)) (node (node (lf 1252047979033067543) (lf 8043492070646436053020) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341879) (lf 10805673996) (lf 8523341879) (lf 8523341879)) (node (lf 1810649) (lf 747687700647411734) (lf 1810649) (lf 1810649)) (lf 3211591)) (node (node (lf 10773132748219717271556) (lf 8043699237328807100446) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14564270279) (lf 747687706754334756) (lf 14564270279) (lf 14564270279)) (node (lf 140753663492304) (lf 9224119724561060380708) (lf 140753663492304) (lf 140753663492304)) (lf 3342715)) (node (node (lf 1360121175547961382) (lf 9150404811357684154414) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1522263958689046594) (lf 1126035157578367094) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 2056315) (lf 135253487173706) (lf 2056315) (lf 2056315)) (lf 900814488306475052))) (node (node (node (lf 94568470151309) (lf 8043492064049366286352) (lf 94568470151309) (lf 94568470151309)) (node (lf 12416622761) (lf 9150666042126304673878) (lf 12416622761) (lf 12416622761)) (node (lf 9224362949183415074970) (lf 9002920912068589207564) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3424537)) (node (node (lf 10404369013426366930954) (lf 7896044218846057807900) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 499761) (lf 88520216379406) (lf 499761) (lf 499761)) (node (lf 16242229476) (lf 14093533206) (lf 16242229476) (lf 16242229476)) (lf 3277139)) (node (node (lf 100617059377319) (lf 7895990182247599030312) (lf 100617059377319) (lf 100617059377319)) (node (lf 1679437) (lf 141298385125414) (lf 1679437) (lf 1679437)) (node (lf 68727597867061) (lf 135250937036836) (lf 68727597867061) (lf 68727597867061)) (lf 756683906732064784)) (node (node (lf 7583703081) (lf 8043618185729653817398) (lf 7583703081) (lf 7583703081)) (node (lf 1745107) (lf 91262015422472) (lf 1745107) (lf 1745107)) (lf 68727732084845) (lf 900819985864613942))) (node (node (node (lf 13892722831) (lf 7896134284241535614992) (lf 13892722831) (lf 13892722831)) (node (lf 16845889723) (lf 17247158280) (lf 16845889723) (lf 16845889723)) (node (lf 16980353229) (lf 6125057700878335901710) (lf 16980353229) (lf 16980353229)) (lf 3162407)) (node (node (lf 14832345229) (lf 9372026939125384740892) (lf 14832345229) (lf 14832345229)) (node (lf 2105505) (lf 141300532297750) (lf 2105505) (lf 2105505)) (node (lf 66528037642281) (lf 747682207786909722) (lf 66528037642281) (lf 66528037642281)) (lf 3228003)) (node (node (lf 89464347826477860678582280) (lf 9150503887250951602216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12322848423588720590862) (lf 1157560357452955718) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 69827109511255) (lf 7748542346939895201862) (lf 69827109511255) (lf 69827109511255)) (lf 1143993478645571600)) (node (node (lf 12483739828) (lf 9150666024534118629430) (lf 12483739828) (lf 12483739828)) (node (lf 122609976631495) (lf 945847186716147720) (lf 122609976631495) (lf 122609976631495)) (lf 14093889002893577273406) (lf 981896874993221667)))) (node (node (node (node (lf 1630351) (lf 1117010363385823267) (lf 1630351) (lf 1630351)) (node (lf 12685058213) (lf 8855401035659521736776) (lf 12685058213) (lf 12685058213)) (node (lf 16711885015) (lf 16778215432) (lf 16711885015) (lf 16711885015)) (lf 3252619)) (node (node (lf 14295670937) (lf 9371765728147973521432) (lf 14295670937) (lf 14295670937)) (node (lf 12685058221) (lf 88520081457164) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 9224317870850037137422) (lf 17114587295) (lf 17114587295)) (lf 3424567)) (node (node (lf 270365) (lf 9371765731446508404766) (lf 270365) (lf 270365)) (node (lf 127007486189767) (lf 945844442769276954) (lf 127007486189767) (lf 127007486189767)) (node (lf 68727060930667) (lf 10335649818) (lf 68727060930667) (lf 68727060930667)) (lf 3375481)) (node (node (lf 11068316686594672459788) (lf 9371765739143089799212) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448525) (lf 1157560359734657128) (lf 14027448525) (lf 14027448525)) (node (lf 9372058511608756486326) (lf 115462277578826) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 1144001175226703902))) (node (node (node (lf 5033385995) (lf 6715299469142098378768) (lf 5033385995) (lf 5033385995)) (node (lf 3825655833) (lf 8043744299713359953998) (lf 3825655833) (lf 3825655833)) (node (lf 122610245066955) (lf 7453232280287582666764) (lf 122610245066955) (lf 122610245066955)) (lf 3326221)) (node (node (lf 10330573028833030774792) (lf 9371657643955939688476) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325111) (lf 1125988426924900364) (lf 12819325111) (lf 12819325111)) (node (lf 1777873) (lf 11006148630) (lf 1777873) (lf 1777873)) (lf 3457353)) (node (node (lf 125906229469349) (lf 9150512888952648220702) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044953874766045382) (lf 1044925284308811812) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16577896691) (lf 9224263839749136498724) (lf 16577896691) (lf 16577896691)) (lf 3441021)) (node (node (lf 12819226791) (lf 9371864819434403758126) (lf 12819226791) (lf 12819226791)) (node (lf 119861130461395) (lf 891789696731021320) (lf 119861130461395) (lf 119861130461395)) (node (lf 69827243499579) (lf 134154512400466) (lf 69827243499579) (lf 69827243499579)) (lf 981879282806915107))) (node (node (node (lf 112161730035853) (lf 9371657637358869921808) (lf 112161730035853) (lf 112161730035853)) (node (lf 16711622825) (lf 9150666044325327929434) (lf 16711622825) (lf 16711622825)) (node (lf 6241869853) (lf 9396125708) (lf 6241869853) (lf 6241869853)) (lf 3244315)) (node (node (lf 119857371906203) (lf 9297996768450533867548) (lf 119857371906203) (lf 119857371906203)) (node (lf 1564849) (lf 1098966829294845966) (lf 1564849) (lf 1564849)) (node (lf 2007269) (lf 16509747222) (lf 2007269) (lf 2007269)) (lf 3424597)) (node (node (lf 15503532199) (lf 8855247895680004816936) (lf 15503532199) (lf 15503532199)) (node (lf 14832738507) (lf 909835987185123398) (lf 14832738507) (lf 14832738507)) (node (lf 139104933028053) (lf 7748542329347709157414) (lf 139104933028053) (lf 139104933028053)) (lf 927820693310300176)) (node (node (lf 11879702673) (lf 9371846809433940754486) (lf 11879702673) (lf 11879702673)) (node (lf 16443482325) (lf 135247849242632) (lf 16443482325) (lf 16443482325)) (lf 114852675792889672658419772) (lf 1080963973643788342))) (node (node (node (lf 113811198828687) (lf 9372026932528314974224) (lf 113811198828687) (lf 113811198828687)) (node (lf 16845856923) (lf 141300532297736) (lf 16845856923) (lf 16845856923)) (node (lf 6376087639) (lf 9224110705267177717774) (lf 6376087639) (lf 6376087639)) (lf 3326247)) (node (node (lf 34636696870935) (lf 7895963155152276619294) (lf 34636696870935) (lf 34636696870935)) (node (lf 680003) (lf 127554154201110) (lf 680003) (lf 680003)) (node (lf 1621361843598065704) (lf 7453376403172240179226) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3178857)) (node (node (lf 128104447402149) (lf 9150512894450206359592) (lf 128104447402149) (lf 128104447402149)) (node (lf 113813078204559) (lf 1157540566511796298) (lf 113813078204559) (lf 113813078204559)) (node (lf 1684412239320891446) (lf 9002920943954426413126) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 1134992876326117404)) (node (node (lf 16241868982) (lf 8043681238323460374586) (lf 16241868982) (lf 16241868982)) (node (lf 9076798002144061571270) (lf 13288128520) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445881521099733975230) (lf 1144026463994478627)))) (node (node (node (node (lf 22541129293829) (lf 1117012562409111587) (lf 22541129293829) (lf 22541129293829)) (node (lf 65425170161687) (lf 8855419050058031251528) (lf 65425170161687) (lf 65425170161687)) (node (lf 14564368537) (lf 738667307118805004) (lf 14564368537) (lf 14564368537)) (lf 3318163)) (node (node (lf 116560313417880) (lf 8043744270026546003992) (lf 116560313417880) (lf 116560313417880)) (node (lf 16980091053) (lf 1157515273583230988) (lf 16980091053) (lf 16980091053)) (node (lf 1056857) (lf 135249460641806) (lf 1056857) (lf 1056857)) (lf 3350935)) (node (node (lf 1319069) (lf 7896044219945569435678) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 88521021685786) (lf 127008023109831) (lf 127008023109831)) (node (lf 68726792233005) (lf 9076897047244492931098) (lf 68726792233005) (lf 68726792233005)) (lf 3473785)) (node (node (lf 12684992677) (lf 9150539918246993887276) (lf 12684992677) (lf 12684992677)) (node (lf 14027432137) (lf 141303619682412) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955258445145505848) (lf 1044946171472969802) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 900812289283219496))) (node (node (node (lf 42333143965709) (lf 6862891436130552741904) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639541) (lf 9371909873022863589454) (lf 8120639541) (lf 8120639541)) (node (lf 138003407855819) (lf 7748524300655548481548) (lf 138003407855819) (lf 138003407855819)) (lf 3457297)) (node (node (lf 32437673631771) (lf 8043555121041219354652) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292335) (lf 738678859104550926) (lf 12819292335) (lf 12819292335)) (node (lf 1712289) (lf 909835981346619414) (lf 1712289) (lf 1712289)) (lf 3260747)) (node (node (lf 125355869667493) (lf 8043744273325080887326) (lf 125355869667493) (lf 125355869667493)) (node (lf 99740291179273090748661770) (lf 17248321572) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846348531) (lf 9076707901557701165092) (lf 16846348531) (lf 16846348531)) (lf 3359103)) (node (node (lf 1450033) (lf 9150548926545760272430) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1125976880843948040) (lf 1744981) (lf 1744981)) (node (lf 13946306040904549089338) (lf 1126027458379612264) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 1135001672419213347))) (node (node (node (lf 25840603766799) (lf 7895990169053459496976) (lf 25840603766799) (lf 25840603766799)) (node (lf 1414197357364871227) (lf 9372081028500401651824) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 8389369885) (lf 738668406630432782) (lf 8389369885) (lf 8389369885)) (lf 3440925)) (node (node (lf 1286173) (lf 8043699236229295472668) (lf 1286173) (lf 1286173)) (node (lf 1548465) (lf 1125988427059118094) (lf 1548465) (lf 1548465)) (node (lf 15638257863) (lf 7453223280784909303834) (lf 15638257863) (lf 15638257863)) (lf 3408225)) (node (node (lf 1035927981531660455) (lf 8855256902879259574312) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 990906280989769868) (lf 1044943976006484038) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139104664461493) (lf 9224281855247157641254) (lf 139104664461493) (lf 139104664461493)) (lf 963849490866397200)) (node (node (lf 16174686381) (lf 8855364996966898057270) (lf 16174686381) (lf 16174686381)) (node (lf 65426781003847) (lf 84669643309064) (lf 65426781003847) (lf 65426781003847)) (lf 1153060609606975708) (lf 1135009369000722467))) (node (node (node (lf 26939175854093) (lf 7895909108658213191704) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094124061) (lf 127554154201096) (lf 4094124061) (lf 4094124061)) (node (lf 8523604055) (lf 7453376396575170412558) (lf 8523604055) (lf 8523604055)) (lf 3506473)) (node (node (lf 52231030431771) (lf 6862963501421172195358) (lf 52231030431771) (lf 52231030431771)) (node (lf 15369674957) (lf 1318934) (lf 15369674957) (lf 15369674957)) (node (lf 136905372803241) (lf 9224263834251578359834) (lf 136905372803241) (lf 136905372803241)) (lf 3285391)) (node (node (lf 8560118009301034123428) (lf 9298122875837170237480) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 936862535504150670) (lf 1157552661676752978) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905775308983) (lf 945864780647383110) (lf 136905775308983) (lf 136905775308983)) (lf 837756396606275614)) (node (node (lf 1387172460931514421) (lf 8043735281518988918842) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1108007568621101254) (lf 1044946171204288520) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 1056895) (lf 963883575726948419))))) (node (node (node (node (node (lf 286731) (lf 1135020364117164067) (lf 286731) (lf 286731)) (node (lf 16443187381) (lf 9298140900131284402234) (lf 16443187381) (lf 16443187381)) (node (lf 8120901717) (lf 1126010965704917000) (lf 8120901717) (lf 8120901717)) (lf 2105597)) (node (node (lf 792721505079378060) (lf 7895918115857467949080) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 4094009373) (lf 2105352) (lf 4094009373) (lf 4094009373)) (node (lf 17114587355) (lf 111060204470286) (lf 17114587355) (lf 17114587355)) (lf 3440943)) (node (node (lf 855771900802187406) (lf 6862999530218191224862) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 15302557900) (lf 137449758998550) (lf 15302557900) (lf 15302557900)) (node (lf 8855486620552901755048) (lf 115459056353306) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3482023)) (node (node (lf 12550791341) (lf 9298239969427482083368) (lf 12550791341) (lf 12550791341)) (node (lf 7583965263) (lf 1108000967859552338) (lf 7583965263) (lf 7583965263)) (node (lf 140204310192311) (lf 13288439878) (lf 140204310192311) (lf 140204310192311)) (lf 981871586225446942))) (node (node (node (lf 40134926082057) (lf 1135039055815114787) (lf 40134926082057) (lf 40134926082057)) (node (lf 16577405111) (lf 9372062992111659581512) (lf 16577405111) (lf 16577405111)) (node (lf 67626072694859) (lf 6125012663782550487052) (lf 67626072694859) (lf 67626072694859)) (lf 3482023)) (node (node (lf 47832447000599) (lf 6862900449926877265948) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341883) (lf 1157540562351046668) (lf 8523341883) (lf 8523341883)) (node (lf 1827025) (lf 10334978070) (lf 1827025) (lf 1827025)) (lf 3506497)) (node (node (lf 1351717) (lf 9371783745845017919518) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 1125988427864424474) (lf 57729259986953) (lf 57729259986953)) (node (lf 13577380161132188794928) (lf 7748380198661611896868) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3244411)) (node (node (lf 26941189316623) (lf 9298276000423524368428) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 17248993398) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812229816) (lf 13556875338) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1116985074618228776))) (node (node (node (lf 112710479126669) (lf 6862900443329807499280) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639145) (lf 9372062995410194464846) (lf 12416639145) (lf 12416639145)) (node (lf 8191345281055680184474) (lf 8560199054298754662412) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326231)) (node (node (lf 50031738740763) (lf 8043600157037493141532) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325151) (lf 909815644944941070) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 111057922768918) (lf 1892581) (lf 1892581)) (lf 3490127)) (node (node (lf 1324083581899038754) (lf 9372026940224896368670) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 13826097355) (lf 945847192018108454) (lf 13826097355) (lf 13826097355)) (node (lf 1990867) (lf 127554355527716) (lf 1990867) (lf 1990867)) (lf 3539327)) (node (node (lf 3288702993) (lf 8043618184630142189620) (lf 3288702993) (lf 3288702993)) (node (lf 14832804051) (lf 1125977980355592200) (lf 14832804051) (lf 14832804051)) (node (lf 1135045111048782010) (lf 1126035154961088620) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 963869282075574307))) (node (node (node (lf 9961593105863934074890) (lf 8043618164838932889616) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1564859) (lf 141296639508488) (lf 1564859) (lf 1564859)) (node (lf 14832804045) (lf 7748326143371455447054) (lf 14832804045) (lf 14832804045)) (lf 3227941)) (node (node (lf 10478164998020239958028) (lf 9150566931048665137180) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105529) (lf 141298250317846) (lf 2105529) (lf 2105529)) (node (lf 1108013067185733798) (lf 9224110711864247484442) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3539297)) (node (node (lf 57727112224777) (lf 7896107275837910876200) (lf 57727112224777) (lf 57727112224777)) (node (lf 52232104534031) (lf 17248600134) (lf 52232104534031) (lf 52232104534031)) (node (lf 9150688575524852891828) (lf 134151559610406) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 1116971880478695440)) (node (node (lf 16308953269) (lf 9150548930943806783542) (lf 16308953269) (lf 16308953269)) (node (lf 119311441748167) (lf 891802890870751240) (lf 119311441748167) (lf 119311441748167)) (lf 2089087) (lf 1135017065582231619)))) (node (node (node (node (lf 2483101701) (lf 1135023662652096579) (lf 2483101701) (lf 2483101701)) (node (lf 16443154597) (lf 8855365006862502707272) (lf 16443154597) (lf 16443154597)) (node (lf 8120901657) (lf 884744) (lf 8120901657) (lf 8120901657)) (lf 3195139)) (node (node (lf 936845490254913676) (lf 7895963151853741735960) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12685107373) (lf 137449758998536) (lf 12685107373) (lf 12685107373)) (node (lf 14967038111) (lf 945833994321805326) (lf 14967038111) (lf 14967038111)) (lf 3424565)) (node (node (lf 999903581619609742) (lf 7896026205547059920926) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1468220762355195970) (lf 891801247240732698) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 8255283307) (lf 1044919783193903130) (lf 8255283307) (lf 8255283307)) (lf 3252619)) (node (node (lf 1523886) (lf 7822230229749414133804) (lf 1523886) (lf 1523886)) (node (lf 7583965257) (lf 141302814310504) (lf 7583965257) (lf 7583965257)) (node (lf 9372063017957968232630) (lf 137452242026566) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 1116979577060089886))) (node (node (node (lf 5033271307) (lf 1135043453861691459) (lf 5033271307) (lf 5033271307)) (node (lf 1515577) (lf 9372026965513663807564) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 7305649320498383061004) (lf 121510733439179) (lf 121510733439179)) (lf 3178761)) (node (node (lf 1252047979033116695) (lf 8855148809891132719132) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228243487) (lf 17248124940) (lf 4228243487) (lf 4228243487)) (node (lf 1810641) (lf 891802890870751254) (lf 1810641) (lf 1810641)) (lf 3260743)) (node (node (lf 10773132750418740527108) (lf 9371864810638310735902) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15638012103) (lf 891802896977936420) (lf 15638012103) (lf 15638012103)) (node (lf 140753663492272) (lf 7748524313849688014884) (lf 140753663492272) (lf 140753663492272)) (lf 3375485)) (node (node (lf 1360121175547961358) (lf 8043618181331607306286) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 1522266157712302146) (lf 1157562559697469558) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 69827377979499) (lf 137452510462026) (lf 69827377979499) (lf 69827377979499)) (lf 918828887084204067))) (node (node (node (lf 112160656195725) (lf 8855148803294062952464) (lf 112160656195725) (lf 112160656195725)) (node (lf 12416622745) (lf 9372026971011221946454) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956382669815962) (lf 9076707888363561631756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473689)) (node (node (lf 10404369013426501148682) (lf 8043618171436002656284) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 96718788214909369626001440) (lf 141296774512654) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16443580645) (lf 1108013059601661974) (lf 16443580645) (lf 16443580645)) (lf 3293523)) (node (node (lf 11745435815) (lf 8855220874082240544808) (lf 11745435815) (lf 11745435815)) (node (lf 59929625469003) (lf 17248337958) (lf 59929625469003) (lf 59929625469003)) (node (lf 66528305913909) (lf 137449960325156) (lf 66528305913909) (lf 66528305913909)) (lf 774698303698001936)) (node (node (lf 7583703057) (lf 7896107283534492270646) (lf 7583703057) (lf 7583703057)) (node (lf 16443416787) (lf 108856348950536) (lf 16443416787) (lf 16443416787)) (lf 68727732084829) (lf 927841584031490102))) (node (node (node (lf 11745353871) (lf 8043708236831480463376) (lf 11745353871) (lf 11745353871)) (node (lf 1532059) (lf 88521021014024) (lf 1532059) (lf 1532059)) (node (lf 14832738461) (lf 7748371179367729233934) (lf 14832738461) (lf 14832738461)) (lf 3211559)) (node (node (lf 8117414157133615939724) (lf 6715371534432717832222) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445588753034933305504) (lf 111061479538710) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 62129453998121) (lf 91269800181786) (lf 62129453998121) (lf 62129453998121)) (lf 3260771)) (node (node (lf 89464347826477860678565896) (lf 9371864816135868874792) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912858300615) (lf 1126008769299300422) (lf 114912858300615) (lf 114912858300615)) (node (lf 69827109511223) (lf 8560199086184591867974) (lf 69827109511223) (lf 69827109511223)) (lf 963853888912646168)) (node (node (lf 133053390700724) (lf 9372026953419035902006) (lf 133053390700724) (lf 133053390700724)) (node (lf 135804653068499) (lf 91266713174024) (lf 135804653068499) (lf 135804653068499)) (lf 14093889002893308837950) (lf 1080976068271767587)))) (node (node (node (node (lf 1630375) (lf 1144031961552699427) (lf 1630375) (lf 1630375)) (node (lf 16443154597) (lf 9150548940839411433544) (lf 16443154597) (lf 16443154597)) (node (lf 14564384921) (lf 1108019656671526920) (lf 14564384921) (lf 14564384921)) (lf 3260675)) (node (node (lf 14295670941) (lf 8043618169236979400728) (lf 14295670941) (lf 14295670941)) (node (lf 12685058205) (lf 725164211797442572) (lf 12685058205) (lf 12685058205)) (node (lf 778329) (lf 127552879132686) (lf 778329) (lf 778329)) (lf 3473719)) (node (node (lf 270361) (lf 7379535385880762466334) (lf 270361) (lf 270361)) (node (lf 13893181639) (lf 1157540563290570778) (lf 13893181639) (lf 13893181639)) (node (lf 68727060930637) (lf 1107970178648211482) (lf 68727060930637) (lf 68727060930637)) (lf 3408249)) (node (node (lf 11068532865974057410596) (lf 8043618180232095678508) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14027448521) (lf 1126027460996972648) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 9002956974950468698186) (lf 2039929) (lf 2039929)) (lf 1144001175226966046))) (node (node (node (lf 1155085) (lf 7895891089861657165840) (lf 1155085) (lf 1155085)) (node (lf 8120639543) (lf 8855401038958056620110) (lf 8120639543) (lf 8120639543)) (node (lf 122610245066907) (lf 747674511205515276) (lf 122610245066907) (lf 122610245066907)) (lf 3211535)) (node (node (lf 118759605141657) (lf 6862945485923151052828) (lf 118759605141657) (lf 118759605141657)) (node (lf 12819325103) (lf 141296773808142) (lf 12819325103) (lf 12819325103)) (node (lf 2105561) (lf 1125990074983677974) (lf 2105561) (lf 2105561)) (lf 3539273)) (node (node (lf 125906229502117) (lf 9298086841542593069086) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 1157552658589745188) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 7748542328248197529636) (lf 16846332147) (lf 16846332147)) (lf 3473789)) (node (node (lf 11745419407) (lf 7896134300734210031662) (lf 11745419407) (lf 11745419407)) (node (lf 133055269994707) (lf 1044912086343319560) (lf 133055269994707) (lf 133055269994707)) (node (lf 13946306041455445885018) (lf 135254024044626) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 1080958476085461027))) (node (node (node (lf 918828892453732493) (lf 6715371526736136437776) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622809) (lf 9372026973210245202010) (lf 16711622809) (lf 16711622809)) (node (lf 8389369941) (lf 1107962482066817036) (lf 8389369941) (lf 8389369941)) (lf 3277083)) (node (node (lf 981886983952629915) (lf 9371783744745506291740) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564833) (lf 1157559254183215118) (lf 1564833) (lf 1564833)) (node (lf 16443547813) (lf 16778215446) (lf 16443547813) (lf 16443547813)) (lf 3359063)) (node (node (lf 12282355879) (lf 7379517376979811090472) (lf 12282355879) (lf 12282355879)) (node (lf 13758980237) (lf 1157536168196784198) (lf 13758980237) (lf 13758980237)) (node (lf 139104933028021) (lf 8560199068592405823526) (lf 139104933028021) (lf 139104933028021)) (lf 927820693310562320)) (node (node (lf 16174686383) (lf 7896125297933001785398) (lf 16174686383) (lf 16174686383)) (node (lf 1810645) (lf 891797393312530440) (lf 1810645) (lf 1810645)) (lf 114852675792889672658288700) (lf 1116992771199516707))) (node (node (node (lf 927837191354318991) (lf 5829873772398985314328) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1548349) (lf 111061479538696) (lf 1548349) (lf 1548349)) (node (lf 6376087631) (lf 747675610717143054) (lf 6376087631) (lf 6376087631)) (lf 3375401)) (node (node (lf 52228882915351) (lf 8043537107742221467678) (lf 52228882915351) (lf 52228882915351)) (node (lf 14295867593) (lf 141302814277654) (lf 14295867593) (lf 14295867593)) (node (lf 128108608430249) (lf 7748524308352129875994) (lf 128108608430249) (lf 128108608430249)) (lf 3211625)) (node (node (lf 128104984289447) (lf 8043744278822639026216) (lf 128104984289447) (lf 128104984289447)) (node (lf 122609439694991) (lf 17248632906) (lf 122609439694991) (lf 122609439694991)) (node (lf 140204444672243) (lf 9076707920249398837318) (lf 140204444672243) (lf 140204444672243)) (lf 774706000279396382)) (node (node (lf 1482805) (lf 8043699252721969889338) (lf 1482805) (lf 1482805)) (node (lf 999917878962176198) (lf 1107994367903711240) (lf 999917878962176198) (lf 999917878962176198)) (lf 1153061709118423230) (lf 1144026463994478659)))) (node (node (node (node (lf 22541666164741) (lf 1135026961187029027) (lf 22541666164741) (lf 22541666164741)) (node (lf 65424633159703) (lf 9150566955237920948296) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885001) (lf 747674506507763724) (lf 16711885001) (lf 16711885001)) (lf 3326211)) (node (node (lf 14228553880) (lf 9372026936926361485336) (lf 14228553880) (lf 14228553880)) (node (lf 16980091037) (lf 747686058225090572) (lf 16980091037) (lf 16980091037)) (node (lf 729121) (lf 137448483930126) (lf 729121) (lf 729121)) (lf 3375425)) (node (node (lf 1319065) (lf 8043618172535514284062) (lf 1319065) (lf 1319065)) (node (lf 14430101703) (lf 10805788698) (lf 14430101703) (lf 14430101703)) (node (lf 13429788193594314408012) (lf 9224470999834437779482) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3506553)) (node (node (lf 11611185293) (lf 9298113870836938735660) (lf 11611185293) (lf 11611185293)) (node (lf 16174948557) (lf 135250735710316) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955257345633878072) (lf 127556905664586) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 963862685005709347))) (node (node (node (lf 42334217707533) (lf 8043483056850111528976) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825541145) (lf 9150566958536455831630) (lf 3825541145) (lf 3825541145)) (node (lf 120410684874907) (lf 8560181039900245147660) (lf 120410684874907) (lf 120410684874907)) (lf 3490065)) (node (node (lf 50029859676187) (lf 6862972507520915324956) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292319) (lf 738668412871671822) (lf 12819292319) (lf 12819292319)) (node (lf 9445732885817342951584) (lf 13288128534) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293515)) (node (node (lf 125356406538405) (lf 8855419026968287068190) (lf 125356406538405) (lf 125356406538405)) (node (lf 99740291233316286277107722) (lf 1157559255659610148) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577880275) (lf 9224281854147646013476) (lf 16577880275) (lf 16577880275)) (lf 3383707)) (node (node (lf 3288719401) (lf 9371909855430677545006) (lf 3288719401) (lf 3288719401)) (node (lf 64327403610195) (lf 738668406630367240) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204578660539) (lf 135255500439656) (lf 140204578660539) (lf 140204578660539)) (lf 927837185984806947))) (node (node (node (lf 43432789811215) (lf 8043564121643404345360) (lf 43432789811215) (lf 43432789811215)) (node (lf 1548475) (lf 17247862817) (lf 1548475) (lf 1548475)) (node (lf 14832853205) (lf 747675606019391502) (lf 14832853205) (lf 14832853205)) (lf 3490077)) (node (node (lf 33537051025421) (lf 9371864809538799108124) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548449) (lf 88521021014038) (lf 1548449) (lf 1548449)) (node (lf 15638257831) (lf 7748371185964799000602) (lf 15638257831) (lf 15638257831)) (lf 3440993)) (node (node (lf 1384489) (lf 9150404808059149271080) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 1157552660871446598) (lf 1695823) (lf 1695823)) (node (lf 139104664330421) (lf 115459861659686) (lf 139104664330421) (lf 139104664330421)) (lf 981863889644052496)) (node (node (lf 11879653521) (lf 9150512902146787754038) (lf 11879653521) (lf 11879653521)) (node (lf 47834326425623) (lf 10334978056) (lf 47834326425623) (lf 47834326425623)) (lf 1153060609606975676) (lf 981894675969933347))) (node (node (node (lf 44531361882121) (lf 8043483061248158040088) (lf 44531361882121) (lf 44531361882121)) (node (lf 8389107771) (lf 141302814277640) (lf 8389107771) (lf 8389107771)) (node (lf 8523604047) (lf 108861181181966) (lf 8523604047) (lf 8523604047)) (lf 3522857)) (node (node (lf 34636696838159) (lf 8043555122140730982430) (lf 34636696838159) (lf 34636696838159)) (node (lf 125358554317000) (lf 2105366) (lf 125358554317000) (lf 125358554317000)) (node (lf 132506789159081) (lf 8560199061995336056858) (lf 132506789159081) (lf 132506789159081)) (lf 3375473)) (node (node (lf 1044931881915957412) (lf 9371909852132142661672) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 999913480378728590) (lf 141301337915474) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 140204310421719) (lf 115462009143366) (lf 140204310421719) (lf 140204310421719)) (lf 927828389891694622)) (node (node (lf 1387172460663054372) (lf 8043744288718243676218) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 1108007568553951430) (lf 111057922768904) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1056893) (lf 981897974504865827))))) (node (node (node (node (node (lf 548875) (lf 1135020364117164099) (lf 548875) (lf 548875)) (node (lf 12685058213) (lf 9371927876426256826426) (lf 12685058213) (lf 12685058213)) (node (lf 5973385241) (lf 14093533192) (lf 5973385241) (lf 5973385241)) (lf 2105593)) (node (node (lf 936836693155233932) (lf 8043492068447412797464) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 8389107757) (lf 141303619682312) (lf 8389107757) (lf 8389107757)) (node (lf 14967070879) (lf 9002920913168100835342) (lf 14967070879) (lf 14967070879)) (lf 3457327)) (node (node (lf 999887088878043278) (lf 8043591150937750011934) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1630279) (lf 738678859909857306) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 9002956948562189631514) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3506545)) (node (node (lf 12483674284) (lf 9372026945722454507560) (lf 12483674284) (lf 12483674284)) (node (lf 5436465169) (lf 1157560358258262098) (lf 5436465169) (lf 5436465169)) (node (lf 135805189939383) (lf 1126008766681940038) (lf 135805189939383) (lf 135805189939383)) (lf 1080950779503992862))) (node (node (node (lf 9740205152083120300036) (lf 1135039055815114819) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12819292327) (lf 9371900864724097204300) (lf 12819292327) (lf 12819292327)) (node (lf 50033349713947) (lf 7305604284502109274124) (lf 50033349713947) (lf 50033349713947)) (lf 3514795)) (node (node (lf 47832447049751) (lf 7822131141761518780444) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309039) (lf 1044923633632083980) (lf 4228309039) (lf 4228309039)) (node (lf 2105567) (lf 1107970178647539734) (lf 2105567) (lf 2105567)) (lf 3522881)) (node (node (lf 10773132750418941878306) (lf 7896107270340352737310) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 12101532535098593320968) (lf 747687700647411745) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 13577380161131920359472) (lf 91270471270436) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3277179)) (node (node (lf 34637770711055) (lf 9372080991117006307372) (lf 34637770711055) (lf 34637770711055)) (node (lf 50033618231379) (lf 16778535034) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445854497302006923448) (lf 1107996566927278154) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 1134999473396146216))) (node (node (node (lf 112711552868493) (lf 7379409277394614468624) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639129) (lf 9372026969911710318676) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675162) (lf 909804097791148044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3375385)) (node (node (lf 10404224882845128286218) (lf 9371765730346996776988) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 516153) (lf 945844441963970574) (lf 516153) (lf 516153)) (node (lf 1990885) (lf 13556596758) (lf 1990885) (lf 1990885)) (lf 3195219)) (node (node (lf 1324087979945549858) (lf 6641611585233067819048) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 14631403723) (lf 1044926383820439590) (lf 14631403723) (lf 14631403723)) (node (lf 2007157) (lf 11006738468) (lf 2007157) (lf 2007157)) (lf 711647908310794256)) (node (node (lf 7583703085) (lf 9371864822732938641460) (lf 7583703085) (lf 7583703085)) (node (lf 14832804051) (lf 84664140349448) (lf 14832804051) (lf 14832804051)) (node (lf 1144052310303523002) (lf 137455463252086) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 981883680853491747))) (node (node (node (lf 10671497359) (lf 7896107262643771342864) (lf 10671497359) (lf 10671497359)) (node (lf 16845889723) (lf 141296773742600) (lf 16845889723) (lf 16845889723)) (node (lf 16980353237) (lf 84671925010446) (lf 16980353237) (lf 16980353237)) (lf 3309861)) (node (node (lf 10537361549) (lf 9298140883638609985564) (lf 10537361549) (lf 10537361549)) (node (lf 1450145) (lf 91270269943830) (lf 1450145) (lf 1450145)) (node (lf 1908841) (lf 7453232287984164061210) (lf 1908841) (lf 1908841)) (lf 3162467)) (node (node (lf 89462576903014139050622984) (lf 8043681228427855724584) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12322848423588720623686) (lf 1157559257941311558) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 9298276040562678857908) (lf 135251071254566) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 1134986279256350736)) (node (node (lf 16308986037) (lf 9298122883533751631926) (lf 16308986037) (lf 16308986037)) (node (lf 135804250415315) (lf 909817289648668680) (lf 135804250415315) (lf 135804250415315)) (lf 14093889002893577470014) (lf 1144024264971190339)))) (node (node (node (node (lf 2483134469) (lf 1144030862041055299) (lf 2483134469) (lf 2483134469)) (node (lf 2007221) (lf 9150512912042392404040) (lf 2007221) (lf 2007221)) (node (lf 14564384981) (lf 135247849947144) (lf 14564384981) (lf 14564384981)) (lf 3219847)) (node (node (lf 12147990681) (lf 7379517368183718068248) (lf 12147990681) (lf 12147990681)) (node (lf 12685107357) (lf 725157614727577612) (lf 12685107357) (lf 12685107357)) (node (lf 17114587343) (lf 115458251046926) (lf 17114587343) (lf 17114587343)) (lf 3359031)) (node (node (lf 1318945) (lf 8043600158137004769310) (lf 1318945) (lf 1318945)) (node (lf 1468220762757849154) (lf 909815645750247450) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 7315742795) (lf 127553684439066) (lf 7315742795) (lf 7315742795)) (lf 3277175)) (node (node (lf 1417261) (lf 9150395803058917769260) (lf 1417261) (lf 1417261)) (node (lf 5436416017) (lf 17248878696) (lf 5436416017) (lf 5436416017)) (node (lf 9150697582724241866934) (lf 8560235117180634153034) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1134993975837745182))) (node (node (node (lf 1812062219) (lf 1144050653250650147) (lf 1812062219) (lf 1812062219)) (node (lf 3825655861) (lf 9372062994310682837068) (lf 3825655861) (lf 3825655861)) (node (lf 138003542139091) (lf 90169349013516) (lf 138003542139091) (lf 138003542139091)) (lf 3293449)) (node (node (lf 10330573028833030774806) (lf 9150296715071022415900) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341871) (lf 1157559254048997388) (lf 8523341871) (lf 8523341871)) (node (lf 2105565) (lf 909817289648668694) (lf 2105565) (lf 2105565)) (lf 3293511)) (node (node (lf 99517413531813) (lf 7896134291938117009438) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638077641) (lf 909817295487451172) (lf 15638077641) (lf 15638077641)) (node (lf 140753663295664) (lf 891802893421166628) (lf 140753663295664) (lf 140753663295664)) (lf 3391869)) (node (node (lf 11879702695) (lf 8855337970971087274030) (lf 11879702695) (lf 11879702695)) (node (lf 1522266157846519874) (lf 693631310173929480) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 69827377979483) (lf 127557442535506) (lf 69827377979483) (lf 69827377979483)) (lf 927836086473162787))) (node (node (node (lf 112161729937549) (lf 9150296708473952649232) (lf 112161729937549) (lf 112161729937549)) (node (lf 16711622837) (lf 9298276023513268551766) (lf 16711622837) (lf 16711622837)) (node (lf 6241869909) (lf 115458116829196) (lf 6241869909) (lf 6241869909)) (lf 3490073)) (node (node (lf 120409073901723) (lf 8855274910680699322396) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564861) (lf 10805690382) (lf 1564861) (lf 1564861)) (node (lf 1908965) (lf 884758) (lf 1908965) (lf 1908965)) (lf 3342675)) (node (node (lf 127005338443943) (lf 9150368779262130241576) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928551710733) (lf 1157559255793827878) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727329169461) (lf 9224480012531250675748) (lf 68727329169461) (lf 68727329169461)) (lf 783705503086960656)) (node (node (lf 11879702701) (lf 8855337975369133785142) (lf 11879702701) (lf 11879702701)) (node (lf 16443449557) (lf 127550328324104) (lf 16443449557) (lf 16443449557)) (lf 68727329366109) (lf 963870381587218467))) (node (node (node (lf 13892837519) (lf 8043744265628499492880) (lf 13892837519) (lf 13892837519)) (node (lf 2056379) (lf 90170758299656) (lf 2056379) (lf 2056379)) (node (lf 16980353181) (lf 90169483231246) (lf 16980353181) (lf 16980353181)) (lf 3260711)) (node (node (lf 1302559) (lf 6862945487022662680606) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 141300800765974) (lf 581699) (lf 581699)) (node (lf 66527500509225) (lf 9002758790178584969242) (lf 66527500509225) (lf 66527500509225)) (lf 3309923)) (node (node (lf 97318121824421) (lf 7896134297435675148328) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912858300559) (lf 1157562556476244038) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528440148023) (lf 909835983628353606) (lf 66528440148023) (lf 66528440148023)) (lf 981868287690563608)) (node (node (lf 16241836212) (lf 9372062982216054931510) (lf 16241836212) (lf 16241836212)) (node (lf 135804116164807) (lf 11140382728) (lf 135804116164807) (lf 135804116164807)) (lf 1153061709118619870) (lf 1117004865827602467)))) (node (node (node (node (lf 13288915086) (lf 1144031961552699459) (lf 13288915086) (lf 13288915086)) (node (lf 1499191) (lf 9298122893429356281928) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 6051171644292049518604) (lf 14564368585) (lf 14564368585)) (lf 3285391)) (node (node (lf 12080873624) (lf 7896107267041817853976) (lf 12080873624) (lf 12080873624)) (node (lf 16980091061) (lf 1157509776025010188) (lf 16980091061) (lf 16980091061)) (node (lf 761945) (lf 9530343438) (lf 761945) (lf 761945)) (lf 3359035)) (node (node (lf 270353) (lf 7527109338470707314718) (lf 270353) (lf 270353)) (node (lf 127008023060679) (lf 1044923634571608090) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930605) (lf 135250265948186) (lf 68727060930605) (lf 68727060930605)) (lf 3424633)) (node (node (lf 11879686309) (lf 8043699245025388494892) (lf 11879686309) (lf 11879686309)) (node (lf 16174948559) (lf 1157562558757945448) (lf 16174948559) (lf 16174948559)) (node (lf 66528440393833) (lf 9076743951245441122378) (lf 66528440393833) (lf 66528440393833)) (lf 774711499381112872))) (node (node (node (lf 15944059559947) (lf 5829873768000938803216) (lf 15944059559947) (lf 15944059559947)) (node (lf 3825639465) (lf 9150548944137946316878) (lf 3825639465) (lf 3825639465)) (node (lf 138003676356811) (lf 91268860657676) (lf 138003676356811) (lf 138003676356811)) (lf 3408145)) (node (node (lf 1269787) (lf 7379454319987958022172) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 725164211931660302) (lf 12819325087) (lf 12819325087)) (node (lf 1777825) (lf 91266713174038) (lf 1777825) (lf 1777825)) (lf 3195211)) (node (node (lf 98967590600869) (lf 9371873817837565493278) (lf 98967590600869) (lf 98967590600869)) (node (lf 50033081278475) (lf 141298250907684) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443662547) (lf 8560199067492894195748) (lf 16443662547) (lf 16443662547)) (lf 3506557)) (node (node (lf 12819226767) (lf 8043708253324154880046) (lf 12819226767) (lf 12819226767)) (node (lf 133055538430163) (lf 1098955282677071880) (lf 133055538430163) (lf 133055538430163)) (node (lf 13946306041455445884986) (lf 137453047332946) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 1080958476085649452))) (node (node (node (lf 1171471) (lf 7895963147455695224848) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 9298276037806919712880) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 137448349712396) (lf 6241820701) (lf 6241820701)) (lf 3293467)) (node (node (lf 119859250954395) (lf 7896107269240841109532) (lf 119859250954395) (lf 119859250954395)) (node (lf 2105535) (lf 1107974028549603342) (lf 2105535) (lf 2105535)) (node (lf 1876133) (lf 6125057707475405668378) (lf 1876133) (lf 1876133)) (lf 3318163)) (node (node (lf 127005875364007) (lf 7600878305864728363048) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027432077) (lf 945864784204152902) (lf 14027432077) (lf 14027432077)) (node (lf 136905641074869) (lf 909818391442309158) (lf 136905641074869) (lf 136905641074869)) (lf 954842291477438480)) (node (node (lf 11879686313) (lf 9371864823832450269238) (lf 11879686313) (lf 11879686313)) (node (lf 2007253) (lf 945840589646282760) (lf 2007253) (lf 2007253)) (lf 114852675792889672121417788) (lf 981886979388424227))) (node (node (node (lf 1187857) (lf 6198808653873847435288) (lf 1187857) (lf 1187857)) (node (lf 4094124085) (lf 115459526115336) (lf 4094124085) (lf 4094124085)) (node (lf 8523604059) (lf 91268994875406) (lf 8523604059) (lf 8523604059)) (lf 3424553)) (node (node (lf 34636696870927) (lf 8855193846986918133790) (lf 34636696870927) (lf 34636696870927)) (node (lf 15369609417) (lf 10805411862) (lf 15369609417) (lf 15369609417)) (node (lf 128108474212521) (lf 108861986488346) (lf 128108474212521) (lf 128108474212521)) (lf 3178861)) (node (node (lf 128105521160357) (lf 8855401018067335692328) (lf 128105521160357) (lf 128105521160357)) (node (lf 999913480378728646) (lf 1126010968322555978) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 140204444672215) (lf 9224281872839343685702) (lf 140204444672215) (lf 140204444672215)) (lf 783713199668355102)) (node (node (lf 1387141674337476644) (lf 7896134307331279798330) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 1108007568621101266) (lf 1126008766681628680) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1153061708849987774) (lf 954876376337989699)))) (node (node (node (node (lf 22541666230281) (lf 1135026961187029059) (lf 22541666230281) (lf 22541666230281)) (node (lf 11437260579666835849238) (lf 9298239987019668127816) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14564270233) (lf 909804095509020684) (lf 14564270233) (lf 14564270233)) (lf 3350935)) (node (node (lf 14228553884) (lf 6346391615862070296604) (lf 14228553884) (lf 14228553884)) (node (lf 4228341815) (lf 891801246301208588) (lf 4228341815) (lf 4228341815)) (node (lf 106390194915959185433296928) (lf 738675003700232214) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408193)) (node (node (lf 1319057) (lf 8855274911780210950174) (lf 1319057) (lf 1319057)) (node (lf 15503843527) (lf 17248239642) (lf 15503843527) (lf 15503843527)) (node (lf 13429734148749316948012) (lf 9224480007033692536858) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3539321)) (node (node (lf 12684992653) (lf 9298122878036193493036) (lf 12684992653) (lf 12684992653)) (node (lf 14027432081) (lf 141303753916524) (lf 14027432081) (lf 14027432081)) (node (lf 136905775554793) (lf 9003056054142271029322) (lf 136905775554793) (lf 136905775554793)) (lf 981877083783626787))) (node (node (node (lf 42334217805837) (lf 6198817656675055681552) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639529) (lf 9371927887421373104206) (lf 8120639529) (lf 8120639529)) (node (lf 138003407855771) (lf 108861046964236) (lf 138003407855771) (lf 138003407855771)) (lf 3211543)) (node (node (lf 50029725442059) (lf 8043591149838238384156) (lf 50029725442059) (lf 50029725442059)) (node (lf 17114325175) (lf 1157515273717448718) (lf 17114325175) (lf 17114325175)) (node (lf 876611) (lf 1107994367903711254) (lf 876611) (lf 876611)) (lf 3342667)) (node (node (lf 125356406571173) (lf 9150566932148176764958) (lf 125356406571173) (lf 125356406571173)) (node (lf 99740291233317385788735498) (lf 1107975679092113444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023667) (lf 115459727441956) (lf 2023667) (lf 2023667)) (lf 3408255)) (node (node (lf 3288719377) (lf 9150666020136072118318) (lf 3288719377) (lf 3288719377)) (node (lf 12544308438262711230546) (lf 1044913185854963720) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1144052860663513306) (lf 137454523727976) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 963865983540641827))) (node (node (node (lf 43433863553039) (lf 7896026197850478526480) (lf 43433863553039) (lf 43433863553039)) (node (lf 16845873339) (lf 2105377) (lf 16845873339) (lf 16845873339)) (node (lf 14832853197) (lf 1107963581577740302) (lf 14832853197) (lf 14832853197)) (lf 3359007)) (node (node (lf 51129237069837) (lf 8043735265026314502172) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105533) (lf 141297579147286) (lf 2105533) (lf 2105533)) (node (lf 16577781959) (lf 738675008532152346) (lf 16577781959) (lf 16577781959)) (lf 3473761)) (node (node (lf 22542605918217) (lf 9371765736944066543656) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523139599) (lf 108862456561734) (lf 44535523139599) (lf 44535523139599)) (node (lf 9298276040563618513108) (lf 9224317884044176670758) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 981863889644314640)) (node (node (lf 16174686377) (lf 9371900852629469298742) (lf 16174686377) (lf 16174686377)) (node (lf 65426781003799) (lf 1098962979258581000) (lf 65426781003799) (lf 65426781003799)) (lf 9445872513900345000124) (lf 981894675969933379))) (node (node (node (lf 82209907429036952849072140) (lf 6198817661073102192664) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094074925) (lf 10805411848) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 7748542316153569624078) (lf 8523603999) (lf 8523603999)) (lf 3391789)) (node (node (lf 52228882882575) (lf 7895990176750040891422) (lf 52228882882575) (lf 52228882882575)) (node (lf 14228750536) (lf 141303619682326) (lf 14228750536) (lf 14228750536)) (node (lf 136904835670185) (lf 111061009776666) (lf 136904835670185) (lf 136904835670185)) (lf 3408241)) (node (node (lf 1044936279962468516) (lf 8855419032465845207080) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 999913480378695822) (lf 14094180434) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 135805995245751) (lf 9224317901636362715206) (lf 135805995245751) (lf 135805995245751)) (lf 954849988058832926)) (node (node (lf 11363716799950966136868) (lf 9150548933142830039098) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5973401685) (lf 13556596744) (lf 5973401685) (lf 5973401685)) (lf 1056889) (lf 1080977167783411747))))))
set_option maxRecDepth 524288 in
private def p21954 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13de269830481f3180c30489ed0c0a27c407c89d70a2a2e6207cc2f50c0618244f680f912be3afc30289f1096a0b9427b851713263ac4431801f1d8513de302860313e2181c4f789df0a9218244f680f912be13ac5c68b9b099a244a07cc6070c0a0ba41728ec101f22e6c27b84e703060bd417b82150acd13de76080f917362e3427b82f51227180c3038605096a129c2af85330a6e2e7c5be832d16c20fcc1ed89e881f3180c30389ef0c0a27c42a482f513bd038e302860313e20a2422d860913da0e440e681170c0e27bc2fc82eb0b3a1c5438b86210c46196431c86dd01c601fc24f80b701f2015c75289129d83180c30289f11d8a181c4f785f905ea277c2a4840508aa3b04273859d0e2a188436883c09d83181430189f105ea277c30389ef0a920bdc30489ed0a2e264c17482e5030604bc2b38ba29d7f180c30389ef0c1227b430289f105d20b9475f84e709d6257c54081830a2e145426b899313ae04bc17a89c30ace152c5434e0f810618e4311864b01650406302860313e217e425382eb05ae116c144849f01c60b3408080b71c1d3afe7628ebf1d813b16301860713de12d417282411d87393c4494ec18c06181c4f789df080a18144f885490c1227b4540851513ae145c4c985f905d20b7c2ce87170c4618e453e8eb1150e218c26681cd0ace157c75d84c9034204bc2814ebb806a011c43181171d753afe301860913da18144f882f513ae3af628a8a809d770e440414b7388562dca75cc2830bb13ade144845b0b3a176475ac7151d671cc43974eb189720bac174804701193abe2a4840508aa16741dfc3bf1d0a1c52328c6290ca13ab6303860505d20b94265856109c604bc0bd4eab88b60392754c54304e207ca753c4d51bd314e46f446cb80121b2c37d86148c5b1c84316489196c22d2c17482e505be0b5c0348af91502399425a84a705ca0b5c2b483e1043a0fec11588910292217c0108e8b8ce6387e70f830c854f075c0978178846b10042ff8235054e15bc166859b1d161a82752c2d7094e042a751c4cf060939fe14c818a8db3127c2f48e7f0db13a8634581fe82a30aec0a84e959d2a111274fc171037116461ca84831d36164425e8341082e0c1274ec4a709520bb2298c6090a613a6e22e845f06093a661a083789d2f1a7c1664591872a164425e4e9587660ed42a084489d033a04166414d829a06e22c8c32b06f116362c684c90b213a4e1158e918a7e07c20a8c1f10a7e05441154e8f890e035a746c6290dc93a2e31187169d131cc433f4e7b853e39ea743c11b08da01240764e858e621b42370c6270dc2127a741c49f0db218ac39d8e429d031a7473fc73d0e7539f6391863e9a7b350c2138d3c9cf709dc1178e73859a39cc0fb4e798e621a2a73bc181002a0cca73ac2cd1ce71a2c398869e9ce31c343294e6f899e0c0a736c4d7027939ae0d9818c84cf099c1138e698a8607ca733c12f03412a6e27f85a895332a6c54c82ec9ccb047472784b505d9398e07281ff0cb6398638c868c9cbf14ec2654e5d89ba132a72dc29303ae0bb2082c1190209396623585e29caf046408e887e842308440b8813c9ca7025c729809e9cab0bdc2654e538836393a728c20b012d02d608e841f0169393e08e80b49c9b046415b81049c971ae43644e49800203342dc86570dae1ca234bc73d0d2d391e137818c9c8b17ec23e85ec9c8717ec2f64e418bfa116c16680e50d3e38fe39886589c7b18042938e3b859a1c0c38286a28d770f2c1db46178006000406686550c2e1aec19f4e398e621bfa392c70d0e4938de19683209c6b06740254e3389aa132a36ac53f09950f8e24f83e30db21cf436a4e318dfa1cf436046f78e421bda717c355009938b610a813e9c5737e40a24e298dd2130a320c6fb0c8138662148e189c4f12e417582e9008e0222357c6d70d5d184630880088c3f19cc1d7861f0d9d3896330866a949718243038a4a8c37002430cc61b0c31388e30f86729c4319cc1878e1f8c3e1ac270bc2f31c2d18d639186349c270bbc1b18e129c3b0f745814e1b85de048c30486070a02140c191815d0616051435786d70ce12bae1ef8aea93d7182430384ed09de27aa70cc2f31c31292e27684ef149538661ed8e17861e0ebc70ac6ab0e461b1a709c50f0c251ae638686b88c17182c0044e11833a04fa707c109122538361ef8afc8cd3187c3344e079c0e3824705c5430995381e3028603098e381a704c6050c061324703c26f0b8138161aa8304875b0bcc1d64ddf8012377c09646cd8dae1b32701c03d15511bb637684c29c030bcc2a78dff89860eb4376c6ed1bfb1bec3654dfb89861ba4307818d0cda068c0a44df9898619b439186e89bef05840a34df1806637c26fac6ed0985198639086609be70f2c04f4df185e2143c6f34def8c0e18141e6855e9bdb0cf400486b90e1a18426f5c4d9174927062b889c0948b15bc5224de98c0e181410685608c27184c19f46bd8dae1af26f3c33d0c27184c35c4de59bb61ada6f1c6070c060fbc2c44de1841e15826efc6610e42182a6eec6e91bb71c8c3554dd9963e2dd42138b808c27184c6ebc6eb098537561fa85889ba71c8c3364b5585de0bc45aa4dd182c22cea6e7c1230291373630386050c0616342c481e3098a15826e5c4e10b150ea617983a89b930e340e584ed0a4d) (ReplayFast.packedGroup 6 0xba417282df05ae399211ac6090c0e0c9c3018a59113a261c51084ef004a29f20ffc5150a36268a02ac06700a903fe26686090c0e18144898501012a08d2033c3d709ed01562b086090c0628b43028a3101fe145c4cc863700aa010c4348391039a045c073803503fe139c3038a2f0bf2129c17582d70ba2289c202854903f6167459089c70e2e1c7404786230c4e226431c864f015e01fc07881091259015602a86030c1228b43028a310c6e00d43038a2f0bf212e417582e911ba0134089845b0512039432c838d0c4225b434f81cb011601a403389b3125a0ab411f82cc8ba307fc27386070c0628bc3028a310bf2024404a8899138e10340fd438d89720bac17482e5071a05e20fdc54b050607ec2ce868b0e621c522b0c6070c0628bc25a82e50482393c44c40ff8ac2004407f45619502015459b860305d20b942b040ff83fe139c3048603145a12e417482eb011621a40e685f9072214a438186250dbe1a8c38086230e2e2b3452e8607145e181451884a705ca0b7c16b8af91cca043444c892d081a090407f80fd0b3a127c2e882cc8cff14e46f0463780aa18243018a2d0c0a28c416f82e90342266428b867d10d22aa459b82e5150201e456680110ac305e45a5815f12d907fe02a86070c0628bc3048a2d0ac225b42758b3503fe02dc31b8b4902be29f20ffc05503fe180c16f82e90342181c5178609145a15844b684eb094e0bac16b8b1901ce09b402680d100ce043231bc6070c0628bc3048a2d0ac225b42758b19094e0bac16b801115ea042456480f11259158602a850b85d20b940c141ff80aa180c3038a2f0c0a28c43048a2d05d20b944cc8517171a13ac0c1896c80ab180c3038a2f0c0a28c43048a2d03fe25b42758055133204ec28b84d117190c261848ddd098501560ce8054846b13242b042159c7219fa0ffc0550c06181c5178605146207fc2a58549138e289c097809500a507fe02a8035024a181c3018a2f0c0a28c40ff8869042a2374029845b051204bc4e3823b0226398a10ac0550c0618145188609145a010c28541ff8c0618145188609145a07fc09789990a2e08545cd41ff8c12180c5168391039a045c02a8035024a181c5178605146217e44e38283047608d444c81ff0d161a3431086230c6e1a7c32d807f059a1acc75588dc8d67015c30386050c060bac07380911d4a040449680f7164108d63038603145e103411d860514620a0c3048a2d0722073408b8055006a04942fc84a705d60b5c0ff868b0c4218dc324869f00fe02bc166805701fa043449640558c0e180c5178609145a08d4275896d00aa1acc098830507ae2e8a35ac4b9096a0ba41728e768d6701543018609145a1814518850b9332145c5cd84d51c5901563018607145e1824516823509d625b433e88690c0a28c42a58549138e289c097899900aa142a33ec4b905d60ba404642358c0608d410589c68c1f1344304860709ba05cc28142358c0e180c51786051462152c11a8ea7173508d675386030c1228b43028a310a26181c517823b0506152c0fa867d09a204943f987f50bf207e434586210e2a16742048a0b098604f427a86e90c1e1aac33686070c0628bc3028a310a962984141867d09a21fcc3fa8609145a12e417582e90a0614040ae8173064602345a78869028a051c0e68235061a0cb45b3467d8c0618145188b8d1d4e2e442e58e07172d18a637384c28acf0f5c080450b812a2372284c6250e050e36008808a80ab036c0c785170072015455443278a16131428441018ace131c2b140f985d20b940c040e38c12181c30286030bf227c44f689ef01f2274c1c6840909d2038c449811504820c9c4c981c70a2e14a438086230c9602cc08080350c06038c44980f913a612e417582e90042023443141018c0618244f680f913a60e3430389ef09d218144f883271326145c2fc81c70a521c0c31286df0d461c04311864b0dfe188432c89e91736152c4e180e31126090408a89df081202540578101118d0c9e30180e31126277c30489ed0c0e27bc07c89d309d218144f884b905d60ba417282df0d66152c4e1832713ae14545c6867d03420254314804d004a022c4af8011054d19f63048607026a04bc28546298c0618244f686051d7a27c2193c6030c0e27bc07188930482045407c89d3081218244f6838d16c20c9c01a8049008e231c43181cd1d7618dc31c863b0c42188c31286590c961a8c36f810101610c9e5b086030c0e27bc30289f10d66152c4e180e31126090430489ed01f2274c2748409071a0ba416f81a1024a04bc193895f0d6a072c0b686290cf91ace301860713de038c449824113d218244f680f913a613a4204838d0c0a27c42fc8b9b0b3a145438d89d70c4a1acc1938b618c06038c44980f913a60084758886281c7277c301860913da181c4f780f913a613a4204860513e217e417482df16fa2d8404980911386231c141823b0b3a038c38a81a10c4204947504b6193be180c30389ef0c0a2d844f84b7d93d2277c301860913da181c4f7860513e2264c28b8b9b16c3152c5b040e3806a180c30489ed0c0e27bc07c89d309d2102430289f10bf23adc071851510c6011c4eb4b618126270a4f4c3d713bf180c30489ed0c0e27bc07c89d309d218144f889df0a920c0c73784d31721244e30486070c0a13342af84c90a01)) (q (ReplayFast.packedGroup 6 0x296c144845b022601142fc84b905d60ba407086590c42192436d80b3093e01f434643698c06182416b84a705d604244a280bd0e062c840b5c4d30cfd040630286030c12296c144845b022605ac080889d0e060384590865d0c4e1cdc380410182d6180c30482d7094e024c1758109128a181452d860714b212d425780a30142293407183690202291c1d8844707ee15fc2e041018c0e18141dd810086d3180c304860714b205ac3028a5b06d2291c080c5491642083c08043698c06182416b84a701260bac08489450c0a296c3038a590bf212d4257840d0482028c0508a4d01c60ec41fb84470ad216ac1b4854b03c627221b4c28908b6175475a859882d7180c30482d7094e024c1758109128a03c402282e905ca0b7c1b4816b00aa0d1432f887300762a440088e6514ca05e44af889c82d70cd43048603068205ac5214369896a0b9472780db1ca105ae301860905ae129c04982eb0212251405d8a09017203d4078804509720ba417282df0bb21cb439787330c56188431186c10db60da4008808d1cca05e4439889d130e05ac11a43698c0a180c3048a5b08b6044c022882b1052181c52c85f909720bac174808915222afc439800f070e002424f83690c3a10042048e1e8bb3180c30482d7094e024c1758109128a01143028a5b0c0e296417482df0bb206844d18701118e27242a58b3d03222aba380c28908b617e425784a70a8e134c22c8700918f180c30484b505ca078c07180a110d3393c44e45d981261814301860914b60a2422d860714b217e434f85d91392078c38180e301422272049c8690c4219644638af90c06182402282df05d2024c0d089a303222b92489c4d70605024e43486210cb21814301860914b6116c08980450c0e296425c82eb05d202344398913148e24b42a589c90d6600e44d1812f12d2024c11a4969808a180c30484b905d20bac04688730c0a296c22d811310d2188432c86b3007618dc48982f5148d24b6304860310d218844898a470e5e19643028a5b0512116c2fc892d0ba9257e00f8986925b16ac30186090c0a296c144845b022612bc25380e1016e0f5c1e58447170610a452a49138c061824368860514b6116c3038a590a9210141e048c78c0618243028a5b0512039622d811301c921a630186090226181c52c8649071a22742068241015d218e2b780e28feb181c30184e104521c5e29f858a8cf31c1433c464b833a04ea24cc6050c06182452d845b08aa23ac04a8a4688b3181c30283c90a6e157a1c5c7190c950b2e35082cc829b0ba416b814c83f718243018607094e0bac17482e505ae004c00a810d030205e44a284db09a221a42808a4d062a028c521805d156905ae0e4801f0c06181c3048a590482103408a85f9097212d432586770e2e02c407e833309ce05ac2cd81410ad2226207ec6090c06129c17582d7062a004c5218a67021a01744a240458c06181c3048a59071a2274120840d006a181452d82df008a0b2c1448283050e23ac4e489a301ce0254743804300aa21cc1c5864f0042007c51089871d461ad2022c6030c0e182452c838d113a090420680350c0a296c2fc82eb03f6126422d845508b223ac523805501ce025402480451392268c439854b038a03fc752894501fa1674273864f0042007c51086b5130d193e08a8e0e8c73192c38c863881fb045438b871d0c46189c31c86a10c9e01fc16680fd015d03fe30286030c12296c3038a59012a27242a5889d0026004417a88c7144203fc0108a8683f7180c303860914b20e3444e8241081a17e43fa80130022231c27381fb0b3616742b485471132218a0fdc6030c0e182452c838d113a09042068115006a181452d85f9096a129c17582d70e2a1c7431086270cb2193c35980af11d6039c0848945014629341fa83a51d5e07ec46eca47012a2722463c4b9096a0ba41728181066608d244cc6090c0612d425382e505ae0fec1158893949a029407147f58c0618241c6889d096a129c17582d7021a25143fa88930146293443483f507f614f444c83cb071a1814301860914b6181c52c8a47013215240738b2101e22b5244cc4d31bdd224e30186070c1229641c6889d0482103408a80350c0a296c2fc84af094e2bbc05788630c92151c31086590e5e1acc2ea88eb0b56039c2248adf085629523fac3550fe921a6304860309720bac174831d0632290c0458a2110e6008402e8a668feb180c30484a705ae0bac0868945071a22740338863014629341a2831d0fea0d1a431c6030c0e182452c838d113a09042068115006a181452d8aff015e15242a58649148e272431080950cb21acc47547f58c06182425382d705d604344a2860514b6181c52c84b507ea0ec421e8a470a922c8456a80f115fd1c0e30286030c12296c3038a590a92152c523809313911a3e39e868e8e03111c2d585d48dff2d9c57f86090c0612d42538b8307ea1b9e1ee8a4c8dbb1b8c32746b38512039234fc54b1d711a2e31381150c9e02ca2b0c6090c061584274868a8ac3182430185611441197e25c82eb05d201ac044463b8c961c6436e46258c4a18ea30ac73d0cbd13de30a800883ff1824302860303fe13dc52d467f8c0e181433f468d811a21ca345c4ef130d174626a813c8ac313ac4b440918c0e1814048808f020113de28c89a683ff182430181fe871b) (q (ReplayFast.packedGroup 6 0x68c2f681448bf30bbc474830f06ba18da2e6cad1009e136432f80f9171e15845a6812305de181c301858d042e1b4423d85cd034605242f6c6730d361bc444c45cd8c06181c2c684d9171e15a42648605031a078c6e68ba3035a21cc4498951128e152c4a741ad8ac2182430385f9055e17b439d87410e7a1c143968687035a07040de867f12a6260c2e585cd0d3d1b462b0812305de1b442d684c30dd21c8c355866d061a292c0a348e98d561c8c374889997321434261489185de38846e746b58c0a180c51c8a3b0b5e28ca31bc4c5031201d4758830080e318143018a19142216bc50b406997020f7457e4067843a0f7c4f0404f809e09b435a404f96ca129c25788e9088e019c02780710691013e474806705de068c5d28b4d02461ad40c2863700d22244027834b163e37646f88b748c6f12e4257835b0c6d019e5b288e9031a09b425384af088e06245d4806706920d745d2867d9702386458f4067896a129c1f984c905d612e417282d706ee2e941158109113207bc03a82a70cfa010c7588067169a249610e8afc91d31324474865b87960ed231bc4af094e1124304860517322dd4324865b0c6d23ae30486071436294c277897e90e71824303887291d3129c25a83fa8c33130c00486190ddd23765d283e115f9019e07186090c0e18142fc89e713b226a44f289e3121a230c4ea8959070a0abc0e081110512145403348b3913222cc5b54899913a226246ac9d9118f15b451b48b395d62d6244ec3db07c22bc2373c6090dcd19fe30486070c0a19fa44cce1d170d1b9e4bb8a4b142515863038603008a158437384ed144921a63038b65171e2e945c0871507b621a42b689791496285242ec6090c0e2172449c4eb09da26c2439c9bf129a13bc4d748698c0e180c0228a5109d625f242ec9bb129613ac4dc4829899207ca399c2ef061e1cbe00486ab0e461832376c6ed075d1c5630486070e2a27ac4e784eb13a11c56304860712b6257427489548e0737e40a3470193c6256427589e48dff25c44b984e912c51b9e30386030ac2262a369c16104162cea310c6070c061882368c60512f6292c50b46218c421b442b6856b13511b4630186070c42038c2b789bc8d8313a44bc46b589920b9416b865c8d1b1bc4261467f94ae26142778a1e8cbf12e425a83328cbb08ac0f9465b955a0d3c5cc4659932a16c44d04649963e10ac5d4463d824638aa31dc63b1096018c42e463b80ba017c4804637945628a428b89968c57044c11e80b28aa315442ac84ca8c4f07640444623890a17da310c9ab138226ea2ecc29d0bc1175e1c98e988acf0e6c22f84bc8a4f1804293455d8aba119c2ef45298c0a093c2aa85a489eb14fc1dc44998512175a22cc4a1094a0d6a204c41109120e5425e43cd8a6e0f341db44018482103424f863b015d0e3629d85c086d33a2c0a34235836a0632080c4df020107fe2a284ca83f708fc0b641018a7a378a07fc6e30c7903f617584b905d2022a070c1cd072201fa049c533099a024626c84ca80fb134c22c406f89a6132a02ac05511d2235406288b280ab015449280bd140d019e275823f1c7614a202ac0c10176250a022c07d008a019c02a8aae80cf181430385670c06182403788eb0122019c3018609113a12e417482eb008a023443981fb130e08d400f80fc80cf1824301806f11d6025452384990c0e2964048889d0482103403e85f9097212d426983c106061b44199862109ce1c542ce40558c06182425c82e905d60114046887300fa2a1c03c8ad50c06182425c82e905d60114046887300fa2a1c03788eb071a227400f898700aa0b9400880ff02f2082c04e40558c06182425c82e905d60114046887300fa12d41728067150e01544c3801f10d101f6301860900de23ac3028a5b0c0e29642a4854b11b90156301860909720ba41758045011a21cc02a80670c0a296c3038a5900fa27242a58a87155e01e456a804505be019c17481a102620c141e580130dfd015602a80450c12180c4d181ff1c0501be02286050c06182452d860714b212e417582e905ca0b7c16b808d1cca21cc44e806f00aa00ec532801f130e019c557854b139201f40ff8aa880fb0ba416f8e6680df12e4022806f095e0d6a037c6090c0601f4049806f14aa10f41b486090c0601f405b8409148e1004304860300fa02dc2048a470202181c52c82e905ae0b7c17280931cca2274120840d09720bac022808d10e601bc52a843d0c0a296c144845b022617e425a84a7003e03844c386590c421c5435a84e70b3a166c2a5856913920fdc0f288928813180c303860914b20ba416b82df05ca399444e840d0c0a296c144845b02261524070865b0c461b4c1e041018c06182417482d705be0b940498e65113a12e41758045011a21cc03e806f14aa10f425a84a706d2100400f89870d6a07ec27a83f50202293405189448803180c30484b905d20bac022808d10e6299401d82f50c6d0da6301860905d20b5c16f82e51cca227425c82eb008a023443984b5094e288411a802103f629e41fa86e714e501be210806e8203129c16b82eb021a18243038603096a0e340098011113a0fd42c4889880df01f406d84a705d60b5c1a480d300de043203ec0450c12180c25382eb05ae04244a2810114aa02f423c8a9706d2227430186070c122964120840d0c0a) (ReplayFast.packedGroup 6 0xbec1db4133898e181c301804f0b120f642c5821705de048c191836909ae3742038c071034a131c0a084b5094e0b9416b83fb04560ed40f782f902662e3c25384b507f623743394071834a131c0a082e505ae18dc25a84a707e603e42d581a5095e111c1a4834706ba0bdc27288b305de0c3c03886b11c4608ea272c69f172508ee0a0812305d20b945258673028a05ec0d18131031103e60d284c70c0e180c027823b0b16085c2b08b55024603e41368dfa81f312d40d284c70c0e180c027823b0b12129c1fa85ab028212bc22483b705f203e45c7423b834a131c0a0823b09c915862888b7481f312bc25384490c0e2dd432480f90e5a23ac27585cc89cb05040d284c7095e16ac2538449096a0fec1dc84a7095e16ac22485ed00cd0e3613986050c060e320d2c1a5009e1b521b0c1230d5619b418684ed028d06960d2804f03fd08ee17282d70c6d06960a082e505ae08ac0d241a78a1a2e620d2c14101f212d425383f309720ccc434407d809e181c30184b5094e01f20a9c2e505ae131c32e4095812a035a0a1c04f0c0e180c2c58589042e0f64448413385d20b94099817a80fb14fc6ea4069921a017442f404f8286054c0a182e905ca013c26d8180809f013c02b82d705d206e4034818d04da382403e406985d6013c02b82d705d206e40c6826d1d4a062425384b906fe050c26286090c0e181430182e505be01a43688b4d00be018c1a281a7034a297c5b28e271d0e0d844288837109a214c4278289047637ac0bd8de9025e2e8c2a58840847715a42b684e51086139c0f18e3d04762102034c2e902860b940348ba509b20602034c2d705ca15a4115804f00ae0b5c17481b90312129c25c837f1c1212bc0c6826d0ad201a422483451c4e0bac75284b507f6055c30386030de2231c51d406980d2132425a84a706270fec1dc41578c0e180c0ab8a4501c5055e2b5857113b9050e0a184e1174a050c26e8b8f0286197c27184a709c212d42b0831302ae1c542b883fb0ce50c4e175804f00ae01a40a184e3094e12e41bf83130da20c9c75283450c12062439d8e2700be018c426884709da20fa32fc4e309ba197a0a1c04f00ae0ba416b81b90285194e488805d10c118de136865c863f165c2b943138c121bfc18984ef09d62832189c6090c0e29042768a0e82870c4c0a184df1749050e7038143031a09b403ec06900fa013c17580571d4a18145d48b1f15fa2e8c5cc80f10b96240a0a1cb4d062637ac034818d04da013c703812304ae050c2728b6517522c7c2c382ef005e2bf427a80f108420334329870d0dd622620a1c2eb009e015c0c6826d1d4a1824303860309ca2c7c5c7858d07b22bf4078831f0e2a050c47c88f709d223c218fcb6505de381c5d48123064623a4186431386260c7c31b856905ca0b5c115463789b6188418b873b171d0c9e21e8348863f0c4c2b482e505ae08ac2b484b5094e0fec3104313831a09b4303860906260c9c26d84a70ad212d41fd804f00ae01a470484a709720dfc26484af07720ed422482f506890c4e5a688590ad20b9416b822b031201a4175804f00ae06341368ea5171e0c7c70484c90c0e12bc253885d077218dc22483451c4e0c4c2b5886290bb0c5c49287148c6f0bac0278057031a09b475280691c12132425784a7077218dc1a2844890b315a427248298c0a180c21d85be8e1f1bec38747278df61c9a189c3130286244402d8860862723e402d885880d301a418984df174a38345c0431380d2138c17484db05ca060403484df096a129c1fb8313009e015c03484e305ae0ba40dc84db171e217403180691702013c02b84e305ae0ba40dc818d05d612bc2538e0904da2ea42238ea5163e10a449d4313809e015c03484e305ae0ba40dc818909be136c26484c5096a129c1898ead07ee181c3028ba5171e2e8c5cc8597149e172c35ace0717510c4e03484df09b612d4253831307ee1824303896f146a28dc2758b8e8627136c189831b0d6918de0278057031220a47138637125e016c43546e791aa28ea35ac673171d18de02f8063109101a603484c90c6e3824253806909c212e4027805706fe12bc136844706921b4425384af088e12d41f986070c061ad437385ed147a28fc42dc56b17491ad635a8ba88e77181c39d46ff8c12181c37f47018c12181c38046e796de1b9c5d6472d8c0e1cb2414c05705d612e417489b511fe0174045885a80d3129c25a83f5009e129c25c805706fe12bc70482d705d206e40c6826d088e0d24414806916c91b463688b6490530bac02b8ea5163e376457e80f112751cee4398893129e13a44a4472d91d6260427489668d8309b40f946b58c0a180c25784a7147628e435a85b1088e09b44fb46738c0e1b0433946f190be016c48646e787b62e2a369c4a70972015c1bf8ba916ca2dd436983630d691b4e44e8b648d83181c3738a4b0d811b461b18b748d3f2d745cb8b191c322dea185c2ef0615013e5688011009d19ce3738a1509d6259231bc18d02ae07ca2fcc37315a117b62f68b73162917b621484251621013e027801315a117362768a1c80cf2e045d28b4d096a129c17282d704560fdc0338afc809f381c5b28ba915a2013c2f6826d1052161c2e645ed96ca2ea456882ef009e136432f84c905d6129c16b8b4d171e048c2e683d90b0e07bc08486d30bf2)))) (q (q (ReplayFast.packedGroup 6 0xd04263831d0771213e1d284a705d20b9416f82d7064e0424474804502020d14475818509ae06840238afd163e235403a8ad1002a03c41158179109e2d3410e88ec91d70114448818891d30ba416f84d711ba06840c548dd86aa0d1246acba502022e0238ac5450cb50c262b583088aff15fc38a4717809e181c30187168aff15fc26548c780260112372c6e50a4122ce0b081448cff0c8c30386050cfe13b42748988871b011408084af094e110c1c68444913b38940a2489985e2379a449c21703ea07ba352c6a5069120a62a0882891230ba416b8013002a06e22ddc7270b7521ce75985ec90d710941d7485d884a1bb22bfc57f10b921a60918dd690c703b404b4041805201022fac0290be9218600a817890bb12d4253854507ed21663318dd3028d214e71485f309e51a2e34582cc90a30594542484f96762a140af8b4c909b09242d1407380e60432423c0ed052a0272421c45d089121060ea852e907f0cac18147f58e5e0c2a39ecaf515e60bb239dc5d51d663a5a398c3df07551cb610e81468e470a4c0e782ec8e432a9455182ec8e33076c297470d8e1e19ba362c3df0d891c161ed830c8bd73a042f546ff8b8a170415f85de8df7171c2df82910b511be614b85a88def09242b1467786c619dc18546f5843a32ca379c4cf065a0c02377c3c7076d1bae26983c906091ba61e58e6e8dcf17142d482cf0b491b9637b86288dc7198434946df87920ed236dc54107711b5e1b186af061d0e5e1cb852e8da71abc18646d18a6a133426546c5843a02b2349c15f0d251b0e006861a8d6b08746e746b386460eec73746279bca0cfa2f7c6270bdd1aae1a583bb06091aa62678e6f0602103c23284bc8d4f104c2b146a588420eba351c32307760c0a350c325061919f633e84c286770d8c19d8de5061d084e109813e8d3f0d64182469d857a0432020c07900811a6e1ed83df19591a660b28693801a04a22fac079001618442fa804080df14d403746878dc21d0a340c4d7060909c62a1827103e119f636683aa8cef0cec191867386960c02336c5351c65197e21383ae8cbb0d8c187461f85e6187a200c1150801054612281508caf044c720462b880e18aa24cc5fd0931195608986b28c93092c72d46458c0e2a6a2cec5ff0b39166e2ff859a8bd317ec2f445eb8bf617aa2f3c5fb0bcd16662ff85988ba717f42e94129824204a2186c2ef061904b6090812c8257048409541278242049a041c117010501fe08b807e8167045405940af822a02ba058c115016117562fe85d486770bc419d433d85e20cf219cc2f106710cfe178833e8a4b180429246438dc61b12004c69b001118fe34d86448c671a6c31946378dae195a318c6d70c8518be36b862e8c4f1c1436146238e0a1a1a30ec7190d25183e39886988c1b1bec32a45f78e1a1be22fac70d0c6117ce39186f48be31c8437944c38dde130a24fc6e5093d17be36f849e8bdb1b6c24f42cd8d4a0b322f1c6a30599002630e80088bc3183400443ab85e60eaa1d7c2f3075d020608b8080828f048c0a3414582460512187c2ef061d040e08881028baf120c2eb45df8c06188a2aec6050ab9176630285d88bbb047c31340e1822e0382153c24b054d176e3028e58811b047c0464087823e021a042c11f0109022e08f808a8113047c04440ed823603b2086c1190219042608c81088a5f1824297452d8c1214b2295c6090a5517363008dc88b5318142f145a78c0e16a22d2c6030bed168e30385a68ac7181c2d245618c0e168a083c119020d042e08c810a89cb180c2fa43818c0617ca1bdc6030be10da630185ee86c318142f043138c0a177a17cc6050bb90bae30285da84770a6474341ad859a1a840d3c7190ced0696166849f1d1a1a9a0b5c69d0599055e16686a90d4d054e0918df682930e04252837a80fb00c470940498e7a1a02022c049008a013c2a28071899e132a033cddb0cc501267038b6500fa0114033860f094e12e40a4837f05d612bc17482df05ae01c41a28349088e09b40c581a1009204340684071895e129c22184b507e62e943698ad080cf052416b82e90372129c25c837f095e019c1a48071031905260088149094e011402786090c0e12bc17282d702ae0d24223826d0316054c1158503054e07aa0abc35d008a013c5a68ba9174a19f4136818d02a6068c70d41498022019e25784a708862ea45c08b75084a019a022c04516c903e612b818f0315011607c80450fea2d320a1c26d031903e607c86b48263055c30386030dcd03e607c8143096a129c1fd804f0a8a132c1da88dd05f22e3c0228b4d0972129c339813106fe0bec1a2413185d20b940da81890262060a0a1c0f90a8a16ac25a84a7028607cc1fd83b511ba2e3c0228b4d009e132c0c682f9029619ca0a1c545096a12bc253826d08920c4a07cc4b5094e0fcc5c78ba5116603e42cb816b174504ce02784ca81f316ac30386050c0612bc2538a4f14a216c42d789ff149201c61368446808b1ad45b280f9034a131c17482df00e20114748818b031a04d40d1814306ba0d141aa81a0808b2e3c30381a5098e013c30180710b16078c13684b50b12129c1fa83d9042e15a417780f90246181457e8b1f0266069c11d83b10ac62e8c26186e90e461aac31f866d06c20c3c0568149028e011423e80f102ba06b211dc4c7068e) (ReplayFast.packedGroup 6 0x236e21483ae8c732124050883487fb0d8c39940b1839a0e44293408184821034058863901010fe61fe84a307f1235602d82ad0205231e12281d10296060244fc2410b312246249810c90ff151443f8e4d03e521fe2a282bd0db2042c24383b890f70afc24585850b49157614b855c83fb39d40fe487386e60d1242ec1cf009d216e2708e5e8ac3104c2b0462d8c5a009a429c3dd07552146241837e905f039c06847bd833a062a3bbc2f90b52128423085a50b8d1d4e162849302151d3e26b82108e8f1d3c3be87770e8d1d3e3de874f00c61d4a3dec05b0eee1ef2159c197056520960c5818d0336065c0d9804e8567066c26e817309a206140ad82b3027a090c02744b5833a12d23b0c4d109b2397a25ac189031612d43b0429188d60a42409c5b10b662072402c5c70a6a16a23ffc4d702750a46281829106c11ed63da83448fe312040718411081e244a3ddc2e50912244c20780e28f6b135c34083470602105c241845d072a038a174c48105d11dde02f805d0eed1d860ce864b0ec21ed409f476790e6175209dc18b031204ec09f876705161eea3dac28b0f691fb60c581890f770ad43dac1d1009d1d9e09f824b02751d860ce864b049604fa3a6c74d0ece145c3b047af88ca038a3d6c19b03150a46148818a8a371ebc3ff85171009146628c87ed0f5a145c3f845198a36146428a87ba8a371ed428d88248fab162c2c984130b4d1e8e3ea88130ae220ba39ec4151c9d0cfe212833e8e77120c24483b88da31374368472388761b6a146c18d051a062238bc48f09c9098613080e981d20342381c1210246007c11e81ad835a059a380c3a303c214ba174c41105d10cfe19f8e4b075d1bc6131818a8dc70d4c19580e28cff19fc0c646d9857a1b26246810c8d53121c086467f831219ce0eb828d009d19ae122804e8ca7065c0c4464986220de2322c119023609b4068433b8c1218d41e582e305ba0b9c16a812116620cec54c81211662048c59484b70952047c008801515762b8459683f514de0f7403c8758867704840918b29023e046c00284c1009a38bc1a58b2f0022005455d8ae1165a0f7419d463582360474728462182be0514371866a8c27046408e8ddb1ba60c3c0a380a5014e21fa304c11b023a0262303c5450769181624681068c0702b4187863f0d6117e620785f18912038a15bc54303e1033e15b8487019e04222dfc51108560cfa2c8c2f10c25162604681d30311159e28b85668aff104c2d1449d892e126c24e85b1054a1cea2b7c2530c89159e0e385248a070a6c1b044bd8662141a25cc43b068d12d60c482b5031512be22f8465076d014e029804d094f076404543c7895603ac1e3809f013210261268e4e808b011439142ed808a1aa2174c0450acd0b96022840885af01142c8423b808a1922071c0450979013e17680459c0e013c07182e905ae011446381b9031212bc2a284a70286111c1a3818d096a08ec0f382e51c9e025a022c01500890e36285894086fb02f446942f78052186a0ffc47f05621b620a6c8a9014221ea099c8db125602ec4fa4131887e034a080c89f11fa030447d40fd84e6062a071c2f7026501a60918702809f011444882f7009e182430380690a0614040228013062a0c6407e814d0b122e9417282d70282162411584a7021a04c43108afd15a2087407186f080d301140a08b75097212d425382e905ca0b5c0098e4f021a022c0c0810106460c5418c8589045601a40ff8ab514ce2b640b1821d05bf23b44ac80a3111107fe17282d70282162411581ff0e020b7c0b18a8b043a29aa16fc8f312de017442b41ff85ca0b5c0a0822b096a393c178860703fe0b7c57c8a6b1606143c0b1856f07190b7e10e80a7014a2a2c0b1887e83ff182430380e313b6255c27589dc81c7038c303885b0ca501a617282d70282162411584a7021a181c17482df15921cf45c98131043a038c034856b0ca504060098b7505ee07fc080858907b20df45648b8d16f6381c018850f172e10941d786c90d7219cc19e437d828207fc2c482e905ca060417b804f0afe085c38b41ff85ee013c25a84a706fa07fc1fb437d8026129c02784b906fa0c822c4c04f0c0e180c29f85888a17281405d88e689e314e426540658c6a019217bc4f109a20bdc474804489e3135c28582f6871b1e8c42942f789ae2cec17b8ba5071a2ea40908607009e180c263858907b22e642fc8b750a1e0bc4022885d11a90e3630184c70bf218141c685be85ef133c5c78b990bf22dd428782f109ae134c59d8ba30242165c31485f105ee19fc28a885109e119fe2678b8f09ae2cec2698ba30b2e181c302885113110bde2678b8f0bf22dd41788b990a1e135c59d81211bae1ae42698ba30b2e181c30288eb05ee23e45d485cb0cfe288a47ccb990bf22dd428784c70c0a180c2df85c108420cf41398033163d23ae2678b8f09a62e8c2cb84d71676181c428896a8bf3133c26b8b3b024223ac2fc8e0717522e64286818f05e62e3c31486610d322a12474c2e905ca2182448c015169917e62fc8b80909f095c21085b89053068c0c440d984da0362376c3df0dd917e642785f9112223e421088e911ee20a45cc8afd17522c7c286802f01e2033431b87290b72172c2698ba29123095c0228891031917e62fc804491f323a41a348f7887a0d1a474c045109e)) (q (ReplayFast.packedGroup 6 0x46c08f883d0952043c25d82e705aa14c447181cd02ae0b3438f86dd0b9e166e2f5859a8b9f1ce42e485c30612173c2e98597173a1cfe29d85c48b9f046c17384bb0a62238c38f811f107a0e4420682410bfa0464455810f0b9e127c38cc0f5015d173e20684a905aa173c384c89f0bd715a42d241338bfa046c08f883d023222ac18484a9021e12ec17382d5174204cc1c0805508fe1c24273853111c607342f547098232046c455847f0bfa047c41e810f0bce238c0e6839102ae069438f85cf0b39179e25d82e70a5d04ce2fe811b023e20f408784bb0ad204cc273859b0e3e055c202c1c5039a22ec38c88e2826715a41848ba10bfa046c08f883d0232043c25d82e70a622e5447181cd09d214540ab88d902661c7c20282f511bd15d613e85fd0b92046408d88ab0546047c41e838d061212dc171810f09760b9c2ba85c300aa1c2429885a30b4e238c2b48547039a179c39f87451d66055c2ea823908aa22fc2ab88de8e130c2408d811f107a2a34010801f11b213fc45c45758b9212dc25482e305aa15d41c085630a6a17122bac5c90232046c455838d061215d42bc88c501421714582430989520b542d584e506111a1e08f8119108a073448f46598232046c49080bd11a10df608c811b06f916ce08c811b023a21e405e88808b5b02ec22d8940871b046408d811d110e02ec43e430989620b742d58361023e046408d84bb00aa0e344a78865061207140e686590e322802184c11b119a12c416e85ab06c2281422d82890232247423f82b1023a225408f88650bf6043c25d82e70b660b340ab87450e3e390c2b48687140214c42738309140613e44f9838f08160692184c11b119a12c416e85ab06c2281422d85ad0232247423f811d112a047c43287d90bf60cec087856b081a27f4370859d071e0e1c2e589f3061227e41888b5e8d0f043c0ab8709023a225408f8865096e0b8c1c880b1034a139c20685a3140516ce08c891d08fe0ac408e8895023e21942fd84b705c6043c11e8233048208e44b089cb1406271427d8a01072216cc2d1892d0ad215ec4fd8e4313fa0ffc34345b389ce13fc29389f30e0e102c37044fb89760b9c27d8530871b046408d85b30b620e324a7c119023616bc1bec37d1245253608f811b05ba0b9c02681a092972c3c54a834f163521ce1aa88dd068e21cc16b830092930b0c0dc84e10b49251e0e781a0928b09740c540c99ce20322202c4050a9216624a1c46301d924b612785570b4d02360ec808c87a700bc00443cf879e0f4c071492b82460022492c34707260d22488c45f06b519ae136820b03d607c42638143031604f40e782bb033619aa47fc3bb013d23f6136818a91e3124c1c048eb88be244c1cd87f0836f06dc0d8804e91af07c412181f28bf30e4c2a084af0a821b6c2fc83b690bf0f0c73746b789b201c230fc2f31bfd001e26d832d099e1412000c0010d6e23c4210861f06ba235c1dd83410236047c02688eb10be0f740158005000e0eb46fe8df511fa2bda475c3bb06ba2a4c1ee885e91af187c1a086b7060e12dc25d82ff060a22de267833290bf0c3c70a83a88d6f1adc30f834110e6227442f46b78c3e0d0444e8a9f005623aa331c663005200bc54a4663951e00ac55b461f823e046c717866311fe12dc47883a50d6e004c25483f505ce187c1718011030212ec19988b70c8a29b456e832507ba235a331c6b70022004c30f8663116e23ae3228b0c91af047c08d811d10ce225c46b8965006e23aa2e8c20d0ba123fe35b811f0c3e0044009811b0c8a2c5c71788b68d6f2b3c08f811b1c5e1ada47ec50d163a11045d3461f823e046c47c8e2f0c3d23ee0dc8e468c3f23c408f81190842187c42fc85f0d6f00a401786b690bf2a3c0158645156d18e626d8e368c3f00440098075034623f447d82d505c608ac1d284b709520fcc30f83af0d8e376c6e9885f16a22ac458086391b9d217e08f811d061a217c5348023004a20d242fc11f0d6a2a7453886390046217a47ec2d505c608ac1d284b709520fcc08f811b153e2da45748b4107be087447e461f874a12dc25483f311fe2da45748b4107be187c0a248ff85aa0b8c115811f11f60ebc3638ddb1cfa374c0a28a9d15ce29c431c830d10be008405548fb87b60f7458048f989b214fc0384639823e046408d811d029a00dc31c48f191f223fc00088fb16fd222e44580a311e1240e53b832516f122de0158a9d153e2a9c25b82e30232046c25d82e714c606041998163064a22dc05c88f091ff00ac55548fd90be00dc46148fb887a2c7247cc0010cc7047c08d8e2e8673389409440018002198c562802f0671227608f811b0099198e0008031159d0006000811f0236013444e86631541227601680330d6f191454a466380560ce63228b0e80030d2c08f811b0002108400880130c8a0ce40c5818d031e068c3318b0f168629d40158aa11c6a2cbc0af889d0251198e0198b1c86730b8c08f811902360b9c331802d00662b7454a8b0b14da2c340258e35030a05e45838b1b00ea057c287835d0c261adc19c4663823e046408d8b0f00562a840258e35031e061403a835d05c60b9c0bc8b4314ea2d4c5768b2f11f2057c30986628dcb172c37248f9968629d43498b2e871702bc1c582ca91db0a242ea48eb803e298a474c54304be1702109c19b0425) (q (ReplayFast.packedGroup 6 0x15ec2a9890512120df414182390556195a041c0df0d0e046448f80e5023e211427384ff11de007c04180ff0e0e149a01dc119023e211408d88a500760bd448b40df89760b9c06f40e58232047c42284bb05ce0e441c7891f122a037e27c853081bb02bc08c811b01022294229811f108a16cc08784bb05ce1b842f6849f0e6e19ec71f8e850ca2037448f853109f613e44778915047a167206ec0af0232046c04088a508a6047c42285b3061212dc17182dd0962148c0e680dd0a8e16a42d3856306fa139c26c84990a2a145c48b810101be246407289050472167417a891481cb046408d88a5051203d401a80e481eb0b7417381a109a204bc17a850481bf046408f88450236229416e82e70a9e195448280350342049409788ef003e08f40b640dd8232046c45282dd096223b449185a90aa60f0448c4081810212c416e859b01020c24058c5c3174d020608d80af017a12ec17380810a5e233a040c0af017a046c04088bd023e20ec23c85b309520b7425882d50b4a139406e85690a76196420680df08a2234c2d485470162227c2c085830e26232c4608615014e2352040c081015e11e405e85b30952046c16e84b105ce0b542d284e50ad214ec06e8659081a037c22888d30b52151c058889f0b0225242c187131196015c4608615014e040a06fc0af0b661034120811f023602f441d83910c0211e408782dd09621b8438e85990a8e16a42e240dd823602f42d985791182028457d40b182360b742588451089e234c46485510b51020608f811b015e02f441d85b302320b2415880f701e60ab41548055117a23042f38579119e19641c88081003e05ec45a40af816212ec173814f023a02c444a81331406103412081570236233408f886502322474171810f05ba12c417381cd072203ec28583610b5214d406f80af05020a1406e89c5132a193c2ad801f12c204bc1538e5d0305037e08e8895023e219408c891d02360ac407b80f3055a0aa402a8081135a272c202801f118e2582057c0f5072207340d282cd01be03fc36e80e101e202ba07ac1cd01e903ee0e6840d04820a240ff80f581f603d41c541ff8512116c1c881cd081a09040d280f3080104ce0ab80b1023a225408d88cd023e219408c891d061212dc171810f05ba12c41638133047a08cc11c89611396271427d8579140201541c8847f054a16a42b1856f0a1615a44f9845b081607fa152c11d112a046c4668119123a043c2a385570aaa27ec2858457080e1d9a0abc0b109760b9c300814f8a5e2802099c0b1071a0b1c099811d112a046c466811f10ca046448e8309096e0b8c08782dd09620b9c1668e97059603fc36e81571d66069c4f982a512c2007c31589fb029e16a42d3850b09ce13e422d849902da280409283910a2e020c4ca803503410a96058838d058e04cc08f8865061213ec152839114010e3608c891d02360ac415480550af2272a163c11b0162233408c891d05ba12c41408289138a142428542a5823a225408d88cd023e219408c891d096e043c1668e970dba3acc0ab89f30ade053c4fd8457080e1c640d241578dba102c2ce414f8a8e154c285845b0ba904ce08f8865039207344b084fb140102c6184811f0232043c08d838d026602ec13d884b0162125424d8497080e100c205840d127224ec494893f029e07ec02a82a5058e055c0e481cd11ea13f449e42c7896e046411e823911ea241c2ab856e854b12dc17181190e8a1ce42f485690ac6151c2a985d283f712a416a85770b49053e08c811b053e0a94487857900a902c608c81330176047c425827b071a043c08d80b111ea007c0e4823d029e01542f3893d0c020e44163829f121e15e449f84eb0c9e08f40e4801f0232046c16e82e7006a00e408080b303421934092867903f50b1e11e8574829f0e3411e811f023202ec425827b021e17ec15285748163046409980bb023e212c1c68309021e046c16e84b1029e173c1638233048208e4487893f120e13ec49e83910af2015405885690af624ec23d85e90e861b842d685098aaa16a2058c1190176047c425827b096e0b8c29485a30dee16b44a084e70a8e175439a8509016115e625482d50af216922e7c1330176046408d85cf05420a7c1528901121e01540bdc17b0bd712a416a85ea82f7052c25482e305ba12c417382d506c216a4202817b0b4a160c33645eb8b4a1cfc27245cf826602ec08f8119109612ec17385cf039a14bc49e45d38baa25022e7c1330176043c0a7827b02d61a5c099827b0612096a27ec4bb05ce13f4298459d804202ca0a7c1190c0217fc49e84fb127d04ce08d82dd0962047409988e70b52053c2aa8553013515d600f81c90d15053e25882dd023604cc47383610b5214d42a3811911560a8c08f883d071a12ec17388e5048210342ba853111c607341c885cf0ba609e413b88bb117e156c265814f1172007c275859d0e36083431281a1006a020a0a7c2e305ce04bc0bd814f0319174e08d811f107a073420682410bfe151c254810f05aa055c38f87088b9f046c09988e709620b742cdc80506c115d625882dd06c216a429a85c7080b12a416a80930b4904ce08c811b11560a8c08f883d071a12ec13e857511ca090420681330b9e139c20285c90b86103412085fd0952043c16a81570e3e166a2e7c5c90482103409985c30bfa) (ReplayFast.packedGroup 6 0xa2613f82850f8e023c3b8423d8242048c00f823d0512059c13f82790cea1f1c3eb868f03c6087c3e846558caa07440e781af06d61e141c381210246195e2e78c6b0c8703c46554387841604da1b5c2d3020901fe16d8123094211c4248848d0ffa05ec408865501da1dc403f87c1035e073c3d98039186d01fe1c381bb0242048c02f82af03561a2431180ff0c861d0403f836b1c8a00e41ed87b3032e31b232ac33b0cd6050c328c121024606bc693464f84da061a2d1c537076a134c312406b857607540274053849e168a026c04d073201ac029464d868e0edc1dc84650c7b103c2304631864a1fd2315c45d081e120407146258c4a0c0a2dac4250a2216d2313c2e906a60b941a44625860a0ba41db461586060c0420787ae8bf30d5418044f1885215da266c4cd09e117de0c788fc8b330e542cc456f806215ba200c2f108010a260e482888be323ac340444d8a7a11322f7ce7d0d8e0eba2f6ce4f095603b22f5c1f5013d018631f8e2300c117a628385e783be14ba23dc50d08f5026e299809a812314fc048438d9c460e322ecc4291aed175622383468187030c30d45d38a2234622e7c1230242335a045c1dd0115170e245836881870f7c31886cd018516fe366886a8b7b00cc0178c7e8b6f03c406645b39b4a14446e145ad884e356a23cccd50a22331a094c47902510ce62848e47031e068c19c438d82c20e322cec48b09c9030e06186c48b3700bc078859b09ed15de01780f10aee13da030c6c50d6a0184004459b8c8202b22ccc4ad094a0e6c22383428b1314346d6457f88560cf22bec2b90b4912d625a819d009515ee127857e8af3143c6ac45778c1a03322bac5ef06cd030e06183ae8adf0d8c313865c866f0f74177861909861abc366830f066e0eba2acc2ef0e5e13ea293c0f10a4d154e0178c288aa300a4630433982c20ce445941fb805607ea0edc1db0a6114a621d83488a4f0f84056444188820d22290c8590255147e0b086670ce20e36094838d116503f617783d28167067407e40a9815202b411980b28a3b1ac436783c08a27351c2868d4c88f311e428f450b8bee1472201c3dd05de100a284c26f03150b1e2138033058d14160b0816517d513fe2868db089fb14346c2430f87ba0c3a27dc3dd061913e6132804e89cf128425583f489a3013c74e84b707e912f607380988973131c13281f3093f0aec0c6449d86920d14240845f088d126e12785a681b7093439e404b8236047c02540cb81b6032a24cc28b01f5125e1a28483088d1256114815a88ff0a4c145818a88f7172c2dc412d825a148423cc5f70cc911de15d804488e71ac41864461869224942f8445b890e041a22bc2c10219114e08e811b012d114623082ea889f17942db444d845207ba225c41d190910c6090868d0cd2057c349838d0c79108e64e850d192d10762878c96881b10c41a3440788ba11941a3440582c20ff2201c4010d9e197a200c03300110ff610e81470e1a0c7a1e0c30f077f0d7435243ad84de03d21c7c15f0d2605141c6c18f10510e2e21d84b90bf20d221bec427006637b2198c26d03e10c4e18985110a1a320a189cc8b0a1e3262184c4250a22187a166ce4f016a105419042c988420d2c1a342c78d960eb2162c0310ced0a96179867c853f00c41fe4289822e1c0a060c29f0181090619486e28473048436141ff8a6e1b7a0fdc2ef125501060058040834b02342c44183899e12f20bfc1af0ca505f626983d7060505ee2a283b882db05fc170817c82af0cc442f414f806616fa057c2b9015d04ce20c892c821f0b144784103858a2242080c41d0add03ee2a281f281ef135c18040f58a8a07c2072c46f0bb1037e21083d90771037622684a1089503562308312818b045411c8e96818309dc11785e281630e541a240af8b7a1214272409b89c2132a041c1a300e9020608f8119126221b402d89b680ab14343724051823e046c1a5894b00a238d44a6403b8232046c06a8b1d0232046c057803b018a030408e887509520b5402a80830b4a16042c188a91146029457d405586120b7425880550b5202c425882dd0b5217aa02ac081023602bc01d80c5023e046406088370bce22b41c881cd0c02047443a8309021e151c04d88b108a209f42ea87370dc2101c201840d114e22a4457855703f6228402a82390939026e16e84b106c214d404d855b0995026e08d811d0aa2026a040c0af0076031408d81190182047425482dd09620b542398477115201542d284e50afa160426585c50b5215642ad809a8077047c08c84bb05ce0204422803b072214bc48f403b8076020e18482dd0962166c058403b815e16cc01d8659081a090404181190236020445280bf08a6047c422877b06120cec254810f05ba12ec25882e705aa0374370849f0e3a1cdc29785a5123e15a406f85990032151c2d4837d0932144c30c40df8ca202ca06ec0af0076196408c811b0102229422985b308e6108c48d840d023212a416e84b105aa169427285690b0215f42e284cb0b52151c2ac889f077e246201dc08302320204057811b01ca00ec06e847308ee246c0fd805481070464040811b05ba12ec25882e70c0217ec2fe891f00aa248c29884050b5100ee08c80810236229405785b3096e0b8c20384030816246448d891503f6015406f86870076020c2d185a7125a))))) (q (q (q (ReplayFast.packedGroup 6 0x22401a80570676048c08a8039036e013c3e081bb032e06a43d980c5009209fc0ef816b0c02206201cc7d103d600f43e3822f006a015c09080390d2a1a443118e79007e1f040c2807b81fe1eca01fc2e1024606a40de81c1037e1e7c40c875d02ee0e8c298403d84de099415582a910421e1424984e48073099413681230182087c3c280a5021212344084035807e00f401a8207011100d601f820b007a07ac01a833b04ca013c01f803d00720614100807b027d031609c807b898e07ba01ec03f007200d419d82bb01c2013c1008245007a1f5c035c185026d00f601a803905760cec01f80e1009e092440d85ff00d61e1410082470ede1f1c01e82770546031403d860f04b1038612e87ac811309740f5407b8f0a044401c82bb007e00f401a833b009e08b41008249048a1f1c40d8077103a01ec13781850272135417c407b8f0a03643eb87bd01761dc423780ec80d70aec19d866b020900fe0908123007e31ac03580890db208a40bd881118b631c41ef8c6c80d7048401f8c5b007e048406c8c610f0a2af40918c6b157201ec01e8039006a0cec079806b009e08b411187d101421dbc12a824d04a2206c3e3879f01c209dc13f87d7030a1eca070c1210246178c74b82cb0cf239e430e816903f2165c110407782420a0c2a581fc80d700fc09080d918c21e1412e87d701761dc414c8944807f01ec01a833b00d600fc111804f08fe00d403d833b00d600fc111804f04ba00e40a5879f045200f43e3823701de09743eb8275024203643c281110546038474b860f00ee096c3b885ab053a0dec409882081c32c240788ae2807f01ec01e8039006a0cec09087d101121e1415480e104ba061402787b3045a030434a86910cf239e401f87c701ff09fc0fb403f845a0aa40908123049a093c125876f10361e7c05085ff02d208f4275803e81c302243c280d900f600d43eb833b024207cc0f5853f0a860dec4108203009e0a5414b8771102602ec672408980f600d419d808903d6080c104804e80d701ec01a833b00d61e1407f8103009e041c13680e0820f1f44090812303e607ac29f8543049e34a4087881b0ada2082081c25d01fe062c12e87d705b21f44090812316562c9c03d803d00720cec0228e7b0f8d03fe03d80350676048409186d902f6204469280ff009e0974077ce7f01dd03fe0908123044a32ac1ef8d2881df035c082406b8242048c07780d900d501ee01c812102460b040d980d90cae1e12035c6430b9d00f601c80350242048c01e875d039a2064035807b058206cc3c28c6b00ba0e5c3fe407b807a1d740e4879f007207143d9818500d603fc01a833b0242048c11d804f033e07ac0a58c6b00f630aa07fc24b01fd01ae01c803d0eba07243cf803500d60b4474f406b807a1d740e287b303921e7c097819b007206143eb81cd103200d419d8123009e01ac41282c1058607b43c28841072e20842a184ad0ffa0d8402e881318f100f601a803d1032071c0e587b30f3e040c0ce8084820700e40c2833b0206052c0d9823b03d5040e01c8185006a05e415380ff848a07aa021c2c1020900e63e08039038206fc01fc819007a1d7201cc7c1008600d419d8121024600e43ae80ff0f0a016c0d48685034e187401f825d04ca013c11680c10fa20914123879f0ede007c0b340c1845a048c10f8221014e02842b488110ede095440d856d1042023e245857c807f1f04091804300721d7407f878500b606a4341860f0092045c01a8e4706761f5c03b8771011e039440e85fd04fa05ac116803f009d023e14c8186807f1f0402180ff0f0a048c01c875d00b606a4341860f0fae01dc3b886230092045c723803f0fa21f5c072881d0bfa09f4060816b0f8e08cc047876e807f1f5c3e0804300721d7407f878500b603647238123057e089c4108c6318f202ec01f881281ff02240c640e185a20412044c26d1c99010e15782a1055a20843eb878504da1d4a01cc7c1024600e40d5403d806a0e8c29740399c8e012437e8035031200e404480470086067c3f587710e02206401e807f84da035a01ec0490dfa1a0c307833b0c020e242928515103a0be41b084a1020e1e1401e84f90fae01de05d827b04b100f6089822d040a05ac14087c6807312b41c1839f07461fac40c85250a2a140c40e403585a606ec16d865500721d740f081d903ba193c3cf8035020a1e1201ac64f0f661f04090812302220ab40d58683007a3a2401a81930a120a1c142881d007f03943b8403d903218043d981210d060124744803d0ee20a140b58193032a08dc11f803f0a2e1f1c40d87eb103a15542ed403d8f660484076846d08de207428c8287032900e632a87c105b606ec09180770f3e075c0ef87b30c9e20641b5878500b60ab40d4868901fe038401a8039007a1dc43f5846d01d901de32a82d300ee041408681030c9e20840cc807e80ef0b8411886550f8204843c2805b00ee2ef2118c01f0cbe1dba03bc6550f82048c0dd878500b60ab40d48049022e065c3d9817f1582317403b87d1014208c43b7828902d501de3d986550f82048c0dd878500b60ab40d4804902ba045c03b8ac104f2078c3e3827f046e05aa13cc7b30caa1f043c282ad01b21f5c13c875d0f3e045c09081230cb21f1c1058656835b048409181ac8cbf008c05a87dc8cb306ec09082371ce5) (ReplayFast.packedGroup 6 0x93c12180890e2e372c1fb408d807201cc046833b000a10841a3805b0692122402781af002a06340f1808907e901ce19d800508420d1c02d81ef045201ca046c25d08fe07c2044c41306760014210834700b60d2401c81f304ca1c5c6e58073802a0fe2035c7790f1615b43c9405b8a8a016a01cc049007e0014210833b0242048c2e78d2b085610a469180391a49016e01e84af0c790126002842106760364024805b00d60af40a1804511f9016e101804984da001421080d701b200fc19d8121024603d40f582bd0286062c0e78299009e088c6958d25084a348c1a4849100e500fe19d866b009200fc04482011cda016c12882d9033a218a044c0e5020d016e01f8201000a108402d8347080e11b404f406b800a108406c826d067607ac0a1818b0582011201fc33b0092065c0cd804f04ca00fc15d820b03d5016e00284210246016c2a286ee80b7016c6af8ce90856354a02dc05b08521094673405b8b5a33c2024c33b0ffd00f62a283b6807315143264035880e18f2002c03d006a0124136826f0072001402d806b10861a02035c03d00920cec01a826d04de00e400287b500b7117c1a08448800b00f401c804904de099412e826d006a0cec0238005009e0804060824500d60124132825d06760014027803504da09bc01c8047007a08040608247031206744a18096800b0224024826504da00e402d810b007a05fc0cb81bb006a09bc12e825702460012044c6530079016e01e819703620622002c1d103aa074c002805b01aa0224046851b0e9a017463b408d98ea03c465b4089824633b202dc20d09aa04e2002c121000a048c260877d0eea1e1c6b48ced070a033431b87290b72145c1438567042a0652023c0ef01b900f609181211a4e012401a80cf008e004401e4047809202bc01a403d802a0124132825d067600f40d7804f044600e4137826d006a011c22382030181011e11184ab095a117422f837f068a03742a283b501820fec1278dca807b0054023803d00720124132825d06760fd41fd854504521134270858b02b6093c11d87ec808f00e4024826f04da00d409084ab096611241bf8345031231bc0238746807b00e409080e9007a018c1cc8015017604843c087bf0eb2016c6374063802a0dfa01ec0e90242005403140398092099412e8035067604842418485090e120401c8433011a00f40608089002200540748223009e06bc031c063017732cc6a583e11a6102260248035090612142438481007210cc0468088807b012401a8483090a121c24080390866023425280bb030a022400884a7007902ee1018049006a120c2428487090200e4219808d04ca097419d804f0ca20622046c20b04ca097419d81230182023409b8245009e07440ee80750e8e05bc63b408d84ca097419d8123032e067402780e508b208941248d67186e358c6ac834f0fe61fbc2b587e8807300d42438483094a012409180bb01ca03140c2819d011a1d1c01c8c76818b02ec0628049040203cc0f780bb0676131c09d40c5809202ec079826504ba0cec02781970fda082c06240f384ca097419d81e31cda091433987ec81cb099412e833b02fe013c11182650676039426381e7027604f40c281710cfd039619d825d04ca07bc10080e4817700d42408485011202ec074c53f045213842c940bb811200540908d3f0242352c01a84870902120c008812101761a6c031c1210f021fe43df806318dd02ee01a8481090e1214024826504ba0cec0908185035e013c11682230d360ebc3c088150f621f3c36381110bf60ac42b68ddb0f46093c12982550f8a1e743b6827f038606b40508025061a32b2023c0470bb90126024818d0206022203bc0450a1101260c681b3035e0cec03b804f0446012203bc0f308fe01da056c12119c101de0c681b3006a08a42ef807711d201ee14d894480ef03d40c68229042e01dc03d8103024207c429c80e9017631cc6728d431a9e32d407883df0bde02b205dc121017635242e58d46817704840c5829905361dcc3c787db01763382083c201044607aa081c20b03d607c42638151027901ee03d818c81ff3a6c223407b836a01ec044833b0f5a08040db407b83d606d40a881f1098e04f40444077831a00d419d8487058201dc03d866b021103ce23f81ea81df111c22f834480ef063416086a90069012610181ea807b0484241874718dd00e62528483011a01d201ac03d031a00d4077803d0f5a00e419d81b70402091409e84c703e100f60778039006a0cec12e826500ee00f402480e582fe013a03bc26504ba0cec11281b70ca6013a024c03904ca08ac01ec26f01e61f0402482af055a00f2024c039048a1e7c07987c1037a091c3b781150492206c2ff822d03c61f1c137803500ae048c0d48077009220740b580e505021dc2079c039048a078c03580ef8112004401a4039806a004401c8088818315140f7408982460484693407b8242048c0da8d26807f09940c64039841600e201ec0ef0f0900e63e8803500ae0cec04481eb04ca00f401c876f00f61a1401f87c1036e061412880c4807f0cec09181a9007e06ec027407b80721dbc3e881eb007a09bc3e3822f02461874110856900f60954060881b0f0a15b4077c10f104101ee3e881eb0f8e08bc730826501120cec090804f032e01ea01cc7d103d600f413287c7045e)) (q (ReplayFast.packedGroup 6 0x74e1048205095212c408d811f1c5e034c0e68445007602e402b889d15f60874304845305f6005c0f384cb09be074c5444209840e2ca40068a7081a7073406940b9840a046c08f8e2f095212c4567804b003e01d40c280b880eb12a408f8119097601d2103c11b023e38d4102c635040a003c0068a62840b0b8c16e82e705aa2a640058a6e8403136c25b82e305ce158c4308506806f2bec1ee811f02360d040df88e1006e21ba077c50d0229031e57d81390c1a031a064c3dd0219031e07880c701de03220efc3bb0c11075e562842b15b5006e212801a81e72bec0798b7103962e22079cafb021203cc2138b76839710ac08441c7895212c42ea418187be06fa064c0f1019204ea0a2c35d0219034601d84a90232046c25880d1088d04d6288833e8037006c19e4131841e0eb205cc03b0892046408d80d08147047c08d82dd05ce38bc0d04083803e0b9c16a88fa803f004c57d82010a761adc54181d7003e0c94100853b05de046400884b709520b8c08d82e70302071c05181df026a2ccc00681cb07ea04c458b80830296000405c80bf11e9020e08f81191ba6184c0a2835d0105072e0e583dd0cb6240a0e5c11f023a072a09ac53b040a047c08e891309ae397c09a83cb12060f740e5c8570042223209ac53b096e12a42588134814714ec10284b70952047c08d84bb0962008c01281071c6a244c07b84d71cbe0d6c051813587ea0ec42c081ca8147047c08e883507ba1c8c481401f840214ec1028a8300220b8c16e84b105ce081c0c08209014609bc284801f041a041c2e885a90b82160c36a8135056d083608c811d1115007e08f811d10ce225c00f8964841314ec25b84a905ba12c41fa81f70b0e161413783ad1c1617042ad85a8840f080429d86b6840b12dc25d86b70665080600882e305aa08ac0fec54303f309bc0f941f784de03ea0f6cadd07c22c8a0ebc1d71505030e17980c283af2ba40088b410c8a09bc723803b034600040f6843b16ae0bcc0eb8671028a1ad40b1815f16d22d6c3b08b2c83af08e40eb41ed807607a625484b1039a11120f0c50f0b65049e0b0812683bf047c08d811d1072008443b41d78c6a2cb20eac26f0075074e08f811b001600345588e35167d041e0e98107168d071e5a081c714e1074e0af8163166506fe17981be83a3376c08941bf837e0eba0dec2ef0379073608d811d079602620e5c3c90df5072626e8070838f0c945a341c584ae11ea0d8c00d02be06c409541c3865a39ba0e0c00b021d06fe00486ce837b002423940a382320474051888f1106029c44b40a3837a2734051890a837b02940508926803b0f741f08b8480371ae409d4019823e047400d88550032222200dc11f023a007400d883283770c7c387812e836f2d0c5a284271615020608f81190c760202069c4a90232046c25880d301a209cc22141b585e60bc45b841b385de0bc45a941b1821e199a002c00505ed018e0028062835b00143184061800a0182061c005018506ae00283088353001437641a7800a166a0cfc005066d066e00283d2833300146ef40fd800a03f20cac0050ab1064e002837c830f00141634177800a10020b5c00508050156002805482d3001430c4167800a0a7a0adc0050c3d0566002859082ab00141524151800a22620a5c0050bc104f6002860a827700143084139800a13da09bc0050d1904be0028df4824700143144121800a375a08ac0050985044e0028e28821f001430d4009800a0022086c0050e6501f6002807c821700147004109800a15da083c16502c62ca2081c0050be903ce00284f081df108412b803a80eb01d4009837681d30f441ea80e281cb14fc0f740d9899e141a06bc2290932113206ac48502f5033e2708494819b0be42d4842f08ce00f2062c5a50bbe122c0bd40ad882a106c1da40978a7e372c0748413093502561ca83110665023612f82b680ef01dc67985d91ad501de0398d7f085633d2039c427084a33ea035c1e3012a00f2031c2f30c35016e121850908ee391a029c225040607ba024c097013a11a40764039805e16da002c33b0072150c1378053000a391c46b81b6800b014c01c8005084209bc2a185c70676012402d81ed057e062c42e818c80b700e4723804900720014210826f0a86171c19d82c300ed0126024803905a20b8447d404980a600e42a1826f067601240d981af009e088c0f940538072150c002842104de01ec2e240499c8e00e201fc03f19ca33742128cda807f34f421584291a6900e601c8049007e00140908d4d19c210ac69c4039807200440028421069200e404480630e2e138c27084dd0992016c4928049007e0dfc251849100a600e40ac806280a707bc029806a80c700e40088039000a10841a4892500c60014210805b007202241a38349009200fc19d84a109461244247837500e60974056804f035e19fc0ad81e31c9e0232056c0e9044601ac1278255011b025c1aa80ec80d710840bd812100d501ce01c8089067606340c5815503d6080c022405b800a10841a48489009200e40448073011a07a4008810b0a7e0e0419d834700b600fc09083f7082601ae06280ad085232c46a0806b18d903160908d4f19ca32d4639806b81e201aa046c039000a10841a48489124a08d4031408984ca39aa039c33b000a10841a3805b0692122401c8073011a) (q (ReplayFast.packedGroup 6 0x159212ac36f0689094e2678210849315140e3424789a60f241814241860608fe26383b4847b0d4407441458a22051211dc63f0e2108de35786bd058908ce2a181e484630bcc0a542118912047a071c0e305ea10dc1a341f18a1a04bc393847a83cb09bc0dac1f1036a07ca0f1c53d076e0ed421683e7007d02d629c84d30aca05f404e8255016906d612181b5031907760f181e50dfd02160ee808483cf084410981e6845f0c04181839301d108b60c8812c845713fc6db4225908e026206dc0db0131088e20a809883b30764042422181ce013210fc4830bae0bfc1828395098e0de410dc3b5085a013a01ac17b006a00f2022c1f111ae011210ac5431d52016c198420d853a027a104c411012901ee03d82f8840f0f1418284c70ddd081617e84c7076d080e135803a84030e6c01f41ef884a05420f6c54f0b7107a61e1803e83cf05fc01d8269018d077e18a83950665075e1a28047068d074617781d10e0902b61e1841f015a131c181411b8792046a0eac02b0aa1074e2dd812e839b35840b28d26838f0f2c000406b887e3aa40358270836f1b04198826d0286080c0dac18b057601120d9c4c9076906161c98179865e0c02028c4cf06020d5c028414d85b2092c0244145884a056209cc03106c604d2000c3b50002189208fc0010c2903a600080e8806b000401a411d8002118208dc0010b45016e000805a8233000431541078002189a079c0010715038e00083ce81a7000443940d1800219aa063c001104902fe00082e8817b00042f840b980020aca054c0010cfd029e00087ec814b000433940a380021fc2050c0010f75026e00087fe81070004120407580021ed2022c0010089014600082ec809f0004172404780020b5a01fc00101c500ee000804e803f000401b801f0c7100de1a88344803f18ac1a4401d85de029200cc4d301350006322801915f612dc25484b1007e01d41fd801f000211240bd801d16d22c345a9807716ae00cc0c0401d963a12a4258801f0002112401f84b700ea0fec01d817b15f6007408c811d006e226c49d80a10412278201bc00100ea06cc25484b1003e112401f84b707f60b5401d817b04ae00640798afb003a0b8c08c811b023a075c008822b006e05344614037800201d40d984a90962007c224803f096e0fec16a803b02f6095c00c80f303ae047c08c8011036e0b8c1158afb003a047405f80bd010624344428849004208745444001839a00fc08d811f1c5e0004558807516d22c8c00f8bab096e12a41fd80190962111c5c281c7069210a401b40018002011c03a80c6808f2c7403a811b023e38bc0008a9f005600640878075003e00045b680ef16bd000657d8b1d00320f84000810d06ba007c2548349039a011a000c11b023e38bc00f803f096e12a403a83fb000200ac069817b1545007e01f80750032047c08d80a31c5e014400f8b0d03da029c0a28528814f028c01f801f00ea2c340f682ef0236047c717805100322c4c052c0090a39007e00f811b023e028c7178051007e12dc254807507f6029405380a90172031e17981cd16ad02e601f84b7095201d41fd80a30236047c7178051014a029c0548afb0032066c36781cd16ae0f7c0ef83aa81532bec07885ab00320bbc1f080c7029604340de81a71cfa0d7410d83490842042413d8119023e212408e88850042102c57d80a90c8e1a5c12d40a795f60294078811b023e028c717803f096e12a403a83fb02322da455881cd003a212403c8a88814b2bec08d811f014638bc028803f00ea00645618ad705de0f84004810d06ba14a428e8ac6814707a40ea408380322bec00e81bc81030c8472a834480eb18d401f84b709520b8c17382d5039a0fdc00a822b02f20204041807515f5020625484b707ee0b8c17382d5045605e404080838106133c26d832d0402141c29c81c30aae07ba041c10714f629bc0b08a7081032bec08c811d05bd01d603a80a7014a395a03acafb0232047444680a111e501c626d8070807f073401f4051803e198a01fc03f00a201d4041853f0d6e12dc17184e10452216c03784d70146169c2c580af031501d60ea803e80a300fc25484b1088a075201fc0510daa073406884df007e2c72025c1d1061d00fe25484b1088e047c08d8081006600ac05c803f1c5e034c54f403f84ae00fc03a8aa1030a012a069cafb07ba047c08d8e2f06922acc1ae84291c2d02e6171811f02360b7417382d516e238bc390408180322d8c17781391bfa2dfc57d83dd11b62e9a028c1cd00a2046c08e81c705f60262028c1cd036a12a425884490076133c25b82e309a6169c262853f05ba0b9c16a805100261344104858e80a312a425884490076095c00c803f021e002439486bf01022c3c5928b1316360144287842506790206269801901e62b6c5658ad303ae11ea01fc1b5003200fc0798033158900fe5878031156d006600c82070236047c1028e2f095212ec32280b900760044137804b159e061400a83790102073401f800d03cd02e6102811b023e38bc0f44019840a012c05c811b023e38bc25484b1039a034c222803b030a079c25484b10236047c1028e2f01a60734222803b0412081c17182e702f2074c00c420983c6114a0f3c4a90962046c08f82051c5e111401d825715f6046453f8a7514ee29b428780f1084e2404425805f0c2d) (ReplayFast.packedGroup 6 0x139c038853f0512127424483f5088e0d1c1aa81b504ba03b411140a7991e01e460340a58a8a06d4122825d04ca02940534089811200ea042c09502ae021405e803c810b021404a801102da090e267824884130bc41778574810b02541e5808482030bc40388c0517fa172c601856104862fea042c095010a0fac1f28101065a08241948317007e092c04cc46d0131092e0428101065a02541f583e5065200fc18b8209060a131c1db822d88c60262080c101010908366d18d9b0b96367a080c9131cde022e00a816c810b055c17882ef011630e463d8d6f00e235dc04a8bf1010a01e408087690b96046c6b94101812a01c408d810105d6131c2358304840301e43b4415787960252080c2f105de35bc6bb8d730b961da422883b68117025403882f105de055c1f783ed07ce35dc6b78c7b040235cc2e583cb013a12b4175808a813b00fc11688b70555022e40682d1065e08240458101100e1da404e805f04fe1f0a100c4d307921bac11682010605055e04a8157041a092c15042ab878a0aba150c3e507d60f2c1e382d1007d092e0ab8319041b025403882f105de35dc6b78d751ada08342088333095a0d5c37585611ae60bac125420d841a0252145c2ef05e235b46ba8d6f00e235dc2b08d730b96165c416845105d6119c2358204841b0bbc1788d6d1aea35bc0388d77079605f410685611ae6092e2e582438b2e20b20abc095099e08b43748157065e00fc24083cb007908b61e2869e819700843b5407180e20bcc17880cb1b25047608e88230fc613b43d2411d823a1e6c27487a0823b13bc27587e080e315041868070813b027402e87650a921da204ec78d0a921e42049c3290605023e12786a680e3038c1f7807110f6023c73440718126150407183eb07de08b408e85c100e2038c1f283d90126032c1f783b1017a15841f5803f06520b441218e4f087e027419482d10a820a2c07680da84870bc417082d90a5a068415d82a10486092c00a82cd198636841558d55043a1ea2166c2f105fa0c3c69d8d23195e0b345f3430f861e06446d38d57080a3312187cc1f189a101461942fd8f6e1ee4275879685770bc46d442a185e20aec15082ab0b2e369c69d819118990aae6cd8d3703223112150c80b0f92153c416411d8126150407183eb07de08b41f2803f01c60ec4194820c8197038c04980cb023a15041f583ef087608b637d808f0dcd047607180cb00260a8401b823b0126047411682f31b6a36cc2cb8dae8543038c065811d05e600dc150803f09121234220878d191e332c0788d0485430bcc07180370126032c08e822d047636d41ec8411081e244c1798db31b5e332c69f8405002a357211dc3f1054108b626d832d099e0aaa08ec037082600fc240811c81970d4c206409f8196027a098c2ef05e635f2083c0bf0605038e07182f305de03cc6be40e385de0bc46b8409585e20bcc6c9409382620bc417982ef061e35ac26980e305e20bbc179830f1ad605f4083817d0a6a0c3c17882ef05e635ac0378c3b045a08ec1f98093012a0d12116c2ef05e6134c6bd8003097e1044209840f05fa157c12c8913069617240fa822d1a590c7e17882f30692364a13bc35304ed0c3e037831702f90c3621786ee847712042448342816302c417e40ab815608ec2b9415582aa1a8c0e8430989ae071a126c3dd0add026604f824d01310aa621982a885f30a741a442cd82c60ff2126c24d059905be0b7817100750bde27d86a310a50bb61ed865c85d3143c62441e183c216242d942e7808a08cc223421b898e0b9c1bb82e504360eda173c4c70e750b962038417007d06be0d7825d00750b8e0fa821701810b7e288813685bb10cc21681e90c0d019e03386a0841f0bc4018810e819b03c4301408d819a0a5c04640b5841e02d216bc3db05ab09cc36688da85a70f6c28e4045898e12e402242d186ae0bfa165c41505390916122824b01810b1e20883f4858700bc11c42c1880e105c1ba803e857f15342b942bb85760afc4cd854f13490afe2a6854b13390aee4c8898f0a922632159c0f111e90ac62868dbe855f0d6417f42ad8cd20e32155c5e90a01036e06d809e855310b401f4253891219220e6c165001a04aa0d6c2ef0359049609281cc83df14440f741cb85e2072a04bc229012d070617781c0830b061412942a7806615fa05ac3d701690a9621e8034830b133c0c241e1866a07820c9c2f10325061e1788186828f163c245858a81170e8404540259bb60c346e98e7d015600940a3401b85e614341a7802d00350a8e1b18da48447103c11142a187d200fa14fc39b02f90a7622f8481007d06a617981a8853732fc664836318bd09d63698272814710d401f40a180ea0d441a980a301420d22099c0c10a8a05ec30382750b261364099429589020fec255844880b707dc02d83ac808b09b40a180450315036e06d83b4851314fc0db428784da07aa142c4db065a133c280841903850a0e1b8836d01d208bc041830485030bbc0b4427f85821b22106c17d05fe11ac37c820d0bb509f62fd8e82839b09ec0e68bee84f7057c0b08c0884f3129425983f484ef0d4401f40e391ba17e4702839501c509d607d80af0b19012e179804a84e70bbc08a403786da00da138c58f0b160ae42ce426b899e071a134c3b9076e097e1f5825b878a00fa12cc4c50992)))) (q (q (ReplayFast.packedGroup 6 0x1392042c003068e10b4041c345009f01c41e5804f05fd00fe17f8305072a086a011c07100460f2c1f582ff060a0ca41888317098e09a4116803e80e30f2c11f830480bf075c180405d885a081a011c3c306560bfa010c4d70969001e26b864a8007008417882f31b26021c001800707360cb4055805c800f008c00180a700420bc404c808507de02841ab839d073e001c0388c871896158402f407189a60f24049405f9b3e300403c812c8047000c043802300ba0262011c08500450176071839b05ea0cac05183b28047151c001802105e201c41f780a100460e6c1ce80070ac2047410640238a8e000c01083ef014212b41cd839d073e0bac3f280070ed2008c080400380420bc4177805d079a35cc02f8071010a04c46b78d770b96151401e84af05ea0bac001881f100e0e0c1ce847501b2209a02fc17b00bb008417880a705de31ec043845f0bae10d421f8d77020e35cc05f8083073e35bc22885cb100e1da402f805d0f86115c3c840bf85e20084177810708be02fc0658002820f134c0ff83c9020d021e0438117010e02661e58240810f008417880a705de026463d8071026235bc6bb8087000612b4252839f08920f341758d730b961da4403805d0c0a1e42043c02105de026417880711aee35bc67980a718f60e6c20880bf17e20f346b985cb02320d642358c39010e080208cc2ef05e201c46bb8d6f1ae6172c01f82eb091a1e440788cba813304a408c839b013104660538021025218141f7808500e20bc400184ad073a001c123856105d604746408cfd1986083408c4131814e00841c98253000504a6010812902f60f2c22f84831d2904a608b83cb03b5045e17a8606814f008417882f305de029c0098d6a8223132412c81850abd038e22f815681970e7c0718bf0814f004c38a82f10196029c01082ef17e20e6c0888545095e0a7c071c2ef05e201c46bb80851ade35cc17585cb022d029e2a284af014e020a065c0cb0026038c2528545095e008422486ba822f1da43f2802380461e9a088c39f01971c54053c003079602fc01e408382f6181c21a81e8810315140da402182520d541a881310042004c1a4808701020f4413b848708720bcc6278c8f1a0a332c053817c81030f0c15440218262032c0948083094611c41a882f30c7214ac1aa8349036612142438437052206940098205042204442b484df010214cc0108c8d1926172c64840218bf6082408b87570eaa1d8c3a4845507fe0e1401041178bf60bcc1778117030620043fb839108aa0ffc1f1411185e60444647421185e61da40538c4e8223082408887f703061d5a088c20908aa0ffc0884183822e01743bf878908aa0ffc0c142098eb61fec02e8782822304444008755022e0822088c2110ec61d2408881828423045c02e878904130bcc6da81830ff615c42b587cd109a200a0c1c5fb070a060a102c831101e205c404882b0f2a1dac2fe83ff08aa0e4401041db86421314181408384ee020c19084c5107d06ce219808303660c820c2c29706c104c6065812902620c9c1a9835106aa05ec1e582a9015a08920c1c47d041104a606582f305de0d04094817b1af905f6078874882af11941d9412d8ec61d44274876482530dcc1b883410726032c1aa808304ee0054094812d122639bc1798daf02da021c1798c071aba313c647807902c61d2a096c371047904a61e183b2823303c43c840d985e20bbc3d388070fca0d9c71885cc81970d441a98003009e02fc1a440ab8006104419980a18006026617a8411062e0c4405083eb013200fa050c003062202fc18f402182220822001c08505e20bcc001840f08ca00fc01080cb06aa028412f80150476363c6a98d9719820874295811d109a1f4c3e584ed0f31028617882f305de35ac12383ed051500860018465081e00fc24582fb042204641a5808500e20f64094825f002a136c003823b01b2148c3808595003e0bc417984bf1b3236446a98bf91b2e330410e80ab0ae60084050870b0b5e142a094c00305e20bcc17780cb06aa0f2c6b540cb8006119417d821102320d241ad40039cde000c065891108b202541db84c7023d032e06580150006244c03882f105e60f641ac83030476131c2698129076e34d46c78d531b2e3654660850507f904a6240844307ca0a72065c00305e20bcc1778d6b0606131c26983b705160f9c14e400380060d541a980cb069210f41658224819739bc00182f908260214179852b023a36ba001c91305e60bbc065812d00060c746964003891209dc209815706aa0d2c042817d063a0bcc1778003097e30ec6bc8191023a148c0ed81290f5613bc3dc417d8826021417982ef03060c6c6be415785e60bbc18e8d7a825b05f417880cb05de0bcc6b5831b1b2201c46cc89131a6a12240428d950b9604b401f82eb0826060c3d387e5105a13bc6c7412d86960bc41798003097e11b41ac8c43032217ac09640cb8912055c06584ae82af122401f83e507ce055c0c2830309a60a2a0abc48906820edc065c4c7045d0296207825a810b029404240bd9b1a36142e58d8880431d7c01087de8143032c3f3408b87ca0fac13b808b07d60f9413b836d0622097c1548204811700dc1548342810b021405e80a1006e179c04583450692005414e828502d9022e05e8085050602f404280a1099e022a05ec08507f2) (q (ReplayFast.packedGroup 6 0xac00440eb868e013424180eb088d08460568408814b0cbc0524131860e09ac0514065801601e40328130841b138405340a3841a028a0efc1df05fd083611985128413095c2108182840f045436683dd077e012a102c289186102c61e5803500ba087c21988dd068a089405682768147028c0588d31046635346708cb307ba0b52100c34700be013424180eb05cd028e69380b11a8a34c41448d4b036e14e46a486f5014502c61008d38807f0d541e5803f11b9024e1e484d30162024a100cd3f0466046c6a68d491a8e172c09087270102213c01a41f9864a06f20fbc03300c507c62888146827304e402941e99b3214346c841e58a2236da0f1c5791ac507766b1850d1ad1076e0158116820b002c002408b8ea6041415e8592806f0ba46234023804600dc04582dd02f5008e02d81c70045075e0c18d1a81ab170c06a836883a7181422d86da83a3005469341cd8a1e14446e241c78a8a06da06bc4dd01ad04462628110829b09440a640b186a202c202ec35300b9070e28882a682a3056c35581508327064c35581868377143c6c2410b82160bb20d9c50f1b6106c611b8114835f143c6bd41a9801606b2097c62d025d069e617800b17d10696015802f182d066e13981858d9a1abc1ed83c0802f050400b409f87760e9c04f413b832204ea0acc10f0ccd032e17f84210195007e26781c30506007a0abc35511ba38142fc82550581011e1aa88dd068e133c0238300819f003c61f40a9801a301a034c0df00a633fc06780691a0a055c0898ddb027233b42708d1707b602a209ccced09c633da09bc00f01cb043c28f40df80a6132426281c6819f01cc68740a98d422f72039c05309ba33b4034cce119fe055c0a38bdc80a7014c0088069046633fc2e9811500e6319a053c2290a7e03940f98185049e09940d780a9019d01a60cd80690466029c67f406980a601a40088233002a14f467f85d3022a1abc67b8c6700620d8c32e80df02b1029e67280a719b904062678533020101ce018813717b901a60cd823300a633fc0d2801100d233e468f8ca71a1204e463440698ba601a4650807319e90696119812880d3174c68c8d05194a01a463340d986c600c406c419b802a014a080c59f020104ce1ee813281b303640ac416182c20eba039c0730351066636b827282fb0f7c4354175801a045a0b4c59702ca13ca033c0670d3104e61ee813882c337f40904153831e040a06bc22901ae03ec0c282650b4200ec0d78175019d04760188116811b02341d681dd03ed036621086ba80a7014c6764099801e0012034c4250499014e04c853f00d2066467f8ce102a602d40b085d30226374c06c8be3023a109410b805303e605a43ea416182c2066c0be8bda8337003419c415399fe2f6429f8d0d0a1e054a0bec50f02f902fe29e83cb0d760ed406d83ed017d055e2878d128217376c08940698332026467f853f19c2066c0ab8d011a0e05840858d0b0ba604840348d030e4e085c2e5805303e61f5412b844e82af33fc04c853f00b6174c0cc815701b22f720cdc4d30da9029e66c8cdf01de1b34053886a8333133c36a8098830b14fc13881f282d3095c2f281688037003c00d400380060b0a0c1c00303e105a600181d281df000c077400580060012084c0030211018600180608297000c0d3413d8006066a09dc003033101560018054826f000c11c41318006052a097c003027904b6001813a8247000c09b4121800604ba08fc003024504660018120822b000c08a41138006044a087c003021d002600180088207000c0814117800605a2085c53b03c9026604c8cec81970eec0ad409999fe08cc04c8d1f0a22338c05a8d1b021634440948d09084a2f8400181370cd221a439281cd022e07d410b80ca821733fc1218d0917c2000c212851102be003409b812f022e19a43938217025607d4065c1eb04ae042c2dc409999c2026467f82330196000c5f182df1c4604c2065cce1013208cc08c80b502da000c006815f074a037467f80cb0a220b7c21281170cd2085c096812a8133000c08c8ce1046633fc05a811f01322f8c2888425025e37f45ea83db04ea1acc1d4411f800602645f18511025e37f40e18bc707761cc204cc00301960b7c3348098819700340af8d1d019632a208cc00319c208cc08c8cff023e04a60118545079604a435d40238a8a008c1e586bb095e181c1f584488233060c67f8511048604620c1c4cf0492342a0b1c16300d105f6034821703f9055e0a98bd882ab000c0d84153800604dc334815f001a045c449812a828f000c21841338b7e09ca098cbd902c21cb45e3412d83ea07ac12b81d30ada15c44c0856112e904a614a8606823f3404685816105be388c3968ca2823b054c5ec411999460874034815f17ad045e0af8068820f0c940e8410189c2163c0a38279058e047a071c3db02a90366001815f026e01a43348217039a07d407240cb87be087439685210ce219bc366870f057e1cc2034c00300d102be0bd80fb015e04ca05fc463089102ae26b8248814f0f7464f40a380060f6c0dd40a1992a36741b18d80812b0e541724085845214fc0fc4003810a0bc41778d71012a000c0114095810a025204cce23071d021604282ef05e635f400183450132000c18a82fe8133000c1a2837106da03a2049c53d03c610cc1db40878572) (ReplayFast.packedGroup 6 0x9469840098a2204ca001c003004a04a2001c003038e0022001c019004e00340018bc0804f000c19a800903ca037a00cc00300ce3212001c0090006009c2a2801900b6331c23c80d880330024001802701e600d4040805119aa33441048cce800700240018229015e0fb411480fb089a021406b80870032025a001c009038e002401180390292000c013887f00d203c403780d5007e0f64303817b0842018c0068dc718060d8c0e68617126e095c2d880f50aba24d2031c13d0d7e371c0a78daa807f03c401180fd001a371c6018363085624bc14a893080730024152800900720f640bd8421000603cc01380090102095c01f81091a3e01c468a403f8046003c006803f177100e6004800301e6002401a80810842095c01c8d150212003460740398012020412b80350842009c011806b00e200e408480630c6e0034394847b023606ba038c05103ad01ae011816500c6347a001c0270012008c1f08003066a0d8c32e81490d5a190403580d5038e0f84011887f00d203c42938937125e085c2b68295018224cc01e8557011d01ae011814907c201ac13381d300d203140788527126e24bc10b856d018224cc2bd86d1011d000e004806700de071c0f0802700d209cc0018bfe80df046c046406780120a9400480230161018e007813b05c6052a013c0670012071c0048063004e0cd406f80231b1a04340e5817704ae1afc07d81c3042e0d2c0a583d900e1009e0138067819a0022031c05b0011009e00480231ae215140118035010206dc2108257004e0424007800d007e2eca013c02319ed00260318009015200345e080730466009c0f0800d182200340858bfe804f08cc006800f060e0164075819b177100260048063004e323c05f807300ce011403781b1198101be02280bf022a01bc35786bd058a365a037c3e10332364a033cd05017e16f408b40278012018c183823301d608ac03380271832076c632406784da23f40a1894708fe098414c82871d1e1a72013c30701d604441158116801301cc03180270012019c64d84dd00de078408e8daa80cf018c013800909ba01bc26781e101c5002626e806f060e03ac004806718be108c103406780ce081c08b80291841019e18381bb005206b2004c079060e03ac004402780c601dc03380a11936304405d8115022e083c0138da08143018c0508313192a041c5e040a187b6029c017806903c201140714067842a01a403380a1005e00cc64440a1860e05e41ee80c9032a03f405083251785019e1ed80bd005e00cc2848bc100ce320205ec3db014e2f040fc8c94814f059c0de81d517fd01de0318307046603ac03b8c9b060e304405381170052009c0ac40a7860e05ac0dd40798846066a004c2d3030a0024014813504e501de169819b0012108c014813480c7018c00a810c80e708a427081fd014d018e031801518f901be03781f680c7005403c8063026204746b5406380f2018c00a8233017a14fc11486c100e600bc6c681ff045214fc3608077099e0404004819303e61cac6b981c51add02f66c68d8b1ae200c42128181197901e603180790a7e072203cc0151afa018c119801509ba1334075807b07f2362c65e80bd17e630fc6c283df00f2064443881d9133d018e00a8d7d002a08cc0658d8d1ae207fc08a803100c507fe2888d708197005411980eb019613f408b8123005e00a43348c3d184e2ecc2fb869881972fdc62080cb1b0507de2a1826f03fa1bfc1138777052e0ada027c35511ba0f1c02741e983ee04520f2c033083a045a0d6c009035900761ee801c83ab0c946ce416b82d636f2013c1150d5e18bc01341bb82ca14340758c5482cb03ac62c415981d6314209ac15918a5016609a8c0c804f0594192802700b20c2a000c4cf000106ce0c88054827700a409d4169864a05a2028c0f300a105ae192816a835f2edc1aa88dd0796087c1a34067831e019a0d6c51d07ba334a0a7c363029d06962868d1281fb03f4358865d1b5505e61838ccd17a60a6c0d640eb86aa03ac47b80b081d70d5446e822106aa03ac46e40cb8196361a0b5c165025f00a409740cb801a00a40c880ca82b3143462b41358a1a304a097c079025d04c60d78d6a8253005469841118052154a086c00d17e503360118cbc8197056434c40bf8366364a05dcdab0a1e3702052c1bb1ae102760f281e88127346466a816b1b590246069894680fb0c540654025846600942a28307012231bc12486bb008a351c21080b100fa34e2048c093004a024404e83350175024e0528093066a00941248045017702fc094409381260092052c307041a029469c801118de00c41b180bb021902960128545060e00440db80b0813b009400880938a8a04c2048c02517d2002c61780e7079637cc10884bc80a3024c04840018a7a00041e1805109ea10d404e835702f101461f680a500a1024618384d3079214dc1e681ff00ba132c21983fb08260442025c1a503aa308a012cd3f009634e465983dd004a31bc1b18031026a35340fe8215042e0334670402587ba08cc6a68be910d61b1c6ed86a11a8a133c01280911a9500961ee886b0d8e0044693821d0049012e69f8cb30466012a116c1b9128d088e0a1894711f9012e111835d0a26012a111c3dd06921084289816083730b3c16d81b905190196014806481f3060c07c80548437))) (q (ReplayFast.packedGroup 6 0x2d46b2801f046635a42e58d510016074400a8d59003a109465c801b002631dc0008bb1007204e406e80f1000e01ec00c401f9aa200546ac801318ee00c4005805d03a100760008d5c80173544010801318ee00546ac8031186e002c5f7401984ae2504021818c8003008c6a8800102363592000c0011ace151401180ab004a01442f98bef02d209ac6b040018a8a008c0558025009a198401e80151ab2007461b8bef001a05dc6768331000207d400c401d804602ac01280151ab200b40078048802b005401a804f002b00746ae801f002a0044023401f804e007c01b8c07189e00f4319807501360d2c0c780110082323a00fc4d7004d007600e8029004d00761198d69007600141d280b51aca00bc022801d04ae09b4675802b184a06440c182c90065007611981b50316063426381cf003a068401c801e803b0b3c16c8293003901161198d69085200bc05a8d65007600140228257005608cc6b4803d0306015c61a4045846635a421480b700760e940da818b031a131c0e7801f03420154149829911fd00be11980b51aca35a401d80050026011463b81b919da00bc12b81b5031606342638090805f10a4017818300bb016c5f64045808a23f40a1801301a608b2002c00500260092015c8dd06aa0d1c24183a50056101c04a82e70bf100ae11988dd06aa0d1c2418e0505fe133c02282e70b3212ac033802a806b017401a83cb054a10cc11280ad04ee020a02fc0c7004d007e7028355080e007a02bc00f043500fe1ee842900bd005600a8057007d006600c8125025500e6073826d00fe20bc243818d00da115a003c0070071018600381e880bf001c0b0405b800e05d202cc007033d0156003815a80a7001c030403d800e048a012c0251a41000e26b80028017002c01e4051800e044a026c007023d012e0038114808f011c05580028093001c1404047801231da01ec007022d00de25a8026800f08cc00481dd004e001c02384d700ea026c25a834b031e04d40818011084500a60bf80e10e9e0222003c00903c6001c008844a800f012c00380bf03c215041848048800f00f4003802900a202940268052800f013402480470016001c01b4053832a331a014c04d00920784017802919fe02cc01b404b807a013402480470646001c07b838700c600da01ec051014a012400481e302fe01340f0804702ba05c40b9803d0f7a00dc0ea804a80a3002400a81e2809b0784024804d00a206240c586f1056a05bc1c34051809201342878047033a314c0298235031a10740d1801500a20292029c049009a143c0ce8c53005a011c05c80111b72005420e80a5054606a2026c00903c50126004802703c5011e02c8049004e01243a7817f008d01260048bee808f031c01ec263040500ce6778ceb00aa33c2015c34710a20d1200fc497068d007674981ea802f01242f68e52801308cc00483cb007a09242a28607008a120406d846308920204027825d01d9002601d8009045600cc02d4009816a002402d80170056004c00f806f00e2011c1a580530852013400e84fc809b051c091811902b62fcc3348725040e01ac5e74047868e0d1412a807906ea0b9c07484ab03bd007e1aa88dd068e055c0268375003d00ae004801700b605040dc802b0446011c02f834b00a610a403484230a1a04d401781371b7101a60a38115024604640ad86690e4a01ac039405f868e0d1402f848305ce12ac1ea81de808f34640238423026a00bc00780e5056236ea023c1470246302c0238bba80570d5410088dc803f118c17340178012016c267801f11f2005c0ab806f00e201dc03c834b00a601a400ec50d026a333c007802b003901e61a3834506ea03fa03bc0cf09fa051c08a8bf517aa030c5e640719b1a346466a820707ba04d428e800f03f501be0a1822300da0982034c429028e0b5c60780f91829014e02981a5028d014e5ef8bdb03662eba023c00f05590026004805b00e22ffa004c05b00120274019c147180d0026019805b0026011c0298bf300122f42029c511028e016a023cc131b1a003403780928067016c019804703e22f02023c05b006607c45e88031084a14440a0812102a237f426284c7099e01140be816d182209ec06e80470566014a019c0330626051c5e24033982600c40af800d19aa08c40aa8dd303ea1cb46e3853f00660cc4034407183c2051a035ce231166068c156807100d501ce5da8099177d01c60c4818d031e095c0f681268067109c019800d02aa061c09681bf03ea39c47488257013d01be0a1826d0346062c0c7862080d7003c0068bb680cf004c199405b8076016a032c02d038100ee26b8213041604fc0cb80d11cda38440a6803b04ca127c0f5406182260184090405b80b60062030cdfd1bb60bda02dc0130009000601180008097002c09740278022000a002cc6f004e34fc0018d27016a08cc00240478c0a022a002cd4d1a92001400c85110062051409081ef06ca0d7c6fe872706962ce465986f317d205f46a28d470356058c2e5834d077a086413e85b4800b34e40238513000a0d5446e807d068d00162898123022a016c0d38117000a0184102804a808f009400180a3008e30b40148047185a01940058be480cb34cc08780ef1a5d018e1a5815280b7306c0828bc880a30d8c032403f854a02c201cc0f11c920422013c0230033) (q (ReplayFast.packedGroup 2 0x40038e53002e0a3c02f4007841600160138001803a001c00284d70002014c65c4007800e0034007800b00722ec2005c007001a000467682331ad200fc5e54007802a3564003800b009601846768001002a356403280391839002e5e58007802a356402c8001802a35646a8800b03a2004c63b803100b6) (ReplayFast.packedGroup 1 0x48005004200040088001000a001c0f380030001001e0008005000e002c0b88e6c8017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21954 : (runProg 6 (evenMask 217) (s21954,get4 s21954 0) p21954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h55 h57 h68 h69 h73 h74 h75 h85 h89 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have good : Claims4 f s21954 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u89 Z1335 89),Z5743,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2248 48),(R Z6860 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z378,Z4926,Z378,Z378⟩,⟨(R u32 Z1531 32),(R (R Z6012 u68 68) u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2428 112),Z7146,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3536⟩,⟨⟨Z743,Z5230,Z743,Z743⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),(R Z6286 u75 75),(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨Z2675,Z7468,Z2675,Z2675⟩,Z3828⟩,⟨⟨(R Z1040 u68 68),Z5409,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z2029 u119 119),(R (R Z6640 u55 55) u119 119),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3042,(R (R Z7783 u55 55) u119 119),Z3042,Z3042⟩,Z4229⟩⟩,⟨⟨⟨Z159,Z4705,Z159,Z159⟩,⟨(R Z1382 u25 25),Z5785,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2295,(R Z6930 u75 75),Z2295,Z2295⟩,Z3331⟩,⟨⟨Z518,Z5060,Z518,Z518⟩,⟨(R u32 Z1574 32),Z6070,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2472 112),(R Z7298 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5265,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1812 u97 97),Z6340,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2759 u50 50),Z7492,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3866⟩,⟨⟨(R Z1147 u118 118),Z5501,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2074 112),(R Z6686 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3087,Z7806,Z3087,Z3087⟩,Z4299⟩⟩,⟨⟨⟨Z270,Z4771,Z270,Z270⟩,⟨(R u32 Z1432 32),Z5832,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2341,Z7008,Z2341,Z2341⟩,Z3427⟩,⟨⟨Z628,Z5127,Z628,Z628⟩,⟨(R u96 Z1606 96),Z6119,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u49 Z2501 49),(R Z7370 u75 75),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3680⟩,⟨⟨Z936,Z5305,Z936,Z936⟩,⟨Z1899,Z6414,Z1899,Z1899⟩,⟨(R u113 Z2936 113),Z7550,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3884⟩,⟨⟨(R u32 Z1210 32),Z5585,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2162 u10 10) u34 34),(R (R (R Z6744 u55 55) u68 68) u119 119),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R Z3153 u117 117),(R (R (R Z7844 u55 55) u118 118) u119 119),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4401⟩⟩,⟨⟨⟨Z314,Z4846,Z314,Z314⟩,⟨(R u85 Z1500 85),Z5942,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2377 112),Z7068,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3488⟩,⟨⟨(R Z694 u10 10),Z5178,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1652 96),(R Z6238 u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2616 113),(R (R Z7407 u55 55) u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3762⟩,⟨⟨Z993,Z5368,Z993,Z993⟩,⟨Z1984,(R Z6584 u118 118),Z1984,Z1984⟩,⟨Z2994,(R (R Z7619 u55 55) u119 119),Z2994,Z2994⟩,Z4033⟩,⟨⟨(R u96 Z1247 96),Z5693,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2209,(R Z6791 u68 68),Z2209,Z2209⟩,(R Z3208 u118 118),Z4575⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z4647,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5749,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u48 Z2259 48),(R (R (R Z6870 u55 55) u68 68) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z403,Z4940,Z403,Z403⟩,⟨(R u32 Z1535 32),(R Z6022 u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2432 112),Z7150,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3542⟩,⟨⟨(R Z773 u75 75),Z5247,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R Z1786 u51 51),Z6295,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨Z2679,Z7472,Z2679,Z2679⟩,Z3832⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5415,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2044 48),Z6650,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3046,(R (R Z7791 u55 55) u119 119),Z3046,Z3046⟩,Z4239⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4717,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u89 Z1401 89),Z5807,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2314,Z6939,Z2314,Z2314⟩,Z3339⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5067,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),(R Z6084 u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2476 112),(R Z7306 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3620⟩,⟨⟨(R Z906 u50 50),Z5272,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u98 Z1845 98),Z6350,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2866,Z7499,Z2866,Z2866⟩,Z3871⟩,⟨⟨(R Z1169 u21 21),Z5526,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2105 u9 9),(R (R Z6700 u55 55) u119 119),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3104,(R (R Z7812 u55 55) u119 119),Z3104,Z3104⟩,Z4323⟩⟩,⟨⟨⟨Z293,Z4778,Z293,Z293⟩,⟨(R u96 Z1446 96),Z5854,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2345,(R (R Z7012 u55 55) u119 119),Z2345,Z2345⟩,Z3433⟩,⟨⟨(R Z640 u9 9),Z5141,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1629 32),Z6148,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2512 113),(R Z7375 u75 75),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3701⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5330,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6428,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2958,(R (R Z7561 u55 55) u119 119),Z2958,Z2958⟩,Z3983⟩,⟨⟨(R u32 Z1218 32),Z5649,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u98 Z2170 98),(R (R Z6765 u68 68) u75 75),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3158,Z4459⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4875,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u85 Z1506 85),(R (R Z5966 u68 68) u75 75),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2387 112),Z7080,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3496⟩,⟨⟨(R u74 Z703 74),Z5186,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1656 96),(R Z6258 u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2645,Z7416,Z2645,Z2645⟩,Z3767⟩,⟨⟨Z1011,Z5381,Z1011,Z1011⟩,⟨Z1999,Z6594,Z1999,Z1999⟩,⟨Z2999,(R (R Z7629 u55 55) u119 119),Z2999,Z2999⟩,Z4043⟩,⟨⟨(R u89 Z1293 89),Z5697,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2223,(R (R (R Z6802 u55 55) u68 68) u119 119),Z2223,Z2223⟩,Z3234,Z4597⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4673,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u74 Z1347 74),Z5774,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2273 112),(R (R (R Z6879 u55 55) u68 68) u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3321⟩,⟨⟨(R u74 Z498 74),Z4996,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1549 96),Z6032,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2436 112),Z7155,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3574⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5255,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1796,Z6320,Z1796,Z1796⟩,⟨(R u49 Z2698 49),Z7477,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3857⟩,⟨⟨Z1114,Z5441,Z1114,Z1114⟩,⟨(R u48 Z2050 48),Z6664,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3050,(R Z7798 u118 118),Z3050,Z3050⟩,Z4247⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4731,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1418 32),Z5816,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2329,Z6957,Z2329,Z2329⟩,Z3375⟩,⟨⟨Z590,Z5071,Z590,Z590⟩,⟨(R u32 Z1582 32),Z6094,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2480 112),(R Z7313 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3651⟩,⟨⟨Z922,Z5287,Z922,Z922⟩,⟨(R u98 Z1858 98),Z6374,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R Z2892 u118 118),(R (R Z7535 u55 55) u119 119),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3875⟩,⟨⟨(R u85 Z1177 85),Z5548,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2110,(R Z6718 u68 68),Z2110,Z2110⟩,⟨Z3109,(R (R (R Z7823 u55 55) u118 118) u119 119),Z3109,Z3109⟩,Z4345⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4782,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1456 96),Z5861,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2351 48),Z7025,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3439⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5145,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1644 96),(R (R Z6156 u55 55) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2552 113),(R (R (R Z7392 u55 55) u75 75) u119 119),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3708⟩,⟨⟨(R u67 Z970 67),Z5338,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u98 Z1951 98),Z6442,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2978,(R (R Z7601 u55 55) u119 119),Z2978,Z2978⟩,Z4011⟩,⟨⟨(R u96 Z1232 96),Z5669,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u98 (R u74 Z2177 74) 98),(R (R (R (R Z6775 u55 55) u68 68) u75 75) u119 119),(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,Z3177,Z4493⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4892,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u89 Z1511 89),(R Z5978 u68 68),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2401,Z7093,Z2401,Z2401⟩,Z3505⟩,⟨⟨Z735,Z5198,Z735,Z735⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6268 u75 75),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7422,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3774⟩,⟨⟨Z1017,Z5393,Z1017,Z1017⟩,⟨Z2014,Z6602,Z2014,Z2014⟩,⟨Z3018,(R (R Z7772 u55 55) u119 119),Z3018,Z3018⟩,Z4169⟩,⟨⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5707,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z2232,(R Z6848 u68 68),Z2232,Z2232⟩,(R Z3259 u119 119),Z4613⟩⟩⟩,⟨⟨⟨⟨Z152,Z4693,Z152,Z152⟩,⟨Z1377,Z5778,Z1377,Z1377⟩,⟨(R u112 Z2280 112),Z6894,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3325⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5028,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1559 96),Z6046,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2462 48),(R Z7166 u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3591⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5261,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u67 Z1800 67),Z6328,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨Z2750,(R (R Z7485 u55 55) u119 119),Z2750,Z2750⟩,Z3861⟩,⟨⟨(R u85 Z1124 85),Z5480,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u112 Z2065 112),(R (R (R Z6676 u55 55) u118 118) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3075,Z7802,Z3075,Z3075⟩,Z4267⟩⟩,⟨⟨⟨Z261,Z4752,Z261,Z261⟩,⟨(R u32 Z1425 32),Z5826,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2336,Z7001,Z2336,Z2336⟩,Z3394⟩,⟨⟨Z620,Z5083,Z620,Z620⟩,⟨(R u96 Z1602 96),Z6113,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2484 112),(R (R (R Z7328 u55 55) u75 75) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3665⟩,⟨⟨(R Z931 u81 81),Z5293,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1892,(R (R Z6385 u55 55) u119 119),Z1892,Z1892⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R Z7542 u55 55) u119 119),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,Z3879⟩,⟨⟨(R Z1199 u119 119),Z5573,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6729 u68 68),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z3130 u57 57),(R (R (R Z7833 u55 55) u118 118) u119 119),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4359⟩⟩,⟨⟨⟨Z304,Z4796,Z304,Z304⟩,⟨(R (R Z1487 u21 21) u25 25),Z5870,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u48 Z2362 48),Z7036,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3452⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5152,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1648 96),Z6164,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2603 113),Z7402,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3758⟩,⟨⟨(R u67 Z982 67),Z5357,(R u67 Z982 67),(R u67 Z982 67)⟩,⟨(R u98 Z1968 98),Z6576,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2989,(R (R Z7608 u55 55) u119 119),Z2989,Z2989⟩,Z4025⟩,⟨⟨(R u96 Z1241 96),Z5681,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2189,(R Z6787 u68 68),Z2189,Z2189⟩,Z3184,Z4535⟩⟩,⟨⟨⟨Z354,Z4910,Z354,Z354⟩,⟨(R u32 Z1521 32),(R Z6004 u68 68),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2405 48),Z7106,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3512⟩,⟨⟨Z739,Z5205,Z739,Z739⟩,⟨(R u98 Z1752 98),(R (R Z6276 u75 75) u118 118),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2671,Z7459,Z2671,Z2671⟩,Z3813⟩,⟨⟨(R Z1036 u68 68),Z5405,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z2025,Z6630,Z2025,Z2025⟩,⟨Z3032,Z7776,Z3032,Z3032⟩,Z4205⟩,⟨⟨(R Z1329 u25 25),Z5727,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2239 u75 75),(R Z6856 u68 68),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3264,Z4625⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4639,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5744,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u48 Z2249 48),(R Z6861 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z379,Z4927,Z379,Z379⟩,⟨(R u32 Z1532 32),(R (R (R Z6014 u55 55) u68 68) u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2429 112),(R Z7147 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3538⟩,⟨⟨Z749,Z5233,Z749,Z749⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R Z6288 u75 75),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2676,(R Z7469 u118 118),Z2676,Z2676⟩,Z3829⟩,⟨⟨(R Z1041 u68 68),Z5412,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z2030,Z6644,Z2030,Z2030⟩,⟨Z3043,Z7786,Z3043,Z3043⟩,Z4231⟩⟩,⟨⟨⟨Z160,Z4711,Z160,Z160⟩,⟨(R u89 Z1388 89),Z5786,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2308,Z6932,Z2308,Z2308⟩,Z3333⟩,⟨⟨Z519,Z5061,Z519,Z519⟩,⟨(R u32 Z1575 32),Z6074,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2473 112),(R Z7300 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5266,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,Z6342,Z1818,Z1818⟩,⟨Z2840,Z7493,Z2840,Z2840⟩,Z3868⟩,⟨⟨Z1148,Z5505,Z1148,Z1148⟩,⟨(R u112 Z2076 112),(R (R Z6692 u55 55) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3099,Z7807,Z3099,Z3099⟩,Z4301⟩⟩,⟨⟨⟨Z287,Z4772,Z287,Z287⟩,⟨(R u96 Z1440 96),Z5834,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2342,Z7009,Z2342,Z2342⟩,Z3428⟩,⟨⟨Z633,Z5132,Z633,Z633⟩,⟨(R u96 Z1607 96),Z6134,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z7371 u75 75),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3684⟩,⟨⟨Z941,Z5306,Z941,Z941⟩,⟨(R (R Z1919 u69 69) u97 97),Z6418,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7551,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,Z3885⟩,⟨⟨(R u32 Z1212 32),Z5597,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u98 Z2164 98),(R Z6746 u68 68),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3155 u117 117),(R (R (R Z7845 u55 55) u118 118) u119 119),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4415⟩⟩,⟨⟨⟨Z320,Z4848,Z320,Z320⟩,⟨(R u85 Z1501 85),(R Z5954 u68 68),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2378 112),Z7069,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3489⟩,⟨⟨Z695,Z5183,Z695,Z695⟩,⟨(R u96 Z1653 96),(R Z6239 u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2617 113),Z7409,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3763⟩,⟨⟨Z999,Z5374,Z999,Z999⟩,⟨Z1990,(R (R Z6586 u55 55) u119 119),Z1990,Z1990⟩,⟨Z2995,(R (R (R Z7623 u55 55) u118 118) u119 119),Z2995,Z2995⟩,Z4035⟩,⟨⟨(R u89 Z1281 89),Z5694,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2210,(R Z6792 u68 68),Z2210,Z2210⟩,(R Z3210 u118 118),Z4579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5760,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u48 Z2260 48),(R Z6873 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3317⟩,⟨⟨(R Z404 u68 68),Z4942,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1546 96),(R Z6024 u68 68),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2433 112),Z7151,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3564⟩,⟨⟨Z774,Z5248,Z774,Z774⟩,⟨(R (R Z1788 u3 3) u51 51),Z6298,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2680,Z7473,Z2680,Z2680⟩,Z3853⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5416,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2045 48),Z6652,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3047,(R (R Z7792 u55 55) u119 119),Z3047,Z3047⟩,Z4241⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4719,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1411 u75 75),Z5809,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2315,Z6946,Z2315,Z2315⟩,Z3341⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5068,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),(R (R Z6086 u55 55) u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2477 112),(R Z7307 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3644⟩,⟨⟨(R Z907 u50 50),Z5280,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u98 Z1846 98),Z6351,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z2887 u118 118) u119 119),Z7500,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z3872⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z5529,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6710,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3105,(R (R Z7813 u55 55) u119 119),Z3105,Z3105⟩,Z4331⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4779,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1450 96),Z5857,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2346,Z7013,Z2346,Z2346⟩,Z3434⟩,⟨⟨(R Z643 u9 9),Z5142,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1633 32),(R Z6150 u118 118),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R (R Z7379 u55 55) u75 75) u119 119),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3703⟩,⟨⟨Z967,Z5334,Z967,Z967⟩,⟨Z1924,(R Z6432 u118 118),Z1924,Z1924⟩,⟨Z2959,(R (R Z7562 u55 55) u119 119),Z2959,Z2959⟩,Z3987⟩,⟨⟨(R u32 Z1219 32),Z5658,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u98 (R u74 Z2171 74) 98),(R (R Z6766 u68 68) u75 75),(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,Z3163,Z4475⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4877,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u85 Z1507 85),(R (R Z5968 u68 68) u75 75),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2388 112),Z7082,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3498⟩,⟨⟨(R u74 Z715 74),Z5189,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1657 96),(R Z6260 u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2646,(R Z7418 u118 118),Z2646,Z2646⟩,Z3769⟩,⟨⟨Z1014,Z5387,Z1014,Z1014⟩,⟨(R Z2002 u55 55),Z6596,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3005,Z7769,Z3005,Z3005⟩,Z4047⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5702,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2226,(R Z6811 u68 68),Z2226,Z2226⟩,(R Z3235 u55 55),Z4601⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4681,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u74 Z1350 74),Z5775,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2274 112),(R (R (R Z6880 u55 55) u68 68) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3322⟩,⟨⟨(R u74 Z501 74),Z5001,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1556 96),(R Z6038 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2437 112),Z7157,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3575⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5257,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1797,Z6322,Z1797,Z1797⟩,⟨Z2736,(R (R (R Z7479 u55 55) u118 118) u119 119),Z2736,Z2736⟩,Z3858⟩,⟨⟨(R Z1116 u21 21),Z5453,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 Z2058 112),Z6668,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3051,(R (R Z7799 u55 55) u119 119),Z3051,Z3051⟩,Z4249⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4739,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1419 32),Z5823,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2332,Z6963,Z2332,Z2332⟩,Z3380⟩,⟨⟨(R Z591 u10 10),Z5072,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1599 96),Z6098,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z7316 u55 55) u75 75) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3656⟩,⟨⟨Z924,Z5289,Z924,Z924⟩,⟨(R Z1869 u68 68),Z6378,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2921 113),Z7538,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3876⟩,⟨⟨(R u85 Z1185 85),Z5558,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6722 u68 68),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3121,(R (R Z7827 u55 55) u119 119),Z3121,Z3121⟩,Z4349⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4783,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1457 96),Z5863,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2352 48),(R (R (R Z7027 u55 55) u118 118) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3445⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5146,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1645 96),Z6158,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R (R Z7393 u55 55) u75 75) u119 119),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3710⟩,⟨⟨(R u67 Z972 67),Z5348,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R u98 Z1955 98),Z6570,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2984,Z7605,Z2984,Z2984⟩,Z4017⟩,⟨⟨(R u96 Z1235 96),Z5671,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u98 Z2179 98),(R (R Z6777 u68 68) u75 75),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3180,Z4499⟩⟩,⟨⟨⟨Z346,Z4900,Z346,Z346⟩,⟨(R u85 Z1512 85),(R Z5996 u68 68),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2402 48),Z7094,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3506⟩,⟨⟨Z736,Z5202,Z736,Z736⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6270 u75 75),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7453,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3793⟩,⟨⟨Z1019,Z5394,Z1019,Z1019⟩,⟨Z2016,Z6604,Z2016,Z2016⟩,⟨(R (R Z3023 u51 51) u57 57),Z7773,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4181⟩,⟨⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5712,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z2236,(R (R (R Z6852 u55 55) u68 68) u119 119),Z2236,Z2236⟩,Z3260,Z4617⟩⟩⟩,⟨⟨⟨⟨Z153,Z4697,Z153,Z153⟩,⟨Z1379,Z5779,Z1379,Z1379⟩,⟨(R u112 Z2281 112),(R Z6918 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3326⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5042,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1560 96),Z6048,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2466 48),(R (R Z7168 u55 55) u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3613⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5262,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1808,(R Z6330 u118 118),Z1808,Z1808⟩,⟨Z2754,Z7486,Z2754,Z2754⟩,Z3862⟩,⟨⟨(R u85 Z1126 85),Z5491,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2067 112),(R Z6680 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3077,(R Z7803 u118 118),Z3077,Z3077⟩,Z4275⟩⟩,⟨⟨⟨Z262,Z4757,Z262,Z262⟩,⟨(R u32 Z1426 32),Z5827,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2338,Z7002,Z2338,Z2338⟩,Z3395⟩,⟨⟨Z621,Z5097,Z621,Z621⟩,⟨(R u96 Z1603 96),Z6114,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2485 112),(R Z7362 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3666⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5298,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1894,(R (R Z6388 u55 55) u119 119),Z1894,Z1894⟩,⟨(R u113 Z2930 113),Z7544,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3880⟩,⟨⟨Z1201,Z5574,Z1201,Z1201⟩,⟨Z2136,(R Z6730 u68 68),Z2136,Z2136⟩,⟨(R Z3131 u57 57),(R Z7836 u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4361⟩⟩,⟨⟨⟨Z308,Z4820,Z308,Z308⟩,⟨(R (R Z1488 u21 21) u25 25),Z5871,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u48 Z2364 48),(R Z7054 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3454⟩,⟨⟨Z671,Z5160,Z671,Z671⟩,⟨(R u96 Z1649 96),Z6166,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2604 113),Z7403,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3759⟩,⟨⟨(R Z984 u81 81),Z5359,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1974 u118 118),Z6578,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2990,Z7611,Z2990,Z2990⟩,Z4027⟩,⟨⟨(R u96 Z1242 96),Z5683,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2203,(R (R Z6788 u68 68) u118 118),Z2203,Z2203⟩,(R Z3205 u118 118),Z4545⟩⟩,⟨⟨⟨Z356,Z4915,Z356,Z356⟩,⟨(R u32 Z1522 32),(R Z6006 u68 68),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2407 48),Z7137,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3514⟩,⟨⟨Z740,Z5211,Z740,Z740⟩,⟨(R u98 Z1755 98),(R (R (R Z6278 u55 55) u75 75) u119 119),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2672,Z7460,Z2672,Z2672⟩,Z3823⟩,⟨⟨Z1037,Z5406,Z1037,Z1037⟩,⟨(R Z2026 u119 119),Z6632,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3035,(R Z7777 u118 118),Z3035,Z3035⟩,Z4211⟩,⟨⟨(R (R Z1330 u10 10) u25 25),Z5733,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R Z2240 u75 75),(R Z6857 u68 68),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u48 (R u32 Z3274 32) 48),Z4627⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4641,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u89 Z1337 89),Z5745,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2254 48),(R Z6862 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z400 u68 68),Z4931,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u32 Z1533 32),(R (R (R Z6016 u55 55) u68 68) u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2430 112),(R (R Z7148 u55 55) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3539⟩,⟨⟨(R Z771 u75 75),Z5236,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),(R Z6290 u75 75),(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨Z2677,(R (R Z7470 u55 55) u119 119),Z2677,Z2677⟩,Z3830⟩,⟨⟨(R u85 Z1070 85),Z5413,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2038 48),Z6646,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3044,(R (R (R Z7787 u55 55) u118 118) u119 119),Z3044,Z3044⟩,Z4233⟩⟩,⟨⟨⟨Z161,Z4713,Z161,Z161⟩,⟨(R u89 Z1390 89),Z5787,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2312,Z6933,Z2312,Z2312⟩,Z3335⟩,⟨⟨Z522,Z5062,Z522,Z522⟩,⟨(R u32 Z1576 32),Z6076,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2474 112),(R (R (R Z7303 u55 55) u75 75) u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3618⟩,⟨⟨Z883,Z5267,Z883,Z883⟩,⟨Z1828,Z6346,Z1828,Z1828⟩,⟨(R Z2864 u55 55),Z7494,(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3869⟩,⟨⟨Z1154,Z5506,Z1154,Z1154⟩,⟨Z2083,(R (R Z6696 u55 55) u119 119),Z2083,Z2083⟩,⟨Z3101,(R (R (R Z7808 u55 55) u118 118) u119 119),Z3101,Z3101⟩,Z4303⟩⟩,⟨⟨⟨Z288,Z4773,Z288,Z288⟩,⟨(R u96 Z1444 96),Z5836,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2343,Z7010,Z2343,Z2343⟩,Z3430⟩,⟨⟨Z634,Z5133,Z634,Z634⟩,⟨(R u96 Z1608 96),Z6138,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2506 113),(R (R Z7372 u75 75) u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3686⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5309,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6422,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R (R Z7553 u55 55) u119 119),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩,Z3886⟩,⟨⟨(R u32 Z1215 32),Z5603,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u98 Z2167 98),(R Z6747 u68 68),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3156 u117 117),(R Z7848 u118 118),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4445⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4854,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u89 (R u85 Z1503 85) 89),(R Z5956 u68 68),(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2385 112),Z7075,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3491⟩,⟨⟨(R Z697 u10 10),Z5184,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1654 96),(R Z6240 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2626 u119 119),Z7410,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3764⟩,⟨⟨Z1005,Z5376,Z1005,Z1005⟩,⟨Z1992,(R (R Z6588 u55 55) u119 119),Z1992,Z1992⟩,⟨Z2996,(R (R Z7627 u55 55) u119 119),Z2996,Z2996⟩,Z4039⟩,⟨⟨(R u89 Z1284 89),Z5695,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2217,(R Z6797 u68 68),Z2217,Z2217⟩,Z3211,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4667,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u89 Z1342 89),Z5764,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2261 48),(R (R (R (R Z6874 u55 55) u68 68) u118 118) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3319⟩,⟨⟨(R Z405 u68 68),Z4946,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1547 96),(R Z6026 u68 68),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2434 112),(R Z7153 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3566⟩,⟨⟨(R Z775 u75 75),Z5252,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1789 u3 3) u51 51),Z6314,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u49 Z2686 49),(R Z7474 u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3854⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5436,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2047 48),(R Z6656 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3048,(R (R Z7793 u55 55) u119 119),Z3048,Z3048⟩,Z4243⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4723,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1413,Z5813,Z1413,Z1413⟩,⟨Z2326,Z6950,Z2326,Z2326⟩,Z3351⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5069,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),(R (R Z6088 u55 55) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2478 112),(R Z7311 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3647⟩,⟨⟨(R Z908 u50 50),Z5284,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u98 Z1847 98),Z6366,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2888 u118 118) u119 119),Z7532,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z3873⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5537,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6712,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3107,(R (R Z7814 u55 55) u119 119),Z3107,Z3107⟩,Z4333⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4780,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1451 96),Z5859,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2347,Z7014,Z2347,Z2347⟩,Z3436⟩,⟨⟨(R Z644 u9 9),Z5143,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1642 32),(R Z6152 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2550 113),(R Z7386 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3704⟩,⟨⟨(R u67 Z968 67),Z5336,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1932,(R (R Z6436 u55 55) u119 119),Z1932,Z1932⟩,⟨Z2962,(R (R Z7563 u55 55) u119 119),Z2962,Z2962⟩,Z3989⟩,⟨⟨(R u32 Z1221 32),Z5666,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u74 Z2172 74),(R (R Z6770 u68 68) u75 75),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3164,Z4483⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4878,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u89 (R u85 Z1509 85) 89),(R Z5970 u68 68),(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u112 Z2389 112),Z7088,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3500⟩,⟨⟨Z721,Z5196,Z721,Z721⟩,⟨(R u96 Z1658 96),(R Z6262 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2647,(R (R Z7419 u55 55) u119 119),Z2647,Z2647⟩,Z3771⟩,⟨⟨Z1015,Z5389,Z1015,Z1015⟩,⟨Z2004,Z6598,Z2004,Z2004⟩,⟨Z3006,Z7770,Z3006,Z3006⟩,Z4097⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),Z5704,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2227,(R (R Z6813 u68 68) u118 118),Z2227,Z2227⟩,(R Z3236 u55 55),Z4605⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4689,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u74 Z1353 74),Z5776,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2275 112),(R Z6881 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3323⟩,⟨⟨(R u74 Z504 74),Z5007,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1557 96),Z6042,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2457 48),(R (R Z7159 u55 55) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3577⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5258,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u67 Z1798 67),Z6324,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨Z2748,(R Z7481 u118 118),Z2748,Z2748⟩,Z3859⟩,⟨⟨(R Z1117 u21 21),Z5459,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u112 Z2061 112),Z6670,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3052,Z7800,Z3052,Z3052⟩,Z4251⟩⟩,⟨⟨⟨Z247,Z4745,Z247,Z247⟩,⟨(R u32 Z1420 32),Z5824,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2334,(R Z6966 u118 118),Z2334,Z2334⟩,Z3384⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5077,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1600 96),(R Z6108 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2482 112),(R Z7319 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3660⟩,⟨⟨Z927,Z5290,Z927,Z927⟩,⟨Z1871,Z6380,Z1871,Z1871⟩,⟨(R u113 Z2924 113),Z7539,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3877⟩,⟨⟨(R u85 Z1186 85),Z5560,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6725 u68 68),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z3126 u57 57),(R (R Z7828 u55 55) u119 119),(R Z3126 u57 57),(R Z3126 u57 57)⟩,Z4353⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4787,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1458 96),Z5865,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2360 48),(R Z7029 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3446⟩,⟨⟨(R Z668 u69 69),Z5147,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1646 96),Z6160,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2557 113),(R (R (R Z7394 u55 55) u75 75) u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3716⟩,⟨⟨(R u67 Z979 67),Z5353,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u98 Z1957 98),Z6572,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2985,Z7606,Z2985,Z2985⟩,Z4019⟩,⟨⟨(R u96 Z1236 96),Z5674,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u98 (R u74 Z2180 74) 98),(R Z6784 u68 68),(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,Z3181,Z4501⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4904,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1519,(R Z5998 u68 68),Z1519,Z1519⟩,⟨(R u48 Z2403 48),(R Z7102 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3508⟩,⟨⟨Z737,Z5203,Z737,Z737⟩,⟨(R u98 Z1749 98),(R Z6272 u75 75),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2664,Z7454,Z2664,Z2664⟩,Z3794⟩,⟨⟨Z1022,Z5403,Z1022,Z1022⟩,⟨Z2018,(R (R Z6616 u55 55) u119 119),Z2018,Z2018⟩,⟨Z3026,Z7774,Z3026,Z3026⟩,Z4193⟩,⟨⟨Z1307,Z5720,Z1307,Z1307⟩,⟨(R Z2237 u75 75),(R Z6854 u68 68),(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R Z3261 u119 119),Z4619⟩⟩⟩,⟨⟨⟨⟨Z155,Z4701,Z155,Z155⟩,⟨Z1380,Z5780,Z1380,Z1380⟩,⟨(R u112 Z2285 112),(R Z6919 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3327⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5053,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1561 96),Z6050,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2467 48),(R (R Z7169 u55 55) u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3614⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5263,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u67 Z1809 67),(R (R Z6334 u55 55) u119 119),(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R Z2755 u50 50),Z7487,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3863⟩,⟨⟨(R u85 Z1127 85),Z5492,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2070 112),(R Z6682 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3078,(R (R Z7804 u55 55) u119 119),Z3078,Z3078⟩,Z4289⟩⟩,⟨⟨⟨Z263,Z4763,Z263,Z263⟩,⟨(R u32 Z1430 32),Z5829,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2339,Z7003,Z2339,Z2339⟩,Z3397⟩,⟨⟨Z622,Z5104,Z622,Z622⟩,⟨(R u96 Z1604 96),Z6115,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2487 112),(R (R (R Z7366 u55 55) u75 75) u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3668⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5303,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1896,Z6392,Z1896,Z1896⟩,⟨(R u113 Z2933 113),Z7545,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3881⟩,⟨⟨(R u32 Z1206 32),Z5576,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2139,(R Z6734 u68 68),Z2139,Z2139⟩,⟨Z3147,(R (R Z7838 u55 55) u119 119),Z3147,Z3147⟩,Z4389⟩⟩,⟨⟨⟨Z309,Z4821,Z309,Z309⟩,⟨(R u89 (R u85 Z1497 85) 89),(R Z5934 u118 118),(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u112 Z2375 112),(R Z7055 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3456⟩,⟨⟨Z679,Z5164,Z679,Z679⟩,⟨(R u96 Z1650 96),(R Z6234 u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2605 113),Z7404,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3760⟩,⟨⟨Z989,Z5360,Z989,Z989⟩,⟨Z1977,Z6580,Z1977,Z1977⟩,⟨Z2991,(R (R Z7614 u55 55) u119 119),Z2991,Z2991⟩,Z4029⟩,⟨⟨(R u96 Z1244 96),Z5684,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2204,(R (R (R Z6789 u55 55) u68 68) u119 119),Z2204,Z2204⟩,(R Z3206 u118 118),Z4569⟩⟩,⟨⟨⟨Z366,Z4916,Z366,Z366⟩,⟨(R u32 Z1523 32),(R Z6008 u68 68),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2409 48),(R (R Z7141 u55 55) u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3515⟩,⟨⟨Z741,Z5217,Z741,Z741⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R (R Z6280 u55 55) u75 75) u119 119),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2673,Z7462,Z2673,Z2673⟩,Z3826⟩,⟨⟨(R Z1038 u68 68),Z5407,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z2027 u119 119),(R Z6636 u118 118),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3037,(R (R Z7778 u55 55) u119 119),Z3037,Z3037⟩,Z4221⟩,⟨⟨(R (R Z1331 u10 10) u25 25),Z5738,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R Z2241 u75 75),(R (R Z6858 u68 68) u118 118),(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R u48 (R u32 Z3280 32) 48),Z4629⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4643,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u89 Z1338 89),Z5746,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2255 48),(R (R (R Z6865 u55 55) u68 68) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z401 u68 68),Z4932,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u32 Z1534 32),(R Z6020 u68 68),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2431 112),Z7149,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3540⟩,⟨⟨(R Z772 u75 75),Z5242,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1765,Z6294,Z1765,Z1765⟩,⟨Z2678,Z7471,Z2678,Z2678⟩,Z3831⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5414,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u48 Z2039 48),Z6648,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3045,(R Z7790 u118 118),Z3045,Z3045⟩,Z4237⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4715,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u89 Z1397 89),Z5801,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2313,Z6937,Z2313,Z2313⟩,Z3337⟩,⟨⟨Z531,Z5066,Z531,Z531⟩,⟨(R u32 Z1577 32),Z6078,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2475 112),(R Z7305 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3619⟩,⟨⟨(R Z905 u50 50),Z5271,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R Z1844 u34 34),Z6349,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R Z2865 u55 55),(R (R Z7497 u55 55) u119 119),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3870⟩,⟨⟨Z1165,Z5508,Z1165,Z1165⟩,⟨Z2084,(R (R Z6698 u55 55) u119 119),Z2084,Z2084⟩,⟨Z3103,(R Z7810 u118 118),Z3103,Z3103⟩,Z4307⟩⟩,⟨⟨⟨Z289,Z4774,Z289,Z289⟩,⟨(R u96 Z1445 96),Z5849,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2344,(R Z7011 u118 118),Z2344,Z2344⟩,Z3432⟩,⟨⟨(R Z639 u9 9),Z5137,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1628 32),Z6142,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2508 113),(R (R (R Z7373 u55 55) u75 75) u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3699⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5327,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6426,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2946,(R (R (R Z7557 u55 55) u118 118) u119 119),Z2946,Z2946⟩,Z3981⟩,⟨⟨(R u32 Z1216 32),Z5624,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u74 Z2169 74),(R (R Z6764 u68 68) u75 75),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3157 u117 117),(R (R Z7851 u55 55) u119 119),(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4449⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4862,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u89 Z1505 89),(R Z5960 u68 68),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2386 112),(R (R Z7078 u55 55) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3495⟩,⟨⟨(R u74 Z702 74),Z5185,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1655 96),(R Z6242 u75 75),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2628,Z7415,Z2628,Z2628⟩,Z3765⟩,⟨⟨Z1010,Z5377,Z1010,Z1010⟩,⟨(R Z1998 u55 55),Z6592,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2998,(R (R Z7628 u55 55) u119 119),Z2998,Z2998⟩,Z4041⟩,⟨⟨(R u89 Z1287 89),Z5696,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2218,(R Z6798 u68 68),Z2218,Z2218⟩,(R Z3233 u55 55),Z4587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4671,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5765,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u112 Z2269 112),(R (R Z6876 u68 68) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3320⟩,⟨⟨(R u74 Z497 74),Z4992,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1548 96),Z6030,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2435 112),(R (R Z7154 u55 55) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3572⟩,⟨⟨Z777,Z5253,Z777,Z777⟩,⟨(R (R Z1791 u3 3) u51 51),Z6318,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u49 Z2687 49),(R (R Z7475 u55 55) u119 119),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3855⟩,⟨⟨Z1095,Z5440,Z1095,Z1095⟩,⟨(R u48 Z2048 48),(R (R Z6660 u55 55) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3049,Z7797,Z3049,Z3049⟩,Z4245⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4725,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1414 32),Z5815,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2327,(R (R Z6955 u55 55) u119 119),Z2327,Z2327⟩,Z3357⟩,⟨⟨(R Z588 u10 10),Z5070,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1581 32),Z6092,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2479 112),(R Z7312 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3649⟩,⟨⟨Z920,Z5286,Z920,Z920⟩,⟨(R u98 Z1856 98),Z6370,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7534 u118 118),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3874⟩,⟨⟨(R u85 Z1175 85),Z5547,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6716 u68 68),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3108,(R (R Z7819 u55 55) u119 119),Z3108,Z3108⟩,Z4337⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4781,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1452 96),Z5860,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2349 48),(R (R Z7018 u55 55) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3437⟩,⟨⟨Z660,Z5144,Z660,Z660⟩,⟨(R u96 Z1643 96),(R (R Z6154 u55 55) u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R (R (R (R Z7388 u55 55) u75 75) u118 118) u119 119),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3706⟩,⟨⟨Z969,Z5337,Z969,Z969⟩,⟨Z1934,Z6440,Z1934,Z1934⟩,⟨Z2965,Z7566,Z2965,Z2965⟩,Z3993⟩,⟨⟨(R u96 Z1229 96),Z5668,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u98 Z2176 98),(R (R Z6773 u68 68) u75 75),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3175,Z4489⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4889,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u89 (R u85 Z1510 85) 89),(R Z5974 u68 68),(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2390 112),(R (R Z7091 u55 55) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3503⟩,⟨⟨Z724,Z5197,Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6264 u75 75),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2648,Z7420,Z2648,Z2648⟩,Z3773⟩,⟨⟨Z1016,Z5391,Z1016,Z1016⟩,⟨Z2007,Z6600,Z2007,Z2007⟩,⟨Z3009,(R Z7771 u118 118),Z3009,Z3009⟩,Z4101⟩,⟨⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5706,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨Z2229,(R (R (R Z6814 u55 55) u68 68) u119 119),Z2229,Z2229⟩,(R Z3258 u119 119),Z4609⟩⟩⟩,⟨⟨⟨⟨(R (R (R u67 Z139 67) u68 68) u75 75),Z4691,(R (R (R u67 Z139 67) u68 68) u75 75),(R (R (R u67 Z139 67) u68 68) u75 75)⟩,⟨Z1360,Z5777,Z1360,Z1360⟩,⟨(R u112 Z2279 112),Z6887,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3324⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5015,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1558 96),Z6044,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2461 48),(R (R (R Z7163 u55 55) u118 118) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3589⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5259,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1799,Z6326,Z1799,Z1799⟩,⟨Z2749,(R (R Z7484 u55 55) u119 119),Z2749,Z2749⟩,Z3860⟩,⟨⟨(R u85 Z1122 85),Z5476,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2064 112),Z6672,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3054,Z7801,Z3054,Z3054⟩,Z4255⟩⟩,⟨⟨⟨Z249,Z4751,Z249,Z249⟩,⟨(R u32 Z1424 32),Z5825,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2335,(R (R Z6967 u55 55) u119 119),Z2335,Z2335⟩,Z3393⟩,⟨⟨Z618,Z5078,Z618,Z618⟩,⟨(R u96 Z1601 96),Z6110,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2483 112),(R (R Z7327 u75 75) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3663⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5291,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1886,(R Z6384 u118 118),Z1886,Z1886⟩,⟨(R u113 Z2927 113),Z7540,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3878⟩,⟨⟨(R u85 Z1188 85),Z5561,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6728 u68 68),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z3127 u57 57),(R (R Z7829 u55 55) u119 119),(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4355⟩⟩,⟨⟨⟨Z300,Z4793,Z300,Z300⟩,⟨Z1466,Z5869,Z1466,Z1466⟩,⟨(R u48 Z2361 48),(R (R Z7033 u55 55) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3447⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5151,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1647 96),Z6162,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7398,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3756⟩,⟨⟨Z980,Z5355,Z980,Z980⟩,⟨(R u98 Z1963 98),Z6574,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2988,(R Z7607 u118 118),Z2988,Z2988⟩,Z4023⟩,⟨⟨(R u96 Z1238 96),Z5679,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u98 (R u74 Z2182 74) 98),(R Z6786 u68 68),(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,Z3182,Z4533⟩⟩,⟨⟨⟨Z353,Z4905,Z353,Z353⟩,⟨(R u32 Z1520 32),(R Z6002 u68 68),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2404 48),(R (R Z7103 u55 55) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3510⟩,⟨⟨Z738,Z5204,Z738,Z738⟩,⟨(R u98 Z1750 98),(R (R Z6274 u75 75) u118 118),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2670,(R (R Z7457 u55 55) u119 119),Z2670,Z2670⟩,Z3810⟩,⟨⟨Z1030,Z5404,Z1030,Z1030⟩,⟨(R Z2024 u119 119),Z6626,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3031,Z7775,Z3031,Z3031⟩,Z4197⟩,⟨⟨(R (R Z1328 u10 10) u25 25),Z5726,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R Z2238 u75 75),(R Z6855 u68 68),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R Z3262 u119 119),Z4623⟩⟩⟩,⟨⟨⟨⟨Z158,Z4703,Z158,Z158⟩,⟨(R Z1381 u25 25),Z5784,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2286 112),(R Z6924 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3328⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5058,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1573 32),Z6066,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2471 48),(R Z7293 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3615⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5264,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u67 Z1810 67),(R (R Z6336 u55 55) u119 119),(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨(R Z2757 u50 50),Z7488,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3864⟩,⟨⟨(R u85 Z1129 85),Z5497,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u112 Z2071 112),(R Z6684 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3080,Z7805,Z3080,Z3080⟩,Z4293⟩⟩,⟨⟨⟨Z267,Z4768,Z267,Z267⟩,⟨(R u32 Z1431 32),Z5831,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2340,(R (R Z7005 u55 55) u119 119),Z2340,Z2340⟩,Z3424⟩,⟨⟨Z627,Z5122,Z627,Z627⟩,⟨(R u96 Z1605 96),Z6116,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2500 49),(R Z7368 u75 75),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3670⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5304,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1897,Z6394,Z1897,Z1897⟩,⟨(R u113 (R u89 Z2934 89) 113),(R (R Z7548 u55 55) u119 119),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,Z3882⟩,⟨⟨(R u32 Z1209 32),Z5581,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2159 u10 10),(R Z6742 u68 68),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3152 u117 117),(R (R Z7839 u55 55) u119 119),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4397⟩⟩,⟨⟨⟨Z310,Z4843,Z310,Z310⟩,⟨(R u89 Z1499 89),(R (R Z5938 u55 55) u119 119),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2376 112),(R Z7066 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3460⟩,⟨⟨Z680,Z5173,Z680,Z680⟩,⟨(R u96 Z1651 96),(R Z6236 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2615 113),(R Z7406 u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3761⟩,⟨⟨Z992,Z5362,Z992,Z992⟩,⟨Z1981,(R Z6582 u118 118),Z1981,Z1981⟩,⟨Z2993,Z7617,Z2993,Z2993⟩,Z4031⟩,⟨⟨(R u96 Z1245 96),Z5692,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2205,(R Z6790 u68 68),Z2205,Z2205⟩,Z3207,Z4571⟩⟩,⟨⟨⟨Z377,Z4921,Z377,Z377⟩,⟨(R u32 Z1530 32),(R (R Z6010 u68 68) u118 118),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2411 48),Z7145,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3528⟩,⟨⟨Z742,Z5229,Z742,Z742⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z6284 u75 75),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2674,(R (R Z7464 u55 55) u119 119),Z2674,Z2674⟩,Z3827⟩,⟨⟨(R Z1039 u68 68),Z5408,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z2028 u119 119),(R (R Z6638 u55 55) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3041,Z7781,Z3041,Z3041⟩,Z4227⟩,⟨⟨(R Z1333 u10 10),Z5740,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2243 48),(R (R (R Z6859 u55 55) u68 68) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3283 32) 48),Z4633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21954 ok21954)
