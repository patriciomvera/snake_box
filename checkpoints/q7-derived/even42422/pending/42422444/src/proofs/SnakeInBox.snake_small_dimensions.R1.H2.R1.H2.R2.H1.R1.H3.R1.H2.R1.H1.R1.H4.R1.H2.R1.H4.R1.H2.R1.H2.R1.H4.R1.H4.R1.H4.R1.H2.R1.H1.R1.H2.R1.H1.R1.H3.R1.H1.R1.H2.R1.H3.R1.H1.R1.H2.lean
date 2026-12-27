import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s37375 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3490079) (lf 135249997512726) (lf 2113542)) (node (lf 810742502202318980) (lf 6862999526919656341528) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 110514274869385) (lf 8043735281518988918842) (lf 110514274869385) (lf 110514274869385)) (node (lf 778329) (lf 111058056986657) (lf 778329) (lf 778329))) (node (node (lf 86321394720901) (lf 3342675) (lf 9224065673668950442006) (lf 86321394720901)) (node (lf 11879702701) (lf 7896044218846057807900) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 725164211529007112) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 200119438671948) (lf 9076473698983914684424) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 7674638256168252850312) (lf 878288798419763216) (lf 945840591525789722) (lf 7674638256168252850312)) (node (lf 94905178124558541550665754) (lf 7600977379558972555294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 65426915254355) (lf 1125988427059118094) (lf 65426915254355) (lf 65426915254355)) (node (lf 1144050661371822294) (lf 84671790792716) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 120407194820747) (lf 6346436645261274316816) (lf 7453376426261984362564) (lf 120407194820747)) (node (lf 1564849) (lf 9298239971626505338924) (lf 1564849) (lf 1564849)) (node (lf 121510733439179) (lf 882795691481792545) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881521099733975230) (lf 675618012786769934) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1543577607) (lf 3326251) (lf 115459727441956) (lf 1543577607)) (node (lf 1384613) (lf 8043681219631762702360) (lf 1384613) (lf 1384613)) (node (lf 181425459019851) (lf 7896134317226884448332) (lf 181425459019851) (lf 181425459019851)) (node (lf 1826977) (lf 134148204118049) (lf 1826977) (lf 1826977))) (node (node (lf 17043571204103) (lf 3473761) (lf 7305793441184017317910) (lf 17043571204103)) (node (lf 31339638579237) (lf 9150566931048665137180) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948559) (lf 725157614727577612) (lf 16174948559) (lf 16174948559)) (node (lf 16174948529) (lf 738665113061720072) (lf 16174948529) (lf 16174948529))) (node (node (lf 10256777031044749778950) (lf 878296495940796446) (lf 7453367401470543560740) (lf 10256777031044749778950)) (node (lf 8389107765) (lf 9372026940224896368670) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068499) (lf 13288611910) (lf 135804653068499) (lf 135804653068499)) (node (lf 2056315) (lf 7305604284502109274124) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 8043618164838932889616) (lf 9076897070334237114436) (lf 103914386186381)) (node (lf 1663171) (lf 8855364992568851546158) (lf 1663171) (lf 1663171)) (node (lf 9224371956933029675210) (lf 1125990077601628196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 7305649321597894688782) (lf 3260675) (lf 3260675)))) (node (node (node (lf 92919001325701) (lf 3408193) (lf 13154238532) (lf 92919001325701)) (node (lf 3288703013) (lf 7526983236581629083676) (lf 3288703013) (lf 3288703013)) (node (lf 6241755211) (lf 9372081008709192351820) (lf 6241755211) (lf 6241755211)) (node (lf 133056612303042) (lf 9002641686692668473352) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 113810124972175) (lf 3178869) (lf 1125982378402889750) (lf 113810124972175)) (node (lf 65424633258007) (lf 7600833264370896437278) (lf 65424633258007) (lf 65424633258007)) (node (lf 133605361361107) (lf 882794047046451212) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664576213) (lf 9076680864566774104072) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963870386419859607) (lf 6641512492847125954576) (lf 945846089083928612) (lf 963870386419859607)) (node (lf 4228341815) (lf 7527082324569524437036) (lf 4228341815) (lf 4228341815)) (node (lf 5973401685) (lf 17249026170) (lf 5973401685) (lf 5973401685)) (node (lf 140204578791611) (lf 882782500161093644) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 86441664369572614550798350) (lf 6420169582758764707864) (lf 9224317903835385970762) (lf 86441664369572614550798350)) (node (lf 125907840311429) (lf 7822338320538517733428) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832853197) (lf 141303753916466) (lf 14832853197) (lf 14832853197)) (node (lf 3293453) (lf 7453367389375915655182) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13624369291) (lf 3490121) (lf 134154512400466) (lf 13624369291)) (node (lf 3288719375) (lf 8855211860285916020764) (lf 3288719375) (lf 3288719375)) (node (lf 52232104534087) (lf 9298239996915272777818) (lf 52232104534087) (lf 52232104534087)) (node (lf 15369576617) (lf 107761266884616) (lf 15369576617) (lf 15369576617))) (node (node (lf 44531361898505) (lf 3342715) (lf 84669777723418) (lf 44531361898505)) (node (lf 8120639529) (lf 7822230222052832739358) (lf 8120639529) (lf 8120639529)) (node (lf 12544308438262711230546) (lf 725162012908371982) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69827109511255) (lf 1125974681821495304) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50031738740763) (lf 8043483056850111528976) (lf 945864778902454322) (lf 50031738740763)) (node (lf 12819226783) (lf 9297996777246626889772) (lf 12819226783) (lf 12819226783)) (node (lf 14564368537) (lf 891801247240732698) (lf 14564368537) (lf 14564368537)) (node (lf 139105067049149) (lf 9224470992137856385036) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270353) (lf 7600770210677578252312) (lf 270353) (lf 270353)) (node (lf 5302181895) (lf 9371864823832450269238) (lf 5302181895) (lf 5302181895)) (node (lf 6376054815) (lf 909835981346619425) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 9002956941965119864846) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204363) (lf 3260709) (lf 107762474844186) (lf 1204363)) (node (lf 1026919682631049348) (lf 7822230218754297856024) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13490512009) (lf 9150566947541339553850) (lf 13490512009) (lf 13490512009)) (node (lf 761937) (lf 1107996569813041226) (lf 761937) (lf 761937))) (node (node (lf 112710479126669) (lf 3539285) (lf 7453223278585886048278) (lf 112710479126669)) (node (lf 11879686313) (lf 9297996768450533867548) (lf 11879686313) (lf 11879686313)) (node (lf 999912930287337614) (lf 891787497707937800) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8523751535) (lf 7231817306008113594376) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161240211) (lf 878287699444989976) (lf 1107970178648227866) (lf 14161240211)) (node (lf 137451705696443) (lf 9150503881753393463326) (lf 137451705696443) (lf 137451705696443)) (node (lf 47834326425623) (lf 10805788698) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144050111280234678) (lf 108861046964236) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8043618172539944263826) (lf 7600833256674315042832) (lf 9224263857341322543172) (lf 8043618172539944263826)) (node (lf 1548465) (lf 7822230230848925761582) (lf 1548465) (lf 1548465)) (node (lf 121510733373595) (lf 891802896977936420) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056895) (lf 9002686725987477143566) (lf 1056895) (lf 1056895)))) (node (node (node (lf 4764917767) (lf 3162419) (lf 137449960325156) (lf 4764917767)) (node (lf 1515689) (lf 9298077831044803428376) (lf 1515689) (lf 1515689)) (node (lf 129207314784459) (lf 7896161338824648720460) (lf 129207314784459) (lf 129207314784459)) (node (lf 1810593) (lf 137449758998638) (lf 1810593) (lf 1810593))) (node (node (lf 43432789811215) (lf 3424615) (lf 9076680872263355498518) (lf 43432789811215)) (node (lf 11363716799950966136868) (lf 9372080982320913285148) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027432081) (lf 675616912134291468) (lf 14027432081) (lf 14027432081)) (node (lf 16443662547) (lf 882780298319118344) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834835) (lf 918841536971112478) (lf 9224254832549881741348) (lf 100615582834835)) (node (lf 12685107381) (lf 8043618178033072422952) (lf 12685107381) (lf 12685107381)) (node (lf 135804116164759) (lf 13557047370) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827243499579) (lf 7305649320498383061004) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 990879889489084556) (lf 8043681215233716191248) (lf 9002920943954426413126) (lf 990879889489084556)) (node (lf 1459212463857270853) (lf 9298140893534214635566) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9224362949183415074970) (lf 108856349179937) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 9002749776382260445198) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261177481) (lf 3522881) (lf 111063962566726) (lf 110512261177481)) (node (lf 4094009357) (lf 8043492070646436053020) (lf 4094009357) (lf 4094009357)) (node (lf 114912724082885) (lf 9150666037728258162766) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443547845) (lf 6051171642093026263048) (lf 16443547845) (lf 16443547845))) (node (node (lf 113811198697611) (lf 3375481) (lf 738675004639838234) (lf 113811198697611)) (node (lf 16577405111) (lf 8855211861385427648542) (lf 16577405111) (lf 16577405111)) (node (lf 120410953375891) (lf 909815644810723340) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641074869) (lf 9002902895471056437256) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10330573028833030774806) (lf 7822104113566684741648) (lf 1107975676206366756) (lf 10330573028833030774806)) (node (lf 4228309023) (lf 8043591158634331406380) (lf 4228309023) (lf 4228309023)) (node (lf 5973385289) (lf 891795194289332246) (lf 5973385289) (lf 5973385289)) (node (lf 9372081034555501134010) (lf 891789699415851020) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 122606218076303) (lf 7526974227183351070744) (lf 9076897073632771997770) (lf 122606218076303)) (node (lf 8412634141899923931268) (lf 8855392017465150701620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353237) (lf 891820489163980868) (lf 16980353237) (lf 16980353237)) (node (lf 3260687) (lf 9076680867865308987406) (lf 3260687) (lf 3260687)))) (node (node (node (lf 42333143965709) (lf 3260747) (lf 16509747310) (lf 42333143965709)) (node (lf 11142328850567662002190) (lf 6862999529118679597084) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 61029271330887) (lf 9372081028500401651824) (lf 61029271330887) (lf 61029271330887)) (node (lf 16711753897) (lf 9127706632) (lf 16711753897) (lf 16711753897))) (node (node (lf 82209907429036952849072140) (lf 3473789) (lf 7453367395972985421850) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 9371765731446508404766) (lf 12416639129) (lf 12416639129)) (node (lf 121510330785989) (lf 88520215904270) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800663) (lf 78074720927756) (lf 8523800663) (lf 8523800663))) (node (node (lf 1270064576834289691) (lf 6346391609265000529936) (lf 1126008766681628722) (lf 1270064576834289691)) (node (lf 516153) (lf 8043699245025388494892) (lf 516153) (lf 516153)) (node (lf 9150562459341049888920) (lf 945844442769276954) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1153060609606779068) (lf 90169483231246) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319057) (lf 6862963498122637312024) (lf 1319057) (lf 1319057)) (node (lf 963883583378350274) (lf 9298276005921082507318) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 105785658223678075989245982) (lf 108862456578118) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293467) (lf 1125977980356378638) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 9463472261) (lf 3457321) (lf 10335666202) (lf 9463472261)) (node (lf 1491118) (lf 9371756720948718764056) (lf 1491118) (lf 1491118)) (node (lf 14027399305) (lf 9298239979323086733370) (lf 14027399305) (lf 14027399305)) (node (lf 1056857) (lf 1157562556744679498) (lf 1056857) (lf 1056857))) (node (node (lf 112711552966797) (lf 3391835) (lf 9076536757075279380502) (lf 112711552966797)) (node (lf 16174686377) (lf 7600977378459460927516) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 909815644542287880) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574767) (lf 693629116787933192) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 30238650343447) (lf 878297595049787416) (lf 882795691481907236) (lf 30238650343447)) (node (lf 137451705688218) (lf 8043735266125826129950) (lf 137451705688218) (lf 137451705688218)) (node (lf 103367511432038939215052822) (lf 17248321572) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872528070710259286072) (lf 134149814779916) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1286173) (lf 9371720687753653223440) (lf 9076707919149887209540) (lf 1286173)) (node (lf 1515681) (lf 8855274920576303972398) (lf 1515681) (lf 1515681)) (node (lf 122610245066907) (lf 945846087204503585) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105599) (lf 7305604285601620901902) (lf 2105599) (lf 2105599)))) (node (node (node (lf 22541666230281) (lf 3326259) (lf 14093533234) (lf 22541666230281)) (node (lf 11342749833) (lf 9372080980121890029592) (lf 11342749833) (lf 11342749833)) (node (lf 8043708269824413548682) (lf 9150548943038434689100) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105553) (lf 1126035157578367094) (lf 2105553) (lf 2105553))) (node (node (lf 9961448981879765196806) (lf 3342701) (lf 9002902903167637831702) (lf 9961448981879765196806)) (node (lf 1098981675520925860) (lf 7600815249972386922526) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1728595) (lf 725164211797442572) (lf 1728595) (lf 1728595)) (node (lf 1126035163149394130) (lf 74774173073416) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 118209782161559) (lf 981891933633462330) (lf 9002902910864219226148) (lf 118209782161559)) (node (lf 12685058221) (lf 7527055302971760164908) (lf 12685058221) (lf 12685058221)) (node (lf 135804116066455) (lf 1319022) (lf 135804116066455) (lf 135804116066455)) (node (lf 1702429936633724986) (lf 9224110704167666089996) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1302559) (lf 7896134284241535614992) (lf 9002956972751445442630) (lf 1302559)) (node (lf 178126521466949) (lf 9298276001523035996206) (lf 178126521466949) (lf 178126521466949)) (node (lf 6241869901) (lf 111055640870945) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 891790796242960398) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294115631236) (lf 3227973) (lf 135253218738246) (lf 900812294115631236)) (node (lf 103915460010125) (lf 9371657643955939688476) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 9298239993616737894484) (lf 121509793849485) (lf 121509793849485)) (node (lf 909383) (lf 639585921259388936) (lf 909383) (lf 909383))) (node (node (lf 927837190414786698) (lf 3473785) (lf 7748371185964799000602) (lf 927837190414786698)) (node (lf 1107989974287310998) (lf 7379481342685233922078) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8929206032956583854226) (lf 76973196189708) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513108) (lf 909801898902110216) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 828750302635278472) (lf 5829873768000938803216) (lf 9224480012531250675748) (lf 828750302635278472)) (node (lf 8523341855) (lf 9371756731943835041836) (lf 8523341855) (lf 8523341855)) (node (lf 5973286937) (lf 1157560354231730198) (lf 5973286937) (lf 5973286937)) (node (lf 9372076526007534436538) (lf 7748542315054057996300) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 8191075032088930599054) (lf 8855139800492854706200) (lf 1108000964973805650) (lf 8191075032088930599054)) (node (lf 47834058006599) (lf 9372026952319524274228) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353181) (lf 1157540566109143108) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 9002902898769591320590) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1207006484530069517) (lf 3539277) (lf 137455463252086) (lf 1207006484530069517)) (node (lf 3288719405) (lf 8855247889082935050268) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300615) (lf 141304022384673) (lf 114912858300615) (lf 114912858300615)) (node (lf 136354744303784) (lf 5682272789415183171592) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 97316511015053) (lf 3383707) (lf 9076680874462378754074) (lf 97316511015053)) (node (lf 12416524441) (lf 7822257243650597011486) (lf 12416524441) (lf 12416524441)) (node (lf 134705007206597) (lf 909815644944941070) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672243) (lf 7305550241306580729868) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 120407194837147) (lf 7379409277394614468624) (lf 1126010965704917042) (lf 120407194837147)) (node (lf 499745) (lf 9371864818334892130348) (lf 499745) (lf 499745)) (node (lf 52232909905947) (lf 1098966830100152346) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827243663455) (lf 111060204470286) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1315079681447624741) (lf 7822194189957278826520) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1646665) (lf 8043681238323460374586) (lf 1646665) (lf 1646665)) (node (lf 14967070879) (lf 1157560357452955718) (lf 14967070879) (lf 14967070879)) (node (lf 3440925) (lf 90170020102166) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 13221601413) (lf 3195179) (lf 11006263332) (lf 13221601413)) (node (lf 10920724719606218129416) (lf 7822257240352062128152) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 50033081294923) (lf 9371909869724328706120) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827037) (lf 1108000967859552338) (lf 1827037) (lf 1827037))) (node (node (lf 7527046286980976582794) (lf 3342687) (lf 945838390623223830) (lf 7527046286980976582794)) (node (lf 168228903354419) (lf 9298077833243826683932) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436416017) (lf 1157559253780561928) (lf 5436416017) (lf 5436416017)) (node (lf 7449731119) (lf 7231862342004387381256) (lf 7449731119) (lf 7449731119))) (node (node (lf 47830836371463) (lf 963877532842246168) (lf 90167335862308) (lf 47830836371463)) (node (lf 4094124061) (lf 9298140884738121613342) (lf 4094124061) (lf 4094124061)) (node (lf 135804250415303) (lf 13154656324) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130777) (lf 7305586270103599759372) (lf 16712130777) (lf 16712130777))) (node (node (lf 10478164982626875817996) (lf 9371765723749927010320) (lf 9224317900536851087428) (lf 10478164982626875817996)) (node (lf 2105505) (lf 8855355985369596788782) (lf 2105505) (lf 2105505)) (node (lf 138003407855819) (lf 1098968479837356068) (lf 138003407855819) (lf 138003407855819)) (node (lf 3162371) (lf 9076491716680959082510) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205152083120300038) (lf 3522871) (lf 16778215474) (lf 9740205152083120300038)) (node (lf 19998818348) (lf 6641539521041959993372) (lf 19998818348) (lf 19998818348)) (node (lf 1679437) (lf 9150666036628746534988) (lf 1679437) (lf 1679437)) (node (lf 1990885) (lf 7231754255613330292744) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365067) (lf 3457393) (lf 9076707893861119770646) (lf 87420906365067)) (node (lf 1098981675520925860) (lf 6641602572536254922782) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 185823505580115) (lf 1157515273583230988) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528305913909) (lf 7305793433487435923464) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118209782210711) (lf 5829855753602429288464) (lf 909817292064899108) (lf 118209782210711)) (node (lf 16980091053) (lf 9371729710346070769708) (lf 16980091053) (lf 16980091053)) (node (lf 9076770979996205891734) (lf 17248977012) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067229403) (lf 76973196328972) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 34636696870927) (lf 9372080975723843518480) (lf 1107994367904038982) (lf 34636696870927)) (node (lf 125908377215173) (lf 7896044232040197341236) (lf 125908377215173) (lf 125908377215173)) (node (lf 6241820701) (lf 141301337702450) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 1098956382189010958) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10403029131) (lf 3162439) (lf 134153975529546) (lf 10403029131)) (node (lf 103365905588364) (lf 6862963500321660567580) (lf 103365905588364) (lf 103365905588364)) (node (lf 990906280989769868) (lf 9298239994716249522262) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16175112393) (lf 82472499068936) (lf 16175112393) (lf 16175112393))) (node (node (lf 9346855575561) (lf 3219847) (lf 9224110711864247484442) (lf 9346855575561)) (node (lf 3825639465) (lf 8043564129339985739806) (lf 3825639465) (lf 3825639465)) (node (lf 64327135158341) (lf 1125988426924900364) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298262528114529304756) (lf 9002956938666584981512) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269787) (lf 7379400270195359711248) (lf 107759522054194) (lf 1269787)) (node (lf 17114325179) (lf 7896044227642150830124) (lf 17114325179) (lf 17114325179)) (node (lf 16711885015) (lf 88521021210650) (lf 16711885015) (lf 16711885015)) (node (lf 8389566557) (lf 945832894944395276) (lf 8389566557) (lf 8389566557))) (node (node (lf 1318945) (lf 6641539518842936737816) (lf 1126034055449444462) (lf 1318945)) (node (lf 47833655336967) (lf 9297996782744185028662) (lf 47833655336967) (lf 47833655336967)) (node (lf 8523604059) (lf 1157559257807093828) (lf 8523604059) (lf 8523604059)) (node (lf 3277079) (lf 909805197436993550) (lf 3277079) (lf 3277079)))) (node (node (node (lf 112709673787531) (lf 3162451) (lf 7748326147769501958166) (lf 112709673787531)) (node (lf 3288702993) (lf 9371765730346996776988) (lf 3288702993) (lf 3288702993)) (node (lf 113813078204559) (lf 725157614459142152) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389533773) (lf 7305586267904576503816) (lf 8389533773) (lf 8389533773))) (node (node (lf 114908697043081) (lf 3506559) (lf 891797395997245466) (lf 114908697043081)) (node (lf 3959840795) (lf 9150422816960100646942) (lf 3959840795) (lf 3959840795)) (node (lf 1098997070630109380) (lf 1098966829294845966) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905775308983) (lf 9002650696090946486284) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120407060603019) (lf 7895918111459421437968) (lf 135247849963570) (lf 120407060603019)) (node (lf 1056817) (lf 9371909854331165917228) (lf 1056817) (lf 1056817)) (node (lf 67626072694811) (lf 1125988427864424474) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186097745982) (lf 135249460641806) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 99517413531813) (lf 6641611576436974796824) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101460473106039095304) (lf 8043708259921224646714) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 17114587343) (lf 1157562556476244038) (lf 17114587343) (lf 17114587343)) (node (lf 3359007) (lf 111060741341206) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 1138821) (lf 3522847) (lf 137449020801046) (lf 1138821)) (node (lf 1026919682631073957) (lf 7379508360984463310872) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14027399367) (lf 9298113878533520130106) (lf 14027399367) (lf 14027399367)) (node (lf 1056863) (lf 111061479833674) (lf 1056863) (lf 1056863))) (node (node (lf 95117487743109) (lf 3391829) (lf 738672805616582678) (lf 95117487743109)) (node (lf 11879702697) (lf 8043618171436002656284) (lf 11879702697) (lf 11879702697)) (node (lf 936862535504150670) (lf 738678858701897736) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 200119438671916) (lf 9224047651573859532808) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 7674638256168252833928) (lf 878296495001272336) (lf 9076743924857162055706) (lf 7674638256168252833928)) (node (lf 138001394393243) (lf 7822338308443889827870) (lf 138001394393243) (lf 138001394393243)) (node (lf 48934106587159) (lf 1157562552718147598) (lf 48934106587159) (lf 48934106587159)) (node (lf 1144050661371822262) (lf 90169349013516) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 120409073901723) (lf 6420241635954756255760) (lf 891820485741428804) (lf 120409073901723)) (node (lf 1564833) (lf 9372026947921477763116) (lf 1564833) (lf 1564833)) (node (lf 138003542139091) (lf 882795697723179044) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153061709118423230) (lf 7231799294908138962958) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 11006754852) (lf 4764803079)) (node (lf 11879653513) (lf 9298059816646293913624) (lf 11879653513) (lf 11879653513)) (node (lf 120410416455883) (lf 8855365009061525962828) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810649) (lf 134149076582510) (lf 1810649) (lf 1810649))) (node (node (lf 25839664226311) (lf 3490145) (lf 7453367393773962166294) (lf 25839664226311)) (node (lf 33538661834789) (lf 9298140883638609985564) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448465) (lf 1157503178955145228) (lf 14027448465) (lf 14027448465)) (node (lf 140753663295664) (lf 9002749773083725561864) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 10256777044239291973655) (lf 878297595452440606) (lf 7748515306650433257508) (lf 10256777044239291973655)) (node (lf 4094009373) (lf 9298275992726942973982) (lf 4094009373) (lf 4094009373)) (node (lf 122609976631447) (lf 17248600134) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827377979483) (lf 9002704739286475030540) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 121506572230797) (lf 7600959357463881646096) (lf 9224480030123436720196) (lf 121506572230797)) (node (lf 1728707) (lf 9150512897748741242926) (lf 1728707) (lf 1728707)) (node (lf 8191345281055680184474) (lf 1157562554194542628) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293443) (lf 7453223274187839537166) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110511187370117) (lf 3440961) (lf 134153572876356) (lf 110511187370117)) (node (lf 3288702989) (lf 7600770212876601507868) (lf 3288702989) (lf 3288702989)) (node (lf 5167996941) (lf 8855392031758801862734) (lf 5167996941) (lf 5167996941)) (node (lf 2007269) (lf 78074452492296) (lf 2007269) (lf 2007269))) (node (node (lf 113811198713999) (lf 3277173) (lf 9076897045045469675542) (lf 113811198713999)) (node (lf 93696104730989123407855638) (lf 7822194193255813709854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410819158163) (lf 1157532865769537548) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028069) (lf 7453376393276635529224) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 963870386419851410) (lf 6862873421732043227152) (lf 9076743930354720194596) (lf 963870386419851410)) (node (lf 4228341807) (lf 7600869300864496861228) (lf 4228341807) (lf 4228341807)) (node (lf 5973401673) (lf 738672804677034006) (lf 5973401673) (lf 5973401673)) (node (lf 140204578660539) (lf 9076680866765797359628) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 86441664369572614550765582) (lf 6641530511643681980440) (lf 1098989367538335818) (lf 86441664369572614550765582)) (node (lf 125908377182341) (lf 8855355988668131672116) (lf 125908377182341) (lf 125908377182341)) (node (lf 16980353243) (lf 137449758998578) (lf 16980353243) (lf 16980353243)) (node (lf 3326221) (lf 7748515294555805351950) (lf 3326221) (lf 3326221)))) (node (node (node (lf 909811796654784651) (lf 3539273) (lf 135254024044626) (lf 909811796654784651)) (node (lf 4228243471) (lf 6862972507520915324956) (lf 4228243471) (lf 4228243471)) (node (lf 61028197556295) (lf 9372026973210245202010) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712081609) (lf 108860778528776) (lf 16712081609) (lf 16712081609))) (node (node (lf 26939175837705) (lf 3375485) (lf 1107970178647736346) (lf 26939175837705)) (node (lf 8120639513) (lf 7896017198347805163550) (lf 8120639513) (lf 8120639513)) (node (lf 12544308438262711230532) (lf 1157507577135939598) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69827109511223) (lf 9076897037348888281096) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1270046982769180699) (lf 9150287701274697891856) (lf 108859033698354) (lf 1270046982769180699)) (node (lf 17114325167) (lf 9371783753541599313964) (lf 17114325167) (lf 17114325167)) (node (lf 16711885001) (lf 891797397272313882) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609606975708) (lf 9224479999337111142412) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319071) (lf 7822131139562495524888) (lf 1319071) (lf 1319071)) (node (lf 5839052807) (lf 9371900852629469298742) (lf 5839052807) (lf 5839052807)) (node (lf 8523604047) (lf 909835987185123398) (lf 8523604047) (lf 8523604047)) (node (lf 3522841) (lf 9076743918260092289038) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597579) (lf 3309861) (lf 108861986488346) (lf 1597579)) (node (lf 12282355881) (lf 8043591147639215128600) (lf 12282355881) (lf 12282355881)) (node (lf 14027399365) (lf 9298140900131284402234) (lf 14027399365) (lf 14027399365)) (node (lf 1056861) (lf 1157560357721391178) (lf 1056861) (lf 1056861))) (node (node (lf 112711552868493) (lf 3359063) (lf 7748371183765775745046) (lf 112711552868493)) (node (lf 11879686289) (lf 9371783744745506291740) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 891801246032773128) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 7305604282303086018568) (lf 7584211023) (lf 7584211023))) (node (node (lf 115459056910483) (lf 878288798956634136) (lf 1125984577426145306) (lf 115459056910483)) (node (lf 1126004373065261210) (lf 9298077834343338311710) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 65426781003799) (lf 17248239642) (lf 65426781003799) (lf 65426781003799)) (node (lf 2039929) (lf 111060070252556) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539944263818) (lf 7822194185559232315408) (lf 7748542345840383574084) (lf 8043618172539944263818)) (node (lf 1548449) (lf 7600896323561772761134) (lf 1548449) (lf 1548449)) (node (lf 138003542139035) (lf 1157533966891794468) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056893) (lf 9076473702282449567758) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1122313) (lf 3227955) (lf 13153894450) (lf 1122313)) (node (lf 1384585) (lf 9150666008041444212760) (lf 1384585) (lf 1384585)) (node (lf 129207314800843) (lf 9150539935839179931724) (lf 129207314800843) (lf 129207314800843)) (node (lf 1777873) (lf 141304022384750) (lf 1777873) (lf 1777873))) (node (node (lf 43433863553039) (lf 3178861) (lf 9224254824853300346902) (lf 43433863553039)) (node (lf 134702591025317) (lf 6420223629252828135454) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948553) (lf 725162012774154252) (lf 16174948553) (lf 16174948553)) (node (lf 16846348531) (lf 891787497708077064) (lf 16846348531) (lf 16846348531))) (node (node (lf 118207768879251) (lf 954870333990141982) (lf 7453376408669798318116) (lf 118207768879251)) (node (lf 12685107373) (lf 7896107275837910876200) (lf 12685107373) (lf 12685107373)) (node (lf 135804653068487) (lf 14093533217) (lf 135804653068487) (lf 135804653068487)) (node (lf 1702429936701104186) (lf 7453223273088327909388) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 990895282853224602) (lf 9371846788543219826704) (lf 9076707920249398837318) (lf 990895282853224602)) (node (lf 1459212463857270853) (lf 9150666020136072118318) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9224371956382669815962) (lf 108862456250418) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3416479) (lf 9076536752677232869390) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110512261243017) (lf 3547567) (lf 115462009143366) (lf 110512261243017)) (node (lf 368653) (lf 8855148809891132719132) (lf 368653) (lf 368653)) (node (lf 114912724082829) (lf 9298239990318203011150) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443547813) (lf 639585917232857096) (lf 16443547813) (lf 16443547813))) (node (node (lf 113811198828687) (lf 3408249) (lf 7231862351899992031258) (lf 113811198828687)) (node (lf 12819292311) (lf 9297933719155262193694) (lf 12819292311) (lf 12819292311)) (node (lf 8929206034056162730178) (lf 945832893064945676) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664461525) (lf 9076689871766028861448) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 84628054252200188107210760) (lf 7895891089861657165840) (lf 1125990074984284196) (lf 84628054252200188107210760)) (node (lf 8523341879) (lf 8855247897879028072492) (lf 8523341879) (lf 8523341879)) (node (lf 8120901717) (lf 909809593067249686) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034555501002938) (lf 9002902897670079692812) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 105014031999119) (lf 7600761203478323494936) (lf 9224471026222716846154) (lf 105014031999119)) (node (lf 8412670170696942895236) (lf 9298113875234985246772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832803997) (lf 1157533969039278148) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 9224254820455253835790) (lf 3293455) (lf 3293455)))) (node (node (node (lf 42334217707533) (lf 3293515) (lf 16778215534) (lf 42334217707533)) (node (lf 11879702671) (lf 7527082315773431414812) (lf 11879702671) (lf 11879702671)) (node (lf 61028197523471) (lf 9372081032898448162936) (lf 61028197523471) (lf 61028197523471)) (node (lf 136355549839560) (lf 134149546344456) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 82209907429036952849072136) (lf 3506557) (lf 7748515301152875118618) (lf 82209907429036952849072136)) (node (lf 16711622839) (lf 7379535385880762466334) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206611) (lf 882794047180668942) (lf 134705007206611) (lf 134705007206611)) (node (lf 8523800631) (lf 6051171644292049518604) (lf 8523800631) (lf 8523800631))) (node (node (lf 87421711769747) (lf 6420178585559972954128) (lf 945866977925742642) (lf 87421711769747)) (node (lf 516145) (lf 8855355984270085161004) (lf 516145) (lf 516145)) (node (lf 1794139) (lf 1157540563290570778) (lf 1794139) (lf 1794139)) (node (lf 1153060609204125884) (lf 9529868302) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1351717) (lf 7379472332187444281368) (lf 1351717) (lf 1351717)) (node (lf 113263121064130) (lf 9372062982216054931510) (lf 113263121064130) (lf 113263121064130)) (node (lf 14967070935) (lf 141300532625478) (lf 14967070935) (lf 14967070935)) (node (lf 3326235) (lf 9076897040647423164430) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 11074084997) (lf 3506473) (lf 134150754304026) (lf 11074084997)) (node (lf 1384489) (lf 9371765728147973521432) (lf 1384489) (lf 1384489)) (node (lf 14564270217) (lf 9372026955618059157562) (lf 14564270217) (lf 14564270217)) (node (lf 729121) (lf 115459526344786) (lf 729121) (lf 729121))) (node (node (lf 6346382602072256233604) (lf 3473755) (lf 9224110709665224228886) (lf 6346382602072256233604)) (node (lf 16174686353) (lf 7822338307344378200092) (lf 16174686353) (lf 16174686353)) (node (lf 5436465169) (lf 945844441561317384) (lf 5436465169) (lf 5436465169)) (node (lf 62129856700463) (lf 9002704737087451774984) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47830836387863) (lf 878300893584719896) (lf 891802890870865956) (lf 47830836387863)) (node (lf 1548349) (lf 8043744273325080887326) (lf 1548349) (lf 1548349)) (node (lf 119311441748167) (lf 1318962) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710125068344) (lf 135249326424076) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 33537051025421) (lf 7527055287578597376016) (lf 9224281871739832057924) (lf 33537051025421)) (node (lf 2105529) (lf 9297996778346138517550) (lf 2105529) (lf 2105529)) (node (lf 138003676356811) (lf 945846092506480676) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105597) (lf 7748326143371455447054) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40133852274697) (lf 3424565) (lf 901170) (lf 40133852274697)) (node (lf 3959808045) (lf 6198817663272125448220) (lf 3959808045) (lf 3959808045)) (node (lf 8634004080183119200394) (lf 9298122895628379537484) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1712289) (lf 1157562559697469558) (lf 1712289) (lf 1712289))) (node (node (lf 9961593097067841052678) (lf 3285391) (lf 9076689879462610255894) (lf 9961593097067841052678)) (node (lf 134153036562613) (lf 7895963155152276619294) (lf 134153036562613) (lf 134153036562613)) (node (lf 50033618231379) (lf 1157509776025010188) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 1098953083654127624) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 1144046259834699888) (lf 9076689887159191650340) (lf 100615985488019)) (node (lf 12685058205) (lf 7600842279266732589100) (lf 12685058205) (lf 12685058205)) (node (lf 9076798002144061571270) (lf 2105454) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204713140467) (lf 882782497342373900) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 17044242358287) (lf 9150666003643397701648) (lf 9076743949046417866822) (lf 17044242358287)) (node (lf 117111747322053) (lf 9372062977818008420398) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369947) (lf 111061479538738) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 909805195020877838) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812294652502148) (lf 3260741) (lf 137452242026566) (lf 900812294652502148)) (node (lf 846773498580074636) (lf 6862945485923151052828) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724033677) (lf 9298276022413756923988) (lf 114912724033677) (lf 114912724033677)) (node (lf 974919) (lf 9002650693891923230728) (lf 974919) (lf 974919))) (node (node (lf 927837191354318991) (lf 3506553) (lf 738675008666370074) (lf 927837191354318991)) (node (lf 3825655861) (lf 7527055295275178770462) (lf 3825655861) (lf 3825655861)) (node (lf 8929206034056095482002) (lf 88520082178060) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513076) (lf 9002920909869565952008) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 972878685320454294) (lf 6198808649475800924176) (lf 891820483057057842) (lf 972878685320454294)) (node (lf 12819325111) (lf 9371765739143089799212) (lf 12819325111) (lf 12819325111)) (node (lf 8120901657) (lf 1157562553255018518) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 909804097925365772) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843104918) (lf 9371648634557661675544) (lf 1126015363751723090) (lf 8191210140627843104918)) (node (lf 5302198343) (lf 9372080995515052818484) (lf 5302198343) (lf 5302198343)) (node (lf 1826911) (lf 107762944950340) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 9076689875064563744782) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1207006484530167821) (lf 3359055) (lf 6051225692985136201750) (lf 1207006484530167821)) (node (lf 3288719401) (lf 6863008536317934354460) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300559) (lf 137449759055994) (lf 114912858300559) (lf 114912858300559)) (node (lf 136355549610152) (lf 6051207670890045292552) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 97316511015049) (lf 3408255) (lf 9224254827052323602458) (lf 97316511015049)) (node (lf 16711622825) (lf 7896044219945569435678) (lf 16711622825) (lf 16711622825)) (node (lf 9003002018649834406084) (lf 945844441963970574) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775538391) (lf 7453124193896525578252) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 102814874558611) (lf 7526983229984559317008) (lf 115456103563314) (lf 102814874558611)) (node (lf 466993) (lf 8855364991469339918380) (lf 466993) (lf 466993)) (node (lf 52232909840411) (lf 1157559254988521498) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827243663423) (lf 115458251046926) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 160531650773029) (lf 7895981166252251250712) (lf 160531650773029) (lf 160531650773029)) (node (lf 48933166964805) (lf 8043699252721969889338) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967038159) (lf 1126008766681628705) (lf 14967038159) (lf 14967038159)) (node (lf 3473693) (lf 10066739222) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 13221798021) (lf 3244331) (lf 107763145932836) (lf 13221798021)) (node (lf 11879653541) (lf 8043618169236979400728) (lf 11879653541) (lf 11879653541)) (node (lf 1486237360290627659) (lf 9298239987019668127816) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1827033) (lf 1157560358258262098) (lf 1827033) (lf 1827033))) (node (node (lf 7527046286980775231620) (lf 3375457) (lf 82470754467862) (lf 7527046286980775231620)) (node (lf 168229171789875) (lf 7896134290838605381660) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965201) (lf 1107974028146950152) (lf 7583965201) (lf 7583965201)) (node (lf 69826438094895) (lf 7305649318299359805448) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832447049751) (lf 1135014318682636312) (lf 1107975676205875236) (lf 47832447049751)) (node (lf 8389107771) (lf 9371927861033094037534) (lf 8389107771) (lf 8389107771)) (node (lf 119311441649815) (lf 17248583748) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114393) (lf 675616917301673996) (lf 16712114393) (lf 16712114393))) (node (node (lf 10478164998020239958042) (lf 7379535378184181071888) (lf 1098986069003452484) (lf 10478164998020239958042)) (node (lf 9445588753034933305504) (lf 9298077843139431333934) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 120410684874907) (lf 1157559255659610148) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 9224065669270903930894) (lf 3195139) (lf 3195139)))) (node (node (node (lf 84122371432581) (lf 3359035) (lf 108864805060676) (lf 84122371432581)) (node (lf 19998916652) (lf 6715326497336932417564) (lf 19998916652) (lf 19998916652)) (node (lf 5436448843) (lf 9298239989218691383372) (lf 5436448843) (lf 5436448843)) (node (lf 1876163) (lf 7305541231908302716936) (lf 1876163) (lf 1876163))) (node (node (lf 96216999387275) (lf 3482023) (lf 945838392502534166) (lf 96216999387275)) (node (lf 1499191) (lf 6862963501421172195358) (lf 1499191) (lf 1499191)) (node (lf 185823505596499) (lf 88520081686540) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727329169461) (lf 7453367386077380771848) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 819742003801809042) (lf 6198790635077291409424) (lf 9002920925262728740900) (lf 819742003801809042)) (node (lf 16980091037) (lf 6715425585324827770924) (lf 16980091037) (lf 16980091037)) (node (lf 9076798002144061472918) (lf 16510099574) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067163867) (lf 1107962482066341900) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 52228882915343) (lf 5829873772398985314328) (lf 9076897071433748742214) (lf 52228882915343)) (node (lf 117111478853765) (lf 8043618184630142189620) (lf 117111478853765) (lf 117111478853765)) (node (lf 6241755165) (lf 10805428274) (lf 6241755165) (lf 6241755165)) (node (lf 3195149) (lf 1107963581577969678) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13624254603) (lf 3342663) (lf 135253487173706) (lf 13624254603)) (node (lf 103365704188044) (lf 7527046286976412385308) (lf 103365704188044) (lf 103365704188044)) (node (lf 990904631520952460) (lf 9372026971011221946454) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175112361) (lf 84671522357256) (lf 16175112361) (lf 16175112361))) (node (node (lf 26939175854093) (lf 3244411) (lf 882790193923768346) (lf 26939175854093)) (node (lf 3825639449) (lf 6862999530218191224862) (lf 3825639449) (lf 3825639449)) (node (lf 64327403610181) (lf 1157562552583929868) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298276040562678857908) (lf 9224317867551502254088) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 32437673631771) (lf 7600761199080276983824) (lf 1107993268392067122) (lf 32437673631771)) (node (lf 12819292335) (lf 8043618180232095678508) (lf 12819292335) (lf 12819292335)) (node (lf 14564384921) (lf 141297579343898) (lf 14564384921) (lf 14564384921)) (node (lf 8389566525) (lf 1098955282677874700) (lf 8389566525) (lf 8389566525))) (node (node (lf 270367) (lf 6862900447727854010392) (lf 1126035154961088622) (lf 270367)) (node (lf 4899528711) (lf 7822338321638029361206) (lf 4899528711) (lf 4899528711)) (node (lf 6376087583) (lf 1157560357318737988) (lf 6376087583) (lf 6376087583)) (node (lf 3408153) (lf 9002920913168100835342) (lf 3408153) (lf 3408153)))) (node (node (node (lf 95118293049483) (lf 3227987) (lf 693636813369327638) (lf 95118293049483)) (node (lf 3288670225) (lf 7379535384781250838556) (lf 3288670225) (lf 3288670225)) (node (lf 122609439694991) (lf 10805641224) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389533741) (lf 7453160220494521352200) (lf 8389533741) (lf 8389533741))) (node (node (lf 114910844559501) (lf 3539327) (lf 9002902905366661087258) (lf 114910844559501)) (node (lf 8254873651) (lf 9297996769550045495326) (lf 8254873651) (lf 8254873651)) (node (lf 1098999269653364932) (lf 1157559254183215118) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310421719) (lf 9076437672385918910476) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 102815008776339) (lf 8043492064049366286352) (lf 137447141654578) (lf 102815008776339)) (node (lf 96718788214909369626001440) (lf 8855419034664868462636) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626072629275) (lf 1157562553523453978) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711701987074490430) (lf 137448483930126) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 95119098552453) (lf 7379481339386699038744) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455614661) (lf 8855364999165921312826) (lf 114912455614661) (lf 114912455614661)) (node (lf 14966972575) (lf 945866977925742625) (lf 14966972575) (lf 14966972575)) (node (lf 3408159) (lf 115458787917846) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 1204357) (lf 3178789) (lf 90170288537626) (lf 1204357)) (node (lf 1026915284316102788) (lf 7527082313574408159256) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14564270279) (lf 8043744288718243676218) (lf 14564270279) (lf 14564270279)) (node (lf 778273) (lf 141300801060938) (lf 778273) (lf 778273))) (node (node (lf 112709673787525) (lf 3424597) (lf 7231862349700968775702) (lf 112709673787525)) (node (lf 11879702673) (lf 8855274910680699322396) (lf 11879702673) (lf 11879702673)) (node (lf 999913480378728590) (lf 88519813251080) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 200118633070636) (lf 6051225685288554807304) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 10403111059) (lf 878297594512916496) (lf 9224317877447106904090) (lf 10403111059)) (node (lf 138001528610971) (lf 8043699237328807100446) (lf 138001528610971) (lf 138001528610971)) (node (lf 52232641470487) (lf 10805755926) (lf 52232641470487) (lf 52232641470487)) (node (lf 1117028513516011702) (lf 9395650572) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 6862900449933387776138) (lf 6641602564839673528336) (lf 9002902928456405270596) (lf 6862900449933387776138)) (node (lf 2105535) (lf 9298276000423524368428) (lf 2105535) (lf 2105535)) (node (lf 121510733439131) (lf 1157532867380150308) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153061708849987774) (lf 7305586271203111387150) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1543626759) (lf 3457327) (lf 134151425392676) (lf 1543626759)) (node (lf 1450153) (lf 9371846792941266337816) (lf 1450153) (lf 1450153)) (node (lf 129206509478091) (lf 9150512914241415659596) (lf 129206509478091) (lf 129206509478091)) (node (lf 1810641) (lf 141303619682414) (lf 1810641) (lf 1810641))) (node (node (lf 43431850270727) (lf 3514795) (lf 882787997719232534) (lf 43431850270727)) (node (lf 64324987412517) (lf 9371927859933582409756) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432137) (lf 10805673996) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 9076536749378697986056) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777044239291965446) (lf 878304192522305566) (lf 882795694300626980) (lf 10256777044239291965446)) (node (lf 8389107757) (lf 6641602578033813061672) (lf 8389107757) (lf 8389107757)) (node (lf 135804116164807) (lf 13556596769) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979451) (lf 9076491715581447454732) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 121508719730843) (lf 7822320286348798918672) (lf 7748542346939895201862) (lf 121508719730843)) (node (lf 1613893) (lf 9298086850338686091310) (lf 1613893) (lf 1613893)) (node (lf 9224371956933029675162) (lf 107762944606258) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 7748371179367729233934) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001391241) (lf 3473729) (lf 135253084520516) (lf 92919001391241)) (node (lf 3020201997) (lf 7822131141761518780444) (lf 3020201997) (lf 3020201997)) (node (lf 5167947789) (lf 9298140911126400680014) (lf 5167947789) (lf 5167947789)) (node (lf 1876165) (lf 5534662808028219293704) (lf 1876165) (lf 1876165))) (node (node (lf 96217938911371) (lf 3309941) (lf 9224470997635414523926) (lf 96217938911371)) (node (lf 11437512784544570728470) (lf 7895981169550786134046) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 133604958691475) (lf 891789696731193356) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028053) (lf 7748524298456525225992) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 31337759301641) (lf 7379382255796850196496) (lf 9224317882944665042980) (lf 31337759301641)) (node (lf 4228341791) (lf 7822230229749414133804) (lf 4228341791) (lf 4228341791)) (node (lf 8120901719) (lf 882787994900373526) (lf 8120901719) (lf 8120901719)) (node (lf 138004481663163) (lf 7453376395475658784780) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 87421577519247) (lf 6862891440528599253016) (lf 1107996566927294538) (lf 87421577519247)) (node (lf 8412670172896167502018) (lf 9298077846437966217268) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832853149) (lf 141304022384690) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 882783599672721422) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1155085) (lf 3162443) (lf 137453047332946) (lf 1155085)) (node (lf 7449600047) (lf 7527055294175667142684) (lf 7449600047) (lf 7449600047)) (node (lf 43435743043599) (lf 9298276037806919712880) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712081577) (lf 111059801817096) (lf 16712081577) (lf 16712081577))) (node (node (lf 44531361882121) (lf 3391869) (lf 1125984577425653786) (lf 44531361882121)) (node (lf 12416639157) (lf 8043591150937750011934) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530437) (lf 725164211931660302) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147447) (lf 9224470989938833129480) (lf 8121147447) (lf 8121147447))) (node (node (lf 1270064574955225115) (lf 9371648630159615164432) (lf 1098987168514752562) (lf 1270064574955225115)) (node (lf 17114325151) (lf 7600977387255553949740) (lf 17114325151) (lf 17114325151)) (node (lf 14564270233) (lf 909811792090505242) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606975676) (lf 82472901722126) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319069) (lf 8043492068447412797464) (lf 1319069) (lf 1319069)) (node (lf 12027664488512367419398) (lf 9150666024534118629430) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 6375989279) (lf 1157536168196784198) (lf 6375989279) (lf 6375989279)) (node (lf 3244315) (lf 1098956382189502478) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597587) (lf 3326245) (lf 111061009776666) (lf 1597587)) (node (lf 1425576) (lf 8855247886883911794712) (lf 1425576) (lf 1425576)) (node (lf 14564270277) (lf 9371927876426256826426) (lf 14564270277) (lf 14564270277)) (node (lf 761889) (lf 1126010965704917025) (lf 761889) (lf 761889))) (node (node (lf 112710479093893) (lf 3424599) (lf 738672809643114518) (lf 112710479093893)) (node (lf 16174686381) (lf 7600959364060951412764) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 891787501667663880) (lf 5436465229) (lf 5436465229)) (node (lf 7584210991) (lf 7453178234893030866952) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 878294296514854936) (lf 9076897047244492931098) (lf 1237015)) (node (lf 1126004373065261210) (lf 8855364983772758523934) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 65426780905495) (lf 11006148641) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872528070710259515480) (lf 115458116829196) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 8043618171440365453450) (lf 7895981161854204739600) (lf 909834884250943556) (lf 8043618171440365453450)) (node (lf 2105533) (lf 7896044228741662457902) (lf 2105533) (lf 2105533)) (node (lf 122610245066955) (lf 909817295487451172) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056889) (lf 6051225688587089690638) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13745036271623) (lf 3277107) (lf 13288128562) (lf 13745036271623)) (node (lf 11879653541) (lf 9372026936926361485336) (lf 11879653541) (lf 11879653541)) (node (lf 120410416439435) (lf 9298113888429124780108) (lf 120410416439435) (lf 120410416439435)) (node (lf 2105561) (lf 1157560360539963508) (lf 2105561) (lf 2105561))) (node (node (lf 43432789794823) (lf 3244397) (lf 7453376400973216923670) (lf 43432789794823)) (node (lf 134702859460773) (lf 6862945487022662680606) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027399313) (lf 1157507577001721868) (lf 14027399313) (lf 14027399313)) (node (lf 16577880275) (lf 909801896485994504) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985504407) (lf 981891931754414110) (lf 7748524313849688014884) (lf 100615985504407)) (node (lf 12685107357) (lf 9372080988917983051816) (lf 12685107357) (lf 12685107357)) (node (lf 122609976533143) (lf 14094180434) (lf 122609976533143) (lf 122609976533143)) (node (lf 13946306041455445753914) (lf 738667312084975628) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 8117414157133615939724) (lf 7600977371862391160848) (lf 9224281872839343685702) (lf 8117414157133615939724)) (node (lf 178125984563269) (lf 9298239972726016966702) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810525) (lf 108860308766770) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 9224110705267177717774) (lf 3449251) (lf 3449251)))) (node (node (node (lf 756688309946753156) (lf 3178821) (lf 13288456262) (lf 756688309946753156)) (node (lf 3020201997) (lf 9150296715071022415900) (lf 3020201997) (lf 3020201997)) (node (lf 121509793849541) (lf 9372062995410194464846) (lf 121509793849541) (lf 121509793849541)) (node (lf 15369543845) (lf 7231763262812585050120) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206245908618) (lf 3424633) (lf 7305649328194964455450) (lf 783713206245908618)) (node (lf 16577454263) (lf 6641611579735509680158) (lf 16577454263) (lf 16577454263)) (node (lf 8043744303020015894674) (lf 945844441829752844) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664461493) (lf 9224263824355973709832) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330573028833030774792) (lf 8043465042451602014224) (lf 9076897052742051069988) (lf 10330573028833030774792)) (node (lf 4228243487) (lf 9150395803058917769260) (lf 4228243487) (lf 4228243487)) (node (lf 5973385241) (lf 141297311399958) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034554964132026) (lf 9076689873965052117004) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606218043535) (lf 7895909108658213191704) (lf 9224480033421971603530) (lf 122606218043535)) (node (lf 8412670172895966150788) (lf 9371900851529957670964) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16980353229) (lf 1157536168062566468) (lf 16980353229) (lf 16980353229)) (node (lf 3408145) (lf 7453376396575170412558) (lf 3408145) (lf 3408145)))) (node (node (node (lf 42334217805837) (lf 3342667) (lf 135256305746036) (lf 42334217805837)) (node (lf 12819226767) (lf 7822230220953321111580) (lf 12819226767) (lf 12819226767)) (node (lf 100949364644900102929465414) (lf 1319041) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136355549839528) (lf 135249057988616) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 82209907429036952849055752) (lf 3539325) (lf 882790196742488090) (lf 82209907429036952849055752)) (node (lf 12416622761) (lf 7527109338470707314718) (lf 12416622761) (lf 12416622761)) (node (lf 134704470319301) (lf 891790796242821134) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975031351) (lf 639588116256112652) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 87421711769739) (lf 6641539514444890226704) (lf 111058056986674) (lf 87421711769739)) (node (lf 516129) (lf 9150503889449974857772) (lf 516129) (lf 516129)) (node (lf 51133398278171) (lf 88521021702170) (lf 51133398278171) (lf 51133398278171)) (node (lf 2089087) (lf 107761669537806) (lf 2089087) (lf 2089087))) (node (node (lf 29140078370853) (lf 7527046284777389129752) (lf 29140078370853) (lf 29140078370853)) (node (lf 117661167575234) (lf 9372080996614564446262) (lf 117661167575234) (lf 117661167575234)) (node (lf 14967070927) (lf 1157559257941311558) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 9224480000436622770190) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 13221568645) (lf 3522857) (lf 135250265948186) (lf 13221568645)) (node (lf 26940786647049) (lf 7379535382582227583000) (lf 26940786647049) (lf 26940786647049)) (node (lf 7969930299079227113608) (lf 9298276008120105762874) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 663585) (lf 141301337931858) (lf 663585) (lf 663585))) (node (node (lf 7526974222789667537028) (lf 3490139) (lf 882787994900512790) (lf 7526974222789667537028)) (node (lf 32439284441139) (lf 8043699236229295472668) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448841) (lf 88519813742600) (lf 5436448841) (lf 5436448841)) (node (lf 8523735119) (lf 9076491713382424199176) (lf 8523735119) (lf 8523735119))) (node (node (lf 47832447000599) (lf 878304192119652376) (lf 909817289648783396) (lf 47832447000599)) (node (lf 4094124085) (lf 8855419026968287068190) (lf 4094124085) (lf 4094124085)) (node (lf 135804250415315) (lf 2105394) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130805) (lf 137448349712396) (lf 16712130805) (lf 16712130805))) (node (node (lf 51129237069837) (lf 9371729694952907980816) (lf 945863681269973060) (lf 51129237069837)) (node (lf 1450145) (lf 9371783754641110941742) (lf 1450145) (lf 1450145)) (node (lf 122610245001371) (lf 1157540563961659428) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105593) (lf 693632415322816526) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40134926016521) (lf 3359031) (lf 16375513138) (lf 40134926016521)) (node (lf 163831125229612) (lf 6346391615862070296604) (lf 163831125229612) (lf 163831125229612)) (node (lf 8634058123378647646346) (lf 8855419052257054507084) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9445732885817342951584) (lf 76974940848136) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 9961593105863934074886) (lf 3375473) (lf 9224263832052555104278) (lf 9961593105863934074886)) (node (lf 134152768102564) (lf 8043537107742221467678) (lf 134152768102564) (lf 134152768102564)) (node (lf 1522266157846528083) (lf 738667307118895116) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727597867093) (lf 1107960283043086344) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118208171532435) (lf 1144052856904466556) (lf 9224263839749136498724) (lf 118208171532435)) (node (lf 16980091061) (lf 8855220876281263800364) (lf 16980091061) (lf 16980091061)) (node (lf 8191327264458147414166) (lf 16375513121) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204713140459) (lf 891789696731332620) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 34636696870935) (lf 9372026932528314974224) (lf 9224317901636362715206) (lf 34636696870935)) (node (lf 125907840344261) (lf 9372080992216517935150) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241869853) (lf 141300800766002) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 945833992576712718) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900812294652559497) (lf 3293509) (lf 115462277578826) (lf 900812294652559497)) (node (lf 103365905588388) (lf 8043537106642709839900) (lf 103365905588388) (lf 103365905588388)) (node (lf 990906280989769924) (lf 9372081013107238862932) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 196820501119046) (lf 9076437670186895654920) (lf 196820501119046) (lf 196820501119046))) (node (node (lf 927837191354310794) (lf 3539321) (lf 9002749782979330211866) (lf 927837191354310794)) (node (lf 3825655833) (lf 7600842271570151194654) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 141296640311308) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618382004) (lf 9076707886164538376200) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7969822190145161576584) (lf 6420169578360718196752) (lf 909834881834975282) (lf 7969822190145161576584)) (node (lf 12819325103) (lf 7527109346167288709164) (lf 12819325103) (lf 12819325103)) (node (lf 14564384981) (lf 738675003700289562) (lf 14564384981) (lf 14564384981)) (node (lf 8389615733) (lf 9076707888363561631756) (lf 8389615733) (lf 8389615733))) (node (node (lf 8191210140627843104910) (lf 6346391613663047041048) (lf 9224480037820018114642) (lf 8191210140627843104910)) (node (lf 43435608825863) (lf 8043618185729653817398) (lf 43435608825863) (lf 43435608825863)) (node (lf 6376087639) (lf 141300398407748) (lf 6376087639) (lf 6376087639)) (node (lf 3522833) (lf 9224263827654508593166) (lf 3522833) (lf 3522833)))) (node (node (node (lf 86321394720907) (lf 3457359) (lf 693636809342795798) (lf 86321394720907)) (node (lf 3288719377) (lf 7896026204447548293148) (lf 3288719377) (lf 3288719377)) (node (lf 114912858267791) (lf 725156514947497992) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250187) (lf 675614714251886600) (lf 16846250187) (lf 16846250187))) (node (node (lf 114908697059465) (lf 3441023) (lf 7453376403172240179226) (lf 114908697059465)) (node (lf 16711622809) (lf 8043618172535514284062) (lf 16711622809) (lf 16711622809)) (node (lf 990910679573217476) (lf 88520216395790) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204444672215) (lf 7748272099076415275020) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120407060603027) (lf 7600770206279531741200) (lf 1108000964973576242) (lf 120407060603027)) (node (lf 466977) (lf 9298086849239174463532) (lf 466977) (lf 466977)) (node (lf 67626072694859) (lf 1107974029354909722) (lf 67626072694859) (lf 67626072694859)) (node (lf 69826975227999) (lf 9530359822) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 160532187643941) (lf 8043555118842196099096) (lf 160532187643941) (lf 160532187643941)) (node (lf 40136939708425) (lf 8855355991966666555450) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114587351) (lf 1126008769299300422) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 107762206408726) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 882795696314450053) (lf 3260715) (lf 108862657576996) (lf 882795696314450053)) (node (lf 12416524453) (lf 7822320290746845429784) (lf 12416524453) (lf 12416524453)) (node (lf 181424653697099) (lf 9372026963314640552008) (lf 181424653697099) (lf 181424653697099)) (node (lf 1827025) (lf 1126015366369067090) (lf 1827025) (lf 1827025))) (node (node (lf 7527046286980976582788) (lf 3408225) (lf 1107967979624480790) (lf 7527046286980976582788)) (node (lf 168229171806259) (lf 8043735265026314502172) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448525) (lf 1125988426656464904) (lf 14027448525) (lf 14027448525)) (node (lf 1974385) (lf 7453223270889304653832) (lf 1974385) (lf 1974385))) (node (node (lf 47832446984199) (lf 878288799225069596) (lf 1125990074983792676) (lf 47832446984199)) (node (lf 4094074925) (lf 9150666011339979096094) (lf 4094074925) (lf 4094074925)) (node (lf 135804250415255) (lf 13288128545) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114361) (lf 9076473701182937939980) (lf 16712114361) (lf 16712114361))) (node (node (lf 85837127663781805736280076) (lf 7527109330774125920272) (lf 1107993268392411204) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 9371864819434403758126) (lf 1614019) (lf 1614019)) (node (lf 138003407855771) (lf 1157560355171254308) (lf 138003407855771) (lf 138003407855771)) (node (lf 3227907) (lf 738668407570071566) (lf 3227907) (lf 3227907)))) (node (node (node (lf 92918464454789) (lf 3350935) (lf 111063828348996) (lf 92918464454789)) (node (lf 19998916654) (lf 6862900449926877265948) (lf 19998916654) (lf 19998916654)) (node (lf 5167996997) (lf 9372026965513663807564) (lf 5167996997) (lf 5167996997)) (node (lf 1990891) (lf 7453115184498247565320) (lf 1990891) (lf 1990891))) (node (node (lf 113809185431691) (lf 3506545) (lf 9224317875248083648534) (lf 113809185431691)) (node (lf 31339772796951) (lf 7379472335485979164702) (lf 31339772796951) (lf 31339772796951)) (node (lf 120410953392339) (lf 141296639819788) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675405039931916340) (lf 882780301137838088) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 963857191877664914) (lf 6346364587667236257808) (lf 9076707901557701165092) (lf 963857191877664914)) (node (lf 9298010295745849426076) (lf 6862999537914772619308) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076798001593970114710) (lf 17248993398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067032763) (lf 1125976880844259340) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 52231030431771) (lf 6198808653873847435288) (lf 9224471024023693590598) (lf 52231030431771)) (node (lf 125908377247941) (lf 9150422829054728552500) (lf 125908377247941) (lf 125908377247941)) (node (lf 8389369885) (lf 17247879218) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 1125977980355887118) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10403045515) (lf 3424585) (lf 137452510462026) (lf 10403045515)) (node (lf 846773498580074636) (lf 7600833263271384809500) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989720716) (lf 9298276023513268551766) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16711983305) (lf 90169080578056) (lf 16711983305) (lf 16711983305))) (node (node (lf 44531361898509) (lf 3277179) (lf 891797393312727066) (lf 44531361898509)) (node (lf 8120639541) (lf 7379508364282998194206) (lf 8120639541) (lf 8120639541)) (node (lf 64327672045637) (lf 10805690382) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 1098953083654619144) (lf 2023543) (lf 2023543))) (node (node (lf 50029859676187) (lf 7822122127965194256400) (lf 1126007667169984562) (lf 50029859676187)) (node (lf 12819292319) (lf 8855274919476792344620) (lf 12819292319) (lf 12819292319)) (node (lf 14564368585) (lf 882794047985975322) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658288700) (lf 1107962482066833420) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270365) (lf 7379409281792660979736) (lf 9224480056511715786868) (lf 270365)) (node (lf 5839118407) (lf 7896125297933001785398) (lf 5839118407) (lf 5839118407)) (node (lf 6376054863) (lf 1126007669787672644) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 9076707889463073259534) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112710479093899) (lf 3277139) (lf 9002704744784033169430) (lf 112710479093899)) (node (lf 7583703081) (lf 7527109337371195686940) (lf 7583703081) (lf 7583703081)) (node (lf 122609439662223) (lf 9127862280) (lf 122609439662223) (lf 122609439662223)) (node (lf 7583932461) (lf 675614718278418440) (lf 7583932461) (lf 7583932461))) (node (node (lf 7674566190327676371080) (lf 878285499884830736) (lf 9076689881661633511450) (lf 7674566190327676371080)) (node (lf 67623924949019) (lf 9371783745845017919518) (lf 67623924949019) (lf 67623924949019)) (node (lf 1098999269854716100) (lf 1107974028549603342) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 135805995245751) (lf 9224011624975863758860) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 120407194820755) (lf 8855148803294062952464) (lf 1108019656671526962) (lf 120407194820755)) (node (lf 1564861) (lf 9298140892434703007788) (lf 1564861) (lf 1564861)) (node (lf 104576584825608357357961242) (lf 90163309215777) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153061709118619870) (lf 5682272792713718054926) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 99517145063557) (lf 7527055291976643887128) (lf 99517145063557) (lf 99517145063557)) (node (lf 119310502125765) (lf 9298086856935755857978) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587295) (lf 945866983227408458) (lf 17114587295) (lf 17114587295)) (node (lf 3440927) (lf 10067230742) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 1597573) (lf 3227941) (lf 10335174682) (lf 1597573)) (node (lf 1026919682362613892) (lf 7600869289869380583448) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 119310502125705) (lf 8855419042361449857082) (lf 119310502125705) (lf 119310502125705)) (node (lf 761945) (lf 1157559258209747018) (lf 761945) (lf 761945))) (node (node (lf 95118293082253) (lf 3473749) (lf 7305649325995941199894) (lf 95118293082253)) (node (lf 16174686383) (lf 9150422815860589019164) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378695822) (lf 1157532865501102088) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 200119438377004) (lf 693629112761401352) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 14161207443) (lf 878304191582781456) (lf 1098962979259269146) (lf 14161207443)) (node (lf 104466222637210) (lf 8855355976573503766558) (lf 104466222637210) (lf 104466222637210)) (node (lf 65426781003847) (lf 17248206870) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050661371592886) (lf 107761535320076) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8043492070650799079562) (lf 7527046280379342618640) (lf 9076689904751377694788) (lf 8043492070650799079562)) (node (lf 1548473) (lf 9372080991117006307372) (lf 1548473) (lf 1548473)) (node (lf 138003542139083) (lf 891802890870751265) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105473) (lf 675618016813301774) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764852231) (lf 3522863) (lf 135250937036836) (lf 4764852231)) (node (lf 12416524425) (lf 9150503878454858579992) (lf 12416524425) (lf 12416524425)) (node (lf 113813212455051) (lf 9298086866831360507980) (lf 113813212455051) (lf 113813212455051)) (node (lf 2105565) (lf 141303753916526) (lf 2105565) (lf 2105565))) (node (node (lf 25840603766799) (lf 3539297) (lf 9002893895968383074326) (lf 25840603766799)) (node (lf 64325524299813) (lf 9372026939125384740892) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948557) (lf 17248124940) (lf 16174948557) (lf 16174948557)) (node (lf 16846332147) (lf 9224110701968642834440) (lf 16846332147) (lf 16846332147))) (node (node (lf 87421443301523) (lf 900827138461597726) (lf 9076680879959936892964) (lf 87421443301523)) (node (lf 8389107741) (lf 9371765736944066543656) (lf 8389107741) (lf 8389107741)) (node (lf 118211661586583) (lf 13557309514) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727731871803) (lf 7231862344203410636812) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 846764701413228684) (lf 7896107262643771342864) (lf 909835983762571334) (lf 846764701413228684)) (node (lf 46734412161093) (lf 9371873826633658515502) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956933029609626) (lf 141300398063666) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326211) (lf 738668411596603406) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110511187435657) (lf 3506497) (lf 137452107808836) (lf 110511187435657)) (node (lf 368677) (lf 7895918118056491204636) (lf 368677) (lf 368677)) (node (lf 100344237589254090412032012) (lf 9371927887421373104206) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1876133) (lf 5682236760618164142088) (lf 1876133) (lf 1876133))) (node (node (lf 113810124955787) (lf 3252619) (lf 9224480004834669281302) (lf 113810124955787)) (node (lf 12416639127) (lf 8043555122140730982430) (lf 12416639127) (lf 12416639127)) (node (lf 133605361377491) (lf 891801246301208588) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028021) (lf 891787500392595464) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 48929945346057) (lf 7526956208386795044880) (lf 1098968476817408036) (lf 48929945346057)) (node (lf 8523341883) (lf 7896017206044386557996) (lf 8523341883) (lf 8523341883)) (node (lf 5973401625) (lf 1157532866440626198) (lf 5973401625) (lf 5973401625)) (node (lf 9372081034555501134042) (lf 7748524300655548481548) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 105014032031887) (lf 7379400274593406222360) (lf 1126010965705211978) (lf 105014032031887)) (node (lf 7822338331541218279556) (lf 7822347327737772490804) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832804045) (lf 891820483057057825) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 9002893891570336563214) (lf 3244303) (lf 3244303)))) (node (node (node (lf 24740957921293) (lf 3244363) (lf 16375513198) (lf 24740957921293)) (node (lf 7449468943) (lf 7600842270470639566876) (lf 7449468943) (lf 7449468943)) (node (lf 61028197556239) (lf 9372063014101892137072) (lf 61028197556239) (lf 61028197556239)) (node (lf 16174882985) (lf 115457848393736) (lf 16174882985) (lf 16174882985))) (node (node (lf 82209907356971112272592904) (lf 3416479) (lf 7305793443383040573466) (lf 82209907356971112272592904)) (node (lf 12416639145) (lf 8043600158137004769310) (lf 12416639145) (lf 12416639145)) (node (lf 134704738771155) (lf 738668406630522894) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528440148023) (lf 9224479997138087886856) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1270064576834273307) (lf 6198817656675055681552) (lf 1107994367903711282) (lf 1270064576834273307)) (node (lf 516157) (lf 7896125292435443646508) (lf 516157) (lf 516157)) (node (lf 16711884953) (lf 1157536165243994138) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345000124) (lf 84671925010446) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319065) (lf 6641602569237720039448) (lf 1319065) (lf 1319065)) (node (lf 118211393167559) (lf 9372026953419035902006) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523603999) (lf 945864784204152902) (lf 8523603999) (lf 8523603999)) (node (lf 3277083) (lf 1107963581578461198) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 106662426919044) (lf 3424553) (lf 115459056353306) (lf 106662426919044)) (node (lf 1491112) (lf 9297969744653746339864) (lf 1491112) (lf 1491112)) (node (lf 13490495625) (lf 9150666026733141884986) (lf 13490495625) (lf 13490495625)) (node (lf 729169) (lf 1126010968322555978) (lf 729169) (lf 729169))) (node (node (lf 112711552835717) (lf 3359067) (lf 9002749780780306956310) (lf 112711552835717)) (node (lf 11879653521) (lf 8043681221830785957916) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 909801896485855240) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574799) (lf 7748326140072920563720) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 17044108140551) (lf 878296495538143256) (lf 9224480007033692536858) (lf 17044108140551)) (node (lf 137451571470490) (lf 9371873817837565493278) (lf 137451571470490) (lf 137451571470490)) (node (lf 103367511432038939215151174) (lf 11007172644) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445950812216) (lf 9396142092) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8043618172539877081226) (lf 9150359758868735950864) (lf 9002920942854914785348) (lf 8043618172539877081226)) (node (lf 1515697) (lf 8043618181331607306286) (lf 1515697) (lf 1515697)) (node (lf 138003676356819) (lf 1157536165915082788) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056881) (lf 693632411296284686) (lf 1056881) (lf 1056881)))) (node (node (node (lf 40133315338247) (lf 3309875) (lf 13556596786) (lf 40133315338247)) (node (lf 12416524453) (lf 9298275989428408090648) (lf 12416524453) (lf 12416524453)) (node (lf 8634058124478226456770) (lf 8855401037858544992332) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1777825) (lf 1157562559563251828) (lf 1777825) (lf 1777825))) (node (node (lf 43433863667727) (lf 3309933) (lf 891795196973989910) (lf 43433863667727)) (node (lf 103366442524836) (lf 7379454321087469649950) (lf 103366442524836) (lf 103366442524836)) (node (lf 16174948497) (lf 693631310643806220) (lf 16174948497) (lf 16174948497)) (node (lf 16846315731) (lf 945830694041829384) (lf 16846315731) (lf 16846315731))) (node (node (lf 118208171548823) (lf 878300894926897196) (lf 891802893555384356) (lf 118208171548823)) (node (lf 16980091067) (lf 6641611587432091074604) (lf 16980091067) (lf 16980091067)) (node (lf 135804653068439) (lf 17248698450) (lf 135804653068439) (lf 135804653068439)) (node (lf 1702428837122097210) (lf 9002749775282748817420) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 990895282853224588) (lf 7896125277042280857616) (lf 945864780781600838) (lf 990895282853224588)) (node (lf 178126521434181) (lf 9372026949020989390894) (lf 178126521434181) (lf 178126521434181)) (node (lf 6241869909) (lf 141300532297778) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 882783596854001678) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900803498022609028) (lf 3195205) (lf 134153707094086) (lf 900803498022609028)) (node (lf 97318390243469) (lf 9297870667660967264284) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 9372081009808703979598) (lf 112713566560397) (lf 112713566560397)) (node (lf 974959) (lf 7305550239107557474312) (lf 974959) (lf 974959))) (node (node (lf 927828394321764490) (lf 3449251) (lf 7453223280784909303834) (lf 927828394321764490)) (node (lf 16577388695) (lf 6862972508620426952734) (lf 16577388695) (lf 16577388695)) (node (lf 8929188018558074372242) (lf 1157540562351046668) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664330421) (lf 7748542312855034740744) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119307280507017) (lf 9371630615761105649680) (lf 9224471005331995918372) (lf 119307280507017)) (node (lf 8523341871) (lf 9297969755648862617644) (lf 8523341871) (lf 8523341871)) (node (lf 8120901705) (lf 1098966829831716886) (lf 8120901705) (lf 8120901705)) (node (lf 9298289549712696230074) (lf 9224263826554996965388) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7010483411371519295630) (lf 8043483061248158040088) (lf 1098993765584846930) (lf 7010483411371519295630)) (node (lf 1630279) (lf 9298239976024551850036) (lf 1630279) (lf 1630279)) (node (lf 14832738461) (lf 945863679390810145) (lf 14832738461) (lf 14832738461)) (node (lf 3440913) (lf 891790798927478798) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1206988891270283277) (lf 3457357) (lf 137455329034356) (lf 1206988891270283277)) (node (lf 104465417232526) (lf 8043591149838238384156) (lf 104465417232526) (lf 104465417232526)) (node (lf 100949364644900102929432590) (lf 141303753916449) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131956697792680) (lf 137448081276936) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 79724190736521) (lf 3359103) (lf 9002893898167406329882) (lf 79724190736521)) (node (lf 16711622837) (lf 7600896314765679738910) (lf 16711622837) (lf 16711622837)) (node (lf 134704738771141) (lf 891801246435426318) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 7231763265011608305676) (lf 7986667575) (lf 7986667575))) (node (node (lf 102815008792731) (lf 6862900443329807499280) (lf 1107996566926999602) (lf 102815008792731)) (node (lf 499769) (lf 9298077842039919706156) (lf 499769) (lf 499769)) (node (lf 52232909905995) (lf 141297579835418) (lf 52232909905995) (lf 52232909905995)) (node (lf 69827243729007) (lf 108861181181966) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1315079681447624741) (lf 7600833261072361553944) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117661570228418) (lf 7896107285733515526202) (lf 117661570228418) (lf 117661570228418)) (node (lf 17114587355) (lf 1107994370789785670) (lf 17114587355) (lf 17114587355)) (node (lf 3391773) (lf 84672461881366) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 11074117765) (lf 3162411) (lf 137449289236506) (lf 11074117765)) (node (lf 1333096279248805896) (lf 7527109335172172431384) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1663051) (lf 7600977402648716738632) (lf 1663051) (lf 1663051)) (node (lf 106390194915959185433296928) (lf 1157559258746617938) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7527046280383705464964) (lf 3318163) (lf 891795194289471510) (lf 7527046280383705464964)) (node (lf 1378133375436881971) (lf 8855355975473992138780) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965257) (lf 141296371875848) (lf 7583965257) (lf 7583965257)) (node (lf 8523735087) (lf 738665109035188232) (lf 8523735087) (lf 8523735087))) (node (node (lf 30238650327047) (lf 918841536568459288) (lf 945846087204618276) (lf 30238650327047)) (node (lf 4094124077) (lf 9150566932148176764958) (lf 4094124077) (lf 4094124077)) (node (lf 119311441748119) (lf 13153894433) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 5682272791614206427148) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10478020867438799962124) (lf 7822230214356251344912) (lf 9076743947946906239044) (lf 10478020867438799962124)) (node (lf 2105521) (lf 7600977388355065577518) (lf 2105521) (lf 2105521)) (node (lf 138003676356763) (lf 141298250924068) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105585) (lf 9002704740385986658318) (lf 2105585) (lf 2105585)))) (node (node (node (lf 40134926082057) (lf 3506487) (lf 16509747250) (lf 40134926082057)) (node (lf 163831125229612) (lf 6420178592157042720796) (lf 163831125229612) (lf 163831125229612)) (node (lf 8634058124478159274122) (lf 9298140910026889052236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925349) (lf 630578717978099720) (lf 1925349) (lf 1925349))) (node (node (lf 9961593105864873598982) (lf 3441009) (lf 909809595483504662) (lf 9961593105864873598982)) (node (lf 134153036538020) (lf 6420241643651337650206) (lf 134153036538020) (lf 134153036538020)) (node (lf 185823237144659) (lf 738678858970333196) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727597867061) (lf 1125974681821003784) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118209782145171) (lf 5756068777307456864272) (lf 7748542328248197529636) (lf 118209782145171)) (node (lf 12684992669) (lf 9297942734051098345516) (lf 12684992669) (lf 12684992669)) (node (lf 9076798002144061571222) (lf 16375881844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204713140443) (lf 945832893065084940) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 52228882915351) (lf 9298275985030361579536) (lf 1098987168515080262) (lf 52228882915351)) (node (lf 112713432342661) (lf 9371765743541136310324) (lf 112713432342661) (lf 112713432342661)) (node (lf 8389369941) (lf 115459526115378) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 78072707956750) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597722763) (lf 3342661) (lf 13556891722) (lf 9597722763)) (node (lf 96768634421388) (lf 6641602571436743295004) (lf 96768634421388) (lf 96768634421388)) (node (lf 936861435992506508) (lf 9150666042126304673878) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712081637) (lf 9224011622776840503304) (lf 16712081637) (lf 16712081637))) (node (node (lf 1187857) (lf 3187075) (lf 9076536759274302636058) (lf 1187857)) (node (lf 8120639543) (lf 7822203200455068467230) (lf 8120639543) (lf 8120639543)) (node (lf 48933972369477) (lf 1157560353560641548) (lf 48933972369477) (lf 48933972369477)) (node (lf 9150688575524852891828) (lf 9224281838754483224584) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 972878685320454280) (lf 6862891436130552741904) (lf 945863679390810162) (lf 972878685320454280)) (node (lf 12819325087) (lf 7600896322462261133356) (lf 12819325087) (lf 12819325087)) (node (lf 14564384969) (lf 1157515274522755098) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084797) (lf 9224281840953506480140) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8191210140627843072142) (lf 6420178589958019465240) (lf 1108019656671527022) (lf 8191210140627843072142)) (node (lf 5839069255) (lf 8855274924974350483510) (lf 5839069255) (lf 5839069255)) (node (lf 6376087631) (lf 1098986072023400516) (lf 6376087631) (lf 6376087631)) (node (lf 3211543) (lf 7748542316153569624078) (lf 3211543) (lf 3211543)))) (node (node (node (lf 95117487743115) (lf 3539279) (lf 7305604289999667413014) (lf 95117487743115)) (node (lf 7583703087) (lf 8043600157037493141532) (lf 7583703087) (lf 7583703087)) (node (lf 122609439695047) (lf 630578723279699976) (lf 122609439695047) (lf 122609439695047)) (node (lf 16779141322) (lf 7231799291609604079624) (lf 16779141322) (lf 16779141322))) (node (node (lf 97316510998665) (lf 3473791) (lf 7748524308352129875994) (lf 97316510998665)) (node (lf 1531963) (lf 8855274911780210950174) (lf 1531963) (lf 1531963)) (node (lf 1098999269854716114) (lf 141296774529038) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204444672183) (lf 639588120282644492) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 102814874558603) (lf 7822131135164449013776) (lf 134148204118066) (lf 102814874558603)) (node (lf 401441) (lf 9371873825534146887724) (lf 401441) (lf 401441)) (node (lf 50033349713947) (lf 1157560354500165658) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138711704186634616894) (lf 134149948997646) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 160532187676709) (lf 9150359763266782461976) (lf 160532187676709) (lf 160532187676709)) (node (lf 99135164195684672269221896) (lf 9298077849736501100602) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 14967038111) (lf 1126008767151816774) (lf 14967038111) (lf 14967038111)) (node (lf 3522845) (lf 108861718052886) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1006706695) (lf 3309867) (lf 111061680865316) (lf 1006706695)) (node (lf 11342749833) (lf 7896107267041817853976) (lf 11342749833) (lf 11342749833)) (node (lf 181425459003467) (lf 9372081006510169096264) (lf 181425459003467) (lf 181425459003467)) (node (lf 2105567) (lf 1157562557281550418) (lf 2105567) (lf 2105567))) (node (node (lf 1171471) (lf 3440993) (lf 1125982378402398230) (lf 1171471)) (node (lf 1482805) (lf 8855419025868775440412) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 639588115115261964) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161132323012656) (lf 7748371176069194350600) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10256632915856673923078) (lf 878304192388087836) (lf 7305793448880598712356) (lf 10256632915856673923078)) (node (lf 4094074909) (lf 9298239963929923944478) (lf 4094074909) (lf 4094074909)) (node (lf 122609976631495) (lf 13288874054) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302812229816) (lf 9224047653772882788364) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10478164998020239958028) (lf 7896044212248988041232) (lf 1126007667170328644) (lf 10478164998020239958028)) (node (lf 1630403) (lf 8043708253324154880046) (lf 1630403) (lf 1630403)) (node (lf 138003407790235) (lf 1125990074983677985) (lf 138003407790235) (lf 138003407790235)) (node (lf 3252619) (lf 7231862345302922264590) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110510650499205) (lf 3375425) (lf 115461874925636) (lf 110510650499205)) (node (lf 1417261) (lf 7379409283991684235292) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 9298276018015710412876) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925315) (lf 630578722004631560) (lf 1925315) (lf 1925315))) (node (node (lf 96217938927759) (lf 3539313) (lf 1107967979624972310) (lf 96217938927759)) (node (lf 65425170161715) (lf 7527046288075924013086) (lf 65425170161715) (lf 65425170161715)) (node (lf 118211795902611) (lf 882782497342234636) (lf 118211795902611) (lf 118211795902611)) (node (lf 1675407238955171892) (lf 9002893888271801679880) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 963870386017198226) (lf 6420151563962208682000) (lf 9224281854147646013476) (lf 963870386017198226)) (node (lf 1564735) (lf 7379508371979579588652) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 16778535034) (lf 1777753) (lf 1777753)) (node (lf 140204578791643) (lf 7305793435686459179020) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 86441664369572614550798358) (lf 6346382606463792283672) (lf 945866979804856394) (lf 86441664369572614550798358)) (node (lf 117111747289221) (lf 9297996781644673400884) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832853205) (lf 141303619682354) (lf 14832853205) (lf 14832853205)) (node (lf 3260685) (lf 7305793436785970806798) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13624270987) (lf 3457353) (lf 14093762642) (lf 13624270987)) (node (lf 1433647) (lf 8043555121041219354652) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 9372081014206750490710) (lf 1695823) (lf 1695823)) (node (lf 16711983273) (lf 9127215112) (lf 16711983273) (lf 16711983273))) (node (node (lf 26939175854089) (lf 3309947) (lf 945840589646479386) (lf 26939175854089)) (node (lf 3825541145) (lf 7600869293167915466782) (lf 3825541145) (lf 3825541145)) (node (lf 12544200349672429731908) (lf 17248141326) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8523817079) (lf 1107960283043577864) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738724379) (lf 7895909104260166680592) (lf 909835981346619442) (lf 50031738724379)) (node (lf 17114325175) (lf 9150422824656682041388) (lf 17114325175) (lf 17114325175)) (node (lf 16711885013) (lf 891797393312587802) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245757) (lf 1125976880844750860) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270361) (lf 7526983234382605828120) (lf 270361) (lf 270361)) (node (lf 47834057990151) (lf 9298077847537477845046) (lf 47834057990151) (lf 47834057990151)) (node (lf 8523604055) (lf 1157562556342026308) (lf 8523604055) (lf 8523604055)) (node (lf 3473689) (lf 945833994456023054) (lf 3473689) (lf 3473689)))) (node (node (node (lf 112711552835723) (lf 3293523) (lf 9076491721079005593622) (lf 112711552835723)) (node (lf 7583703057) (lf 7822257242551085383708) (lf 7583703057) (lf 7583703057)) (node (lf 999913480378728646) (lf 17248092168) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 8389238829) (lf 9002686722688942260232) (lf 8389238829) (lf 8389238829))) (node (node (lf 7674638256168252850316) (lf 878287698908119056) (lf 9224263834251578359834) (lf 7674638256168252850316)) (node (lf 8254873627) (lf 8043681222930297585694) (lf 8254873627) (lf 8254873627)) (node (lf 1761367) (lf 1157560353694859278) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 82472767504396) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 102815008776331) (lf 9297870661063897497616) (lf 1126035154961088562) (lf 102815008776331)) (node (lf 1564857) (lf 9150666019036560490540) (lf 1564857) (lf 1564857)) (node (lf 104576584825608357357895706) (lf 90170758414372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153061709118619838) (lf 6051207674188580175886) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 99517413499013) (lf 7822203197156533583896) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512069) (lf 9371873833230728282170) (lf 13490512069) (lf 13490512069)) (node (lf 778333) (lf 1157540566511796298) (lf 778333) (lf 778333)) (node (lf 3473695) (lf 134150485868566) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p37375 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c5f181f900a201dc12c4be3872e0e3412a4bb78f2e1e54336804b0cd5217e084800e8db722ec42f46d58db618e436a4b53802e003a574c011001d20563d988148f9b1f3469c87cd0f221e545f5879317da0e4c1c686b705662eda3e6c7970f2a1f345744b278f2e1e54574c6430cd529e63ca879307260e3432486db079a006c15747cd8f221e5c5f3879317da1f349784a138c8613f24ccc105001d220e02d800e8f9b1f3401587910f2e2f9c3c98bed0c6218b4313867b164e2d4c972899911061174032809114f24bb45f18a1325ee2ba2509c7cd00561e443ca8beb0c5a0e641c9855314252ba63c9879117da0c9c2de879717ce126c13f81e10f2a2fac3c3839915d14bb63c9879117da0c9c2de879717ce126c13f81e10f2a2fac3c383990d6a152c574c713119623343d587ad0fde1f3c44f819d01d2185c0ac81bb013e4ab457448838f221e4c5f68b270f2a2fac3c383a507662f8c35a854b0b6e1c4c46587ab1106138a5f0c061001d1f363c8879717ce1e4c5f686310c4e19ec33c8b5317c22c9c97a92f308ba01940458091133229e40f0827f0b7a0c9c97687cd0f561fbc0cf4b278f221e545f5862d07320e4c1718b271427055c50952f58f221e545f58be30a961e4c5f686b50f2e2f9c33c8be10cf62d4c3c38397071a1c4c46687ad0f9e4bd49728c991332190c13f86db25da4b5c12e52f58f221e545f58be30a961e4c5f686b50f0e1c4c46687ad0f9e1e5c5f3867917c219ec5a986310c4e4bd4976840f08b94bb6032808b133207849764b2785c20b8c593804b14254bde35984fca5eb09f413f8b2700922662979c7910f2e2f9c3c98bed07664bc633c8be0a5df09fc976c49b01d94bae1d984f4a5d3232c973c8e711c94b963188399072e022c08152e389c249ec46552e1a5ba0ec296fc7950f2e19b296ec857101a07da96dc80b10ab225c42a52d98d5219023f1c7b30fc54b5e0fc866ca5ab1e543cb866aa5a738bc17d8dbea5a31adc69c52cfa496232a966ce2d0c9e3892965c62707320e340d752c99bf2118c71552c785f6487a962c05d031d4b0e184818ea58312ec43ec00110fa22cc3d052bf838a061a95ed1eb10f54aee29383eea573042495bc05d001d4ad62ba84b8a5671e442fc8634a5630d5c0bf81d4a55f49f44215295894a4a52935d26b033d4ab61c2861f03a94aae0f281aaa55305dc0b9800ea54f016404b529d8c2e4a7444f52a38c2e4a8c3bb52a58d1e185c92692a391de226a950c1e502ea06aa948c1e50b8a4a4294fc37b10864a763d688cd0e214a6e0f2832d06a60e6a94cc6a70c814a5e1408258a52b0ecc20a529380b2003a948c5ed0c69062e2ae84f68313062c0048188a5130e7424f85ed251e4a2431a84230aba0f32661ccc119860e6a947c5bf0b820f32688cd111a1e0e6a420c84106f54a2624f92890c694a3626684cf0d5e169a945c39d07954a261fe8480a50f016404952858d561c02941c2fb05394a062a2926aa4ff1ecc453527d8f5a2332935c6170fde239c44e4197a4d6065a93dc8e71105228e3d888a30c2d0b4e16986ed06f6493441f88ef91e223ba93cc4230b451f5e46c87d6a28b45142bb913ea4ef12e493ac16910f61f9646387e49b0736146c1839aa4e719141e54cb7997232dc1cd4da185120cc40fc8252906736846d1839a8553067c15487f1119e20ca938d02724df1aac320526d83f20cc4158415183ce05420e7c1e3039d49ae3fa837b0f62211a934c353060d499e2128640a4cb0e7c007526391662072930d13d0c9e44e292fc4390839497620e9205a40a08ea0aac1e70aca055292dc1e702a949661ce800ea4af107c92ac86710f5494e44b88dea4a3231c3e3483b91e220ea927c419088d0fa61cf83e88ef71e242f1877aa49b1e243bd524b91ce1fba924c78b0f1e1a0a923c87b11b7231c46d52458c2e223c478889a976b192c320488b91e2222a462c8b510e723c443943ef873e0fba43fc4b90f4b21fc35f87a5118922ae46b88aa8fb322cc3ec4baf8f2e1e4c3c88c4f0d22312a5cdc793166e2e6a5cec7970f261e445da8baf0cf22e72921c6310c4e003c00a92418022117291fc397071a006c00c825ca417482c210479d8f3a000291ed2090fc9486602b9218a47706c40b447a98f52208291cc81f0f4700043d287a2a46f108491ad20504791f1646c87c4a467149c0a15231802a003a433c8c710cd206e3218e248f3f206c0f9879f100d20363d4880ca45f0e8400c844f079948b64028816a457213443c51f1800247c40fb52298d6e1ad4913c29b243a12e2912c89710fd488e459887ca4430ffc335521f89760a7490ec87f112e20ba90dce2d09b2376a90cc019001d485e3168627003613f290ac829100b235c40252138f2a1e4c1c9838d055e1b4a908c2a505351ee646b87b8a41f22cc416520d883e482e00088672413231c3ce51f780ae034259bc7970f2647dc59b5207a3fe0eb2902c81f2407225c4355201887a107a8ffc865109b235c42651fd8f2a1e442928700a3f7015c07780d0a3f30ecc22a51f78f2e1e4c33e867f17592cde59b8679166947d60fa91f3800247c640288d70f3147be02b800ea3db0e341c28306a3d7231c40d51e99ade38142bb8e14a3cf18fc31e91e58a4e134a8f1c67d0cfe31828f0c4ff0969477e24b827d0d3d) (ReplayFast.packedGroup 6 0x4be41c9838d04420aba62dcb270f261e441cc83930c5a055c5188631082a210c62d4c5f8f2a1e443804c5b8c5a187c29a87950f2228b43528700945b1e4c3c88393070a28b260ec5b1249d28b61688a2c9827016442f4bed8d52484a516ca2d17d92f463528b838c861902590c52702792c6e1cf801508020f22421c649108528b63c98791260628b462f4aa78d4a4c4426a86d0857f077c1718553057e05223fac8a50fe92a963528640951707fc00d92f8945b04546a849998c9219023f0c7e1154a2a2c0b08a508fc31f8457e815d181924ce1cf864091c70ecc22e4803873e041c35491e48fdf1fbc17f82f91b891fe60b08d7a8f671ecc40147ef9af60bec6ad47e182be056c58d47cd85fa487a3dac2ff04751ec6200804e8f57359c2218cb28dcf077437346fd8a96077417186e7829a1f6c0cd45e1864e16f43ae92e90e1d0f2e25e84f481bf4bcc06f87970f220e5c1c9838d070a09745c183cb048e32da1e5c7910f2e037c1c6839725e609741258b82857f1f843d888d30e2506ae32683ca826b01744cc40df8f261e443cb8c690f2a319c03285e1145a077c2a982e30dce0afc37381350f221e5c06f8b210bc228b40ef89330c4e0e641c681ab02b2016495486fd001e304c4718175068a1ed463187f90bb606fa37ec7930f221e5c634879518ce23945e886b7064204d4499878700b24aa40078c1302ea318c2d987270eb91b9e3c987910f2e31a43ca8c6711ca2f4435b813501be2c842f08a2d05c6154c03289330f0e0e4c1c2810d0226044462d87cd05a21b7437e870f11961eac3f78c3d154e307402c800f02124c8437386490da530f60ef85bd263130763138399071a06aa408c8bb102126d60ef931291cb0e4c1c692f3055d210e3ca879309da1aa43684835820a4a4a3eec37b0296210c3d6c8cf0fb904d61c9838d002e006409a8643055e4be209ac7930f221e5c634879518ce0e4c1c6932481bf4c3c3cb87910f2631a4499879518ce0e4c1c6838501be04d41688133001e005c00c82af17a21adc69c864325f104d606f930f0f221e5c3c98c6912661e5463386310c5a187c1cc8393071a0e1416781d7026a003c90c801700220abc5e886b70dce1ab48fe8415183a30f43218c991bd91b9e3ca87930c5a189c99084f50da904d63c88797070a187c1cc80df059e074c0ac86dd0f2a319c2f08a2d05c6154c0ef80650f2631a43c388e5154e4c842de83270d660674967870e81bf1e443ca80df0e061a9499040df8f9a4c3c3c887950f2e319c2f08a2d05c6154c0ef80650f2631a4499862707320e4c1c68135001e005c00c8d3d055e1b9c5e88c5b0d6e20d408680df03560afe55385bd26321f6c0a440df821a1e4c3c8879718d20e349878933026a003c1c98017055e2f441908d3d00221e5463385e1145a0b8c2a981df0f0e18c41cc8397038a04044da81491a2a337c63f87dd057e037c3d6932990860dea41ac62d0c3e0e641c281d70a76083c10880cb07d6198497c8d38826b1e443ca879718ce18b430f8399070a20d43738c5b026a14dc08481d2a61f0e6402b930e906b1e443cb85e1145a18b430f8835020a04246a88537265120d630f8399070a20d40e948e58c4e0e641c6816b035520d608687910f2a1e5c63385e1145a0b8c2a9879318d21e1c3138399071a0e1499081ab0d662a9c38785bd064e232446587b50f5620d447282c50eba0d0499653218f261e443cb8c690f2a319c1c9838d05664c82994c11518b54c9615c9321a5a22f4298fc6450cd54abe957837aa5ef077c0a680ed24531f7446787ce9073191c33545e1a63e178408687970f221e4c634879518ce1e1c0939321025604a4083810516422a9c62d87cd0e0e151437382d7069235dc70d8dc102ba056c914870f11aa0b143d988388bc34c8c98f810d00ca1e5c3c8893307320e341c2800f00ae016402d92f7255a2a9c590932526561f340988c5b0bc24ca43c987910f2e31a419385bd03ba1e1c1c68385033a1fb43fa87b50f621fe447581bf0eba0d14996c721061a304a995c7930f221e5c63483270b7a07743c386270c3e0d24995819d0fda1fd43da87b10ff223ac0df875d0bb61c842d38c62a6571e443cb838d070a4ca60ad830718254c9e4788834a64b1e443cb879318d21e546338393071a1acc35b82b317a14c8e3168399072600440ab53218c4e0e641c6931f020a06aa97bc62707320e3497b531f87320e4c3168152a63b22943f04c9999320fd46ec531b80be003a98cc327033d4c5e16e87128fa31f74467889e8f5f1ebc3e8531591e21fe2989c14d0fb6067a988c7950f261e4435287010e061b4c27f82bb053e12dc90e8298a61b1e543c8930ca61f0164956530d8a621c02985c575258d4b6e0f792db075d4c2631e86d0a60f192c10353059bb610f470553038f2a1e4c3c88c6b0dce317a61ec7970f2a18c431684150cd52dc697987910f2e30f43c98c410cf62f8c5b8530187260e3415752ff881e0f2297ec3b125b607d297dc7970f2a08ac33647d58f661f5297cc7950f2618b431386d30daa1aa427a42a983ba0aa297bc05903554bd63188399072e012408152f38c8e1e5c3ca82210cd94bc61108206a5db0eb496d81f28fb71fbc47387da91731ebc45c52e580ee003a5f3c397071a2f9c0ff8beb802209725f3c397071a)) (q (ReplayFast.packedGroup 6 0xfaa268c3a309a1134e1d184d2885f0e842174437874210da0abc1e702ad054e0f3815288630e842184435874210d23b5c7930ed51e163c887848e3f1e5438f51e7820e479a0e8c1e303a107560f181d48f071e443c147818f221e023bfc7910efd1df63c8877c8ed31e4c3b447678f261d9a3b2c7930ec91d8e3c98762983f0e7460f4be783ce2f9a407c8cf101d212614e882d047520fe1bd861724fe212241dc4d5096d0c061bd8301107620fa9a3c83f06f54d161bd884b10914d0e14e9263847a20b6931882ca6830714067533f80ae03bc04b4ba7820a0714962448980ba2e9a241c4890c3a120a98bc643262d4cf645a882391e2208a99dc20b0cd9494e15d829c966b041c168486b8e62494c43547a18f420002262c7930f221312599cb33173e2cd299cc0df0f2e1e4c99c4b358f261e4459a533997f61c94625533781b202d299ac01110694cce3c987910b3e1aac3a353318ad60bdc90f47cb912e1f2a997c7970f2a18c431686730cda19149218414a65b0e6431883970202004407f532b89fe0aec38353258b3610da991c7930f2216643a348dd91662372990c59f0e8d4c7e3cb8793174219ec5d253178eaa37b2989c6270c3e169c981c1090b4131863cb879301be31843928c06a5ff38542848d4ca5eb1dbc39852ef8cf22dc2965c57b0841313699192ca974731345d1869118914ba627a86d0a55b1cc492384ba988f04140e2814297ff48243cb879117f61a445ff482190421cc441e88e0988b2e443928bac974f071406a4b9f8e521c9c15f4b359666311c3928c4496671e4c3c88bf917fe1c8c5fe4b0f966a1a3c5994ad58f222ddc31884170c4e11643cb8b6516e62ccc348924e8ff30e5c04f838504de105c313861f071a0c342d387f915aa2e2c5fc8267161d2b5620b86270c3e169c1cc809f255a119c5878af5015e2e3a3fcc4170c4e187c2d38399013e4ab43c98791161a099c2338ad5174e2e945cf87250ff14b563918b60a59f092c66a524f8886335291ecb5b0e4a2df2909c44319b5482634d869301bd2c3e6b7857b1c552c366b782ff1c55264e4c989ad015e25ca56ac7970f222c3c586869115a930de61b8c350cf62da28fecb710f2e1e4c61191e58d1e2d9433d8c268f8f06cc01280b7000248243e34da183ba0b7c0a646c18d821b2c32041af8c5e188c19981ae9acf0a2c07f4d238bde1e1265bc3a3031e134c2fb81d698ff00440d44c6b894a170431a469f8f1e1a7a633c1e7025e075a62fc4ad01fd0bbe3c982ef0d8e1c7a62ac1e5035d31061458258983f005432292fe97cf04c4174883897a7155c2f9849f0c692e1e0ee831902be066a596c54702260522554c1e100d216ec0cf4a3183ba0c8c033819e945b0a9481649b9800248f40b147d185c6154c30b87d1029124d602d84309073156c0a944c58d561d2215fc7930f220afc31684c50c4e13f462a879518d60e4c1c68cb71a7113163cb8795098a1914207866a898b20e449a84c500ae329c15f8d390f261e44313805d071a0e640d68aa9189e1e5463586310c5a0e5c1c9810302ae31fc4dc8a31006200cc0348067165a307c6208b87252a36845f34935857e1e4c3c8879518d60e64318862d072e0e4c1c680150032006c08182b902ae26e45e98a311a7231fc35c803318aa0eec60f44c58f261e4449a800f057e1e4c3c8879518d60e643168393071a319c69c840f02ae28c469182bf0c5a189c27b84c5097e041c62f8a2c98cf191496a4c4f8f2e1e545dbc3ff263d20e641c8bb718ce0ffc15f8c4f1a71319e63380df0f261e4460f84970f2a31ac2a78bb7079e0fe443088a511a620e415f87970f0e0e4c1c6866b0c8a0ae4627931717a5319e3c98791183e0e6431883970056040463389b89ab70b8410c4839976e1e4c3c887950f2e0e6431883971ab626e408084091071356e5db8d5b0812356c00980d7046201426adcbb7057e1e4c3c8879518d618b43138393071a319c60f8d3907fe13f4691cc55196f1ae41598bd299331ab48fe4c678f221e4c1cc83930c5a055c6338a3098d3113c02d809498cf00cc63f4bb799be348c5db8d3298c718b431384fc98b716e44da4bb78f261e44318861f08d62eda627c2bf0f261e443ca8c6b0c5a189c1c9838d057213f45f3cbd30d7231525dbc487189d2c9e45e87d3914a1f4a466c27f093603a215fc6430d661e4c3c8879518d61e5c3c383990c4e0e3415f8be7164e318c0d78aa9176e28c417185530e26233446787cf18b64bd43364c5b83ba00ac06f87930f220e5c1c689b9009a09fc24d823118b52ede15f8643176d318e15f86430f261e446318bb71461318e03282bf00561acc3c987910f2a31ac06f878703be0b8c2a98713119a233c3e78c6325de26e2631c795057e2c9c3218797009219b25f3c2bf0056190c35987930f221e54635893501be1e5c3c383990c4e0e34002801500224be40d78aa903ba318c60f8673092e153c020803d146226e4171827f0e26233446787cf01da019c5f38b8698c71e4c3c8838d0c4e0e6400881af15520774009802b0d661e5463580df0f0e0e5c021803f146226e4171855304fe126c38988cd119e1f3c62dc0ed00ce09745c342bf8d661e4c3c8879518d61e1c1cc862d0726055c5188c5b021a0afa53cc3b7077629e262dcb270c86316c1ff92df0c86) (q (ReplayFast.packedGroup 6 0x144c9f041f1a64a1b740f88653209907c635781f1281613548208247087a0ec49f3936b10ad503e8f981f2a81b0d6c137540b848e49ac9ae82bb281650244249032a8171abc26784d10a2615ac20f8421087a117c6e98dd507d6100c9f041f1848e19149d183ff0a260fac22f81f10872110c1e480191e1d5026084903305f24042a03c5f50f09348e3a7874906be348aa02c7510e8e0cbc3b55403841619caa00c2f905394ffe175871ea7fb100c1f553fb85820a72992d32520bd497e32283ff24be0faa9fcc2bb26954fde8f5823aa7eb10041f653f38d5e100c20293e127aa134428f84eb0c694fc61ff83c8a7df15ac26893ed89aa4fae9cb83b0a7d3192427683cca7cf207c9f2c85524060eb49aad35508394f8e9eb84d0a7c3160c2c7863483e3191420e8865100a22ac34386850ea61a74337866b04260bcc0f8871f053e13b436c525f88be497c1e453df8e9e1dac1be8784a7bb19241e453db89da4f6626793d7800a0f329eac6af09a54c963279324a7a708a41065325a64a408a9e8c84d07594f3e25b887b10f2219c426841d26aa0ea29e6d25709754f2e9cb83aca79308a4163820ea78f129c35153c589421a8a9b6c42124aa12e2992c64f0ca64c948265365844a0832992d325048e4d94935841d08be0fac1f8936d20814f0e01090a4a6cb4c949b24f83803e3e0a9dfc6a717054dbe2bb936ea6cb10f482047cb8f96207a992d365048e194c82683ff07d6117c992539985824e629dec40f24e54d961238443277a10e42218645048e194c9df8f4900324d941e653c190fa12da9dfc4390c8a091c1ff83c526cb4d9441d53bd887219141ce84ff0a0e142c9d18f49215e00641e6883509aa43e42bb936509714eee1e684d509711f0e3e18856a7730fbc1f6845f07e2481c20e53b78f5208e29dac2e3107d4ece1fd83ea8e9b0ffc1f5474b8e9a18f43a553b184ce08e29d7c4d5244612da9d6c01524e54eae22c83c4a67b4cf413453a989fe4e8a9d3c7d702494e9691184ba90eb21d444d53a387fe0fb29d0c645003249cc1e485550b8e18d29cfc66f0cd60bcc9cec5590e3d4e6e1ce86450c814e661528298a72f21340005395848e07da9c9c21f04014e461ad839aa71f1f643d0538d803e1e8a9c5c7a3105e0a629c4c211041a071c182c2e705a10c0e1818304a70f226c36d83f8860b0c141cd53858ba20cec62a538385ee08ea44ec21b04191af635e889d10514e0606c8070a6ff135414f86d6a6fb141c2859086a6f7084c0f95379857608429bbc42126eb13fc9b9c45f07dd4dc62bb83eb07da117c27f936f8842495445d536d875a214442b91eb26d720346d0448980ba07142449369819e09ac08153678aee495c45d536590f621e48f588051b414d8e01087a2a6c31f0440f535f85764d76108820f0f3f097c109879ea6b74d2c0fb82bb100e08448f5825f04714d662bb88bb05f221ec90f91eb057608f49abc25f04214d561f8845f07d51e7e3cf8238a6a7007c06c879d0f7a01c29a8c7a3269f202c40f8da0a69b0a949a5c299242b48540fb5349848e10f4992d26b08394c6617c8848a51b214444f8686a4d72194436880524b31ea46d0c1f3047232de1098c5b84be08325dac059003249624ccc39d0d4e2662596c2f9053608ec14f8a8b847e0822478c4d9096d239e45188f88d031d4c34e8680904b09a4412879891b3006c10448d7896e48ac1d848cf8d4e2ed2463c39f1069230e221841c918315dc17c8421053a20c443648bb8aee12ea1a5c109196d0b4e1a582d291670774935419783ba065a2f0c78b0bc11f460ef87d085530c7c15448ad87464a32454c54d18b51bf62dc86fc914f018499248a58a9a368244bc64b151522560ef8b2c9097077498c47138f1a1c4a388c78d0e211c363c6870c833b07740ce419b83ba066a0ccc1dd0331067e0ee819e8eef1e243bb47798f121de2073c1e101cd1c3e3c6870e81db078407640e983c203a20a6c1df029905260ef81488297077c0a5475d8f161d72413c84b104d1fde42587f690c3229444a483d914a2182400c8a510011e9e41e87a6906320f441847eb907a1faa3e1c83d0f851fa644b87e88f83225c3e04875917621d2437c8bb10dd209645d88248cab233c32a488d919e2232442c8cf11092176467885c9123239c448488f91e2223a450c8b311851f9e45987e6913f231c45647bd918e1ef23dbc8d90f6d227646b88c08cab22a432a4617914e185a44dc8a10c2d226644f8616908f227430b48459136185a2f4c8990bd10dee423837a8f3321141bd40018f3200023d3c7a700011e6e3cd8000a4330e7490c41bf83b606fa0e0c1db038103ae0f080ea8387076c0e153338cea4cca633c5f718cd31fe0f28c7e9a471e446914d6783d2359a62fc1e918bd31a600c8c689073079c41c41ab803606aa49ac3a1126929e61ce8a78a5630cac94b48cd83c223325c3c5b5170d4a3e1ce928ea52b157494a527f83c64ac2939c39d24e549b6176926c975f48245d7410383d2040a07ec1e901f904060f4810087930e741e440ff83d203fa0d4c1e50351069e0f281a6835b07940d64433874210ca0ebc1e303ad074e0f181d28d471e5c35143c7873a0f1a1e6c39d0799133e1d184ce899b0e8c26644cb8746132a8efc78f23bd0f161ce83c487db0e7c1f643eb873e) (ReplayFast.packedGroup 6 0x13442cd84230fde191c12a94cb299b2d745aa867916c1532e3c98d3317ee318ea4380de97ef19f433d8bf68787041c31d863909a6133c216800f0786190c083863918c6133aa64c04d0cc2013aa63c631072e0e14137861f090a531c98fd495263d531e3188397070a09bc30f8485071a2c3c66ad2f304a92b561cb838d04b22b5498f824b04ce3352a62c397071a096423392cf130e02ac59854c39c4e326470a4c1b8f2e1e4c33e867f1835530621c8b1b297120ce1cb8393071a0e1412388329973091c1258cb8a97f189c1c6805700ba06b2a5ec013295d52ee3c987910c4e187c1c685a324d21d2aa5cce11087a377aa5bc76f1c4952d60df87b30c2d52ce27f84baa9631e4c3c894b0a46b48d420e54b18e8e1d242b582f7246d52be10f8204a95b194c3278deaa9570eb4a54c84d102d529e42891eb046d5296a478dd929472e4468d53b7a76e1072a50c38d070a0c22999c84d075d13161c68385098a4ccc1835239a47208f2991c6af26452086410823ca93f0b44107549d88f209ba9d2d3a510a5369e11f823898c3193c6ce4c45a43e369a25ac4d909692e863448ba097471e5c3c98c44971f1e4c630869117462e3a996c39f0c620e5c07f932d2525526e9738846975322e43f94ba38d222ea25cccb990f2e1e543c88ba2a93315d425d54978d1e2eb2a4ac6970d1a037aa49d3f710f552463278e2c97531c945d4548f9a722e4626c8d2e97172e2c3cb879117222e52a46c64f1c35522e70d876f1c3d52263278e3297231a3c5c854879a821dbc69e548587260e1416854838f2a52061f3866a8ff31fe46814de58ca23792587c7970f222c3aa3fc8b911ed2ece10f820c975747ac11e4b99a4121e5c3ca879117561a3c5d94b398d1e2e62587cb77161e2ce25bbd2090f2e1e445b9869116ed51f617d8848a8f71adc7124c338f2e30bc3c98c330cf62d9aa3cc28501fe4cd4080437383c2226c44c87af0f5a03ac1b9814ca8ef000c07f80fd051e014aa3ac5bf0b4d51ce00d83c8a8e30cdc12c546f8c6e10141f685590cd551b6114820ea8d70a1c3514a999616056c54c546984de0a0c107546786c20752a32c04b05e2055aa31c6af0b3a04242685369a6d20352a30c2850205517e12f9378a8bb118c20e545b84425094107820705ca51661ad82d0a8af219c20e544d8bf211fa9f8c1c704da03527acc64f097d224e3ae92e7108112fe44981f1097e006c0098017000a3d64329944d27e2458aa26cf411d7a37546e9918304965094a09825f214a08e4a25c02124714e4621e83b1083e13542b584d0912707c425f801b0026005c0028f590ca6224c8c18f491d8e509421e824b04be08e440f87c110aa1e8c038802f0759224e44982f9289610f4a269390a8970be47a0824b04422124a04c2bb041d224e44993f1887a4f9c9c893c38496515a9c8ccd319aa38fca0994111e35224e25887211e823af46ea8dd31126504c9e1879c9ad748e411d44bf9ad63d640f8944b082e12fc9f894092721514e110820ea8134f9c978d409047935ae978945303e23d64a25939127e235ac12593e728af08e4a04c25f284935aea2a93f1272235ac7ba94090746003c02b8f38a8ab191c1188409285a08141f5828d278935ae6b58e68a8a707c47ac8417097e512a449c89f10ce47ac1258443083a224c20f52f183e24bc4a28c221284a083ca27c25f05764d0aa26c24b27ce08ea449c5d704721a1c34285b304ee12442be869f1172224a978c2f903e2191c7ac92f104424bcca128205041e0d6c198828105ca09bc1cd92b91ad94bc632392f0a723191c6ea8221040a4e4410344bf8c8e0e8c3a693a307fe17cc0d583c9097e13a424e84592893486424253f18c8e10e421e822125e6081410393f1272150e626a84caa867167408493d498270e8c60952b987464ae292fc1d301a93d660f8943324be3d6296fc33105020e6a7acc64704423d6470a8e13082e194c8d792df287246527acc23f0496081400b8f58a87310f49f38238a5bf5094110820f06b6191c00d9439040a0a041374d6b803e4d52666cccf199a0e6a6b4cd6b1ad20e6a92fd4330ca607c496f80171e1e092c0f8925f04724134a269040a5bf5124110925f0c8e4b7c1028207047e08e49c8944d887a4f9a9c8c3311ba6509410782812721497e00d925f2897194ca24c6471bd237ac1109425040a081c107828106624e461729390a88f1a9c367874ea88b48e411c53cf8a6604f21d4c3a910a2219c20e845f279e0fbaa21c001109a5052a20c56102a550fe14686a2a87b49f43895245a48a15f2a1dc75b0b6620faa1cc647073e006c3a693a307fe11d423e81ab07924e842e38458a75f12841f5525f873e006c9d1925f07fe13fc43493af035550de433841e845f08bc1559306a86b15ac25c543384be50940f85431802e47ba1d4c3a907e20fb49e7c4ff279d50be1258070a85b191c11884090cdd50ae25b942987e2509e27f83eca84b08841065423893a1212a10c43907994ede9db886ca4a7494c108541f85f24d0a0f8c64f03e14eb620793ac83e307c4811541d8cde506e14393c4a827149c95d83ed093e504aa0cc3b109aa1342a0bc0210f39505621e83b0a8270fb49ea840527c1504601093558f3a4f2c4339354a8170a749b5d20f0f41027604e800301314c9635784d1099e)))) (q (q (ReplayFast.packedGroup 6 0xf041da83bd24e52f3e323838d072e09541a586310c3e11fc3cb8793179e20cc5ba8b730cf24eda5e7c34b0c62187c23f864717220e341cb82550ca2362c3c98651262e091c5ba4bada41e0a625d2c7910f2618dc31c874905ee1d1c2b587950e021c0c64c84ff057631146e84b95a40a107a5c8c6451baa1e5c3ca867307e2191c6cb834b1c0a10f41d6885123d6091c62d8238961b0f9c339434b869634ca40dc80503ed1a0e1238d9c86970d2c40d8b0d18360afc3448b0d0696190c70b86830f2e1e4c3168627048e365432684f31ba22e446284b0d9036190c58687551a712c3631386430c5a0d2c32284f30c8e206c31c87970f2a1e4c3c882bf0ede1944a4a86890d2a2eb46288c4b24361c043818b0d1bda0f9ca014b0d8f261e543cb8c6507260e3435c82b1179d213e15f87970f26525c5d2468390361a0c15f87550c8634e23e6c5790f991a0e427881b06962c345ca86890d06306e3218bff8eaa385a5cac34b116220c458f4b5d84be035258fc7950f2218e438182bb1b72190c32382991c2e0a946ca4b0d909e206c5868b1f173e1c8c34388b10f52525411b4b57913e1a1258fc6390f221e5438084ff097621ec44f86870f2a1e4431c870305761c0427f87550e4a487c3218dbe961b0e5c1c68b5710361c843cb838d070a2c3433c872506122d72586c7970f262bf63448b80959f1c843c98397071a0e1421a806100b60c3412c923d173e4b52427c81b06961c844278a1329161dbc3cb87930c5a189c3218e2d0eaa19146ed84f309b21a246284a1381be19e415f484f8c9e386c42786431c59213e3aa8687115e21543228ddb09b20ec240dc81b0c6e1e443c986390e8e350240dc84f1036213c2b5834b0c7218dc3c987910c4e187c2d28749291a0bdc32786431c5a19143238ddb1b3a136412394930971206e40d9488909f15ac1a586390f2a1e44380870309fe0aec4278e1f1b8a12ec440883105324bcc6d18643054a38ba453c05f01a9213e31b84c4903718e431b87930f224c821e1c76f25590d2e31b86390c5a189c1a5859b02120e6426883bd14250d2e1a58afd0d1218dc99183c306962bf4586881b159e0e141c6830d109e06c44538791072e0afc33c867b0eaa2dc45b1842304aa0964048864b0fc235ca567c385071a0c343c88397159e191c348825510662d8a40dcb0d0c6e4c8c1c2838d061a2bf41a588a70f220e5c64c847904de206c133868917292c3631b8c1a95fb213c0d888a70c6e4c8c1c68385161a0c3457e84230fde1e5c3c98397071a30445fa867f16ae2d7257ec63726460e141c681b1161a0c3406f87970f26189c3f792ab1822301c542872302ba35ea427c84f0c6e4c8c3c98397071a2bf458f8d7b0c86191c6b982551aae1d541238aca963f2bf4586c63726460e341c280610b3604249614afd878618e431b862d0c4e187c1c281d703a6166c0848399257213441e08a12909f0f0c31b93230f22187c1c6838502b2074c186884f0fde2bf2427c63726460e141c68159061a0f0c30f81d306961e5c3c9884f0d122c7c57b87250ca237e2567cdf91aa600a432388332889213e31b9323070a0e340ac830d0786187c0e9834b114e0e5c64c847904de206c1338acf05fe522240dcd0319fe1dbc15f87550c8633ea1a5c3c3114e206c6a6863706960e649918cf7161a11e45ff481b98c2213c2b5863706960e641e193231a9a38ac6b781b302d21fa446f872f0eaa206a630c63706960e6460d484f8c6e0d2c1cc83c326460e341c2843500be0c3430f838503a635346b78cf7036631821ccc0610b3610d21a5c8a7078618dc99186390f2a1e44316861f0872108c2138c630212134c26884ff09aa0ef41a584791a9a14ec6f58dd50e0600a415d839903620ec49d3884e87330e341c292c2869718c43138639114e108c08484d1077a117421383c30c760e6430f838503ae0d2c0c3808d2551318e31b9323161a318a3e5c7cb016d318e1e18d4d18c62ffa8fbc24725d9318e1e1861f070a074c45384230c6e4c8c1c684791a9a35bc67b81b3061a318671587930f222c3457a8afb0e462bf25abc64704a9229e31b93230c760e341c288a7061a18dc31d88a7264651ec5ab86370c76229c60dd3230fdd2e2e042810296af0f0c30f83850c6e18ec45381d3264618e43ca87910c62189c1cb8c1b171609bc02f80cf086e10cc22e8085001e132438086430c8e2d5c1238c6098370f0c2588d4d17fe530c3238d97048e1e543c88397071a09545b186df16bd2ffe6f580290c8e365c1238d6a878718dc991863b072e0e341c281070786229c95d830d299e53343f78c6304de2e2c6f58cf7259e009c02d8bff248610ca5ffcdd51bd618c43168415192e0fd460d93ca97172ffc5c54c638c6e18ec31c87950f261e44318862700be10cc007845d010a47dc997820b1a661c0c631867b057e1a3c5fe54cd8c6e4c8c31d83c3114e041ca66805b0c76003c00b864316ad5336a67863726460e1431d83c3114e0e3418687970f2618c4313839708ba09643f794cca99f18dc991863b0786229ca3dc64d0c92532c65c8b57871a0e5c12a8385061a1e5c3ca87930f220e4c3f782b116ae2d8c5ae8b5f16c22cf4347947aa997016c227843287870f0c29481070c5a189c3228a13071a0e1431b9323061218e43cb8793072e) (q (ReplayFast.packedGroup 6 0x43430f838503a605645bd883300ca06743f687f30fea21cc3d788eb0eba1acc35a86b7021a187c1c281d303ae01741e083cf0f2e18c43138393071a265c04c84550032024c06083eb07660acc5d2cba51791026604f87970c5a189c1c9838d0136026400c8017018213f415c8bc71792178c248868f08dd265e086861f070a074c0eb805d10661e5c316862707260e344cb8c451892006400b84fd05722f0433c8bc8989349941e04c45821a187c1c281d318871e4c3c8817d02f630ee3a58d40932f019404f87970c5a189c1c9838d011630ec0848997056613dc4668bc8987718c43138c37a43211524cbc62d0c4e0e4c1c68109056613dc4cb4c35833a2df646687af0fe52dee1e086310c4e2dc45bbcc4f08a92dd612f9252906720cc31886270782313c22a8b710ede1e5c3908afd0c3e4bcc5ba8d9d1b0a326421e85a11b2a15d43448c3496e3284c5b84b75a5e618c431383c1189e11541a587970f2a19ac1f8866d04261c8430f8397071a2dd412a8b690b42326498291f71bb52da63cb879316da2da45be867916f52dd641986310c4e0f0462784550f2e2bf43c98575186e32645ba8b76986f20cc31886270782313c22a87970f264c145bbcb710e461a2461d4b6d847e1e5c3c991e316d920ce31886270782313c22a834b0f2e1e5433583f10cda084c3908afd0c3e4bcc4198b77087a365ca6192ed096215d411f85a116d92dde1e08c4f1ba920ce1e08c4f1baa1e541e086310c4e313c22a8afd0f2610f45b888330c62189c1e08c4f08aa2bf421e8b710f2a1e5c1a5866d0cd64bcc1f882131b2e4bb433d86df18712a9e1a587950f262a9a5bac43d1ba12dce210845f29660fba585c011182520ce36f8c3e8f3f0bfc11e43c18c62187c23f838d072e4bcc12a834b0f2e1e54336883316160f04123879f161d2c2e1a587970f2a4bec979866d042637ac64b8d970046091ca07483386961e5c3ca92f315fa0e341cb82550cda084c3c988331b2e091c5b98b7503e619e4585483395fa0d2c97987950f2e19b41098833100e19446c5824703e520ce1c6839704aa1e4c3c891eb10ce1074210856b186e0bdc5cf874b10662ddc11c4c37847a08ec33f8bae973b092c66b4afd95fa38143c9862d0c4e0e4c1c692f3189e363c6e68b9d0c9e382c64c86ab0d4a37fc2798db51c22381c1588755054a13645e54b9d8c62189c627845506961e5c3ca866b0cda38143c8864f292a382c381870104160f9c5ce8695174130be02e9340984f302c0ad8aa29847149c2694c1b85761c0a5efc57b05fe48da5e7cb8118712e9633d8b4496db1e5c3c98c36963f092c9db43b5872e0e4c1c68385088610f4661434b876a1984323834a945318c430f8397070a12141378b0e91e3004499f434b869628a46c782471c0a0ed410986450c86373470381f310162024912920f16da0fb427f864f1c1632644788b1e96db0d2c57ecde51c0928a61da8213069618c431386450c86191c22a8a29071a0e5c12a87950f2638946cb8dd5087a091c5b78c1b16d928a6323838d072e0954318834b0c4e191422a8643076a084c57e843d174a0fac22f8a291b36091c0f98b0b883a480c4054a29887a191c1c6839704aa18c41a586270c8a11545c886310696187c24286270c8a11545b88647071a0e5c12a83b50c721e543c987911972015c6118691170219ec5cd80cb0186082c585809d012e1c0c5ef8c4d000a1b8c09d8a29022235425d2cb710f2e1e4c318861f08fe47f48f28bcf07812bf6323838d072e0954318834b0c4e191422a864307260e146c1824717222bf43288dca95fb284c1c9838d072e0e146c182471bb21e5c3c98afd0eaa31245d28dde984718c41a586270c8a1154323864307260e3415c8b0c98371adc35a92fc97232dc43cb868916d52e063ca8793187e19ec5b64b0d8f2e1e543c98c3b18721adc5e143bd8aee12e21dacb9118360afc3448c1b17020ef431c87970f2a1e4c3c88c4b076a2c3438043b58f261e5c60d8b8118960ef43cb8793076a30ec32287930f2a1e5c63282bf06964c1433986e107ce31621dac34b0c62189c1da4c1b97020ef45c8834b0c721e5c3ca86310c4e191422a8c270c8619cc62280df1886312461c8c2307ce30bc3708e2d0eaa306c7194c498696193c9824c438f2e1e543c8862d0c4e1c0464c83e709e631246118c43087a1ad46ec4c458c620d2c31384550cf21a245b84c27877a0d2c6228c271c221d543218e06988b2e441a5864f1c15309e3c887930c6e18e43a482f70e8e15ac1a587950e021c0c64c84ff057637fc90f8db4983718dc31c949529612e063228b80979f091c5b54b818c620d2c31384551722306c5e78b8098371a5415f4bcf8d1e4bba5c0c69501bd0ef6323834b172218e431b87930f222e043a387490ad60bdc1de92090782091c11b881f2406379420f869514250f066c784631b150ef6323838d072e09541a586310c3e11fc3cb87930c4e0ef45ba8c4b0cfa0ed461343bd8c8e0e341cb8255069618c430f847f1722189c1e08647071a0e5c12a834b0c62187c23f8b910f2e189c5b9867907792e061a58b911bca191c1c6839704aa2e443cb8793179e118c9648d8b048e4c5c15f868f17012f3e323838d072e09541a586310c3e11fc5c88627179e2ddc5d783c18cfe0ef68fe83b588aa) (ReplayFast.packedGroup 6 0x2f72192cb7b10660f0464c83250d5e29d2192c385072604341e08c9905a205cc107832506961e543c986d303fa2fb2192c3c102e60e4c627834b10661e5c3ca838d0566062c33592f307ce35040b980050c5a189c27e84d10c6211541a583c1073e1904258809916f61e4c1cb838d28c61d145e1825525560c948f28a97161a35ca0c5c005078218b431383ed099e0eec27e4173821a2dec04c81730ff2062c3f78afd0f2e1e543c88397070a3d6469e86ab0e061c046998a95154e09bc66f846704ce2e82553c34b0f2e1e5499d80d4952b0f041a587972905296e523811113991fbe41987950f223124a509313031235ec3f78e1f14b62a5499588331c3e31249898afd07822a5427f83ef08be23046e24a9595fa15dc41983c1069618c41cb84bb26de4d9c43d845f087253048f5809516da04045ae823894b720cc70f8afd078218b430f85371c660fbc370845f26dd1fbea5088330782326471986e30782326441987970f260e4c1c281090fde0b446e28bd917ae19ec42445e1952a2c140ad8bf2831705cc3fc8c490132062c98994a103122f8a0c5c397071a09640b987f90c62189c22c8c49013220cc1a5839315aa062c2f08a5b19721a9c1598208831718c4313845915fa0d2c22183b5199e32f41e683c91eb2062c5538cd694b70d2c1e081730ff218c431384591892026456a8397071a096441987950f2618b41c985e11972082415986d1189e13d22f0c62d072604340a987930c4e187c1c68a5b16de2afc4f682e30aa6044c5b385370dba178435986b50d6e13dc1598b4495ab261c5308397071a0964318862708b22bf41a5838509860c1c1e683b5152e342a530c7930f220e341c28bc4930f04242ce81868ff30f040048b7b013205cc3fc898714d601749968a6114530e5c1c682590c62187c1c2848504de2b546518cf7049628a256ac6310c4e116457e94c515a929861cb838d04b218c4313845915fa187c1c28443194612141378ad514c2493a535c397071a0964318862708b21e4c3c8861f23da1d2c2d18a6b18662a5e3cb8793186e2a5c54ccbf717e92a5e3cb8793153219ec583815b152d30de5aa8a5b02b62afa535c3c1193229aa619cafd0886329a4c3c98717c720cc66d8afd2426189c30f85a71af618c422c8397071a0e1412c830d16d2092c587816116a92c3e51a8ac702be2aea538c6af17911fe602b805915fa0f043fc8be3161e29c25f1c7f90c3e1e4c3c88627071a0e142588bc98b462f16183874a8ff318c430f848510661fe457e4b39897a168a587c05716f62c3c9798be2961f0e5c1c2826f0c62187c24283c10c4e2c3c59c8b7714c12ce61cb838504de18c430f8485263d05ce313838d132e05cc59c8179255529869048b3714c12f0e57e8a7107812ce63c987910c4e0e343a58177255529c625f94c294c31e5c9048b3882e7265c1e0839f0f261e44530874b001e189c1c68173255529ae36f8d7694c30f041cf8627071a4a84007498790662bf43188627072e0e3402c805d04b2116407f921319b6340c44bc24b157e261c05480a7276d21ce313838d0032315204cc3c1189e043430f838503a6075c02e88330132310c62440998c62189c22a809906961e5c3ca8793064a21cc44b8c4b1789225e1a587930c5a189c14f92f91a7213f435c8c2c90e70d2c3c9839707260e341c28d1126024be45e28d15054a34e2192cafd064310f468d41ff989e0f0204cc10d0c3e0e140e981d700ba20cc3cb809906420c94193887314e231245e18a9303fe48fc52d867914c107fe4198afd072e0e3444b94b914b629ac0ff8254912f0d2c3ca879307260e3435386d3055e005c44b83b514b50266086861f070a074c0eb805d10660f041a587950f2618b43138393071a02644398c4914e2265c35386d30da2313c27a8c9905a20abc0fe820e9787043430f838503a620cc3c9879102de05c461d4a71821a187c1c281d30f261e444cb8a7102de05c43a54a71932e043430f838503ae20cc43981d300ba31245498393071a29c426a86b528c6523c6ec801b05722f0a538d2d114e12a4e3188627186e1162538cafd0f2e0e4c1c68a93057229c433c8a6a9527005c00d9217076a2a4a53ac6df1c65265e4198d4090e7043430f838503a60e4c1c6816b0212311470f8dc5132e2a9c1598872932f371470f810d0c5a187c1c9838505a214dc71982c10a1629d2439c62d0c4e13dc71786b50d6e29b204cc5bd021a187c1c281d302b220cc04c86b517910266086861f070a074c0eb80990c62189c22c8afd069618b44398c33132e006c97c83b509fa31469688bc0932f18c4313845900ba20cc1e0839f15fa0d2c00792b9188a484c4cb862d0c4e38bc27b8c4d8d6e2f02619c873021a187c1c281d303ae017404c86310c4e11641a587970f2a313496b8c32989b20cc1e0839f06961e5c3ca8cdb188a312c0074c3386961e5c3ca8c4b15fa110c086861f070a074c0eb805d10660f041cf862d07260e3400792b9188a387c1598dc5154e14dc719850b1865312e0fe866c988b1e4c3c8817d02f61d2a439c10d0c3e0e140e980990c62189c22c85bd02b220cc1cb838d04ba21cc5e4c75d178f23ac3fa819a97870f041a58d39132f313c97c48738f2e0e4c1c686b30d6e0ae44398b4b0cfe2f0a439c6790cf62d0204cc5bd0322))) (q (ReplayFast.packedGroup 6 0x1e5c3c986891821051e1a587950f261e440a3870103f5051e1a587950f26051c0fdd4910da21b4c26a829f03170d2c3cb87950ca2193c6f8866d0cd6313c979821307e2376c6ce868325b5051e27f8d410f2a1e4438182bb028e36fc9638e17193219446f641739746037a0a3c79506961e4c47286d28133265c57e83c1028e07fc0fd8c990132062c00b8173028e07fc1e081fb0316005c64c8afd03e20c920c5c0990782051c0ff81fb19322dc457e8397071a09641da83bb087502661e0814703fe07ec3578b7101322bf43cb923f003229e400d88431972062c2938cad0886225a0ffc6310c4e116400c845483f7051c0fd80190c5a189c27a801715fa0d2c98092f9294a0c843ca8793185a314461541fb828e0d2c3cb8795072e0e340ff825d03f619b20ffcc33194e092c0ff443b8f2e1e545e741ff8f2e2dac5b881ff16e22bf43cb8897087507fe04c83c115fa1aac9868a951a99051e22081ff028e0f041cf8afd0696189c30f839707260e341c2800f0f0e015c02e82591066110c3d583b5163621cc2d18ccd0aee2da2439c3c10c5a0e4c29392bb018e055c09e483386960f041cf8147001e1e1c02e88730c820e5c1c6805704b252fc2208b7103fe2bf43cb88332576479c0638745152e32cc6b7824b112d20ce0ff83c1028e0e7c007878700ba21cc9868397071a015c12c844116e22bf43cb86270c3e168c5b491e9112e092c4194897952a2daa439c7930f22189c30f838d070a29c2419cafd1eb2335a3fcc24b04711e1e0a381ff0f0e0e5c1c2826f07822bf41c688c7265a09645148443166e493c1338ca28f0f0f040ff86310c3e121495d83850f261e44313838d179111061e086310c4e2dda21dcf591c4d07fe0a3809915fa353421d81ff152621cc671443b81320f0457e843d189e351a0ffc099028e31246a68afd0c62187c1cb838503fe015c671848504de119c1338b9683ff2dc430f8385028e31240ff81d30f2e1e543138397071a09640d68a6b179d07fe04c83c115fa18c4313861f072e0e341c2805900ba1164656825903ae4cb46718443112d051e0a380991a0d051e3c987910c4e187c1c68385020e04145e4409990662bf41a587970f2a1e4c3c3862d0c4e187c1cb8393071a043404c81ff142610ec22089b3132e051c62e8c650cfa2e1412c8255002e1fe459181db136e31245308c130a6e054c36e8a2b145e15346298d151a5e4c4427b49b78132051c3ca87930ff22c8c1cb838d03fe1e5c632867d170a09641c2805700ee289c13789b719ee029c5d847f9821a265c3c987950132051c1cb838d03fe1e5c632867d170a096412a80170c3e0e140e9930f188a31220a3c1ff01320f043cb8795072e0e3433c867f16fe0954a1683c1021a265c3ca809913661e5c0ff867918ae0e5c1c6867f16fe096412a834b15fa10f421c862d0726496c5158147190e325ca3987f9144e0f9c58e805702222a9c5f2414783be04343ca80990f2e07fc33c8afd088210ec50988330f0e051c56a8b1d022228bc5f286dd29092b5608689970f2a02643cb81ff0cf20e5c1c6867f16fe096457e843d0ff2346a517c5e706a24a8a515c7970f2a1e4c5158679145d26ce0ff8a1313661bb436e8099021a1e543c98393070a2b5433c82d117d12b560ff80990f2e1e543c98397071a319433f8cd516fd26ce27f81ff10660f044d9850315aa3264627930495ab387c56a8e1a936720cc27f8b0307820fbc0ff8a130bbe2bf42208443087602643ca87930f0e18c430f88a3113623e43d7877706d60d441a78485013e03a44d986791762030c4db49b38f2e1e5458e80c113652c0e6388c6f15ab1e543c8928494f312c45e141ff878218c43138b7703fd29863c987910c4e187c1c68385179213245304a27813218c430f8397070a12141378b9890e7119ca6347f98c3e0e140eb81d3188a48620ffc0990f2e1e545b88c3903fe30943478d3283ff1e5404c810d0c5a0e4c1e0834b14f22c6c92d8a270ff251cc3cb8c3917020e5c1c681ff04b2187c1c2887307ce30c40898b09188a074a54ac68f0d224eda53cc0990f2e1e5461c8b7114f21a246ea4a7981321e5c3ca81ff069619ac3cb879518721e4c61f867b07e22bf41e087930f224f9c1d6885110ce107c2b593830e9507fe04c88330f2e1e54318862703fe11545b88c390d1238aa53ac7970f2a1e4c60a867b181d1fe61e086310c4e2ddc3fc48738c62187ca2447f981321e5c3ca8397071a30e412a8b808fdf136446b43bb8dbe0c961cb838d1c4e0c9400b8259173a2e42192c397071a09543418b9082e707c4982409982e62dec08688330c6218b4313861f07260e1419280990fde11543fc86a50d4e14dc1688e3329720eea3fcc34b0f2a1e4c316862725d11fbe1e0834b0f2a1e4c316861f07260e3400d8a79055e0fb436986a50a6d02661e087ef02e60c943fc8005000602641e0839f06961e543c886ab0e061904a5d8a7510e6061c3a2818494eb2bf419083251a72189c31684f30c6211543c98393071a0acca518c4d18591fe641987930c6218b43138393071a38bc70f81ff08aa13cc6ef94b909b230b435b82b317811fbe627838507260434168832501322dec318862708aa1fbc36f93048fdf189c31684f3021a187c29b83bb1c36486c5818c2902362f6a1ddc6e10dc6) (q (ReplayFast.packedGroup 6 0x179c4234bcf83c6079400280031a12061c2cf818503ce277431081e9070633740678bdd0f062f3a5eec1e703c627741c187ed262a07042f38a250e8629d25edc001100a07a40f293cb03ee10e45ecc23f01392f5e32187150ce12f4e1a1837a90b34ccc42c4bcf86a228921e5c62f0c520f2a3a0c7410f052f2600c8ca4978b089c5af8054960b128c58242ed85da0b941074b398b7e17ac59c4bc38af212ea5d8c185175f171462a4ba388120faa4a5cf690366401212dc9790222252a12bc2570712096a5d0c02708ca2e7ea2b879c973b0e3c1c382e504b208025cdc27f09361a7a29ec2e30aa6052c91480ea8a7314f430d853897330e741d085cd08a92e5e171870e972717f40eb4b918af212e25c7c55d0aaa0fb25c2c51f07dd094630c86250909093e127825103152e06142809696ff12dc5bdd22b075d2dde02b826d019a0d741084b7180be11e42194b6f8cea49ba5b6c2cb04212dae28484b696d3129ca354b67843e004c3239425040e52f45b1c20f06b60b9404c4b618c9a081a5afc2e9041d2cde59b846708d6457a59bd16d08ca458a599c3650bfa0752591c5c30ed12c761af878283fb07f41064b0d84420bac1074b098c962a92583c7e902d12c1614280c301fd2c0e2f787430f0129ae1b18a6a95fb1d2c3a886a70ed52b561f583ef136f17ac4db4acf8aea4db2553d49b0eb92a5e2e78c548fd71fac4364a958026087c22d4a938b8e07ea22dc2050662081a22bc45b0c4a115a53cc013272529d62fc878294e30fd41d64a6b8bf21e12530c2f1027528ae2ba8996945316649ea4a2784560832509c43307d626de2ab830e9367119c21049978842495425d48e5889a0ff40fd48c786ba04e42fb81d689070d742fd8483090a075c24f813907d9225e1108670912707a40f38013043e0132439c3b1109f48ac25c48438612061241bc5f703a120ce2aa87db8be607ea3d5c59908691e5e21e841c83070d5c2f8818303a51e5602b80ef002223c404a833725551e4e02f867508691e4637c93fe8f0f155425e85368ee7181c30886130e4a0d1c4494771820e14a435684ce8d6f04b40a942dd85ba1adc38746b58bea0d7c37f87808d17159c17a81568d070a4c08146358ace054a318d3bf0ed518b60088c548c4f054c0ab8c1f09f213f408385290d5a16fc269461f8a620fba262c7db02911106125942f26c208e221dc64704050f062e085c709a10e6e04d8095051604021cbc0250f8a1f5c05b937502490e4e11482c9041d026604c92de871b02649f943858132504a1a5c09927410c8604c9324862302649f0430381320c0a187c09918d50afe04c8bd2856f026494442b581324a42158c099253507ee04c8634831702641cd4173861e0df418840df856e0e1c15a409983f6026406f8675098a05cc35387950f260e5c1c9838d1c4e38b46e092f304aa0ac43418d9d054a062c5a686b5169d07ee1a587970f2a037c33583f10cda084c15f81730d4e193ca568dbd1c4a313c9798dd51b2e136412381fa857f026406f86752646131431841ffa72e0eba0fdc2a525b505ce04c80df0cea1e4c3c8838d070a1d1c3a4859f060d051e123935c81bf35043c88397071a0e140b980df057e0c240a381fb1b79051e1c68385028e07fc18486a502e60afc06f8d410f220e5c3278dc103f719ec17d81fa83ff0e341c2830903fe4b4c6a081730eaa0afa0ffc173057e037c3c88397071a19ec0fdccd516c505ce0a383c108760e341c283090d4a350404c839703fe07ec3aa8651292a1a546f68173293a4ce20ffc689087507ee19081fb08760e341c283091a820bec0ff43218f2a1e5c1a5866d07821e4438381fb1a822e7c21d838d070a0c2404c839725e6082c12a8321171e108ca4a8b9a83f7350421d87730ee20e341c283c1061207ec258809906961e5c3ca8793072e3044348868f17262ff4137809f08f2032c57d933b0f261e5460a86dd0f2218b430f870717b214d416b810d058a070c400883688770e341c2814707820c2435281fb096235041a587970f2a1e4c3c8862d0c4e38946de875505f619b42208c03087613cc27f8c4f0e0e37ac16792fe88831e4c3ca8c151c4a02641a584d509b21ae46ea8bbf245e49b49678b6088770d2c3cb87950f2635040a383c11b7a0bec1c6838506121a947128755182207ec33584b10c7a02643168627180612dc279887b0766236c5fb872f0ad62b3a1e0d4871c4e1b7c1e08795072e0e341c2830914ea33545af43c19a82521c17d8dbc83f7051c6a0844103f61aa435683c1296e38b21e0c441028e07ec3568d4108760bec3aa83c0887710ec6de43c1a5e60e341c2814703f60c2422086ad1a821e4c1cb825516c2091c341876f1b2d07ee2208d41028e0e341c28e1507821a9470b83091b720bec0fd4441828e350415f84410d4a1ab45ff4441888218c6a468e148883051c35482bf1a821d54966443b8ede37021e0d48b1c290eee6138b18876b05745444147828e34ca192d2d704a9051e04c83a1069619046a081470ad602641c68385064a1c8c06f8b71084a0c243458b32864b35040a38b9f0f2e1e4c1c68385064a0c2460843258d120afa190cbaf109d051e6a081470eaa0afc3b7838d070a0c243ca879103f60bec6e0870103ff0d2c3cb87950ca21a2434a8daf29024ce20fdc755057e) (ReplayFast.packedGroup 6 0x1cd45e8878484f3078c0f28a49068a07a44b087230c660c6c1618aa105c6154c3ac82790ea61d2c2a982e30f1618840ec8383268a235438886dd0f091d660f281e30c420e0c53b87810fc2078c0f28a490bce1e2c0f4896103b2314454f827f09364d1441f88d50eb21c4a628c633072a1a8a53bc78b03ca07a44b081d90c661b7438888d5268a09e613c827f14be50fc54f42c38ea61c8c161874b077607940f4896103c629dc54f86790cf6178452f8beb193a00cc0188a8f0cd229525f5c1e90c6618a40f38beb0cd2103c920804c97d707a41c5839503ce0154027823117d529de0f281e912c2079c332866314aa01540188c9c858718841c1878506361e2c0f181e514920d140f489610e46076431983950dba1bdc53b811105aa1a8c54f827f05f24d1c99382c2877718841c187210f060eea627c1e903c625bc13f8af6950f078c0f28af902ba2a1a1dac1e303ca0ed2626c1e303ca079c4e2815d13b5302e0ad85bd16311c8e0f181e503ce27940ad89ce8dbf1e34171855325390eee314838b0e421da40f481e303ca18cc3f083bb0e46268462686df04f209fc91e943f180d1b7e0f28a830c520e2c3908769181616f419381e315ea179c1a881e7143607a44d0878903b2313c9a288fb249a314460386df1812198c5f884990aa220fa628c1d9268a22fc0f48b9b1341313e0f18af50bce079c50d81e913421e240ec82df05c62ca46048665180e126c334869f17e222f42a888a2989b078c0f287e10c520e2c390876907761c8c31983950d461a2460343bb83c60794394872507751c8e0f181e50e460ed61da8afa9897113c00c94cb086a2dc415b83c89893041c002822b041e014c33882e90c6931165c781fa98870fac1f783f109fe2dfa61fc94b1fe130ee81284d9203530e60ee81e103b625440238a3e986717ac29a406f83ba07840374c318ac2055a616c1710b8a06b2615c1390bee074a614c5430bba185a612c091152d13be27784f103f53056123823a98230fb424f83ee980748b40fb4bff8ab615842654bfd8502094a42cc85907c91f2e3e5823c97ef2f0c2bc927497eb10d424e843697e700541e3437f98ce156c097837f02a52fb62e0845897d3092c2218b9497cb007c233920a97c7001400192be97bb17f43c04bdb8c7a134a5ecc44f08612f2633a94049067127435783c10d5e4f5441984d096f714941f741ab873a06aa590c01123dd2c0e25c92470e5d28961ff86450cdd288e110866e940707a40f2838b0c6618a41ca8455013a280c12a4a21800a025250ec24d03e5280e0f481e5002e02524d5c3cf090d26a61ca838304dd12d626c8b7b096926961c583830611266e285921e928b078c0f3810510870b3c09d476789ee0f123a1c1e903c6033a39ec1e903c60f2e23c80ce86df37243288dd286cf07a40f181e5000a025421180ce861b485414d42158ca233ba050c3f50141070e0848987108506660f181e7020e2c820a2c7150da503a66f386511c2503861098670814307a40f180a112e2079c4a281e512b23294008801717920014001839107160e541c18c7b18da34646888199028a0f2c07489a51a0a16e42a6813b061a0dbc07081bf1a12179c0c28367135503860f481e312e2079c4a281e512b207641c1815b13360d9c4d585e70386007c0708bdb05be085418f860f829213163d6932886df1fec3fe924b0f5a067c1b7814886cf1bfc581430d86ce0da4262819e828b07a40f1897103ca25640c389a902ba3422074c391194a0e2c1c18395002e34440088c7b01422f2468c80e90426083412f821503d2078c4b881e7128a043c0a28005033231b40f2895903b20f2c4d285b90f3a2f6c8f5831f03da067c3fa837b068a08d2074c1e903c625c40f38945021e03a20ccc1e903c625c40f38945027a269c0898d04814332940088c7b014200c4016838b0722005c1ca83831a222f240708d1881d30e2c1c8839507063444070c1e903ca00049e5880508722f640f940a1994a2f240088c7b000a078c0f281e7138e2774050815d144203a42dc80e081d334640f181e7143a0ebc1e58857027a1e9c0108d0481c332945e48d19014205640f381e313ba07944e3815d02b628540708a21002e03a40cc873d17ba288c47587f5109506660f381e5138e078c4ee80a102b2056c50a838b07060c32074c391071618a40f386b309b20ae46968a030b321aec3b38a2281c3079c51081e313ba07944e386210c52169c39087430e7a289451185e706a2212c3f688ef0ef2193c3bb40a183ce07944e38bc9000a000c0f18d09030e03842dc80a081c3079c0f189dd1a3228741d783cb109a04f450f8d0502320002050c1e303ca00140018ca51a12061c070859d002e0e441c5862903ce028435982b90ece280c35d8a228143079c0f289c703321fcc3d787f1110a1fb498a80e1096234240f189dd000a000c27086010c1e02840e0836b01d102860f181e5030e166c693856b03ce277405080a924150386001800503ca078c6848185030e079c4e38bc91a3218bc31086291a5a13d450e85b909b206643fa88eb17ba03842d04bdd8e421cf45118bcf864e1d72070c1e703ca271c5e48ca50c5e18a427a8a1d0b7206649258d2d1a32135c001800503c634240c282f7030e15ac4ee8c6d002231ec0ec859f1a7e2f3c05380e11042))))) (q (q (q (ReplayFast.packedGroup 6 0x79451e86330c52019403488e315d906d60f181e912de126c24c8af70cc62baa016c19303c607940ca8a3d0b6a07a44b78c4d03b2228c423861711d6204c925927b0faa1f8c0168af70cca198c5568aeb05be1d62016c19303c607940ca8a3d0b6a07a44b78c4d07760e2c31986290d3a09fc01686b30ed60ed433c867b15da2c3c0da8af1036e2b6c16d8c3d0eb201944718aea836f078c0f4896f07220e2c0db806501da00c415c81f9155906de1c586330c520e5412e845d0c8e07e41d9866e836b078c0f4896f03ca28f41c583950d76212c56d806504ba07ac0fc8aad00620b7c10c402d83c607a44b781e5147a0e2c3148bcf15f61dac36286c715e22b6c16d831f0eb200b20cac193189a07a40f181d903ca0e2c314815d0bb6255c0da87e10f123144542849b032a1da43b58afd0d6619d40db8a870d8a29fc2d7854d108e349c93d857709c106de0f2819302ba31442ed81e3036a1f843c48629071606543b586b30ed22bf433a8c4d05c6154c31b870b03d207944ab8a850936076431986290cd61c4c46988a30b6216bc53e91f914fd06560f481e5032605744ab8c51150a126c13f81e3036a1f843c481950bb631341dd81d9076a1d2c2d9867b0cf2296453e81b7150e0b8c2a9883f11461d6c4698712836f07a40f2895717d63274019803114f619a452941b583ca064c0ae8633072a06d43518a84836b06540c9815d0c4207941c187850f061b740db8a87037216cc5448735036906e60c98c4d03d207940ae89570936176c0ec86de836f18841c1878503d207940ae8957093609fc3c785db189a078c0ec838b0c52079c518832514e60504540811105aa151c38a876b1a9e50ec1da41b583ca247c1c586290b6616bc5448a7f0d821daa0cac1e903ca064c0ae8957189a078c1b58351037206d41a683490fc2298c5398c5114622a14543849b0a7a00c41058a52832709e4319839503261a8c603419383ce09e450d82ef1812154c171831703ca2a0c0f489a103c62bd40ec838b0c520e5413f849b037a309c3b4876b036e065418f832303262eec5ad92f700622ca40fc8254836f24c40f18af503ca0d4416187e0832b06dc24d827f107e0dec0ca87d3263a23340d98148836f09fc0db41bd84fe154c171832706d206de0de81b70c1d0da619385bd093609fc2a982e3107e06d43e842ef862e09e40f38a1b03ca2a0c0f489a103c62bd41dd862f072207641c586290c220bbc16f82d505b62ca45ea8bbb0cca28c460387e10936179c1b4876b0e3e19a461386dd17e216f42a88a2e86d3079c50d81e51506078c57a81d90d661b243638c01184e16e42a68aa6862f09e449881e315ea0eec0f2838b0c521e243c58c730fc2309c39a863085df09e4391861105de079c50d81e5150607a44d081e315ea0eec0ec838b0c520e541bd884126521f4c98e836925ce203c5f885e1165200c44528c01062e1dac61386630432301c0f5849b0cf603b45ad806504b9178613c87230c220bbc2f0472383c62bd40f2835106921f845188bd48c23079413c8a8303c62bd41c58629063e0c9c5dd8775184d17860f38a1b03d226840ec837b06d219a45f84369a63a15443ac43178d661b1461385bd0eb90bbe0f489a104f609fc5948665180d09e61dd81e903c607640f2872304f2056c18c897b05de180430886070a9a151c2a8855316222c4c57f8b17062e0c943f083690bc24d1413d827f156a199c58a45e183c60b7c3348ab486d318bc1c881e311f623b43bb86dd0e3e1acc362892c864b18841c186f50f090c5e0f181e506820d1c5738a310fc10bbe0f1827902b607a44bd83190e4607640f282ef156a00c413d82df062e1f846288b150f1e126c192834115ce28c458b92f705be09ec01881e303ca0e2c1ca806500ce2c3c0a6825d0fbe07ac4088d5a864b0b7c19243178e460b7c0f481e302b625ec18c81d90f120d1c19242ef83c609e40ad81e912f61c8c1dd81d903ca0e2c31485e1062e0da416a82e305b62b9c58b8ae50cca2c5424d8a310fc20bbc36e86f91626177c3bb88f91146302c3bac6c70ed50bbe0f181e502b628c43f081e912f6126c18c862f03b20bbc9ff8c0b16321d2c3598e310eba23a447588b911461dd45cd4a318c420e0c37b8784862f09e40ad81e3062e0d0c1a08ad904162b9a262c2c30ed50c5e13c815b03d2078c4bd8633072a0c5c13f84c4925b1d7458c431783b209e40ad85e106324ca43d68723062e0532016c14d1552138c01693ca8eb300cc0a645e183c61e3c3c68b150cca2c5a18bc1e304f2056c3198395062e1e3c262c6a316290c5e13c81e302b61c8c0f4897b005a1e9c42b888100662bfc4968319077618bc0ec81e50c6618a49a2932906f622243d687f502922aa42f0831716220eac1d98ddd08aa198433a8641277e1abc2794317955207a40f186330c5216e4518819f00ca4d4c22e845919ba0e9402f83cb09be347c28484ba84f31c8c0f481e303b207941c58629149225841a2827915461dac18b86c70d8a29bc54e831505b61534636832514aa199454f827f26521eb40a680330cd22a3a192c03104f613140a6431783ca09e4551872315420b8c2a981e515421e34314838b0ed61acc0f18a49068a07a44b081d90c660e5432187130d46235454f827f268a0c5c18a8a5f064a29ba161c6210706) (ReplayFast.packedGroup 6 0x2ad61528f6a95472a8c7bb4aa7854a2a1a551cf6900b618dc5518853244612e425b856b09fe10d421b8bf507da114423b840519ba07ea551c3af07e20fb427f83171ed52a86107865f0e092a7e42783ae950b20c45424a9d8aee0be49134a8f8aee107a544c80b105e2a1e54281f490ff214c9118b6a903718dc21c82ef0ad612e443f88790cfe206a18bc2a5096e0c5c43c8805109a07dc33f83b094df21549128a6e950b084ca04829895073dbc540c6511ee929fe7e886511fc929f65178409174608ac238820d041e51ac308867294f708ac0294a779f4219447d34a739102215c537c4b707ae0eba531cfa909b23e92420c05b0c7218dc4208599086e2fd42fc848694bf1c0458e870494b3101428d83ec94ab202c0fa4a538b7e171c21a4a4f887a106a524c7a7110222ea522d4151ee128fe0838f64947b117c5d148338b321b3c4198436947716fc0fd4a31900a20a49084a2f88120fb250dc577241913ee436841e89f313ec31184f894273f544d0c2fb1259255e17c8931a6d64842496c2471806305248fc7190ce523b622881fa91d3169401648e5854a225e17e8579244d212e4db84369083016c2cc86cf08a22f223f1c4d91eed1f4e2b587d28fc310cc3efcad5086d1f76014850927811f4e21c84348fa321f425c42c383be0b0a3e7ca1307dd0b4e3c482d2864b077c192421983c208620dac1df0369189e2b086268dbf077c36f47ab80b6312a3d2c48f18511e661fd88e48f231e343e84573893a15ca2b8c6a90ae10ed613b83b48f0f0b9c5ce436780120d9a3bac64927b51dce2468c1c869b154c1a647598b7a2f3a1e5c05f07951cf60838c228e47016c5ec46b785d21ada37dc5eb0f0d1bce14086a28d9f19d43d546cd8c8e225a365c35d18551b0e19b8c248d07017c39e466386ca2f7231ac365172518c64498b668c2315643c8460f895e1a0a2f0c2f50c6916ce2b294648b5f128c07f45ab8c960ab410145a983ea0a947bb45738c4a18ac24f83c9078e192427b457189da133c002928a8a7b16ac30c85a8898b0b3c10843bb8a9e1c421dac6930d3d0dae1c78389055d0da657480fe86a317bc3c1434d85c61c421a4c53107d90c7e394831e864b154c17187dc86471abc320421984f600c416f87991022086218fc3470eed0c6e0ad8a6e862f0a943d284b6862b078c0f3800502790bbe02d843485bb1ccc9cd42db804a482a16ac6ad0a4a134a161c55327690ae60338a7c84f307a40f3840f009d09763fb819a83f31fec0ded24b033506e632187150cd506de32187150cd906d61718553253d06565d4819a805b00b40f181e5031234220c9c0570e8500b60ca81e5032600b40b081e903c6057c4a88c511496126c13f878f123a079c4dd83bb0c5e0e441c586330c5206d43b58a4f0b660c6c0db87e10e960d1c71486790d1e290452181b90a9a151c2a88553148a291c51f8a4d07661c7c32e86f324ce11520dcc1e303ce07944dd862f03b2211441f88ef05aa0b8c3bb8a3b149a1b749ff41b783ca064c016816103c6057c0db8a390c520e2c3b58a4f0b6606540f4895118a2292c24d827f0f1e079c4dd862103b218cc1ca83830f0a1e0c0dc86ab0e9e226c33a87af0cf219ec5208b0f08b2095403281f901da00c451941b7805a078c0c9816102be0794314838b0ed6293c18d85b3032a07a44a88c511496126c13f878f03ce26ec31081d907060b6c0db87850dba06e444c883f24fa0d0416e8a3b146229320dcc1e503c6079c4dd85470aa6291c1928a4c836f064c016816103c607940af862907161dac6288a4b07761f843a586891c5106d60ca81e5032600b40b081e903c6057c4a88c511496126c13f878f03ce26ec1dd81d90d6606d452785b306361d7447588a30a9a151c2a98a45148e2934364832514721f8416d8772836b1acc0ca81e5032600b40b081e903c6057c4a88c511496126c3c781e7137607640da86c70d9e293452282e30aa616bca1e8898836b18a41c58769032a07940c9802d02c207a40f1815f12a23144525827f0f1e079c4dd83bb03b218cc1ca838314720c5416d81b50fc22bf41a3867506f64d143e988fb0ef21a4451b826f013e2334032845904b229040358b0e836b07940f1862907161da435381e912a2126c48e81e7137618840ec83830f0a1cd436e86410d821b0c5228a4d0b5e1b7a0cac193005a05840f281e302be2474310838b0c520e0c2ea85d90ae615c42eb8a470fc2290c3c287830dfe1bec0da8a3b0cea19043a7876b0d9a28e414a8d12805b07a40f18633072a06544b7802d09361a8c57b402d8c660e543518193189a00b4543855303b2078c0f28195147a16d40dc81b70fc2176445188bd03d225bc57b8689173506de0c98c4d005a2a1c0f181e5032a28f42da862103b20e0c0db87850dba1b7a0dbc193005a2a1c0f181e5032a28f42da8c4d0baa15cc2b885d715e62bbc2a981e3124a18841c5862907061e143c186dd0df606d433a874f0c821dac35986cb172e4b8c57841b58c4218cc23f85251bf900b60dc81e3032a064c0f281b5036e00b42ea85d915e60c943f041b983c6065449283bb03ca0e2c31487890f1631cc3f084c515f506de0f18195032631342a6855115e22bac0db8663189e078c0da81e912de19a4556803105be03b43e7880f042d06de0f181e912de)) (q (ReplayFast.packedGroup 6 0xbbc62b879494ab4d8c52a4a49805214245244c6b87ea136443fc87f075d1f462bb87d0979f09545e74c658c32189423f4c638c8646c2630cbdd0099308e0048c2296af2d5c4284c5d8ca2417a62cc6512329315e2e2809498a719448e94c2381de308c2f880ce98a30a140c54c4fa09a31363279050984700246114c4b89b2413a61ec645185719448204c2989b2419a613c4d90fb930963289140984703bc8fd80cf183b0d840e94c0b98124072439c0090c6e10dc219856b087221ca604c6512045301ea1b8850980703ec3228f6c97d74aac0488bea97e34aac0448beb8b8a0bba5eec15102a615940284bd98aaa13d25eac6190c4614d25e7c093012e173c9554bcb8bda51d235fcba30456083410786110d7d2efe12381f710162ef642a9225177750ac1d74bb98a4e0fb25d4c05b11da07ec238843296cf10f49aa4b1d81f2121257fc47711d92bd6002840900a503ee06f80fa95cb07940f4809294ff20bc9084a1380521e8a44fc1f70d0e227c4034659a43a12da07dc0fb0cb1228617c88310f4e047414e482987ea4f2a37fc2f90dcb091c330d35d0576212207dc3a519ba135431c8ae501f62c745ad8a7f0ea219841f683ef182228bc26584cf056a04042f68009000a0c3c04a4661874a03ec5728b1d1ed2198431c8b5b14fe1d447b58ab51ef2135428f86ff10521b94a31864f13423fa2372cae509aa18e42688f6b074a29fc7b48ab51ef2337432786e50c4a169c0f88fd88dcb18e4268832103f604040b983c10b8a027411f825526960e1c16086e50e3e2d9c5de482995ca3da47b58ab502123d9c3b5c2f912591d461c0838f044a527a37fcba30b52121207dc6611ed203ec57a45a9802208ac07c841100a114ee315853a81f73dac55a8ae509aa18e407d84d10b52160c57f45a99ed62b9455a85a909aa518c57f45a989aa18e457280fb099e13447b585eb0b4e2ad42c782bb059a1bfc3b58299071220a440285a9042622822c7c639177103ee57a8ae51ed62ad4002800909aa18e407d86250b1e132c2e285c101360e6c11f822b28124d2a2c7c1090c72132457f8bb90c7218dc37f87510e8e0cbc93440fb89aa2b940848107156a3dac66e858f000a00241d2863914262ea45508ab505760b3414c934b105208fc40285a904260834137838901f64aac0494ba995ca3dac55a81090c72132457f8ba91773083c10882250cbe09bc5d5c3630e052ea631c86370dfe1dac3a8832f0e8d2bfe57f82bb1703091c9a54a1388aa2e022c7c6390a42132c2b5858f0bde284c384865105760a644178fd9240648025c0c3930c7207ec28a87190e0a15a415d82cd041a4d2c137823f17010d4e1a9818a8cc32b9466e863700b619845ad8b8511da0bbc219858108e207ea476c44b11d92e1623b8b848cc33da457284d50c722ad47b5866109a216645408a12860b0844182820c961f08ac107466195ca2ad466e84d50c7218dc57a8ba5099616642c68581161e07ec38c8a5e8ad3198411581510ad12c3e002805b0c6e112c2198b0f15fe128c15d8097047e4d2a5d2c05b0992145421a845117512b963f18f7294d30d4c5d24a398c722eaa18dca69063628e40af8ae48637058418d4a6994d22eec0ae8ada975b0cb49554bab8a262e3c2674a7f820e149c53f4ba980b61f6e21b8bf50fb529861638a61041d2e961aa8210973b186430d84fc972f189431584fc97272ee456d811314012d9e7c082f91ef92ca6174815295f7025419b8096941328240898ae094ff133c5c984d28d7f0f9c57d8b968cb31afc32c83a50c723da458e8a7f10ae20344188b5b165216a4109820d041e2ad40fb823f173a2d9c60884550b8e17042654b6796b64ffc1ad852705a20e3c5cb83eb1746100c5b381010782173c004800501252e7611f8ab5041a2d6c58e8639173a0fbc5178c11174a02741428100974b0ad426585cb09f92e7611f8b5b041e4ffc106835b0a4e0b441c78b9707d62e8c2018b67020202742e585d1179619fc5e04ab5956a3dda5cbc3e7278a19ca2d4c1f50b522ad47dc4b938b7e13f2594c3a50c7218dc594844b08a213f45b383ef0846132a5b3c5270a3e07ec67e8cf919c24e646744b2980b610cc23b8b2896b7144c20283ec94ff0e9458e863707620ebc21c83f107da0fac28f8513165229fca0a8fda96530bbc238858103f633f43278cf4963b18e429283ed07de304432e84050e0a1c0416685f914ea121402d86cf08a2166427e84ca96330a141374b17848e4b7258ac3db0f452c4e9fb885094ef3fb43298fd48d7f3ddc35f8a76962306840c54a7794fe29da404c1f5175a202210ac21519e92c3e7d886511f6d2bfe31c820f0422197c38287030a422bf61b1878295f70a1c3394a7f956a29fa3b5c6390c6e1dac934874895ef170c3b14a7f9ed629147b848a184de083235fca7f0d7e1962420c4a3090d1afe53b8841156a2bdc21c83b110a6228435f87551ef52bde31b82ef073216043b18af7125a0bec17c8f9a95ef05cc7c78fbd0eaa0bfc5df4af59ede2bbe3298f7895cf097c5d54ad9887a5054a21885107c2515a541c76d0e05196654186591ee52a8e1528a44950b20344188a868cb319647bb4a45a82a10f442b8a8525f919665518f69074a13e455a8a4510ae214c4069223114207dc25b86bf047e13fc1f686591749) (q (ReplayFast.packedGroup 6 0x15dc6978643020a3ffa6b9c5090052025c18b83d310b135be7f881072041356e08490209a73356c69c81071fdd356e0ac81091a71355e80681051ff1354e20f886507b64f426a8c57724ae0ef626c83bc9a9f194482b4d4d8ca2470a6a3c65121a53506321913a9a67190c8124d2f8c86404a5bfc4d916fd2166321905887a71e9c42b886d087a10741e983ac812f191c04b8c089053092c11d409790b2025c4148cb9820e3fca414c8292062025e65c88591052025c1528d33048a4d6a3e1c7c300e532e642c8829117f34540838d4090b3216469788590052025c78287a3101632e242cc859054a00a404b89571a1622fc0848f009a1709148f848bf9052025c786485990b200a46858a13048a47c415088be9a83190c7ff4d3da132041486f4d399ff604148074d339e1a041c77f4d2f8c8a40aa68dc5fb03a532e6000884d0f3a1ef40028445049a4f2c538807103e60fc465c8e5e9a2b190c8304d118c8640d2685c0970c863c42683c6511ff920a64148c3c9a0719448ac4cff8b9e06a267ec4d9206933ee167935c905312c441448d789b22daa414c82911ad33e622293ea91af33e4321903509b2111446b4cf98ca2025c7874ce194260be46534b7f87c60f6c5bf48eb809a317c029486190c223aa65bc4d91e2120a632888290c8e191489288290ca2025c3218cb7088a191c3228c3b11af235c1f193ea99bf191c7f84cd78c6e00249f587a708722204a1a8434996f191c7964c598ca23d0258bceff020a3c02414cb1705f207ac04b86370012316442a92250f460f8c1ed84bb0ad610d421c83ad0c8a20a442c4c59903e20bc321823b242209147884b17812e18dc0048b1710aa489462c81050c8a1e8c1f183db097615ac21a8439075a402262cd22510aa07ac04b83cf0c6e0024321864504ae037c62c82450f46284c1f183db097615ac21a8bf5087211741d68bd5214e0a945a34c599e2212d47834b179016207c3218b17187f0914612c239182b32dc50e4ba58426083258bca6f1e2122fe457880b0ca222fa537c2a5151122fe3d3800110ae1ee4126844503e61a141d68a7100e209ec8ef8795842e205445f44b589b229ba04bc645012e40ac3238795096a042404b900905f220a680d9211105647ac60a4795812e337a25ac09718b106460b487e9105d025e58b8097020e064432186470f2a12d45e084391052397a58bc1910c8e009c3d1881f1016406411ac2471b41025e0c88097206106463238643032212d43ca8439046a04240838ba5162e3fc472e802910512c5e1528b17004600a43b58e70962f0a944ab8e5b162e29c25d2cba5004600a473f4ba5905239aa11ac643032212d421c8795012e418461282a519ae2154544419199c22e94084810719f2009c3ce87e50f4620bc40f879b0f8a027c0028009200a0be414e82bb042230fc12f8163046a06440584cf9854a009c67bc7a315112e9667081070212009c32186390c6e002467b8d9921aa423c17c8c9903661e7441787e527f605a48a6856b174a10d4265843927d933de08480270c861e8c40f901319eb0be460a4ce1812e190c830802719c1338e2cf874e99c34084651c2a51945337e321904299b71944808419181ae064411f809298b3025c62c4cd794e2399a66ac6512201333e3289172998700a4235826703661f2a65ec59f086d227e3a9889e9783008c5e04cb98426035c0284cb396ea08f2656c247269d329e40f823a9947091c8f84c99804e1e8a64bd0f305f245725fbc65121492fc63218dd690370bf45fb40978ca2025c40d48598c86191482140978c8e18dc5f882ef001210cc2f683cf10b2027c04b4c879fe60414803484185f208ea04bc841012d2fc63218bf110b131ce1158bfe98db0be462bc22b1853083ca27820c98473fc4601c10520092fc621c802717e20f5c9e54bf18ca210e461488d6953f041480848598c86300c25a8bf10f2a21644398c6c90b311ec22f84390ca2194c6118859075a215c4068a9f00464f2a54fcedd054a4e5242cc6391b7645dc758917911da136463580230e32216484d84ff153d308e32883f507ae3b7418b8eb090e713644394c038c8612d421c87950ca23a842b4c023105112d625a856917e12f060148e748ad3194c32880090c6e10cc23982ef0bda0d9c04b80c30ad23ff408384c523a115a63298651021a417c83484c9098616041c9820d03f6197c2b444b58c862fc43ca84b4953f0b3c38244b5896a30f240dc645208112d631b82ef0ad6300c54f86530ca2308c1d284b1001218dc21982ef0ad6025c06f84f9018612d47fe8c57054a136440d8bc098af13148eb44b58a1212d48334c238ca20fd41eb8edd062f136418b4a9f8ca23ac454f9176980719448a38ea1153f13641fa8a9e97e3190c07d86370f2a2fc42278f6c97e3001400482ef0866025c251810107360e240ba8bf097ff0b3c1074beb901607da04bc00500122ffc04b8095066e2faa3cac005001218dc3ca8c0301de2ffc62b81e7184610dc23d88ed082608ac0284c6d8ca2419a611c009084605f40674bff800a0024177817501291e5660180090c7218dc077879518da042c62b81e7184610dc23d8bff11d9308e2118c2298e320c44704c6f910212e2636c0090c6e03bc3ca8c5703ce049c0a780cf08f623b262bc00529911e5607780050012) (ReplayFast.packedGroup 6 0x25c45f82b51fed337e7fb81072095301e2bc875505fe2c0a57fc6471b7929f621e8c06917f0ad445f8c8702b222fc15a8cb90c8640d45f5902f15fe29f4819864f1a5e40da53ec8bf056a32e43218cfd206a2fac8178aff1f02337c00f8a7c9d1b3ad4723c64f1d61375e7dd864f1f6d365630f85b301961312697c6390a6216cc1678d9499bf18dc00487a71bad300e327909c94fb29f473a48bf99be22fc3238c03020a0ad469c8e331a5d337e66f82b5117e34e43218fff1c6713645dfc2a5177d337e15a8cde9c630d8c53a48c185f215dc9ac84ff07de117c460945f246d365659987089b1f0be47184d338c9e409a45fc8bf0c8e1bfc17c8d3309b238c46b948bf856a22fc0f58d94917f0ad46b78d8f117d291652284c49c631ea44188cb29b270be46594d77803e39ca6adc1071ff916ce16785310b660d22688c2f7053929161678531069211dca3385b3841e101e2d98140856b101c04b82b50c8e407215ac4070c8e0ad47138e5d0d7e1acc6bb47cb8cd21c1215ac407012e18dc00482b50c8e343c80e8f690fbe407a15ac2b50c8e101c31b87cb1489252e26a83ae8f97009404f81090012407c80c8d0f200a252c3f082f92046117c13387ca948b101c04b901c856b29146ad86471a221acc20382b51b26389e0108b669b271afc74f4d5b948a101c15a8d5b0c8e44dc57f8fa49ab7191c0128407056a18dc00491171b2644dc3f0914108be099c6ad90d11c3f06cc17c87ca9c2f356c8684d9d9c2e32b268ac2470471344615a8d14948b0ad404b904a880f36747138e1f148a34440868f6b1c5e008472f8407184a3c12203c159080e2c3a717c24726a1389e70f8a451a223dac57f902e9c3f34442c99032948b34445224df18f2e47fca0a4c25848a10fc9f2880b103e30926e0cdb700121f8470f91729b3b344415a8d9c954f20344188aa69a2334446f88109187a38bc71386b3054a37049b18e311c2e1afc7464e3195fe29f47234df19a2230f468882a51b82389c6f88e17056a354a6f8cd111c5e389c15a841715fe37c47c94e2f804a328a716d05f02124042715c525145d38a632790629c4f30f415a80972016025c712c1092095101e00280ef16ee38941058051009a101c5944e2581de00248fd80cd08fa074a70fc45f1bf3099c3e34d119a221bfc6fc4e1b83f60c4427584ca9c2f10f49f24e1585da0aba708c2670479382e01287a3103e33d2703c47d08ea07ea702c52b1bff11f41f74df99a5e0ad40848d149be3042482a8aff1ee537b62fb80ce8fd7107c3f581689bd7047414c419183220a72603cc07076137962bb87a7110221b49bb88ba9bbf167c21a4ddb89b237126ecc0211c91375e440885727d60ebc21c83f1086a0fb42b591e097532d5c1d84aff8c6e00246e64593848e37522c3caff0b26161c5d44dd5804a21ce1339444856b21cc21e82b5148a375468846bf8d7e28ba439c2b5148a40bc688887309b211e46b98ad51ed5291604b902c947b190c82784d9012e18dc80e90491b7e32b215ac647148a0ad421e8a3d1bab13641d44a3d9aee0ad421e8a450c86091c9aa926b0042107451e8e6a948b0ad404b901d19ae13645168a449ba705a408d829c9ba31f9c0b44cd78c86413a15ac64705692bfe21b8aff08690ad666b82b490eb12c408688749b9b1a0c3ef4dc58f4e35ce44088571775335e26c8dc51ae6025c31b8009203a343c3ef8f69004a335a6e5c64f21ad371626c80970c6e0c5c27f8a6f10aa36fc1d783f107da41226e0c80b272936fe0048855244a1f4e1d887d309710ad6258810d056a21d60ac810a855306cc01282f90f461e744dc881f105e1f94420829d053605a412582a888db21d423642a9857a15b41544dbd8c8644c26ddc2471ae300949a84ad5804a1e9a42cc7050f9f0d7c53a42b5812e18dc0048d7710b2190c3e78d7121f60ad43ef8f96856b1f3c04f86430c6e002404b90fb1ae2441c002864f221a29f46dc8e931b762b542198471056a0e6c79184451b5d2b562118ad49b7735c40048437086a11dc21c88ed1b5e3c8a3e7c6430c6e002404b904f1a6e419c327906d14fa1f7c7358f771b7236ec2c4859503f611c43e74dbb9a6e002421b843508722bfc6d78f109b7310146dac51907d936be12693528fbf2dc423c87de9b4715dc9004da1a22e041c8414d3da12a041c8ab4beb887a354204bc645012d0f4e3ea8616812f2fac1e9809720552b6684a810521b5025e6d08097087a2b646a88beb19712b665f58ad91a7a0424083907495b3136456c4da197d6344265cccb920610f4e5f5902b012e00a41e947ef8a121fba6ced0310212401a04bc65117d6025c8b64d9b9b36042408390729b374344082908a9b33448c08390849b2f421408290ca9b1f30f469c4d8b9fea041c81f43dd91760f742104c3d848e360a5f5cbeb1879360e17c8841105b20b49084beb9b16360c5f580971b1e35cc21e8d511b2b191c6b74d8f97d635da6c5cd8317d6191c6114d8585f608f26c1c02917d6025c1e98d729a83191c6a04d7b8c8e190c86a4d778c8e34ca6b9c647203d2fae5f580971ae635dc69c82f9048e10f411d925d103e21543d183d5075935de82a81071ff135ce01483d317d6025c42c89571aa74034084905497d735cc1238d53054a12d45f54d53812e216421e83d31aa6)))) (q (q (ReplayFast.packedGroup 6 0x354a35933a917f18f4426823509ae0ad437f8d9d1b76354c33a88bf1837418c0849014917f1bfc45f81090a4a3d9c607c47907dd22fe8328f73134238143418479053e0a941f583ef0aae100c0fd8009117e41842c48b710b8e10c25dfcd5b20bd213611a884d1a712c1e01281b3160e1e823e5c247263108d642682348c3f193c83542358c3e08d4624864f1eee415a30fc7cb0cea08d426b8bbf0c3e2684152864f20cd2efe26b82470f9619d4624863d046a1b745df810d05824d2c14f864f09620ad460d83eb07de310c2ab84d50a6e1b6436b86190ed20df41c382d10cd2083a5dfc2350c9e2a7a3e5cc49046a08de3279056846b213411a82371892416c26b8c0f001237346dd8f788c3f41bc26c8bbe846f135c12382b5001a190435286ab18921f2c30f8dbf1016207c0fb81f3054a084c837820d05f6097c11b461f856a003432086a5001213646e6861f0fc635c47ff4f7789ae002454f8dcd1b763dd23e5d05d20b2198615289a0846b135c123866109ae36743e584d7181e36ec7bc810d0962002482d847907d60fbc11a8557087214dc2f584309ba3448c1f74d57853e2dc23e5c84d0f952efe5df84d690f315e417e8865804a06cc6e887a0883715dc20d484d8dfe135a330c2f90cc11f3e31e8715250a1cd4369441b887a1f3c22f841b10ca21a44269223075a50a425d47cf87d60fbc1f884ff274a0eb23e5c8791886117c6f884d7048e18f43e78317269a13fc15d83ed0f96083a3e7c4d7048e0ad46ab86750c3e11e43e78dbb1eee448e31e91e10e2a0f9c42cc8590e011f3e31e8fff23c21c541f387010f9e4d726abc63d20b219dc8f0871507ce4a14382873505761b4c14f934a9837135c54f90571b7611e47ba48799892136426a84d7048e18f415a8d571b76306c8f4843910f211e43f1871523c21b5c1f3829f27f21c1243cc4d7056a00241f583ef0862100c27f856b097621e4402912303e547a626b8dbb09aa091c31e82b5046a11e43f187150dae1b4444fc29f113d478638a81b90ce20a449e2423589ae0fac1f88234983718f482c86770e2a1b5c368829f0e6a306c9a54d57872618f40f58d570c3e3ffc38a86d70da20cd4157461f820a187a11ac3ad10a2215c8f5880d0469448e109820f041a1be46b7d46b0cd931266ce84d6981f4054589c10520012c1e3ec81249193193c7d547df8422083c23c8e0504da0fac3c191e089af35bc80c8b1323d235bc3ef8159056a312489182f91b1e30a4327888111c247b40b984d7119215e45e187310d2e08f49a1881f02362c1a464c2b5000a3eb41339099047a512c75344d78c9e0be46248d6f079e40a42bc8c0717862e4439884ff0bbe135c344869707da14449a186690cce222c60788c905ae1c3a8f6c00d16de409a8f4cd6f20451f7e6248d6f22462c4c23c80090d061f7c33a83ef09fe408c8148d3385fe308e2bc8bc3255a21ec8f5869704792c4e15a8d6f2246003480c902316260bec8148b6f1a652c4e6b7902316263da461191e5804a478e1339238962735bc80c8c492246002423c86830fbe0fac1f7863d0cea0fc427f855720520bec32790271c0a478c2b58431087223b4781824b16260eb28f1d0190c9e409c17d92c7255a0aec3b6820f23c319a4381439b8b960e6a6b7cd6f22452fee2bc92ad0d121a545fd484b88f20fac20183ef109618f42ab86831c0a1c540fd86d10b12173421851d38c4a187425285a50861448e8918e93800a0ad400483a51d251966285865927f52a564498a949fb700147ed5123a246407c611843d1892368c9b8886507e24f42891c2b5000a407c21e909928223972853c6a516e132ce0108cb2a04b193c89e4c0789b2301a713c43908612a7e54f8ffc96e31c5436b484b8d0611e44258b70965b21ec59688809c2f1a9438a8700989331247138d6f856a0014a128b6307060e54341826e9893312415a80051ade445c70b90991d3e0084a0b87a323d620bc6c94e2798920ad40028e27204942960868fda9c4f312415a80051c4e34b45b14e2798920ad40028d6f1c4e3a7c84cc409045608343378051095e51aa7cbc23108123e5c57a508f8af6107a09bc137041d40968129136a107100c35150259bfa2d8a7f7c8ed03f63f562c484309f2f17843384c49820e0ad40028fd5056a041c084800518923f6c8024c49856a3e5c083800518923f6e1108b63041e081c102845b070618cc1c882b3287e06dc1684c49801a0ad4191901920520bf46248e5d00424064659d4170f4647ac4178cb2952b2a545d9821f297a083c103828106b60bb40c54f97856a041c0028f971fab35bc6828b629f2f3e5c002902320ae515421e94111cd13e5e15a80051f2e10f46de93550a4a0084699945518f62d8a7cbc2b5000a407c6938b629f27081c22d82b296c75094110820716c608127c7c64f21c5045e0b481170539026617680989d2708847494f238e0a1c043e783ee989310246244f0186b21e12749c207040a116c107820d05da0a0412c835b1406093a30fcd950c3d161e33a8586948b007c3d3461f948a187a2d9c5b3098a365430f85fb28cd2cb68f58831165936f621e93b8864719d41914d2f8ea61b4a66bc337034d28f62338df8917f14c4292810a856b025c15a88bf19be191c51e80971a5e22fc15a8cdf020a402c5f58cd69a5f) (q (ReplayFast.packedGroup 6 0x1c540dc91e10ce20a441f586a30c3a18ac29a8a5e862f0c5c8de4cbd88f20faa596c05f1b992a9e90984b690eb0bf408b41458d4a051220dc87508362a9c11a841b10ea4a72467d109020a42fa20dc41b046a499c81644b5a356193c8d3441b883612d433a8e93197a194437f9022896b32f432990a508360ad4006800524de416c25a9027165a0ef4467906c896b003415a841b05f232f425a93bf1bbd429665e8653214a106c85982b5001a00149378d3b16c542ce15a800d24e1429665e865308360ad4006929908360ad46ef82f909b2484441890b29bbf0034937906c997b08d48268cbd046a313265ed2d1046a1bfc6c992031b464b3a53fc6751bbd21d643a86510ca629fc8344c438cea32f253fc8750ca229fc551ca13195921d611a902d10ea08d46274875846a21d455190a520392a8e11a82b50836310c82492c7048e32b49ae8aa3244a0aec82787cf2695310e62191baa5a3106c15a800d16dd46ee11a902c9887310c20d810d046a0ad480e800d16de4812621c41b056a19d400686410d4e2dbc11a8c4323751f3e14f87cea59f3a4c89552cd805204928ddd1bb2593193c8db52c7801a49ba961d22d22d1106e20d9289046a106c82951fda19a041484348e9859a09b410848d783b6077c08f441b883623a4553841b11ae499a64ac4a725411cae3c4878b0e55235e20d865111ae4a4453fc2b5204647f464a48d788364a4420d82fb14fe18f415a88d70e2a4afc15d829d105e48944d0937f16d54afe31e92af84221c0c38285f515f929fe20d926714fe0ad400686410836194494886a5192929fe15a800d0836194417d84b525222a9483344b5896a29fa46bc65111ae419a64ac2b5000a408c8338a9516c631ac64a4aa78ca22a7a46bc8d7154e2202948c653248d106e11a841b203a40b417d823528a240b220dc235209a313411a902d13420a94827829f252218f415a84b1074a1c545b8841b0aba18ac0dc92a38ce24a8614886a2a53f30a41158e62a52308d4948902ca14b001415a90a5253b402c0828ff6909f213ca0a4aa389b22a8a948cc4f046a0ad40068aa5209e13645538c43110212e42ba90489887136455390b291d3310c47492898ca241aa916c65122f542ce42b888100121f4a621c8e9046a414a474c8e91886499a858c5070785310e4748bf99b2648943d183e317851bbe91287e918861e8a374c6ef0dd248b414e48e9846a23a4816476d8d4a1c54382870110b20b343b68783104217bc34c8bf891d308d415a8005252208d417f857911ca23a4826904f1a66193c27f90510d4a1314167825f0e121db441048e9846a0bfc2bc928921624a7447490b2a53b08d417f857925124a746e98c571d954a7617f90b111d31a9447450b191ca15e411a90b11ba630a41158ec8a5371a9438a86d0a523347c5b1901c91d315e415a88e909aa1c545b886d1053e1d4c54288e10e5d4a2632790af13370b044cd52758c9e459a936c87b11021f9461187a6a4cf1944819525da166193c85752578af215dc8d652558af246b2929c6530c9e4132927d051248f19448345243851e0402920c5f50ef934be3528d2ea47f4d5c3cf523d8ede2082916cc710e6148ae01287a282c30d943c241258a160b043d092c10fb2483c092816127f548a63279150a43f0bec8f2521d85f6486e0129217a6d64fea90acb91242748946c9520d906e07447cbc47707dd0e5e0d9839695eb0bec9fd412b9f2e28bc118812b15e948262d1802ca40b0014a2d5201844208128ffc6a5083547f60028b63284a088431982050de606da8fcc1b302d147de41881169dcb1fa491287a3188600847724d93905e207c6c951ed85fa15e46e951e98d96033a6e9c021282e1e8496087e5241e374a6abcd57053545d626c8d72a247162421a5099887e0ea27bbc5751ecf1e9c7b34f73857a20fa7b3d2c110da4dda5cac43f048a2e52713c0d7047e4a9a5ddc2fb196520ee26c8bba8f9f18f43e78b7109fe20ea6e8c2fb2815370634d87309b7f10247374d5b8aea0bec91b488b91161442472c4d911c934be38a8f229607172c27a48e985fa15e444b871516060a7c697430b870618a41c5830b11d1354e460901e99fb15d45f24cb9820a16ca387d2af0e1d135e26b9172990f45b4624c64f22dd306e167810a980f50e41d744d78c9e45d220dc71516e21b4c2e484f4846b08d420d8009180e40cc2588cb909ae164c7b58479195a0fac1f7885507e2132471383ac980f08d420d902f1b7a149445f47df8c9e3eea20dc2b5083624cc3ef823509ae00246ce8c1b1b9a301c65c8dc11f69301e6568dbf206633f4352884a883708d420d8cb909ae0ad40028cad26c64264733441b8fbe106c6038c1a988715e417f8bc3184704640b44c078cea08d415a90332072301c17f8c23206a193c27f8dd1206d306e11a902e917f40dc32790328fbf08d43ef8c8709ae00246ce8dbb205e37347b547df846a40cc3ef884b8c9e40da3efc235189240bc64384d71b763dac33a8235206218f415a80090fbe11e462184d509b2212c81a423589ae1bfc11a484d8c9e416a11ac2b5001a22fc3208235109a1ab46ad8c1a909b08d46248d53117e213426b80091b7637347b94d718c9e41c245fc84d046a135c45f82c10f96356e3278e2c8fbf002423c87df07d60fbc37c86cb23a6) (ReplayFast.packedGroup 6 0xf242aa8a929507100c9d7866a94ff113c1e44a63a4a24cda52fc4d9063929265fa85cf08b9286e02c8fee91cb1abc70d42d38bbe0b4a2c7c6430b1d22ee24f91d286470e8419148338cea20ca18bc647062d051632181449143190c94d43b589220ed22b8c6490ae11ec600a87b08eeb1aa43ba489780c229fa43cc061188521d63278e54909f02dc2b582f70362063a40dc39f23dd1f7620486708fa71f3c898472d895650fa281c221041e140ca124115822a4b34524872d20b61cb408a87d30f9e4b340148509258215e432891da8fa71cb408a8c6d259a00a428487a70fba4b0442d84d90ad615e477191dd07ea19d440d93ca8e5b04543e986a50c861cb23e9c7d3022a29243ee84d91a991f4e08a83a10fa6191c1108b6f184e213c38a81b70d9a12aca1f946b040607f4102484f80521424960857920dd1f4e08a87d30c8631b4613884f0dfe3a8a427c637005214241fa87a725824f2c42d856b103710e41f2845f085d1f4e1d08115079e043425883a516de31b43e986a514be0fc443f84d525362dc419a87690c46189420a47d38052142437f8c27229e15e496047d185f20a6c41591eb10811cb63ee82f9142613544178d568daf12ac2ab8414877b1cb4132c6430d7d04963238b62822b045408684b1024a09941de86430e5a1b5c40d88c10c9e3b4236bc4b1021a190c396850b05821f34583841b074a1f3c36b881b1cad0ef61328125022a043420d84b1074a1afc1de86d710361f444608ed2877b142c1608b0710361f447294265824a045408684b104ca190c1de872d109e00846f282f90dfe514489e472d974628bc204822b0be619c42ac8536877b099408a810d024a1d4420d84b1074a1f3c1de86d70e5a21e4838472d9fda47b472a4265824a04541328125022a043439688750042213c31887d31f5638cc7f5487591821e9c8ba91c8909f230476a47d397461024115820d161e030c1ad8bc505a11cb608a810d024a1d4420d84b1074a0ef436b8feb0e5a395236bcc0f0eda017c23c83eb0806101429b86190bd617dc21883cb010a11721decba30456083458784792819099656a8d7309b241b2092c115077a142c16087cd109e049401087d310ea1a9c13293591d850996321810d04560834587835b05a20bb438e86d709aa099243ad3592359213e1de850b05821f3442787cf024a008443a8ecc8f9f0e843e748758456083412f941e909f1f4c1de481b804204923e9d2c90fa3136413247cf8cea4efa1dec11520a1099617c8658822b0ef413286ab022a190c2bb843d1b46213c50d886909aa483c9118b7111760a7c6f546558e2a190c115820d036e19c4255946a877b04544608115077a19545f591310c623b221dec5770779195608a8c6d0caa3b22282c20d041e140e12f82bb283d0ef617c8dd284cb04544608264855338cc8374265822a1f3c2bb83bd15fe141413284d50552414a132c2650fa2008428143bd8aee13641de87d110f6220401087e5106221d428147cf822a15dc32a85050c861a943e784d516e20a7c15482f91ba60a6c766882b04562b9c10642a98c860aa23e7c57709720be493693588cab13641528a9c8a0b46f417e8dd31d9208ac10782bb0f9a0a7441787e918461e8a154c2fd18e1045608a82a90a0a1bfc32a86470c861afc6a08e9d0e5b13640108dc48cab1aac49986ff0caa163c3778e9d05f200849b187a7105e22043e7829a8ddf1c54a1282210d9a06dc201946a8cab0be4a28913b09b2363c6b9458f974610248f04505822a0aa437f912b0c623b0c01082f90f3a47ac9784317800e2d8a154c4b10cea0c5c13886470c862cb42c782bb0f960aa42828d728adb0914424450590625002154c4d90552298a18ec88110ae1f4a18bc2710c8e0c5c61e901c862f1bfc57f42718cea0e8493742658e2a1a9417e85791722225c43d8881053e236c4188145053a1d4c15d8a830e59045608a906b022a09c4321864704ca41bc18b84d909fe2a9a18bc63907da19747914265a37a44d426c8265062d045613886430c8e056425881150a7a0c7435f81730a0a13646a08ee51959141617e857909620e9427c8c00863b44ac47291a8822b0bf42bc86430c6e056408685050d7e2cb46dc8393241a496c0b9831d0ada06cc40d816913b61f9408a882b053915b626c88a08a0b312c18ecddf154d09c6282906b0a0a0bf42bc86dd242a135426c8c7105fa15e47118e210dde207c41788df0caa1ed411e829b053a1cc4138831d069e0af499445058a0a135426c856d1b7e46b470791cb073e1a9438a8aa516e24a6c1c992bf066a0b340c58225041a0a1c0db4dbf821a12c41d0905320de1a9438a8aa516e24afc14f8a5f05760a6441793631b7d15b628284d909aa15e417e856d18e24162699c4ff26e637e2638c6a516e24a6c14f8753053631c4397456d89b234cc27f856d181e28bc1f7845f1a5e37e4450c2fd0af2374c729476d87424c6a2b6c1591a6613fc0b982fd0af213642b688650eda3f422b6c4d511d2312c352871516e24a6c38083350f0618643b44505954e377c1324503a26a18c476642659b9a14142818df71be60be4450888110ae12e41d883af0ada125444d86db07f24d8c40f882f108208f414e829b063a09c41328f729bbf15e417e8b91110220c414e811b24ed37364508d7294bf))) (q (ReplayFast.packedGroup 6 0x33141228d86812301f45f382e900f607840ed8979012225ac06481a5066e0cb419d833312d225bc4b681790ac20ac400a8013008213d44b3943303da367c17d8d7c8563076c0f0896904160804091417983b607844b6897f12020564306837112ee1aec42f817512f61c9c15888610eb905d60bc8175001d217e0ed81e112da004c0208967106b07b468646c38d521b62158c60d0c0a1c9c259857c8193076c0f081d918aa2a5c60085d112e625f433c897e812301f45f382e900f607840ed82b118aa188c0a98129019225c4021804b0121032662a85cb152e0fc45f980c885630cdc1968969046625ba064c1db03c225e462a8baf0b9625dc2668e928123076c0f08be712f2240417492a917ba25bc0948233125225a40308179066e1b0c4bd8c5512e6172c4bb84cd0966332c2218dfa80fb01ec1748be700fa024400881e103b60324480883525522f744b7820b046625aa064c07b05d22f9c03e8091034207640ed804701ee0224158818b06b603244928233124503260ed88d702ca004417480c90f76158499a8152819313541d383c71a2d024602c801103c2076c4b48921158a011c04493351826003c55e8abf02ea51045638ac3078e395a03ec07b00b200445f382e903c2076c048808712e624044bc933502a615942b08971078e217c4bb83a71a8a373c28483ed1b8d01ee0f081db00f601f406488f11256004407780cd12d2097c140833719cd24ae03e80c911e20ba40f081db034e06a419b862312d224840a9803b1ca923c606481df03c2076c49c89d5010e335a064c07b047e032419992ab034e173c47840c980fa01ec0ef81e103b6032400880ef1272033449482e90252082c5ee40c9819206a2494c1e103b6240400740c98b9e172c31180c905d201f40f081db17ce38840a98129124e24044bb8979001e00540218e9312e1249e11f81db007601140238201078e1efc493892b074e24a4007492b9256003a493c927001d032603e81df03c2076c49c8c7f13b608cc4eb8b050352173c4ef81a90872076c0ef89e10b8a10c44f284191a4901f603d81df03c2076c02b807d019224e405d89d7046631fc4ed40c980fa08fc03d80570006076c17480c901e602ec0228047056233fc0b281a703520ccc2e58201078e1eec3df83a711af2bac1198ad08f7f32fc1228d808f772bc41198ad682cb2b4c1198aec8247091c1258cb4819301ec02b81e103b6032467f89728193076c0f0807b00fa015c0d3832d12de08cc4b580c912ea017c5f381a912f2172c2e289771c4225ec25984191bf501f603d805703c2076c03e8cd712d101f66ef807b017a03cc02b81df03b627541748047056233fc0ed8abb157a2b040ef89d500f6017c02b82bb157e059417c807d024604c456283e907a236a203ec1db00fa2b020b2ccaf08863592091cca90886352a03ec8d7005201f403783eb198901f60ef81dd03b61eec3df87d70fce048c0b284ff08320fa46f0407ba0da01f40228c5b00f519f6490800e80f701f433e80f700ea41b401d807b03b6339c1be8333175a09bc55b4bad80fa19f4836803b00ea03dc5d68ce785d207640ed92ab0316188c1ad8153124639525d6c07b20da01f4022803b040219f407b807503b60aec1be826f12462aac566800f03da04a46738ea31a852cd626684cb0d5a2cd233ec1a703520e2431280fe80fb01ec0f081db12d201f40d3837d07120cb44b7823304de25aa03ec1e103b619f44b9807d0b9e004403d8969120241b41748bad12de08cc4b5820b1c46003a33ec1e103b619f46f5896e9aab0cb4183467d80f6004483681db03c225a4119896b0416259c174867d066625b41008d548cfb076c0f0896903b2300433e897c80f741b417481e103b60cdc85f8901034e004403d92ab0c4639540a9506d83be07840ed893920da42fe19b8087217e18940d6506d83c2076c0ef893913aa37ac4ed823320da275a6aac1ed1aaa0be46be50bf810e359a852c1df03b64294859c23313ad310e0448c42a14b07840ed81df127241b6142940c9c3718640d4436981de03dc1b44c7f865a069a0b8c35d02e217c42e281d318fe386a7f7c04d05ce37927e8cd671ee7189462a436986ba073c0ea81330c3a0da2772c1d50c322eb2751c02511ad309e2578c269d2707840ed85cf0b8a25cc4bd8e57874e12cc6e74e558252003a711c12917b9217e1d1885e9c432f9c17481a90c4617140a98129099934d66958d1709b234d270dc133001d379619b818b051237926fcc5cb09ed37de145828f040137ce0b78deb865a49a26f2c28b0099235e9c788d69bbf0cdc03d81a69ba70ccc62a4dcd89d6308a6dfc1df03ba07840ed89bb007625421a9c2e506a52276135889c9b1f363c6df85770af2464a6dfd1990af6462a6c7d0f321d615d48744d579aae43648688575219d355e8a2857b0af244da6a6d14b21a615ec89c4c45988a121a5b0c01b16c11f6e52987da8b83170421185a69a8317042d34d1b8a7214dc2ab83ea98e3033468d80d09887173c0d64c27852603fa611c6a909a130061ad828703151bce110864704061bcca124beb8a36055c09d47db8aaa1f6a5b8c5bf097a2f625b7c5bf0aaa17ac0fd49b7936e4a2a5b1c43f083d2bfe5fa92b3086d2b9e17282eb0da526de1e689b709a12a9e2f681fa953b17cc2424a93a516) (q (ReplayFast.packedGroup 6 0x378420c89ce80fb077c0ee80071212076c4dd8133001601ec00781e1126e01f4256809101fe0e2414289c1046627140bf9268812307740ef81e1000e24dc03e80491212076c4dd8133001601ec007835d05764cd403c805b03aa27242f885fb139e272c20c8d6518b6507c6d8407d83be0774003890903b626ec099800b118e273403d800f03c224dc4e38053051e082c4e08233138a49fc30e85f10bf603fc4e789cb07d201e402d83d1139210646f0407b83ba077c009801104ae048c4df400b83ba077c00381e1126e076c4dd80bf1382002c4df8233138a0d7407981d900f6062c19480ef0c1901ee0ee81df000e078449b81db137602fc4e0800b137e08cc4e280b912120e1c17282e7138626f40f6926902f6003c0098d0c801707740ef800703b626ec0f08937017e03bc106821f04ad001e005835d0122001c099816b06d1001e005835d0122001c19981d905ca062c0b280f302e205b403e828b1be605dc0ef807b0cfd05c60ea8619035905960b2817700160ccc0ef81e11be60d740ec82e503161aec6f2825282cb0ccc172807b80260aba003c1770122077c0f081af14f205d403d80070562002a03dc00702ca0cb40d781770016077c0f0820b04a602e401e867e800f05941968389035e29e40bb809100160d740ef81e1000e082c12980ff007a187433f816d03a9001e00588c702ee02440ef81e111d6000c003817100f605d20b2c1af14f205dc048800b06ba077c0ec86b9034e05b42e888c70512062c11181650c5a0dc430c862303ae0b3c36a871f052600fc321866e85130d741c782e7058e0a222e8c09102ee069c00586b9185a06bc53c835d03be07640f081c90eba0bac17382c902c219e405f8941127a250c4a6804d1276253c31681ed0e5217443a58d9e8cf3069c0b686b9185a077c0f08253018219e23aec18b0e27088c135820c80f703fc62f85af095210c41f4812300f51b560ef81e102eb048c49e416582ca05d414286bb850601321b8c00b012205dc35c8c2d035e077c0ec81e1002a004c3168a970b96174426686d51a6a25244f88a1900fa00fc1b846b982de069a33cc1df0cf219fe0b2817582ea003a33cc1df002a004c316803f152e172c2e884310daa19e43df8371142a285c1d38a188cf327d44f389ef13ee27ac4f689f108321ae41d3918e86e3077c3df823313fa27ec1d389fe8513075c30c861d0c5a03fc0264253927e24f41198942835f0764005835d01220cdc0d7838f04a6004c3c3417780160d740ec82e902ee06be19b818b04460a041064177801604b40bb8371012206bc0b681d90512184c1bb837503c200ac33c89851206003c02086b70bc226042b0898f13161ae4389867d842e205446a46798122002c0d7860d94f2048a0d7c1af0d6d0dc6005809106ba04b41b4ce1b03a50ac605f820c85130114174828900fa0832144c389041a1adc05f862b01fd0246005835d03b20244174812d051203bc07b8b11039d0a26005809102ee04b4174801106ba07640f082b103a6075c0b781a11642241c0c58bdd05120a0c481823312090ac60058091040304b430d8b2882ef04b41ae816b0d6e186c0e940918022002c1ae81df03c20244077805711fa0134007813302d6074c2fd820b23f50246005835d03b20244043807501ee02240bb818b03420cec1b481df122e243c33f891a82ef002c0488075010e231c00881df05ca0b9c100817702d6003c609839f1232243c486891303da361c6c882c9058e14249be909082ef0d7416381ce82eb243c119891082cb245400740918022002c1ae81df03b207847f7804d127a082c49f82331be6250a03dc1df13ea27bc4f989ed13d610641e88de08017077c00581db03c224e4048808713aa03bc03d801112164aa485289da812307840ed81df001624e404889d501930cdc62040918122004c0ed81df0016242c03d80c92552276c10590b2819308fc04880130f0e07840ed81df001624e4485807b03b20804199807d13ae08cc95489da8123002c0ed81df0122032409189d481930cdc129409183c2076c0ef800b12720e24145828513aa275c11989db0122005401f862d0f7e2a5c4ee85cb13be0e9c4f1409180f6076c0ef800b12164aa203ec35b18a1002e03e93850122011401d807d00f6002c064817502ca37dca38820082eb0ba40ed85610b96054c62a812907120cdc33e8acb00ba03fc61384a9159219e455f416580160244023803b00fa01ec9de8be705d2076c0bb8c5506fa0cdc4908175166a05940bcc4a908b905de5f382e90c46173c2e281a502a604a426681650516094a0b2c1db158a2af455f8ac71cae2b0a064c00b0122011c022803b00fa2f9c17483331ba606bc54b8baf0b96054c5f98129099a0abc62081db158608143258d34801702440238045007601f45f382e900f6076c11f800b0666374c0d78a97175e18942e5815317e604a426682af040a18ec3258135255234d4a3c87ba801708fc0488047008a00ec03e8be703b60804005832d02f22b745718adb04662b345828adf07d20322005c091008a00ec11f8201008e01f4174807b03b6315454b86230c4a172c0a98bf302521efc493800b02ee0174a3c88d702ca0e9c3dd4179865a08fc10081db02f220d45564179847e0804119883503b62abc5558ab3160a0fa455880c987a2) (ReplayFast.packedGroup 6 0x414070841b06161acc33c8bf106161a9c31a893282bb06ac08286bb083603840ae8dc8842f18bc31081e303ce4f3a0d5c1ab0c5e18840f181e7056106ae07086bb03c6079c09d8613027a13fc15d81ab0cfa34ec10b8f591a4d085e001804b00b6342465282f9049621220d5c2bb073e003c0d5830b042e1f3c31641ab83c607940c29331030d0606242874c82bb19e418540e18d7618bc31484f71a3e34dc0c08d0901c2224c63d81ab1a3213646b98a4519ba1a0c17340e19a6e0e2c1c882b31a1e0a940ae84d91a320384002867f87fe49ca070c1e71a6e0a940f1813b027a0aec30880e0830334dc1c583910566078c0f38105027604f415d84ff0c22060468782a51c663464070c80907fe1914070418183c6079436a84b7097613642b58d19030e006c326867f0302082236ac1e303ca2204418829d05ee088432381850006081a0d5c3ff035505760f181e514da2b840ae815b244d1aee6f386131c32193c70946b98e8a4efa33fc68300ba0b9a33ec30b03c607941c5838306ee0c2403081848cf3266431ac67505cd0c2e310830a86930ffc1a4462d800a000c31081e303ca18a401681850b4516be5f48cf0815f07a40f185af0c5a18d40368969015e260a31ac1e903c607944aa80af12a118b60f181e500d602a40348a348b5f185403485ae8c2b07a40f2898900da256a309c1e303ce32e4298813c82ff06041c583950c2a06040bf823f03d2078c0f2838b072a05dc06680cf0c26097c22f800504b2025421c93b71a4d185602b82588c270e2c1ca839f28620962306c05d030d181691b8d268a1b194c69d446b8a12143470c44658f6e1e6a1b6c4651bc60db46f4446588ca11ac70145d186d2070c1bb45af83c6079453380a714850dd6083837486ef18841c5862907060c242d0802c85cf18841c5862907060b9a0e1c1e303ca0e2c1c181c286eb18841c5862907060414173437183d207940048a2086db118c2338cee86d3188431485a7011d0d9e115804c85cf0c1c90442b1827604f4149c2cf0a650a260848d2c84a71424960421787160e0c183420187160e5403f825883db512c3da41af997632ac65882f910c9023e4d2802c80ff01fc1d2817f1406023c11f843903d2078c44981810eda1a0c06683670836097c01682f7035e379c64994a714e106be1c5838325720c1a0c0c9a9030106b61c58383085219d4184802c830350940bfc38b072a09520bbc62103d2078c319847f019d05d6183802c82e348949018b7282cb191433841638be614da099c55d0829048e582805481f3083c141821081e71d945918dcd0ed1031e1478102818b191ca5740b18aaa17240fd409180b2016c2d3408b86ba04fc0e8407b89ea4f7427b407780ee43d492a91a480ef01dc8da857b21ed01de2bb857521fd012e1d08be0807710642d8800b908e22442bf4007801601ec03b808b001601ec09682e903c207741ba83770c26001c1ae82d10dba00ec5ee8007001601ec09682e903c207741ba83770c260d7416886dd007601dc048804b001e51044ae820b01a217ec0e992b902fa2f9c4b0895f096634aa025c00b00f604b41ae8077013e001c30a837706da18140ee81e1018a031c02e80b912aa08344ad86cb03a6257c02585fd12b225941e8869b08de09a44138876807700ac020803b0bc2254c4b1867d0e21024647f808b808a0ac203dc07700160ba400381dd03c2076c01589511b7e247461c804501de03cc07a808b06b62c1405d8a43001e04a416881dd03b628cc03d86a3149501ee36e81dd03b604a4309837706ea01ec10b88b71022477c468868f0e22294437b8a4c8117077400381db001607844a88045041901ee93e81dd03b6184c1ba87110bc2293203bc00b000e07740f081db005601dc03d8951187201146138a331496022c52185af160a0a2c51b8a350122203c45b91df04ce092c64f409186ee0dd410b408b83c2076c0ee895106ee0dd40458a5106be1e541da8b19146d022e30a837706ea1a3c3ca869e80fb1a3c34f947f0ef101de005807d00ee0d7409685fb03ad01de0ee800703b6002c0f08951008a30e403b802b03ba076c51986150c260ddc1ba8217102620f41eb83f880ef01f400580070c2a184c1bb837503ba07840ed802b0116011407c8077187228cc52385f3042e204c41e89ab07f101f603e81dd03b6001c005807717ce291a045c951118e257a03ec4ff07de002c00381dd03b601ec61c8a4307a233b400581e1000e076c0ee8951008a316c48e82bb00fa00946a493351abe507c6d4407d8016078400381db03ba25440228c5b123a0aec05887c90fb21f9c03e93351abe36a417c816280fb077c0ed811f1a9101ee005807786ba04b410081d68017001c0ef81dd03c2076c4dd893706ba002c46389cd00f601dc0eb8635039e18742f885fb139e272c03e8091137e022c4e489350832352c09183ef1bc1048e2848c131bf502460ef800703ba076c4dd800b06ba01dc0e7863503ae18742fd807d00b2078449b80f7012209bc4e0409180f6077c0ee81db1376242411989c502f6003a03ec1dd03be272c4e981e1126e309c6b389d1137e1a3c1258cd080ef001c00581dd03be076c4dd88c7139a01ec1ae81e1126e2424099800f00fa26fc145807701fe16bc62f861d0952272c1f489c703aa27241e880610302)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7641b8811906cd092666e8d270cf200940bf824910da107420f845f0ad602bc016825f05ee48e21bac1e903ce27b4033894686cf07a40f181e506ce2904033897286cf07a40f181e500da01ac4a8410f821e0d9c0bf8d270f4e21b40f481e3087e2d8c20e856b08be00b417b923904be02bc0698cdc86cf043c33c81e903ca0d9c0bf809d199218b41ba8ca08c5b0564664838b070618b41b84375947a334a1b3c1e903ca0be40bf809d1975043e0f481e502fe0274087836706ea0be465d437585ee078c0f2843f049630da087c1e903ca05fc04e86790042079c6648c9111263634122836f021e0dd2062c01301890d9e0f4873102b2078c1c5838306ce0334067825f08be18b491b436782fe000c17381e903ca05fc04e867900420d9c63a8c83087e09140ec4367800607a40f383668e6319e40128cdc8e5f00840128c788cfb00848f84635887e349a2e8c57b10c9132602f874286eb0b4c49e437183d2078c3d3923910da097c210845f01a50dbe0f481e303ca2afc51a806912d1076633c81e303ce08ec4f68abf03b2207a1a7c1e903ca26b45b2806715210b4e0f281e7137e01a44f642bd9bce1b546b042b980ba05da124cad50cf1076608787a2838718840f181e50c5200b49818184835f298c3ce41998d0633a2088c38b07060c240888d13033206bc69b87bb1a12076469f41af83320e2c6898383061207a40f28d09194a34fc04e82fb047e203a0d5c0e1035e32820ccc6290716344c124867d07060c24016862103c607940c28199038602440d58ca4848709146c141d98cf200b42b581e70e5e203c3f388650f161d5c121873103b21fa43d1816702d2043c0368a1683b319e40ec881f105e08f49418697069e0af4412424982220e2c1c18309005a0e440028117021213241598d19056a344c33c81e303ce1eec5c98d371a1234fc152880f1516343a08bcd19083634b2088c38b07060c241c88395022e19f41bb837104920444666841b19810446088868306de106c07441118cf2044411f82b9083608d470e8de705f6284c65342b98cf2377467582fb004a35aa088c2b91bba0bec08842b98836387417d87c8849318d46d2411787160e0c184802d0ad619e431081e303ca18a42e88117030a06640e18091104e06ac6d28db3049233a20d5c17f0cf200b42b581ab1bba383c6808249887e2b5427d41ab83d2079417d81ab19d633c421f8b55057226720d5c2fb0cf200b42b5862103b218cc01287a30f3a207c41788df10ce08ec11e928327f60a6c39882430492097c13382d3035602bc1ba8e090a4a1202413c679194232ec66c8025102b0bec3ecc7a3103e20bc11e81eda8be4a0a08bc38b07060c241b487d903da19e40f481e50f76045c6588d5d00b60274309823f190220469b18ca6822f3464016856b0cf207a40f2811719b2016c3098095193a02846fa88650d06340208bc02d03d20794407823f013a045c11e825f102220bc409d379250520462b5867903d2078c3f491f91942017c06641178cf200b42b58116901f19e4016856b0f6a045e40f881d0fd2483c08b41ed86d219e40f481e51b4a370c65d8d5900b60274309823f03da32123ecc38b07060c2468987d91a31045e08b87a28fb31eec3ec472f8e5e1f9e46f88e10fd247dc3d147d980ca0e2c1ca82590f9311141258b54822319e40f181e70496212455d811113d117462e882b51a31174600485d107160e0c184802d099204241b886a9074619e41ca8641085609643a183ef0f7f09bc3df80af19d233bc672824b19c11efe33c8cbb1962334c6508cc705f2330a3ddc2f905f635e2346c81f115e1fe434686848dab042436a4787848a08e2309c0110f0e184a3dbc1e903ca05fc04e86330c520e541c1826f08aa015c00c8ae48333078c0f280610332061a3cac86d08391b560f181e50da91e1e1008ae480ff005c03f475d83c607943ae460d8212166c306475d80ba061236ac59b00c2061a35dc6ab0e0919e60708d0488cb1f1c684403988ca00e231ac41b1b6d184e0f481e500220252306c1e303ca183213cc01504f10efe24280ae86eb07a40f18b8d15e6029c4cf431592be263403689ae815f07a40f181e5015e264c18a8b3100ce299218ac0a701562c020d5c56b083e108422f80ae8333166c2cf867c814318bc31983cf014101fe0f481e515ca01fc04a40e181c2344a050c415014103860d580e10332041c0f181e702760b3c18a8dee838701740e143158c9e37a2185c29f27150b9e3239200856305fc04e41ab81c2041c0f181e702760b3c2864141877e1342070c14101c206ac0828097042f0c2c13882e6835706ac0a0415da5821e8c2b5882f1a2200b20a0c15d01c20f3c317862103c6079c299831502820aec10b8105012e0dd4309841b0c2618a431784f70c420ac414e82f71a3200b493c83cc85630e2c1c1882f244a0ac4316c56b02e9184e3298e1886eb34b407083cf03ce078c31786210a66050410b81050616002415d86130cea10dc2b5837505f23422309c0e1079e079c0f1862f0c4214cc0a082170c52041415d85a3005a0bdc14e882f244a0ac43298d750aee38221bac29d105e489469682b18976141c69d415d81c20f3c0ae8105042e25140aec30b01c20f3c0ae8217061605740d5c1e303ce210a0aec7cf06e903860ae86bb0356) (ReplayFast.packedGroup 6 0x19c11d402d80d601b433c811700521e9c4368439015e023c17b802d038615ac2ce841f1bf9023e0358439022e01b433c80290f4e21b405781e303ca023c4c38dfd28ba384a047c06b00da19e408b80290f4e21b421c808f0ad6107c33c8029079e48e4310863308fe1d0c701826719e101b633c8117005202bc36a817705ee00b42b5859f00da025c17d8e1c83030e743248aa482ef19e408b8029030105060578679022e00a40f181e5005a06142b580970401045e0358439015e19e40f481e303ca05042b5818905ee06b40108731019e033422f825f02ee0f2c08b417783d201fc0f381770f6248d464841ad8f46207c0f181e5015e05042b5818905ee20a46524181994a043e3d1881f1051025e129867880db19e46db8509035901ae04b8cdd194a043c04b8731015e0384317862107160e540ec86d5042a14d42b5825900fe19e41b3806d01b201ac0898c1f03010766310863302fe12041b6824880db19e41b3806d022607a40f28314821f32941e781410ad6078c0f280af03120bdc04b8731042e48e2036c1e903ce0764036810e842f188431983cf028215ac10a8097042e05fc12f83be842f025c66e4215815e225c0474097815e01740f181e5042e061c04b821502ed01ae0ec806b05a509260f2834f0c2a01ac0348a5c842f025c2b5814102eb0f3c0ba4097815e017403f839d0cf218bc0f181e50c52183444b874308be023c2b5842b028200a410b8185000a025c3d383cd0792216c27b83f1154a11ac1f24217815e225c4d24215815e0424002807f0c5e18a41ff807b0cfd080614480ae8283050468f93a900fd05061008117015e05640a0820125820af2100c14100fe07a434181e70f62092405786d5040106b69608db68283050405781e903c607940d6805d130e08543d3886d019e117c96084211bf90856057805d00fe19e40f481e303ce0084067845f042a1ec40bb42159926265c64841ad828206b468f807f03d2079c3d8824904034b0469641ad815e19e4a19859d1a3e3374292802d1a26009469d82f7242d06ae41793fa83271494a194181a582324a0a0c679028206046f18cef004a1e9c436836d0841060603f86210c6606020bac2b9015d05061bb80af00ba07a40f180cd04be033c22f81090eba0bdc302411780fe09e408b4111802a1db2057c111015e143208cc6af0995044668f80af00fe0384317862107160e0c0888019060e00b408c83ff274614dc37d84c70b324e6c03f86330c5218dc9d5411982320da2088c38b070605d4057811082330e0c057868301c20e4416883950231044603f80e127461bec33f40e988c64b2a057c07f0c8a02ba069c005028102be03f839d042e1ab4320867903d207941c5839507060c1c01680af18d210a4215825909922dec3df40af87160e0c183802d0ad601fc0bf80d3015e00640748ae500ae10e412482b0815f01fc10b811100060284319838b07060c1c0168bed02fe15ac310839508fe05dc13781ab015e16bc67282f919d1044603f839d042e0e2c1c18307005a1ab432083690c662fb4069873f02fe0e441e483cd27d22ce4159928511b219a41ff820d04be045c3ce91eb02221fe465841178cf200a40108c8a82231e7491c91eb05f208e465d824d1afd034e03f821702fe0e2c1c18307005a18cc00a80d30012130c5728bed0799034e310807f073a0da431981e703d21ec423f8015009e013410b838b07060c1c01681e3001e04445f68063079a034c59c866904161aea088c1e700fe00540f486210c661ec423f804f0c5203a43db81930766084445682bb09fe085433c836d160e11941338d6c8167349c2338d30814314949d1407f814204440d6807e8143028408880b30daa045a050c36f022202cc36a8d131a5a078c0f28111016601840c282f7030e15ac03f86330c52117433c899b022202cc03083a100fe3464100843900ca184c57280a117a2347c3f78d3686df0444059806100fe078c0f2836f030e108c1f583f102221a0c03f81e303ca02cc030818708462e8c1248d1908724f2a1b7c2351a3104863e3945f160d02ce6848d19022218a4319807f08ba016c309836f0d06092421c93cb07e21e6c3eb879d24a219e41ba8cdd03660fac090845f006602ca090c3f10cf2509c090437580fe044468c86330c52117402d861318f50dbe088807f1a320804319862908ba019402d861306de2b921b8c71f0d99028668c8c9b014237ba1b7cc7b0142347a158c7a709f6349a124c72f0cf10446319862908aa01fa036c06d1279043e0f481e503ce07644df806b126d01fe03f8d1881d307a40f282b080ff19e41c5839500fe0194074810f036609641b3410f8222043c44b8d0881d3044408788970cf20e441c58395070603a4672805f0d061e4c3678d610ad635a40ccc509049103a608780e900be3372074c111021e1b3c0cc8cf30d0603a20ccc10f0cf204540cc8679022a0dbc2848daa86df043c0888675086a15ac03f867903d2078c1248cef09764b0443d802123d60334645889304be1e1c6c4424980524b0203fcca5021e07a40f2838b072a027402d807f04a904661378210821f043c0f481e502fe0274652410f8c6a043c088811904910d9e1b3836e83b307940f38375139104660bf867903c607946848d2700ba261c696841b030e06142b582f7279a)) (q (ReplayFast.packedGroup 6 0xcec19c833514ae0cbc59e838706260e241be86190c4617343b085c90b862d240af819b0fe21eb42888047167a295c5a4815f168a2d044f385870206040402b809b000a00640c69009082a10f480684790861161e0158049114a2c92288ca5716822cf45a4809d130a01a478a872908471e0c5a84047808e055a170c03706720cd41978b3d0676295c0ad831303f100de19c8335037a0b845a1832f167a0d1419d8a5702b61e340ee892f06260e242d686070b7216ec2da8b4516822d242f684230562045c5a385610aba279c59f811305c606fc3fe93150f5a4d1c2c3802b006600dc4c28b250206040404280790186003c59784c304ee16845a5873b0e72196c32041bd86720cbc19a8b3d068a0cec52b815b06fa18740de85bb0b6a2d045a484a9094e12744c28b4b168602a40e087ff11722e6c3478b5105eb1cdc3c141bd89160ce41978335167a0cec52b815b0f1a07741c381bd0a224c54422854f0a8a154c59f8b4713ce129441c82f5168114462458625167a0d140ad878d03ba0704288924b108e153c2a28b3f168e05742568b4301522612288c511167906f659e815b0f1a07741898b450a9606f442342e186720cbc19a8b3d068a0cec52b815b0f1a0774189838905c22d1c34186bb0fda492c4779315111e070404f80a9130a040401586d5168a152c37e884713ce123c0238b3e8dab0ce41978335167a0d1419d8a5702b60ac40588b490bea2d442bfc7290ef2119c2bf4683866a0ce41708b470676295c2dc86830aaa2d1235dc33506720cbc59e833b14ae14460ad831303350b8619c832f066a2cf41a2833b14ae056c3c681dd070e0c4c1c485450d761fec98a87b3249614440ce87a5108a019459f8493091a26145a0810305c21734471451187120e1c19a83390676295c1978b3d02b60d1435d87fd111a15141be85b90b6a2d145a486830c3615842ae89e7167e044c1e885110dba1b845a887370f011a0e19c83350676295c2da8b490b5a1a0c08b46bb8a8a1e340ee81c1037e027c054810d022626144f381010056011c59f848f07a20fe436d889b0b7251045a2468386720cbc19a8b3d068a0cec52b815b0bd617bc5a38b510dc21a0c3bd88f9100206fc086811b02262cec59489e68d070ce419a83890d1e19fe3518b4a8cf31b1438f42f5821a0ce41978335167a0d140df87fb24961ecc98a862b0916189419d8a5703ba0c4c2dd819d00d2261425784ad09462d2c59f8b430f1e1e944228b470a9e15445a689e70d8a0bd429484f68c6b056c0af8ab9169217c40ea42e18b9a4eb422e40db967a0d140ad81db070e0c4c1c481bf0382043404f815302a2178441c862b0a7e15945a68b47167e1e3408d8b3b01b6261402280ff164a0194170819d0fe21fd43fb927d06f61e94388827316861b743708b2f14d62d4206dc78d167a0d140ad81db0626029c24c8b2f108e492c0ce80db107e0b841058b248c671254423924b033a019403480ff130918be31b93088c5b0d5c0eb46298bfa074a0aac04302a9049e09394408c432f8c09a46158b8e129408b43b38b8e4a541d984a5022e147c5ec42f58ace0bd438f46138dda1dda306c1df0aa6228a302c6f5280d0e2e24d838a8b5f091c1258f288b0f044c0a5409986b60262298c637273d143691782b10e4513ee25180c689df2fd4293847908ee13345298278899315d417d8acf097221ec8f588db1b8208f225dc563093e045a240c52b07dd11ae7508eb1054a3b72232d09d21220a948614455823642821f2c57705f21faa1dfc2452889022e04581d4877330ec8104395a0720e46152906e8077175c246803a871b09dc5e9438b84fe03aa1c2c389071e0aca1c1c857101a21448f58c3e86ef17b41f74067827a050c2b0806686eb071409e436f830e0cb4184436da5761cf429381c314b217b418a8c110b0a045a1b4c2cf0a620fbc1f68211041e19a435d8e310e0d089e17f88208447088c11380e086cf397472f82a51cd50d4e1dc80b107d90d3e24e834b88160f22190c5f30792127415f431785764a0a18ac4cf1796134a016c6a909da00b2062c39f00220314323823102564b9418841ad8c8a0f2422981ac86231024028430fa20a0bec86f4303887a2a645aa42e98cea2cb2169c56b099900b6267802d136d02660168098857f00b454940b1805a02c215ec02d18010ae601687da856f00b457f42b1805a2dba144c02d06a509e60168c4484b700b418b4125805a0492129c02d1435093e01687e0849300b44724217805a381a10ac02d0b0d0806016883283f700b447641e9805a13ba0f3c02d0f550796016824e83c700b43cc41d9805a0e320e1c02d070906b6016834a831700b4190417f805a0c420bbc02d060505d6016830e82bb00b415f4141805a0ada094c02d2565045e01681fa81c300b40c540b3805a0fbc2f68c11099e28e451d40af859e2a8204bcb0f14f604a41749440812701740e49368811f0044949407f805a16fc27a852518222a9c1f7406d838a311c035c13d00cf0ba40ab402d80fe07940f4802d18d202bc02c801902fe024a016c06b015e00b4030805d0e6210e46938cdd0f4e21b4059841c805b045c016806b00da329421c814105ee019c6d98ba102ea33a2033c0e10c420f3c31784b10a6a19e428480290f46207c0f481e303ca079c0ae8a5b04b6) (q (ReplayFast.packedGroup 6 0x16e45a282b10c1617fc2d6831307120df401b8ab90be2045c2b089e70cfe044e5a386e1167a0d1c0da827f04ee261459780bf04dd036e19c83350676295c01885b516920df406d410186fa0ce419a833b14ae16d45a480db8bde0bd2054c2f5169100c619c833500622cfc0898b4b092e02a406d833b14ae07741978b3d06260df40a48b4d029a2d441a38129022e14fc38d85590ec62d1c39085df1146185c47c87f70ef2066c347869102b6040407241298152036c19c833500622cfc19d8a57065e2cf418983890b9a17242e18b41168a2d242a48128829b0df43c187850ec21c6408b414986720cd40188b3f02262d2c24b80a901b60cec52b81dd065e2cf4189837d0a9e05245a881bf0f061e145a487610e661cd436e815f022e4e6c0a6845d00ca06743f8924b24fa211c1a685d513ce156c5a3414d967a2d240af837d0f061c843c2854f03ba0c4c1c48b4100762d0c0a686330f2636e4a26414d969217542ed8b471572147428c81d70f2611fa0a4c339066a00c459f854f0152036c19d8a57065e2cf418983890292045c2e685c3168204a45a4414986720cd40e08b45065e2cf41a38031167e153c0898b4b092e02a406d833b14ae0774189838906fa188c0e78b470ab6279c0a685e30bce2d0c55c814916761b8c0da834d04fe09dc4658985165e492c06180e50335053617181dd11320b0c45987ad04fe01940a689850056040a0e7c5df0dc2228c47c88d30eee1c3439086b30ec5070619c833500622cfc0898b4b092e02a42e480b1022e2d1c2b085df0dc21b7c4f341bf8b861cdc3c081b90ec5067e0978838829719141e24149918e1b2c0608159130a00cc37e4129892a07740af8729007617643198b430c2e027c3fb87b30c0e067455c806901822612089c3890d45036e19a8339125e0df43c787890f1a2d2c5a88b4d01b6195c38c87810e661cd432040db86fa045c3b0878281530cd419c832f167a0cec52b81cf0ba600c459f81dd06260e24054898501b62ae41a2811311f605240948617092e19fa094c33506720cbc59e833b14ae073c30d8619167e1e245a881290bde17d45a18189168e0f441f48d628293186c2e98339065e0cd459e83870a92153c2a18b45169a2d1c33c85eb0bea1b745a48b510e521dda089c31307121fdc3d9819d0c0e019404f80fe81b7073c0ee85fd0bf617dc5a88b43168e1e2412e87a481530cd419c832f167a0cec52b81cf0ba600c459f81dd070e12640a480db13ce15440548ab90bfa17ec2fb8b5116862d1c3c483d1270d02a630d85d30c320d140a580a9168604a42f98b51168e1e2408994b4829707043ff93150f5e21141bc80ea81b70cec19c833514ae0cbc59e8031167e0e1c0a484990ba607740cf8ab901b6052c3ff82e10f5e2d341c580eb169609ec3328b24833f186c2e985f10bfa17dc35b8b4916a22d1c59d87290f120d1c2a188e70c25052e24c861b0ba618640ee80a901b62d0c98a81290be62d445a387890a8621120a4c61b008f00ac019815713cd00c619d8339066a295c1978b3d0626144402389850062045c0e7819b167a295c08b81cf0ba61fb44779315111e05240a58ab9068a02a40df8b4302ba04a42f68b4716a22d2439487770a1615f20a5c5d30be217f42fd8b4916a22d0c1a3857e82931fb4447931511de1fdc59e8a57039e174c0ee865b168e181c55c85f10bfa17ec5a48b5116861e241a387290eee124c2be85010c2d00c619a8339008e2614288833b14ae0cbc59e831306fa186c29f85630aae15945a68b4713ce0b8c0a48031136a01940348b41081a11720a4c0e503361fc43d68149112a04340eb8ab881cb056431a4031866a0ce42b289e70ac62d34171878d0aae2d1c19d8a570a7e186c0ee832f167a0c4c1be809f006201a407180e51682052c0cd8b8702b2056c5a48ab903a604343c885dd0bbe2d0c5a887370b81052e3f887f524961eb41bd8847112a0d0c2ee810195722cbc0658b42806315944f38031164a067c3f987af119a199c5a5404786760ce419a8a5703ba0cbc59e831307120df402389e70296186c29f85630aae2d345a3878d05c607e40158103020201940cf87f10fea1eb444a8ab9017e2cbc1a1838d06f62d2c1398667164907e6171878d0dce26d40ac815b00ca18d455c8103017e074c0248b2f021a2c941a182730649052e19a8339008e279c288833b065e0c4c1c481170296317c081809f0056012459282df167a295c0e786e70336151c3f68b47262a196a0e7c15b02be2ae42f88b488297144408b8335067224bc02389e70676295c189806503f200ac01f804901de2c9416f88a9168a052c047805902124bac04d414b86720cd4189833b14ae22a45a2832f167a0df431a819d0fda1fc44779315111e1eb42598ab90bee073c5a3810d0a8e052a259c5d306720cbc19a8b3d068a06fc0e08113168e17cc36a8b4283f3144419a8339008e0cec197831307120404259809f022e295c90c86830bee17ac32d831b03f112ce288811700ae027c03285d3066a0ce44f3833b14ae0cbc59e8313000a026c2c38b450a9a067c3f687f1262a221432d8b470d060e9427184df0d6612cc3b18b490e6e17c45a88ab9068e056c0e046839bfe105232dc5d3167a17dc2f58ab90636181e1a281c08b0f0ecc6ff9294808f0e1c2b280468a23) (ReplayFast.packedGroup 6 0x10c431b80030799011e3229221144a0bcc9ce93a28077155c08b403780d238d2019cb9b164e0e2a018c339066a00c40198985095a2cfc01b8b4509522d041d384af16961e3c251837d06260e1c1978b3d0676295c03d85b90c3a122c31281dd0076185c44c87f7110a066c5c384df02b2056c0728b4909622ae405c85a30b4a1cec219403b86720cd40188033130a128c5a1861d06fa01f2019c03700620cd419c833b14ae0cbc59e838706260df4019860300762cfc252849f09562d045a18b4b00d22aa42f185dd0bae09fc3f98b51168e2d243d787370c0a233435a8b4d013e2cec16b80e50682065a01dc37d06260e1c19d833506720cbc59e8031006e00cc52b807b168a16e42458625007603940cd87f10fe649f4442886f1172011c5a5827f01222d0c24e8b4100d20e9c26f84e3088e1acc2b7876316921cdc5a886890d3d0246018861d066a0ce41be85e30bba175c2f28b51168e2d2455c87370c0a231c3c08b4d16761b7416b83ba808f0c4c19d8339066a295c01b8b450b720cbc018837d167a00ec072819b0fe222141c3803300f612842538b431682178c2eb83a716a22d2427187370d662bda01dc37d06260e1c19d833506720cbc59e8031006e00cc30e8a57013e00ec03e8b42807712742508b41169601a45be8aa88067295c03d8b450b7218ac01d815713ce011c3c78c7d169600cc2558b3e808f18ac24581dd1166185c03487f71682066c25280e5167e027c02383728077295c5a285b909160774015809116961e3c44d86170f5e1fdc1c5803b0335024606b8b4514ae12ac2538b3f17e62d0404e83a700d23c1a03dcb450b7215242a5854d0a822cfc5a689e7168e127c25684ab0c0a2d0c4c28b4b16a21a3c03d819b02b6067c55c407b8fe622e45cd4037806218ac19c8335070e00dc5a584ab094e2cfc03d854f0aa22d344f386c50c4e19e203ec5e30bae02a45a8407b86760ce419a8a57006200dc5a584a7168216ec257898500d212845a1809d09562cfc315848b0c4a07741978b3d070e0c4c1be804700fa21c40488863074a0fdc3b9844707a22d242308b470c2e12f463b801500f502461be8313066a0ce41978b3d0676295c018848b006e2d2c2578985094e2d0403485bb070e18ac2558b3f008e01f42508b430c4a07745cb84f50d8a2d343c686170f4a175c5a384bd169101f63fb87d5033a039c01dc09f01c900de018862b09160cec19c833514ae07741c3878f006e2d242da803b0952129424e8985167e2d0c2eb807d168e150c1e8889910ba011c1fc407d86720cbc19a8b3d0676295c01b8b49170e0ce419a8037169200c401d849d1686175c2528b3f0676295c2da878f0c56122c0ee832f167a0e1c1be87ed249623bc423854f169a19e430286dd063e2d4201dc339065e0cd459e833b14ae00dc5a4815f0b6a00c4245831306fa2d0401d85d50bae176c5a38b431572128c24f8985167e01a413f819d186a1fcc04f87af18ce03b401989e680770ce419a8b41065e2cf419d8a57006e2d240af85b50f1e00c424581dd062602445a681bd157200ec4c2806901b606749408b4680770df419a8339065e2cf419d8a57006218743c78037169201f45a8815f03ba12b42518b3f1686153c01d87210f05036e3c781dd00d2067461a924b013e211c1bf855313cd024619c833500fa2d4401b80310c560e1c1be86c50cf21814378862b0c4a13dc27e84d30c8a102c00283c880fb0ce41978335167a0cec52b80371692057c2da80310c5618941c383470e52176403e8b4d0d8a19e436e877711e622442be84b109ed01f62ec8339065e0cd459e8729068e0cec52b85b50f1e00c424581dd070e06f455c807d11f2228c306854513ce067c5a3407d8eee1de437086e30d1e1a445a38b3b16862cbc06588c6806f00c4315862506760ce419a8a57065e2cf401b8b4d01221c843af873716a20d1c03e8b410b7604a45a384bd09ed01f624584a9093a26145a1827f0bc601f2048c0310c4a1d8c19c83350062036c2548037169a1e3c315861d0c4a0cbc19d838706260e241be81270b42169c26184ed097a115c0a48091250e00440c2815713ce04040898b50824f0ce419a80db125e10a436040db86720cd401b8b4d00621874312833b14ae24bc1c3837d168216ec06d8149097a16842d280610f062d440a686010a9e154c0de8b3f13ce2ae4093812f02aa003a0a6c417097a0cec19c833514ae2d042dd878f006218ac30e848b03ba053429983cf08e22d0c2f1868f08d9053619c832f066a2cf41a3833b14ae2d042dd878f0062122c0ee86dd029a10ac5a185e32549053619c8335125e1b020a4c339066a2d34018861d06fa2d1c21181298a8a1e3c018848b0c4a0cec19c833514ae07741978b3d068e073a06dc0310c4a1d8a01bc78f006218943628763070e00c431586790dba1b14245862506760ce419a8a5703ba0cbc59e892f0e421cdc39d873924de2d449cd865d068e13cc59f84b1097a2d1c2a185df0eee23d447c888d1146143c2dd83d1168212745a14031866a0ce419d8a57065e2cf44978387071200c42d685ff0c1216e42da8b451692036c5a88347006e2d342af86c5022e19e42f686dd16861a8c5a5868f249a23dc45c869f04fa2bdc592873b0cbe49ba01bc339065e0cd406d8b510676295c01885b51692)))) (q (q (ReplayFast.packedGroup 6 0x69e0128e1e8343467c32791a283070414873416fa32e193c8ca416d8c9e3f220b5c2b520560ad42ed816b0576051a0b5c2b502d6190c82182a5170105ae32382b52035044e00483ef1bda125a07fc671192a19aa06dc581022d032621e9415075a13541f8854a81731c5470b870506be0d42044cbeb0285021e77a82451f4901d60ed81e103ba27644a089c30172021c0b68075034e0df41c481d50c3a03fa043c0b903ba270c0f08941010e0cdc19d89e7141e0224613867b1419022606d81dd1386021c19d80c9140202e40f0894103b6276404481a1140a2ccca3382e114221d2c2fd8a0b126a1ca47068419140d036e0ee89c3010e0cdc4f380c902262802043c1e1128207744e180b9010e036c4fc80c9140208cc7e889e681b73dcc06d408783ba270c0f0894103b627644898087010205bc0b5800e82df279c0648a01017207744e181db13b24aac30c9467022708cc4fc40c9817207744e181db13b205bc1ab8ee4817307844a081dd138602e44f38087019102e60f0894103b6276405f89f9017208cc50040b9839607844a081db13b2030450380bf13f202e40ee89c3065a060c0b78c43141610c40898a05083218120e5c1e11282076c4ec80bf13f207744e181c5039608cc6aa8a008c0b380434d8a10868b09ac2a483448c070b3c0a146018e2a190c0db86710956105213bc01527ea1004300827707d518062b993b289df041c27745638c8647fa259c109096503b62b180ec85eb0b9417a406d820a01b2049c61d012515fe32191e0864f0c9c2bf40a98c8a02a21b6c10706d90ece2ae83b2894b191c9024447894a111a051c499014507e632181f8824f1abc0934375820a0dd22f6c01914fd17062f685c08bff004c54a412b8c8e04aa2fec643214d070e08381c285b71ab416d4129821204a21bdc55d0c2905862fe8160866b191c7ed43018e2a1a9432186d1066a429a16cc7050bea1c0a153c2f9052d012625680492485013e3b683a1001e013c02d947684e7091c405881f03e607dc11d823905b209cc15282a706860c020dcc005064105961e4837b03721c5430e92a102c9103e32890e08563103c15845f78e121c0c5ea840f0bee156408b417d82fa1c8a2f8c4a928c1179e3288f0e8bc7008c43e45dd883630aa2edc005024a406a2ecc08908b9174e951866a8a7f091c29f45bd87ea00ca2dac2f9247116b622284408b4b128424245a38aae12b408b45198a32045a2c3c57d22ca28b488945118a223c122bfc7590b7a2f1a2bed01d054a413a2b7c17f27a9158644588448ab70d8c1aa87488aa717d478045519f82106c7eb454f84964e022a5c8a10d0206e21d3c3a70b22045a2a4c2cd059203822a2c011103514fe1258eea8a3b3c847a58f35187a3ca2288cf11054a3c0a16ec73505b9143e002827707d912ee292847709760fb2286c855244a20ea280c6ad09a513ce02b80ef18e1138e1cf8235001d0a3616880e1051a06da26fc5950e45130e01187a28967166c0308399086218f423b847109a2134c0af85550b96045a253c4a50947158c20a449f83c60f32190c3ff0641125e0678c1d01a100b6324802c89270934221938089173fdc245900089233ffc7fd84d91fe9122e2838ffa890f0e14101446fa06240d426c902a88db091c79544618b9a1da2223c03f1715028e0178275014603aa211c01b0249103e30e862b0a690fe639d862e87ef112408b43dd800a0b3c1ac43d189da308a1e3c47127650eee1c7939d0c6e14c41488670876b017c10043a789a613441c6c51f06d713a408b428986d60a221bfc49f095a033a1bdd28b0372129c0f4437988e610ca190c64507da0c841f5416387da058c1f541ad803206b2069c64909da1aa41e280d325150dce3108ba706cb0cb462a4359827e1a2c3824137826e0fb21a7c5c7022d081e23c874c8133083c103820d013208121a6c577240648941ee434591d203e407043418742220a192c13b0a3a055a18fc059031d0bd6168837d05650146115805085c70fbc9d9850c85c317c4a3342df80060f1c21383ea85b7001416bc5250587134c15fc4cf07de30442f685bf171e045a15cc63d07de1c242fc83590e81085602d821485130ca4144427d8ac61c7a13dc671210619b213bc5f3057d097600a8a2f275a2c6c5d185550b8e17cc1a7811683f31c5435290a70b921b4a0ebc64704b6190204bc05b040101e633a899880a308341ce840f002a4eb460f809700a212a400780bb00f2036a0e7c44504961a1a0e0c18f030e0cb454b41bf888a29c20dec2a5048a4d2a0dac467087e10720cfc6750d4e24ca0cec0cd09f603520cbcb6d05960d8409d415f830e18b40c6412f90aa04ba0adc56b283105568e782a52281053689682a5236104a631c859b0252134a057c6390a5202ba0a4c1492172149c8d541498a4a14a4856412fa4064e42094c6390c6e166c03082b909a102ce31c80b309a5049e2cc84d082270d94314410189221a4c1da88c508dd03b6315855907da121a073c37d071209ba072c40107d5036e14280fe81530ffc3a693a314b217cc23881e9022e11341e2409d8bda1212048c46705b501ee274807d00f60f9c04e83cd27c6000c31e8090813b13a403d807d07ce18dc31c84d10012024621a8c6480fb0f1c1e280050c72134203dc4cb099a18e49eb4069885e) (q (ReplayFast.packedGroup 6 0xfb4517845f07e23a1c010865a874f123c39885010e821b841d380290ca24384383c81522150e9e1d1908120ea0bec1d3870d1efa478c83d43a785f6027c3ec80231ce20e9c38346e185ae14041d190ff20ee1b9c86e90f90dc247947c846e1813e1f640108e8b0dc20e9e1d38b0e8e830b5c39e448f8e62123c804470d8052009c7be448f8e824034386872109b6091c656926b0f461e5c1f08d631abe123c87d45018a5214023a0c70d0e7b351c866473ba0ee1b9c9fd412f825e32b2394c7290e73193c32990f88e631cc480a473784561f7239ac64f21d9163e354858e8e670b04012938a8907120c02747318c9e4042397c01f0c191ca687e865122111c5e32791008e2321ac210470f80424e2a230c1170806085a1fcc5251a5d0df6356837d0e2e0fe20bac6511d21034e356864509da034c18088a1081a102c230817527c6170c01d42dd8d561c542768301114217f415782dd05ca1c0a386c23505ad1b061c3876915cd196e3d3920b10ae15ac60345d789b218d226dc2470c59123e21e827310aa480ca0a83ad0f2e107c26d84dd091e175c922462d887a196c26a862d25c21d4c14f81448ae3000c19040d389da034c2b883c50bd635022e0c3ff0c8a13b4360874d0b820f1236dc6db03151c1e7be8f17164239c2080c5d702011bee29386fa8dc33e447458b211e41085e10b83ec857f149c39e8107057d14ae38a86a50c8a4e8c2a48a83072614ac112823103d20c022a4c74d041a506c51242318a9203845d58210818b08340db87150c860a1c13d40bd802608c45d180c5285a0c4405e8c268bdf13542fe45018d5a0e8c0838771059e02bc28087090c8217bc39f947482eb1b842b887751c2e17bc0ba47058c9617fc11084230c011b5e110866d0dae1b3237ec301055e17f237dc6a9020e0afc4014217842e0faa37ac01b06410b5e35682d68b1f190c49942d98b1e3a1438a863d08b20da48398a8300421b4c2e990cb07e208d416b90d121921bc411282d904220aec2a4830109aa2ef41d7882f10a60a64911829f096e18bc27f8d2e85b318f438a820b0e060b6457e87cf16ce433a378c20d28d606da376c5831b9911663598d7a856f1abc22e845909da139433a82b717910d3e24e834e8dd7149c08384cc807717ac01d436f86de063a374c38107120c222fccbb1031d15be5d892c4842f144c10b456d848a51f22afc5f90ef913a63c682a505461c3a259c2fb22150dee1bd83ea895315d42bd90de827b118c905408b811604f21ccd3a30e9a039627f845f1455013e293810700d5005600a8b1b01ca10049fa816b08e22f9c027436b86d60e62217c10917b60e6220cc64909da1dd40ae83c4828711cc20c407b828601ea1fdc0610b360e6421891e709650fa60839232874f0aec2b6431589d20e342b783a7062a0fa20a1c4e507fa1b1451c83c480f7050c1e3842f01b611dc03d414380d218dc31e93d909ca13a41f683fb1f2e045a035c06b02850a3e0838066823305fc08c4085822e15642af88ac807b0a3c2548085007a040a373c6e705f20bfc8b446e7a1ba0bec87f4331870a0cc412c46e38c7a10da370c4ed0d52132a333c4d3099a1aa45ce44bb8d5a12ec42c455581be0cf21b5c63d09a101f62aa836a80d301a428f851307ee11c41f3838d01b601f2034d3b30a3e144c1fb838d01b601a2217c3c701b610ba0f3c1e7078300641a042918522199c9e283ea83f7017c06d8117086207ec1e081090d7512ce23c84b28b47017c24b85a307d506b61ff81ac8dbf189431584f70db70fec1e2849d27651b56a02855327bd146629585188da70ffc32285d28d8b00140b5928a8d830ffc06946bb892e040ca30838124bd0fde22683f68d6f45743b791588d6b14942a9437980be0de203dc07b022d1a6e3a68a59042d182e436860a8d1f0bfc3474679982219e41f6469380c2162421b468f8af24ab233fc4450cfd1a2e2228b5707591636125884081b7163406d4689992e0bfc17d90da8d07007c1df46818f860eb233fd4ab0ff119ee00f92388cf3101408b4665855a03821cdd1f30735197e122880d24b1197630882eb04fa0fb232dc5fd113e228232bc57505f61ba417d857526161bac9564035903e205c3e08855100a01c41d6803503e518d65bf87a714e518ce1238f2e8c5f1a9c3af86d2850b44548679137022a422205dc43d240e293a029ca530aba045a026c00300a6013405d828518bd18b6a0a843d251918a635680b909a5189e9c2818c8c2f01840848200816705ac29280b28c2b202c40f8c3e8c2700441a0460d8f3a1e9c433860b90ae4e42183c35501ce0c1a022c0450275182602e80d48c0f00fc25681028c0b155c29a45db8592514a178c38105e11606111820c8a97192c96c439b982a0efa1cbc46704ce48da171c2671c220e5c40c41e782d60014004844f245e17b40f3893516362e3c1fd847908ee0e6c08b41e782d6079c21582e2890305ac004922f0bda532c529855d083311ec08b437d89ce145426542e185c205ac002800907d612040f18117251e10c20b5c64502d50d7e221824b26a507b61fe851307d905c62ba8171103e20bc0f68d8486af230489c435180621d92178c28f18e10b861fe8db483a320dc0e885fb07dd0ad61788b5e846715dc2bc917083ab007c67b41a784ce069a0e5c32b0311) (ReplayFast.packedGroup 6 0x47e38b811e8367199c242411f8dda105c0da80d3023e06cc8498f7f102a141400f822b1ce506ce0d98fad102a1414010822b1c9106ce17c841710ca28f46a6411f83a2105c08f82511eca06cc6ce90aa83670be42bd83c50a0a0e5c1158e7c823f05cc20b811f03660946050825083670e546ce8fca823f0be401287a303661e6c2da882f13721f5c12f826304c24fec0ee820d04220aec58382a7023e13fc2a382a107da13a43348af8872b17445dd85050456390a0dac6ed072a042416b841704a2042416b873d08320c7c0da8759804a376218fc64f212106d63d387a30f3a2054436881f24a23eb489489b31c22119c13381b50ad60bdc05b8f3103620c7a39ec73d211a00947d3473d902a452a1cac6ed0e7a042416b8419072a1d64327875d9d02007c7c54759804a008443a47578c9e431a3a9c71f27fe51b21cac4170f462054405882f072a19dc2c74747858215b239ec10905ae1ce439e87468e933e0c73b474788323e1c73e83c521811cf608482d7004a008439dc4191ca11ce640a906a8b0b04242c24395872a2a1a2c2c5851b991bb637687178a4e304495d81070a4e105c9d18707890a027433346ed882e1bb406987070e2e3ef439c84a11c56106239cc2ff0af61e9c470920b1b8248e238bc46704ce28f45ef909e8e0f3edc84d917b0ba30bfc2e846ed821240cc16b884a8943128472580251ce9128600f80211f0110663a88b0f281a289a128d3a30e9a147c1289423090a128420c80468db70e6c79c46cf80b2042430c81a30b0a057a23ac4752765151673685451e251ad65908e628d373ccc5908ea88cfb16741b994628cb748ec06a465780ba123a2faccdf0372362c11a8cde8b8f458408390968b33085c8ac455397ae1cb40db44618a3e11821b9c6210b960dca1d3cba308120e9a1cecbb507fe0e7402e81c50d36162c0e086210b96052a254c4a903ed085e327915a83b31bb40ec8216874f11d435782170a4a062c2c18dcd0b9214841d385308a431d1c2a9874e8a1f1e9c436843f27de2d8a16ec2a505b9139681d92191e1112a6405800b90aa48941d883af096e002c25c43d19cca0f44824400b8baa16c42a184950015093600087b90f4e22c4221824d0d0e47c403982a5064d123e1ce923086db469c1b690b6862b1abc32280a107fe1b6c27684e5008e0c5435093c50e99120621c93ba862300445d18a2f062217cc58e444d80320c821e8c39f15d105761ff937080fb1abc2cc8675001200140b586cf086e01f422684cb02ba4a2a0bac6af0cea0e849df893302d605d21dac3d10769112604b83d182d60c8a1e4c135011a18820a0c019028217b21ddc41b1b2d0e360b5850e86f309146ea430fa23e045484342b78826247a03ec6af0892171c2cc807d00120ada03ec59907a228a403e85f517910bbe227837909010b7651881f685b3006422794cb05de19140a083c885ab14845ce84ca82eb049c51486af0b3219d416a851f0daa17243a786b50e8d051e901842081cb3e643298f9081a70b6480680e5028e401416e830f071a034c0ba83bb0aea066417d80511d1600844988dd121f6116615d86a50e2a4aba0bad08120ee1d240288e7081a7116402883bb05f6034c3a4817481a743dc74580d3004224c487d4459a10241e483b82fb00a2034c738907d004624c21ddd0ff0ca2442a1c6c38d061f403416e814701ca0b6418783ba878b0bec383430f80a202843a9830e877741d4872805101423a1c254874321bd0b76802814701ca0b6416e83bb00a20f140ba8e8a878b091c1e290770ca241ea1ddc4b107750f169b1934e877719149d1852b0dbe0ea612386d30df24d7216ed00705b2039480281470752014472d865b05ba091c1dd802323e20a9480943bba0ee15f433e43a98142403a0a3c0e50b660b3c0a3873c871b103c86e40e585b240341dd81730e2e0e3486b90e3221e41fc1d484b10a7a039429c90fd0a12123a072cbbb01ca3a521d4d0e3221e0f141d490fc878b438c88783c50cc244321c6c3bb201a0e3422c8656891f0bec2ba8c0488b30eec3ab838d871a0eec38b82d900a2116432990770e763a2c9b1882e871b0eec38b838d05b10f1632485c104ba0c3a1c6c051274619141ff874d0ea2401c18785c103da011c250838d278e0f12187d10520f20c3c2478e8e8e2f0eec16c87170e7243f4871910f07530ea43a4c2fb0e911ce638b87388caf194c86e865721fd1d2601187d88e2f40341dd82d90e2e443c3ac874905b11d661cc91028e2f1c5c1dd8757a01a0b643a9c399202d1c5e16c87170e93149c9d140e5880203949fa474380423d9a072c0e507d5116632990dc877740540f8900c8753014474a43a787764f12062c6ab018a1c5432182250c5e08c216cd00907520b641d38731201a136c32885d7220d0ea66a382d9a01640346ce90cd074e1cc4806843d073e0ea426c90d508b20b64552474184d64d9239ac01f1ecd1c3639a90f08e0f007c3ec41d5854a0752370c22b144e1afc2048ba30c8650721d3c3a7201d196e66a90f6874f0e9c804448f80421f621d3c48f0e62140480683a70cb6103c37080290ca21c1a370d08105f630a43ec822b004639c232dc6e11a72196c87f86e70fb2008462b8e8a8cb71ab42928b7b07da28bc22f83f10cb6008472d46e18d5a41d486e852516f6))) (q (ReplayFast.packedGroup 6 0x42da06dc04b01b6012409480050006080401282db23b6112488480630d52328c8eb4129a43a0124002800301b60804086804b02520274885412985822c1c39984ff054a0b0c35491d881b7012c08f90568097012c024864f05b63de2025c049009604a406d864f05b6022c8484129800a000c06d82db004a06d4100922881b70b6c08f902480970124002804b0b260b6c04580db0c9e1064330875d21860484354806320fd036e024804b0116001400182010b260b6c3ab408b800a000c29382bf18222ee495d863d08ee139c2cd808b01b5012e2c9804905b6001408f83cf0c9e42e40a482bf18224aec02581b28163057c2e78279022e144c266409d872a018e09483fb0b360b0c49984d10a3e10941bd404b898e0fbc608809c8093012403180b12032012c819412b84fa19b2025c04b025608d47d7412b896204ac11a8d3c82570424012823505a9012e1cf82d700960d0400787df0256085c6018bb925760fc4216864f0dd63cec26a8383075d04ae012812b04ce3e3c0e8c2ff247105b61df8f3282570de479e40b1816204ac0b68fa71efe041c0e8416d825602c4024816d1f0e041c37d804b06823f947ca82431ded05b609580b10092018c51f82d7068216d42a3412b8256408c09580b1096205b411a8d9882db04ac058804900c60b5c02592291b960bf4133934305760844a34836107d20c7a095c0b10092018c258812b177e012c1a0816d06da3c6c29386fb145e3d6c0ea8e3e82db43048858f5f0df60be412282dd23b104ae058804900c604ac11a84b11b1504ae1cf82d700960d04007816d05c6193c25d907f1e4a2ee495d838307e210b409544bb85fa099c9a182bb04224d74a34824506c20fa478e42e38c9e42a48788f430df6090c8d0416d8c9e431c8878f630df609146c191dc816302c40b68fa71f3e08d40e8c2d7119105b60588f7501620434024806305c605ac08481d11ef605b429286ad1e462dec25d89330bc210ac0b984cb09d6037c55a82fb172505b6031804901620b8c11a80b102d90b8e16b804b06820b8c2dac64f1df60db6122935d057651f2171cefd1fda3e6c12282c1263102c6031804901620b8c820823506d9112617e921b20d10db601282d700961e84907836d15ea44221b6c2fd27f641a2171c0630092487c05842d58d12478a058c0b1046a411a090c2f923c502c616b804b068202c48a591510d9e4362058c0b123b6442c17c921a81630094327839b1ec50126024806305aa047c11a80b08093047c024806305ae048493082d7023e0b8c1f683ef18220fc404e84cd09aa02c41d7885706da193c1c18f5286db197c7aa4121823e048489c91151f46487c89f41b585f6478a090c2d7023e321c0908025060d048616b87a3105e04848e28af5238d0486327839b1ea901260248c1301a6018c08f8121036a0b8e1e785270dad048616b811f024213fc16183ef18221aa404e84cd09aa0c1c171812109fe0fb41f8802515aa1e8c42b83af22aa29bc8c742e3a272445489e82f905c63e8a090c307004a2c1c3d182bb103e084412f81210f3e45c2090c2c1238a473417e8e1081634634327919080c705d4058811f00c6042408380d302420d8c1b680251baa099c23685b5077e4452031c11f05ae0c1c1cf800f0d5e0b0c35782bf0162047c1e7806308921b5e0a4864f216d1126a3184d50162047c0128dbb1e5633e489040b1889202c4024c10901a6041c004811f02420d8c024836d846a3f02024cd3300910d8e11a918c824308d48514049960e048415d845f01f2083c10883eb0092039c5e740b18892047c16b8c1301620c1e7ec864f1fb902c606986af0586147c28984ff023e0f3c1b68b0702420aec22f821128d20fac1838363080602c21b6c1490c9e0db2058c18b02fe02c43a542b5856a20e2367c2f905c70b0417146698c9e3a922f5c5eb1d81069e23381a68ccf149c51745eb8c9e3af22ecc64f233d0b5605082d48ba33674848408b8aca022a2d2c8c308861fe4055942e87f30fe48ce4465a12211944d042d389aa0b4a08fc417023e120e05e8b5b28a6049416d819309064aea0c9d453044208341ad875104dd04ae4a586ea817b04ac1cf8013017a003a08fc11f0dc2105c18a81c30d5e12c40c985a50ba23dfc73990851b421cba2e8c4170326169437083150d5e1d641fc91108b4b064c20b8315038616946ce909483271b8420b831503861abc0c985d11efe39cc842801f07f117460c986e1082e0c540e18d9d195a1d243d141938dc2105c2d287590f42483c0c980d305f22dd42da41938dc216943ac8417062a1abc08481930c1a07c489345a58dc2105c18a8d9d195a1e8c9b180251c9913be31886d688df0e9423742f18dde1c12141c28305e1139e27792ba862b06e418a43bb8776366a1bec4e706f9152e2e785d881db186c07643778bd60dda217c59b085d12f61d1854a856312f415841df8c8e288a03ac1df00e9059632181648b0b1aa42c282c308c3144c23045918b4a1d32023c0470da64f141c7871e85ab149435682d48a8f193c7f644e980420fe611a860c85ab2dec60883f9013a0b54242439582120b5c5ad86390d521d4c54187370746042400783950a3e16443334395822e1b3c00e42a78a4e06d60da83ee84c705b47e24261a5962f7c434825f241e204a0dacc110e0d) (q (ReplayFast.packedGroup 6 0x105c0698013009206ca0e8c41703871bfc06941b39d3e45040d5c0131b26193c9b191430b66422a01ccd9d0071064e6dc839300261a9469787150ac61c0c54182af06660a2428c83010b7e06320c8c64f1fc505fe122865f195a111445887c10d0e0c9c039412388862c7a08cd35f037903c69018a8881af091411d40498092030e5178b0f0df205d2059c02515aa48ac000886d103e1ee42d240a5814a01c2050c05d002630bc1f780cf0392346a045c6bd05350126027804880f7185490188c2809f28bc2048ba300f62c3a024c013145e10245d183bd161e08ac51381310622048a01cd03f0027004c2938049181e013c009810705ae02840458c870026041c059808b00720b5c4269139238e19848e1408b8116004c2938dbc8117022c027c0a1009d02ce01c8013020e149c02486a91006133c1bb9475038a019a027c0130a4e01241f78a59284a032c027408b8142004c08382d7082e022c52c85992792105c02480130a4e4aec03680d308be02cc01c8013020e0b5c13091a2816700e402480130a4e105c083806d009e055c0698689036204fc15d81910af61762050c667002500e60e180138026012429286ad00720e7c0598c0f0cee190201cc01305ae0cd400982d709620f3c2fa803904ae0124009852505b64ae416b8b5b1c0a304412480df014228bc33c81190b92172c356839f0166190400488e901b60e4c0e980e102060cf406682f70572097c15d80c3247200849318297046a3aa2061c0490a4a28bc5ad8e05182209241b38021247100e602480130a4a303c16d92b901a60b5c5ad8e051822092406f8a2f16f604641a786790b9605fc1f683f10012025404d80d7018203c4061825506560c6c1b3819300422e9401c419380260b5c25883cf0be904a60d2818c82271114a1740db84d60a0c106407b8456289c5f3807a81170c54089804880d30bec17c908080c749042af83ee80270124009806903da11d418a80628027004c81980131ffa2d6c009808b0ea605d4094815901b6064c010873883273b8417d945108d62684750412996b61d4c0ba81292212475c76f82f9004251444ab914882532d6c3a981750252064c8068ed105f24d8c0d5419396b61d4c0ba8129097e06ca0bac2650e6d022e094801300921aa40ba808b1dbe471401083f88117022c0c981b383660884a288505096506ce06982f927f620bc9b18e6882eb190c39b8a27161e1c740ba41938092076425f836282eb09b41684013809205d4009811383da11d4031c74d0226022c023401380c604a40098c0282532d6c0248479165a303c04e8ba30c7a147c0fd401380c605d400981290116064c110945305760bd421d823f0c9e51f486341938c9e1194863414985a2071c0c74129a102047c069406380c6212a08fc2fb28a1022e08485850091018e094806302ea19dc2c78b5b0ea21b843a9814900c6193c08f818b01160a944d08d9d2399062e8d186612341018e0848049165a18f4031412982ea004c0248b5b0ea21b840948479165a02745c2863d03f504a606986770c8e0884a2984bd025105d600980db82ea1abc0248b5b0ea2036c0c580d281b72d6c024864701b5062e02e810928661674a3181d908c21d4c2e585c9031a14840bb8637045209ea0afcd9d1d4904a632e827a81b70884252827b03b21d4a009c0db0252004c601864f2172431c130857b0d2a1a64113412981b60c5406d801302510526323822104f504a6357804916b61d4409482c303b211843a986250b06062c2e485210c6e09ec110864f2172174485441298c9e08d485440db82b2012423c8b2d181e18f4289851f0b4618945d181fa8027056400980db022707b42e087530c8a0ffc54185d281b70c54009c01301b6193c281917f017a3ad4a12802104be074206dc0130092036c004864f0252446c8b7915b22fe15ec17f8b951e76044c75a8021282e074490587e504be117c32d411382b203bc0898b7708be13cc12f8bde82530be48388c570251036e009864f206e036c8388129977639b208fd15117763a9206dc0490056409c838836d0a8901ee0618054802701ec25286af073e01ec024943105860ad400980b10c9e036c8b784e91d69036e17c8cb31cd9004e0098bb3043e0134007407b80f608d4058c64f208901ee03d80db0c9e047c058808b00921abc16182f908c21d4431285830d46062c26a85c90a4214c41f883af10a221548f58a6f047a1a646f8913c823f4684760912722b600844ab40db80921abc1d382c28163446c6ce916e811747246ce914c80f70764024c0b100f601240c9808b024902c616d8125009101ee2418049809201a4128804880d301a403d83ed07de11dc0f1409d88e24ff2025d4a9075d012602482db0096375c0258049023e02c404e916d0116426a04ec09d0162012c02482db0116300a058c04b016236ec88c40b1804a04340258049000a000c04e82011b76447405890c904ce074204ec049023e012c16d8c488097012408f804b01b63f6404e808b1f0d027602482db0096036c08680050006047c7ec8201013a3f9c0868fe91f2a0bf49fd882f26c61cea06dc04b00920b6c0028003023e036c89c91490252022c8464129823e44e4100921d2295036e024804b01b60014094808b1ff902c62cd83fb00c618f41278bf508ee02c2094c11f054e) (ReplayFast.packedGroup 6 0x8320c7c18f030e0cb4144425d861215ba128c05f01aa033c2f8843083cf071402e8ba706ca061a0ecc64508ea0ffc9d181af8ba615640b1415788f2017c0ec81e70d75010e2b2804302ad06b61e383b71faa14620d5c3ef0126346a0cec01f23c5057608382b880af043c605815d00ae01240bac175145e1f3c3088b0e802b0f1c0ec84010cea09dc1f683eb0c7217cc0d5842705be00541a982110ab651a20aed0190153057460580a904ba3da472e826708ce105c01c88c101a6007c5f292390f4e1e6c2b582f70f8a02dc0d881890c9e409c6dc8b0303460ee46b9901a82bb302c054825d00ae00e420b83ff0c8a4e8c3a6815d09fe17cc0d6845f01a6164424289970cd61b7c2b5871504a102a660581af04ba015c80f87cf01520ee48108e5d055e007c7c6864f03390abe3d187a71ae6364c86540a980c221e42cf889708be02a423b87cf013a19d410a845101da36e420286790daa18e42e940a9803a02a427182671f3d06be12e8c0b00ae19141ff83eb0642117c00c81af078e011c13886d301da058a0d7cfa31d3a3cac00f8267035d097680c8c0b00ae0ba412e80d305d2354c0a4425d9816015c12e8e5d05d2407c80d843d050a4d541b480211fe10a160f8902684bb397460581b900ae302c174814904ba0984010839d1fe10976174901e8487018433a8a5f0fa5081e44b844f0b5d07b60e282cf0c06298419241e385f6315a087c0131815015e60480570026407202bd01900ae40a408782fd18ad076612e816b022106ae1cf8401071a48c2087c10f203106767cf8fab022a16cc7bf405780ae4012087c10f00ae401472e8f69003e0482087d019181606740878149807244da087d02900ae06740878c0b01a6355c29e8173029223041429120833b302c02b819d1d3e06ac868419d981640a402b900505fa15e423c805f181e13fc5e1887b0fca47ac0b4823d03622d72087cc0b021e00e41039136821f015c6058207021d052606982fd0b66018c606876f118244f2087cd5301a502d62ba8742815300742718f9f1d323c9c00f81ae80af302402b80a9082e012480e40a99816015c054810f007202d40a4857505f60e5c7b441499f5a44a4753801f08ce099c9c682350f4e1e6c0d7881f10da1f141578f30821f445c88e8e9704863e7205ac03907323eb4753801f08ce099c9c6879b035e2e7c40f87c51e6210e49d880b50032389a054d0190152302c02b8039205207b426484d50772068c81340a99816015c054911707324472054c057181600e420b80a9073200e4753909300420982054c47500ba041490c81c5033a1224530825f08fa022415d82cf26860bdc0ec814880af015c0544047878e011c3a640a9981202a43709019181202a4814810f06d2078c3ac8d771efd078e0da8f68821f23240da801f0cd102a688991351f420bec13381b52686007c15d8b0f1d35022e1e3804781520d2452c8046801f01841d08105001e0f1c1f783eb0a3614b41db8fd5022d015e045901f2052302c3708159021e11e41f783eb0aae193c8138e05013a094a01dc3a100ba071402b837f0b1200ea087c01d0eda0eec11a91111d323c9c17d8021021d022e604808b2256445489f804903723a7417d805d243220540109089038a29840ce944f0111022e604808b0c7a2cb480e408b82b230240f1816b020a022c170847903ce0afa170d1fd0042014474d408b83c604140b5800502b2302418882e103ce0a9c91785ed222644b48fe84d50c0a0bec32c913311d21e0c38087090e160aec941882f244a12e42b587230ae607a4898858701150b86082816b062a11e415fc3c704ee0fbc04982e11a35078e02e8c090cae407423c83eb057e078c7ea8479078e0fac1fe8116862b444c17d810f1e510c461039134829f053c02a42f58746041c98d42e388a60d2a16dc61b0be617ec03540ff8e3203fa16bc57905fa42c20e0d39b05261ac20d1c3930df904d61d1931b03460702020c529059e2ffc02082d480af04d402b801c856b1dbc2bd82b4827f0e8c33e4041808204fa0e0c05f0746166c0e281c106e60daa02bc1c500ae2e9c310832d01020c241aa80cc83470e8c2cd81a317c50b56356852907b9068e1e481a3085e24d428b814285872c3c1758a2704562f1433980f528d5065e43c80cb058104ee16784c517fe04ec07c8041032e0714137413b859e2ffc020813a8583018444b859f03810afe5da809285731ab4167852906b10ad617f8710855f01640e842938c9218ac206871b0ba501b60e2815700d601b423d853280db07140368093052604ea153c47b09bd0a5e3b7868e8507390c0128e5884c31e9c440886d07fe4e8c3a684ff08be098213dd421083d09e611d827b007209e41cc907084f300e411d841702ba09e213dc23b04f60a0c30f428994d20c22141c399007109f621c8dae84f708ec01c8417118209e606981b927461d345da84ff08be265c2b5825084c312dc20e84d50872052a128c57103721524114822502ee06340c7938502c21d2a124cd7120d5090e2ba873484773674058421f9dde085e1228118816302c482041ed85f607b20a4c05d174e05220fdc2670d0507b62ba876f07864dd438841d98b4217140c2419d833a083201cc013204200e400983210e9a006422f807b1e1907464d9846704ce213c70841b383a2))))) (q (q (q (ReplayFast.packedGroup 6 0xe482a8479181e003c03b83ea80ff193c76a402b800e01fc024802b01a6059c2d98193205e397c11987431fe5064e6c988c11cca4d8c7fc402b800e01fc024805d24ca059c0158193205e40e472f80b51fe5064e003805d24ca059c01588e91c0a1e0c03f8049008a06ac0d6819303ce07d45dd8e6103ef38cc73541f58552411a0f3d0031ffa124426441ada07a38cc0c99058835748640d5852b073241bc10b8f14835741747328ff91e160bec12288108327190c0c94167917e001c03f804504f203d611b905a81d3008484a407f800e1db402f8479181e0fac2ab80e902e622ec07a85b31c0a23a428c80db092e074c0ab84470c0e229c2188081010601fc2e18393034615541a240f5800e03a460784ff01ea40cc81b9039052e401a07acc0f09fe092401d873081df03d48ad40e9800e11e41f58c0f00be1db400780779c0a06b423c83eb181e155c04e804f04a60072022c057204500ee5e187cd10f60aec8f5923e801f303c23c83eb0aae017c3b680a127e200fc00781ab060a14dc04080bf0b2a061a007c47907d6303c007803a800f03a4825800701d203bc60586dd008a034c03b86e72092414c8168d211a3a364c9ac87e9240648940b381692596423c95a85bb0bca12342a08561022a046c2b684e483330b3c0109096808b001c07480ef008a414c8168ff705f62eec94f40ef989e03a6003819901de034c629905520be40c407492031b25066600380ef01a6353c933818f869a364a0a3c2f90fb104f63298e8081df03bc09e818f0052051a0c7c6512175051e6298815199d04f6077800701720116474805d038a07b41678bff0056180c11180450a5e033c23f8c65093a168457d81e68267194485b40efa5220e4c0038c090266289c1158b0f18e6097c15d80ef027a051c916857503323fca0a3c1471546044209ec2891ff103be077801118c104ce9488007181207b412e825f1a9e04f40998bc1245a15d40fa41338576083c109818f026648e414a91f4831f15d40c7413d827a07da144c029077e3c2a12ec1ed04220aec0fb825d027b15d40cc813d028f15d49418815261620bc1ef814684bb40bc15d928304ba20ba09ecbc1027a426a12ec7a31426008c73d41f7826638ba0fad20b0332118c84d418f9ab620540cc8463004639f209dc6511ebd04ce01180291d0504ae329905a822319448604007822240b408880070dce1b94605411198ba1944003811120662fe48084111a2f6442c17c8d9318ae1e8c0118ee081ff4d8c65640f5a1b6457435b868e817319440fa4075825619ba01ec029073500ae09d81ec800f001c8268075000e0e84015905f01ea2c840f6803d208239a47fe8c6b20cd00f61d08b2103da068c05c803d08e604ca05cc6a5017103d6003876d20be00ac03a8393003a0444513822b161e31cc32a87130c6e0d1415d80f5056e1a8c33783f1007e063c07f909b22b211bc43f418f80be0b7a07fc05f019e072408b8589034a10c40c6843905ee0a74417882b10aa47ac1d688291e8100ae03a865703da191490c88e9000e1db402f8c0900560afc31e80ff028610ac53a8bd5031e385c38480cb0576083410981f717821b6a0fbc809054a419a03ac00700ea41320fac65323a104463b6811104ba007203ac00700e90546329917880eb194c83440078ca201b447483a1000e2c840f6921900ae412c03a803d0ad616543c181790b0e40b454281f51102312c25c407580ae412c1c9815111d21b742398a75026613e406f8587205a01d4542888110ae07d462584b709720ec41d78bcd0a8617542d884950f121a5c2b08b89019628220fac9a1231102e65b880b882f3068c5b88e168267068c099857e807b23a402f876d086e10c431b863d011a112c228803d030e09ac0e482890f06082c2fb41538c9e461a036c6511899001e003876d02220974036414f9e8e06f4830411180be07140c781530222053a0a9c76d00db0074015c1c105c1001e32885af04ae18dc3b6809f00da00ac08887130572289c1158b0f04da001c04982b701ea0b440a986a30caa19bc33684f90b0e037c01f86110dee0d445a889e7130a2d1c5a78b4b168a1e242ef854d0716126c2db83d2812731cc626406d8ca216bc12b863700be1db400e806d012611ec239842b03ea063c47482bf01961e0c29a820d1c2e4a842c380df16a22d2c3488b2e8127007404988e901fd024e049801d00be0abc12f826d0b5e05e440391eb0c9e1fe47a6417980ae1d4431e863703e607dc0bc82130b0e10c410785890d820b42036c05f038a4f240c7842b00d90ade513826d161e08ac20982c30ce21c64168425d84562c3c07a8a2704da044402f946b0622032c0c7825d0b120e1c0a182b705a10c46349845d086503d6315841101ea2ca402a41c18c8a0afc0e042e180be0b8423d814307ee448a170c05f01260fdc21942df8856032c0c742b9961e08ac51382c305d610446b740ff8c6e0afc02f80930f0603fc218858905710afe3158719081a174a15ccc33022e385c205876681ff18dc1db80ff07ed07d602f842b031e071c065830482f318dc02b83b707ee4f1c149866f0426287428881f4829f1624513822b02f2050c5828413029d05e602f8c2f02f210ca036c1ed091218ac03642afa7121822144c6a3022e1c643364277865e189a01ec0d1007a) (ReplayFast.packedGroup 6 0x4d6a05ac03b01be23a402e874107261c54321808101c205dc317875f066602d40c6873f02f1037e32b805d03da19240c088e90e820e4c38a80e102ee18bc199818d0e7e037a077c8e90e421d041c987150c860204070862f09aa0a7c25440db8056013c25a80b9000d03060f89186817307c482840b589aa1d041c9814502ee0a7ca238a850ad631ba027c02b1812013c0e180b518e619446568a131ff902d60f68cad0f46284c046c0231cb1013e02780071eb2491a027c02b025500c621e8568805700ac0b6802b009e46bc0b380070cea0e84123864f23661aac474926f0f9e1d041c980e118c605340188c3d05ba43dc17b8ce2809f00ac0b380070cea02e432886ab11d20e4c3e7874101c20554496876b048e0bdc880803119c500ae605802b000e013c046902c814311141d884d90f9e4592046c05f0cea40ec3e7858718962a1418e404f809e00ac003902b0f9e11bc31a9034809f013c015876d011a184c6c987a30ca2008c734408d803a19443299041022a3ff46399068809f1db402f8007009e1944808859f10f2225c046818d030e032c9e9874102ed013e01580070eda007466d871300be19d42cf82c1032e013c0e393d30b021aac0bb82770e9d013e1608197038a4e2201dc057225d00ae00386750142013c02f848f007648640038079005602a42d785870fa102a63298651187a475a027c0070cea013c050c6ab2735013e003872900be123c90c8197010500ee604912f0152444a003c007007602840278235207d028600381b9009d01a602b9140809f00fc01dc0c100d2001c027803b0836363c0508cb90092034c05a909522aa1d0c75440b59b26230475d9363214502c635b915a8077001c004804f00d211e41f588bb181e13fc060841b0d1205cc05880b51972146406d86a301de00ec8ac8bfb21b500ee01d8661134243bc14f81f881df106c8ae86ff21e502d600380690182013c60784ff08360684077803b0e1902c620d9111225200ec865404f818201a4003841b02b2013c024904701622b648aa80b51d5102c620d9047083605c481e40a1883602c2027c00700d202840278e0508f20fac607855700124fc404e87410726146412980e10b12095c12881a5086205ec1d985cd03461552050c007083601a406080d508f20fac607855700124fc4596863d020a05ac18280a10a6e02fc25686190b2a2f64218854b03120c24194832f0db240ac820864f0315035602b9124818301a40dc8006812b47ac3cf4069800e01a404a809b883640ea04ac5dd000d01a604a81f5013605640b9800700d2495c0ac853d0182458c8af800902160354262825f17be1a5411340d585fe459c3b7923d056a303412f845f0cc60352060c16b000a48546c984d524060f3421c908f2091026e04a81f500d2001c81682fb209215d494e899b0136161c82886770301026e0b580050536489c41784d5240609ea04ac1f500d202549338007242a13543628d93244a2f0c28384ff0af2001c17f87e902d206c40c781590216416c60d840717fd02560fa8069012a14246a786512932178c0288e68812b01a40038d07020a034a036c029073604ea034c00700d2106c2ee903a80d307d40348c0b000e05ac91784d500da025404d86e721ba2e441239492813705ac91784d5048e103c5c892bd0f6902560b585ed245e1574227800500120a9c0868df909ee026c04a86250b120a2c12982550182072a036c00702d601a491784d503ea302c90a806d201604342c389a0821b0a9c0b585ed245e157400484f103d2050c0be837e80db05ac91784d5242a336c0b5922f09aa0bbc31e85ed020a0a9c30286530ca2088c8348b6b11d222043c18831062e1c22034cc0b000e106c034806d2056106c1b681e680db01a4605806d0056043479c86511e6904360cc8247007a4d7432882cf213501b6003825700d201b4605810d06da179c790851d08b21f2a086c173023a06ac17d8173021a14e40e9824716b1074e28385091e3904360868f0f162e0b5c789411d85f609142b680d7103e20743d188dd2522074c29c8b59023a49720e9c10d253a4144826857925e901a60368c0b03a64b0c1198245046e4d7415d88490dce00f40344237848a33ea036c0071816106c0fa806d03ce40ec1b68d0280db01b40fa8007181608dc2f38f08846f08dc111803d06da458a11bc651033301440cc423382763d3a0fad28920a5079e62c8f3e80db001c00481e703a6302c12b81f500da3c3a0fac1f520a200f458941f5848a041429c81f516f21dbc11186530e8e458a111c159153d07d6082850b0915079e2af93f10efd074e036906a836700e48e04199848a0db41cd935d03323aaa0d6c4450ad106ae7a4864f1e99064e763864f1d95054e0a9918282db333c8b04167981244b20abd111212a3aa4010816c820711149e5402b8056194493a408382060714041415191d201743a0814501c20cbc19d818c82070844182835d0105037e04082b11c2d020e02e8609019a13ec106408191d21d041c9830101c101de81e81151ff100fe82f8651209500ae0a89162801f193c8ea4007800e00ac007817320be40c40d990551c5223a42d98e0503a61e0c3b6805f08f2303c1e580db07d6168c01f84ad088e040c0ab84310102020c0bc85c30726037c19e80e0801f001c015805d24ca)) (q (ReplayFast.packedGroup 6 0x13e00f812112ae46da004c04f00a6002402b8fa6801300240348013000a01fc13c832100ed01fe00981b90aa101a6009808c80a7013c004801300a6052404081b9009d014e0048049002608d40dc803d00a63aec088918c80a701dc13c4009846a05ac029827104c6004c0b5827100a608d406a816f02d619d4004824f08e201a410a80ed042a10142e9406982d6067c029823500d205d4074406983aa04448cd404f802601a403f804f011b00e47eb404f9ed2004c04680b9019a190c7b8827911820e4c38a8db901a6031454180590de238540d18225009e13d2066c6b30e4214fc066827902464d6a066cfc11de61bfc0bf40b9956a02a2046c0c70a56021e13c830680ff01a4009807f01163f0c3e780131fbe3f8404380fb04e20642043c0131f4a3bd4043811880ff01a403f808b0f9e3e7c7d38fa909b214346c9864f1f1a3eac0ba8369112e39247bf843900424faa03fc17500d2022c3e7867500fe023410a805b156a2a1405c87e3063902e66dc8262811b02e40468e331df20e6c010864f1f120da47f540b9843e3f1a046ce4d1c66394a03fcfc51c663f92034c01300fe01a4024808d0072052408a8ece811b01fc0348049011a02e400f901f16ce035205cce991d3a07c421e815f26aa0da40128e72811b01fc034804901720234066811501bd033608a8e3f1d7a3094768408d809202340ea90668173099c05c80cd01be03be9c6881f1a29037e37f80d300b2398407783d0819b1c8406f938d019a202c4178279150e048e1c9829f0189037e37f86b301be05fc71e80ef89b609e206fce391d7601ee233807a817302e471981d51cc102e605c80d301be0164046801f271a1e9c3ce881f10da49440e890588173099c17c867b0171037e06f938d03f6207c31993b080d303bc091801300d1048e0778175024500d612280352761048e3e781230026075473341238026045476c40ef81de05d43e78057224a451c750811d89b2007c6e240ef82ea03ba08dc6750b3e225c0308a49031903be0778115803e38ba088d38d103e03d61338d1481df1f3c04640e98f9e037c71982171c71037e76e8e41048a37543278e7f06d23b8a03fc013002a01fc01c808b02923b3c8df801f0072004c09080d3176a07ec7a8407f80260054045807f01be015c1ab913901a62ed41af8f2c81bf015c750407f80fe007c9c68d9301a62ed413080cd07363d4a066d38d103e4ec40fd846c80ff031c03f8ed10a5609e203fc52b04f201fa063c0130c8a4e8c3a686df153902e646082f91da620b470840b582d60024a65844f028210d2029c16b000a002433a83c7049e11dc1c68053093d022e1e380130cea4e6c32283ff27461d3404586ab035d02360098e6103ee399a00ac0150091022601280211c9d01b6933806d18122a8c00384b10ca22efa036cc09154600740368c09000e02241da8ffd1ff2118c03d93491dfe48647fa406d800e01b460484b10ca21bfc716406d80da02340148814811b001c00e8d070113010417a80b480db302400383a301122c8400e808d016a01b408840b58a02010495c408d803a3024044800707462c843b6804115463c7c10b86552189022600e80b5000e105c0449289102a00a404640b59a9e302400e8007251219844d086ff053e1944808859b0ca2419c1c981508113140416a92b881070e8c3548b82805707140c2401d800e0036009924f0026494a003c00d000e0ba4015801d007a01a46ce9054807b00e48c5401d801a00ac01e8045003a01de20d80832055007600e8007001a00ac01e80451b3a0ba481782471b2a0ba471990591a4a34a403b80ee803b00ac006839f007a01146568d950f460074032808301d21a6a041c24726ba0aec9ad934d1b720a7c2b19042803b020c003800d05d20124022802b003a499402e80d3016a230479940838056003400382e92079020620d80d4807b003401e802b0476001c00682e901e900f6003800d05d20a14930402b801a06e40068475005600f41d493a2809f162c0bb81288057001c00682e90092486423a874107fe1d34369864503b24f1433782f30056082c0658088807f015c88c403d801a06e401e825f000e003417492190e9a015c22f913902463cb201ec00d037200341068291000e0ba40249219005711d410680c704224e8c5db85710df2033404186ca801b00fc006902d24ce003601580071816003401e809b0102364c9019225009e0452040c0d3209202e4040810c8153091c9ad408191d205ac002874105260e4c04081650e2a03840bb84f1081618bc08b83330b2e07240c4404f82d600145478577090100f6006802b18162a8c3288a9f031e415a006c02b007a05ac00680070cea49bc20d8153005600f4003867518160bbc2d7807901bd00f60038c0b02d6003433a926f083600f43288653233900f60b5800d0cea49bc17780790ca2194c0548f5d007a233a015c02b02da00ac027904a81b7197c21f8794805700ac816802b24cd02d62218cad24062a3a015c04f005602d400380d301b6045408e857705f2364c9ac87e9240613fc0b481b10c06046c3e58da308a9046e17c92190b5e212408d8ff6823b15dc17c935917d213fc7949219061e447c301843d03620f9208ac6ff2255036e05c84b4816b013c00380db016a00ec086c24701bd042e2d780df8b0e) (q (ReplayFast.packedGroup 6 0x2a01cc015013a03f401c803d1e66456401d824501b2099c1b48063016226544c880e717f900f604e93a3075200f201ccea91c6e3ac402382451baa39d200cc00f001240e2007c00f003200e40248e431776021c1b48f648073003c00c80151eea390c5dd8f65006b193c1b48f788033003c0048f7a801f00240078019006a0f14004800f003200d4024803904f220541b482828073012476840358092004c0d980351cde007c9c687a7101620bc6b98a8709aa0a7c8e3805304f100d600981b3006a007c3d38881233e0ffc9d1874d09fe117c25b84d5029610e45cf905c8033003c0248013003200fc01c9054807f0bec708881d11ba1cac9078817100a207c912826705364d0c9c682a105460aec108820f28d2084c19f81f30c9e013490f8241058a304499384ff268e526464740198012003c02480130366006411a8e331cde007c0fd938d02421e743d3880b103e20bc069925110ce35cc3278a8709aa0a7c01f805903a2417201fcf630bfa3d8200cc009001e012482380c7064214ac00c82791eae07ec76b400f8012003c00a906b05f600fc15d821104be08f440f938d1cd100fe17d82471091003e04e8015007e003c026c2fb1c22207446e872b241e193c14d829d036a0a8415182bb004a0844107946926ba490c19f8a6906c209041629327268e076c0f0896e801f004c0268edb001e0da407f90bc801f004c007404d8c9e41c41b4804d003e4e343d3880b105e35cc54384d5053e014e2fe8390809b164c741403f807e0bec708881d241e207c00a829b053a4e3490882bb0422083c07c80e7045201340298ebf0e2a1a9411840538a560d9a026c03d0bd500fe01f83690b26400a01fc1a1007b027400983ff008e1d440b186a328de070201ac0491cdd005600980c3145e09941158b0f08120ef409b813100aa19bc3098c26802341141b48ff48013002401f800900223ec400a9153007a457c02691610d5e00d2026c01100123ec400a9153007a457c6d48dad0e42091c21e81f122ce18b48b284d91aa20ec442a8272807b458c133803d22c20c8c0b58d15024e025c40f84d51e6a215422283b0807b458c133841b007a3cd430980ef1d5500f612293b1103e21540504035825e171c2c99162802b00240088fb100a23aac123801f10e6458a008c0090022005401a8faf1b3a1f3c7d9403580f23ecc0f8852b1f7500560088009002a1f3c37080530dc232b46ce938d1d510056008800900f200d42958014806b45b412393b1102e20149bd854880230024008803d006a36747d7403d8022105c009804d006a367401e404d8022105c024800900ae0da402640578022002402b84170092016c8be915b023a3ad202dc01300b6007c3d38857205611bc9e09429075d016e20b80491c8d015e0088035882e031a00ac3210032105c02481f1195a3ad479d87c109250046009800900223ed48b58057002a004c8ab91730d7e36e47578215006a3cda00ac01322e63ed400a81111d5d015e00984d6802300240088fb31f72375c138836901163ebc35f84d901f6128467c8eec80230024008804900a745b40888eac8023002400883690d7e01362508e2e806b111401a403ba2b2099c0ab4011801205d40458599195a14349c68eb2801703d48ac40098016002401d400b80123dbc005800900220134712804d01a6412482681a719bd013604d805100a50046026800b00ae016c58782bb144e097ca0f80d3011e315c17b863f144e2c3c1ad85a900221a9c137865501ee0a046918b99254d016e005800900a7016c0f8805280b73b0c9c6881f01ea469a02bc0090219014e1238cad26ba4e349158ecb059e39e2027c169015a1082026c00b00120134085804f1e8a3cfc0f884db1e99013e08586b3048a1c840e18159009e016c0298b0f144e0e6c12f80250f0e015c40f843f01b61f04052405b803e093202bc0c1059e4282029c17f1d71013e0bf9180809b002c004804d1e9201440888e3a809b0144122839b26ba009400f804d00f63b0a026d1a7215e07c416791b8801700247b7800900760e8433a804d02d64a641d08675009a05ac9378009001602d40278323029a46cc3998cde809f106c0a9400b874219d4026816b24de0024005804f00a60c8c58791b11e8e0aec0de404f8836461479f9187054a0914399830d21420be40c1400b8012013403e800b2362085c7a3400b80120144005404d801201343e786752262013c04b805b0c2644b474d801f00ae447c3d38a5e80af0f04027c04f223e3ca402b912d0c2e433417c85af088a315c9a98e9a80af3ca4027911f2262015c74d8b0f057631b48668243106215f414c405789b2007c67c404f9e52014474d8057009e433202bc01f024244ba027c897040e015a026c7cf009e0024030861304562c3c51382bb00d208045148be7009901a6309814e80c3014c04b814d0151014e123805300d2018400f82a523e101a676286171d15013e3e78009009d018676490fb1e9609f444b405788724d4a029cc3d19ea3b249c6881e809f002c028861318ae0bdc17c811b1e42085c87d400b8cea014c005801f009e1e9c0889183236e43e40308a5e8017105c3908eb9191a322476484d9187a002c13940538cea191416c82710326007c0278057236e014c7a44057a71a207c0fd93b1040e3c82029c2a51a15) (ReplayFast.packedGroup 6 0x24026808184d609b4070404d8d5e004c005804d0e6603048d540518746022c937403f806201dc318801b0d5e0024009823f041a097c11c881f26c6016c761401b802600c401e800f021e006c00485ff06463ae48c080210166014a01ec00f002600f43238645223d00f601886af001e00240098647011244ac06080610042097c5138e9a8063003c004801301420bec08f8c5717763a6a007c01303d60074356800f007a0bec0189053007e0ed40288cac806300f417d803f03d6003c00e86ad0152002400980a1076a00c201ec03f03d6003c00e86ad01520024009803d076a0234018c0311e12004c1d1808120760084074408d807e0ed435680d7103e0146009903b00b6412201ec013007a0db4829403d8142004c784803f0012004c04b8bbb1cc500c60099048801f00fc0048013014a00f40078213041a083c12f82bb00620144046870f1c7502361df81bd00423b22018c1eb014a004c2c3400f814a07ac0098587007e00f405280090026014452a8e3b048a07bc405936302323b22004c0c3006204cc004808d0186004c007865101fa205486040fd8186011c03b8124811b030c1da80470ca2047c86040098026002485780158c62011a004c6310062004c32890ad09620054004808d076a3c641b690b4806303f408085ff01fe030c0188105027a030a082c6ad01fe030c08286510185041673e802301d1040632380fc81ff03fc5fb80c28037193400d40ff884603f602380c281f7140417a805c8073088432582f1007215745eb40f9858e0b2c07040ad89561a8a049c0ad0c8e088403a872d012650fa07bc62b0e3d02b632380ad161a1cb436640f590a20eb4079c3db0f39001600292b681e3001416d4059800a016202dc00500b50206002808081df00142fc406d800a01b2030c00500c100e6002803881db00141b740e9800a1832035c00500d50216002808481cb00143054067800a019a071c0052861037e002881a81b700143b64097800a025a06ac00527a9034e00288ac819b001426740c9800a1342063c00509a502b610e80ac81830014287408d800a184a02ec08d001100ae02e802a8153027c01f403da4320016002803d015203040098005024a4072054c03d021207ac0b58047003a02a406380cd01a6004c8248c3d19ea413c40f8817014a215445580c920750336009832320a5031e054803d03d6011c08480130e421b9c37240a9807a07ac05440c5802640b2061c0131fed02e62118006801f02e400740c1824a011a01ec03d000d02e604f8027009a007c73c40b58436121a058c22103be129c33640af83be128c336401b80360294173822116c2116c198838505660b8c35180ad961a19b2054c0130151029621184ed014902a6023902c814b068c00e40a18026414a04ec3db0f4d026e1258ba9076221443de91eb285e4e0411c882901c62e6c1a1933c812f2c841d1863b0bfe001a04ac67f1dd1024e315837080330024110808d041a4f2400c945281231a740ef402d805a00f60028124805b002c0098f6b005a29dc005802d0122004c072402d8c620884016801300790246a12945304be0aec17e829d012a20aa046c0af0bfe0572005c00b0011003e026800f1f09002e323808d002617fc1108423024a5094a29801704be0d6c13782870cde0fc4005808f9f7e19fc778408d811a191c004408d802602340478fbf001202247e686af0bfe3f3c3278fd302ba0cd4306408f88460022046c651001202247ec86470bfe02347288ef70886108c2b48fc4811b002400b808d15de08842ed8f92811b00241d18aef1612022e1be82f0811319d4044405980b22d4a044c6af076a075c0044087804e1e9a040c6b51edd01fe65b8f0c807b00f4314407d802e08bc32581e500ae0824116866480f7136484c40798c7605aca1840538496110c000879d173e22ac8f588670d0a014c3fc4057802e015a016c01b005901de0018005040101b621f8b6305a60eaa034c4ab0cd9018e21f935480b72154901805a80c31fe43d4860a80b710fc0ad8b6280af079410240558cda1cb433840538202107a027c64709dd00ae082802a8083041c020404d80520222024c1050269011e0368008803b0074004403f83d60022003c007001100ee125868c802b422c00990868013002400a8c088033039c15e8074802b006400a40398e2a1aa4368830101e500660048c99195900565408008801f008c722400b804619447284009808a002c816800b1ede002c00a80090072006401f800f00762c2c1b68f088077034c2bd803a807f078c8d6403d8a2a180201dc2fb028e364c3f49203009d00e6007800b002a00e482590490aea413404880931fed00e6004800b20a600ec825800b007233f482640398aea3b1c0c9803908ce0a7c1528acf0bde3b2201dc00b002a412201ccec701e226ca00ac015001600e425880190c262c2c8058e0b19bd00e600a800b00120064309805103c646d420d91888033002c0049053078a398a00ac00b1e120db4007c00b0012414a005c00f1ed6003c00580132061002e007800b0072005400c40398012003c00580491d6e3ab47bb84a106d23a3200ac01f1eee40ba005c00f0026005400581151d5d002e004800f002a002c72f801f00261e9c6b984d5206611bc32781a3206d002e00a8039089a3aa4226938d103e)))) (q (q (ReplayFast.packedGroup 6 0x14023800d0032108c16482210c8e0b3402b86510011002e110864705ce02d421d826f03f90026002800b00124562006c005008e020c00682f106fa00e2004c0151e71001600282bb001100160029453003900260078005800a0024062400f8032029400e8013001e006ca1f946b0de600960fe82e6803708843188647015d003e009801d0c62088400c86a90c8e0094007838107121d04350807d03be02c410683f104be4a5c047843b0d921b1c064801b0112166c3739239047a007c40e8eab1d9a483c941401b8ad6020c00983a30cee1ae42ce80270036402a013c0131e8a19fc8c0401b802640ec18180bb05f22cda007c01d004a0bac00c800f00350096110864700d21b3200dc62500260074318822100321aa432393070406000c00b823f28e2509412c825f06b65164958826f0672009436180c709aa15ac014802b051e077c0d883f10472207c40e87e910aa480c46e801b0112009c0b482f922be454c0368f348053189400e8025018e15aca12825f00264f142578c2f019e06c411c881f103a1ea43f488dd00360224013816905f2457c0729152804f004c8738a7d2019006e00986e702d243e487e92f521fd003e3548013055a1b2407c800f0199006600e82210c8e024c05a843b05ca01d400c80f70d45006603a80ad0ce1005600d80150ca2006426e80290ff2009c41440298496111440f88170f8222aca178073039e1a145cd875b0329009e22280270686006c00c84dd0ca2092c2228015285e01cc13a831903361fb43f988230f5e22e41348b9b0a9e0374014868a80371114125801b0d0201cc3de80f28037006422280150036073c4578855162a0eb200dc01b064d00a61258029103e205c64c88ab07161a12014c24b0ff209d405180eb0f464ec44578b9b0d09006e1258445005250bc00d868b0d0a02744584029888a009e3de80f48037111400d83ad004e00a44144027888a006c1d6802700532c5440f40278e4a1c9c222801b075a0fcc12587f9004e19442de402789361e2c2dc81dd276202ac0538b9b117a228c04383d70bd1006e13f844510a2215c42a91eb00761fe44148343173622d4411808704d10066125844507622ea4428885710aa1ef4a17803b0136021c01940158ca600540d6801b0d5e00640028027103e016c0448ed4804f163475a401b8032001400d8445002a15a477340198012011c00c80290f4622bc01e4019808e11142b48018803712c417f824b088a20a440c881f102e1f143e08855115601bc0388073037e0eb41d881cf24921a1424c85b907e61d5413f84e11112221c93d87d51172211c1c5869f08d206ec0138267016d00663188e74800b001402e400f8c3a14ea002c3a30082001407d400b8012004c02393c9024a108ca1294530c8e18c411082d504be0aec007800b113a020400c802d004a006c01b80750b5608fc11c881f0986507c7444037808e002409280170c62183c007800b0032004c16a889d27925094040802d004a06a4189825f000608840f5945328361a8c5b480cf0c5612ac09681610d9a1c7c2d5823f06560122012c125002e000c3189453284a148c28b8139022e0dfc0ef860f2836033a00dc01b0012011c318812505aa000c1108647284a4f2401280cd0c7a1aa403a941b16d210ca012c047001e002c00d8009284a04943188003051e032c01286e3018d00960238009284a003c0058631024a0a3c06580bf279230c426a801900360ed40b9945305960b543bf801700262274040802d03520c4c12f82210c8e07ac21184c103ae10a402685ab047e511401283f10095009601180370085006e0238009024a003c0058019002e004c31882d5113a4f24a128081005a06a412f82210c8e514c211801b025a07340b080bf0196009406986af01aa13540eb8745007e013603a8b970d4500fe22b8313008e07ac2d5823f009a0fc40ff802307c60f8401f404b809608e2026c45700930124a22803780460f7c1ec8a8d134600dc60b4049a88a008c021c03f07aa30645958bef134e287c3c48347043100fe54d8c21006e26c2016c6310846188c31284150d46077a012c0d30b4e031c3548b9709fa02142ae86cc803701ac03386230c36034a00cc00928a60b2c0928017000618c49e48049038a04fc076801906ea01ac02185670d990066263867703ad002e00494530596049400b80030c62191ca128423002609bc073801900160a1c041802d0cee1ba4058842f027203ba007c009008e514c16582bb0442509404f802704de0a040124009801e011c018800f008e0024509881f2786006a01ec24b088a040c34283f101210096185843a8037179c007c0130036003c01f803d004a0ed408f8f4e804b004c00d803d001e3bc43188013003600f40048025007e013430b88151e9d013600d8013007a38ec009801b007a3c8417c819d1e9100fe0078423002640ec00d8013007a3d1401f8e3b0012008400d8013102a3d3c35780e8807f18c4007403d801e00c600b8124801f003c087401b801e004c60580310442006a018c0890061006e01f84d5007a17fc018801b0d5e004c106825f088a01842208cf90cfe00bc761403f807e006c0098031074a1abc066820f0c22013a01fc03d00ca00fc110820508b64a5c106403f84420834018803d003618c403b803f0b56080c1558051053e) (q (ReplayFast.packedGroup 4 0x3fec00b80211e1a018c5dd905504e24192000c005000e0024000904d2076096c110864f20a2004c5ff8c4b1fee008400580e319f23c22005c0050012413432790510026001c7b78873047e514c166800a8003003c0008021003e3d9401a8f7480030014007839f000e1e9c00087a311621ee440f8d930022376c6b9800d20223dd402c8f0f01b2044a006c64f001a404c0099014801b00141cf800700b200f4002864f073e001c0068013196d004682090091eda099c02c87f91e0d003e0028007001e008408f801505d2004200ad06b2006193c1b4907080230014003800f0042509412f839f01c60054327801120b60da47fc4011800a0044003942504be0e7c460801b1dfe0da4006401b887e4f9c3fc4015a0823c3c2d6802f0cfd003e002839f000e038c00780151e162d9c7834015800a001c00787a71162027c01e800900a640f2007c0050f46207c1cf800701c622741748cbd01b611e402f860701a2097c40a823904963c52006d01500b23c4a004c005000e4a440098221001a008c328800f28a6509415d825f0f46207c11c823f08760a7c9c5800922b1004e002800704422ffc0db820f17ae12ac16482cd0de60ab414682bd0049003e00280b8801b001432880070c6239a2004c00522e6175c8bb400580120014a2980468013) (ReplayFast.packedGroup 3 0x8fc2a9800900fe38d4014804a801319fc1f88009004d00a61f883f5004f003400a4025802e037c00c401d843a007400b80790131008e8f483ee803b0e3c1c38259043a0bb421d40138442004ca29401b800240aa00cc009002b00048164013841a0aec12f938b0f460a7c40f8da70875004600280070032514a007c0f107ce1214065806a801b00140038221041a0faca0d81de8017303c09c83ca80030014000800b000e1bd405e8647024a39847348e67002e193c71a8e6d0026047c7358e6f00f609c4732400b800a001c00486311cc5000600280070846001400380090002412c81f905f0c9e418c1b48647024a))) (q (ReplayFast.packedGroup 2 0x514c001801d284a02041568631004a088412f801117fe00040048e34800300a4000800508de0ebc42b87a700423fca001c2210876191c00e942504da01540408337047e0094958825f024a000c3a08631004e0b44049802b0e3608e440f802d0986005400686070806008c005800e805b00047464027800a) (q (ReplayFast.packedGroup 1 0x6400086f50089000600c8001008a006c0018125001a509400b83f104be0252001c031001a0fc4318942504be19fc7828e35003e004a000c0450036) (ReplayFast.packedGroup 0 0x20014003400183d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37375 : (runProg 6 (evenMask 217) (s37375,get4 s37375 0) p37375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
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
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h10 h21 h50 h51 h54 h57 h67 h74 h83 h85 h89 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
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
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s37375 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3465,(R (R Z7186 u10 10) u74 74),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z930 u81 81),Z4980,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1848,Z5733,Z1848,Z1848⟩,⟨(R u48 Z2457 48),(R Z6613 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z284,Z3706,Z7306,Z284⟩,⟨(R u96 Z1229 96),Z5142,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,Z5970,Z2025,Z2025⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z6777,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨Z404,Z3984,(R Z7470 u119 119),Z404⟩,⟨Z1489,Z5277,Z1489,Z1489⟩,⟨Z2192,Z6166,Z2192,Z2192⟩,⟨(R Z3046 u115 115),(R (R Z6902 u10 10) u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z659,Z4784,Z7733,Z659⟩,⟨(R u96 Z1645 96),Z5504,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2326,Z6361,Z2326,Z2326⟩,⟨Z3260,(R Z7057 u89 89),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3525,(R (R Z7208 u10 10) u74 74),(R u1 Z90 1)⟩,⟨(R u116 (R u83 Z1019 83) 116),Z5016,(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5790,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2476 112),(R Z6689 u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z305,Z3761,Z7353,Z305⟩,⟨Z1309,Z5184,Z1309,Z1309⟩,⟨(R u112 Z2064 112),Z6030,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u116 Z2885 116),(R Z6802 u119 119),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R Z534 u9 9),Z4196,Z7523,(R Z534 u9 9)⟩,⟨(R u32 Z1532 32),Z5309,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2227,(R (R Z6199 u10 10) u74 74),Z2227,Z2227⟩,⟨Z3105,Z6937,Z3105,Z3105⟩⟩,⟨⟨Z705,Z4854,Z7766,Z705⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5562,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2342,Z6398,Z2342,Z2342⟩,⟨Z3323,Z7086,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z181,Z3615,(R (R (R Z7253 u10 10) u74 74) u119 119),Z181⟩,⟨(R u21 Z1096 21),Z5064,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u54 Z1932 54),Z5816,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6728,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z335,Z3842,(R Z7394 u119 119),Z335⟩,⟨Z1376,Z5214,Z1376,Z1376⟩,⟨Z2115,Z6062,Z2115,Z2115⟩,⟨Z2978,Z6846,Z2978,Z2978⟩⟩,⟨⟨(R Z563 u67 67),Z4738,(R Z7548 u119 119),(R Z563 u67 67)⟩,⟨(R u32 Z1573 32),Z5434,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2243 48),(R (R Z6232 u10 10) u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3146,(R Z6997 u119 119),Z3146,Z3146⟩⟩,⟨⟨Z748,Z4907,Z7802,Z748⟩,⟨Z1757,Z5618,Z1757,Z1757⟩,⟨(R u112 Z2376 112),(R Z6528 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3378,Z7129,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3658,(R (R Z7275 u10 10) u74 74),(R u65 Z238 65)⟩,⟨(R u21 Z1151 21),Z5098,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1988,Z5864,Z1988,Z1988⟩,⟨(R u116 Z2670 116),(R (R Z6754 u10 10) u74 74),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z360,Z3872,(R (R Z7440 u89 89) u119 119),Z360⟩,⟨(R u32 Z1431 32),Z5240,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2159 u10 10),Z6106,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3005,(R Z6880 u119 119),Z3005,Z3005⟩⟩,⟨⟨Z634,Z4763,(R Z7698 u89 89),Z634⟩,⟨(R u96 Z1606 96),Z5462,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2281 112),Z6314,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3194,Z7035,Z3194,Z3194⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4929,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u51 Z1784 51),Z5679,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u48 Z2408 48),Z6569,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3437,Z7155,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3493,(R (R Z7192 u10 10) u74 74),(R u65 Z28 65)⟩,⟨(R Z934 u81 81),Z4984,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u116 Z1854 116),Z5744,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u48 Z2462 48),Z6622,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z288,Z3715,Z7312,Z288⟩,⟨(R u96 Z1238 96),Z5146,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2029 u119 119),Z5993,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u51 Z2792 51),Z6783,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R u65 Z450 65),Z4052,(R Z7484 u119 119),(R u65 Z450 65)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5282,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2204,(R (R Z6174 u10 10) u74 74),Z2204,Z2204⟩,⟨(R Z3051 u115 115),(R (R Z6908 u10 10) u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z667,Z4805,Z7740,Z667⟩,⟨(R u96 Z1649 96),Z5514,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2330,Z6366,Z2330,Z2330⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7065,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3553,(R (R Z7214 u10 10) u74 74),(R u1 Z103 1)⟩,⟨(R u116 (R u83 Z1024 83) 116),Z5027,(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨Z1905,Z5796,Z1905,Z1905⟩,⟨(R u112 Z2480 112),(R Z6698 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z309,Z3787,Z7360,Z309⟩,⟨(R Z1333 u10 10),Z5192,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2071 112),Z6037,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2927 113),(R Z6829 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z541,Z4220,Z7530,Z541⟩,⟨(R u96 Z1546 96),Z5368,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2231,(R (R Z6203 u10 10) u74 74),Z2231,Z2231⟩,⟨Z3121,Z6950,Z3121,Z3121⟩⟩,⟨⟨(R Z719 u74 74),Z4863,Z7773,(R Z719 u74 74)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5579,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2346,(R Z6497 u89 89),Z2346,Z2346⟩,⟨Z3328,Z7092,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z186,Z3619,(R (R Z7257 u10 10) u74 74),Z186⟩,⟨(R u21 Z1103 21),Z5068,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1951,Z5832,Z1951,Z1951⟩,⟨(R u113 Z2556 113),Z6734,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z342,Z3858,(R Z7400 u89 89),Z342⟩,⟨(R u83 Z1395 83),Z5218,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2122,Z6070,Z2122,Z2122⟩,⟨Z2988,Z6853,Z2988,Z2988⟩⟩,⟨⟨(R Z588 u10 10),Z4744,(R Z7562 u119 119),(R Z588 u10 10)⟩,⟨(R u32 Z1578 32),Z5438,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2253 48),Z6257,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3153,(R Z7005 u119 119),Z3153,Z3153⟩⟩,⟨⟨Z765,Z4912,Z7815,Z765⟩,⟨Z1761,Z5634,Z1761,Z1761⟩,⟨(R u112 Z2386 112),Z6534,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3386,Z7135,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z262,Z3666,(R (R (R Z7288 u10 10) u74 74) u119 119),Z262⟩,⟨(R Z1173 u19 19),Z5116,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z1994,Z5871,Z1994,Z1994⟩,⟨(R u116 Z2674 116),(R (R (R Z6760 u10 10) u74 74) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z377,Z3877,Z7445,Z377⟩,⟨(R u96 Z1445 96),Z5257,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2167,(R Z6126 u89 89),Z2167,Z2167⟩,⟨(R u51 Z3016 51),(R (R Z6884 u10 10) u74 74),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4769,(R Z7704 u89 89),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1628 32),Z5476,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2292,Z6322,Z2292,Z2292⟩,⟨(R Z3208 u118 118),(R (R Z7039 u10 10) u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4955,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1812 u115 115),Z5705,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2427,(R Z6586 u119 119),Z2427,Z2427⟩,⟨Z3447,(R Z7169 u119 119),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3512,(R (R (R Z7198 u10 10) u74 74) u119 119),(R u65 Z62 65)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z4990,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u116 Z1863 116),Z5748,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u48 Z2466 48),Z6628,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z293,Z3735,Z7318,Z293⟩,⟨(R u96 Z1245 96),Z5157,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),Z5998,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2796,(R Z6789 u119 119),Z2796,Z2796⟩⟩,⟨⟨Z518,Z4068,(R Z7512 u89 89),Z518⟩,⟨(R (R Z1518 u85 85) u89 89),Z5293,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2214,(R (R Z6180 u10 10) u74 74),Z2214,Z2214⟩,⟨(R Z3077 u52 52),(R (R Z6914 u10 10) u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z671,Z4812,Z7746,Z671⟩,⟨(R u96 Z1653 96),Z5538,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2334,Z6373,Z2334,Z2334⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7073,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z158,Z3561,(R (R (R Z7241 u10 10) u74 74) u89 89),Z158⟩,⟨(R u116 Z1031 116),Z5056,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1919,Z5804,Z1919,Z1919⟩,⟨(R u112 Z2484 112),Z6710,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z321 u5 5),Z3817,Z7367,(R Z321 u5 5)⟩,⟨(R Z1355 u89 89),Z5200,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2083,Z6042,Z2083,Z2083⟩,⟨(R Z2942 u89 89),(R (R Z6835 u89 89) u119 119),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z548,Z4536,Z7536,Z548⟩,⟨(R u96 Z1556 96),Z5422,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2235,(R (R (R Z6218 u10 10) u74 74) u119 119),Z2235,Z2235⟩,⟨(R (R Z3131 u53 53) u57 57),Z6958,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z724,Z4877,Z7779,Z724⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5584,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2350 48),(R Z6501 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,(R Z7119 u89 89),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3635,(R (R Z7263 u10 10) u74 74),(R Z190 u67 67)⟩,⟨Z1138,Z5072,Z1138,Z1138⟩,⟨Z1959,Z5848,Z1959,Z1959⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z6744 u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨(R Z349 u67 67),Z3862,Z7404,(R Z349 u67 67)⟩,⟨(R Z1409 u89 89),Z5225,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2134,(R Z6085 u119 119),Z2134,Z2134⟩,⟨Z2993,(R Z6859 u119 119),Z2993,Z2993⟩⟩,⟨⟨(R Z612 u74 74),Z4751,Z7566,(R Z612 u74 74)⟩,⟨(R u32 Z1582 32),Z5442,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2260 48),Z6288,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3157,Z7009,Z3157,Z3157⟩⟩,⟨⟨Z772,Z4917,(R Z7828 u119 119),Z772⟩,⟨Z1770,Z5649,Z1770,Z1770⟩,⟨(R u112 Z2390 112),Z6544,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3395,Z7142,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3679,(R (R Z7292 u10 10) u74 74),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1203 32),Z5123,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2004,Z5950,Z2004,Z2004⟩,⟨(R u116 (R Z2678 u115 115) 116),Z6764,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z382,Z3881,Z7451,Z382⟩,⟨(R u96 Z1456 96),Z5261,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2179,Z6138,Z2179,Z2179⟩,⟨Z3026,Z6892,Z3026,Z3026⟩⟩,⟨⟨Z648,Z4774,(R Z7711 u89 89),Z648⟩,⟨(R u32 Z1634 32),Z5480,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2308,Z6338,Z2308,Z2308⟩,⟨Z3225,(R (R Z7045 u10 10) u74 74),Z3225,Z3225⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4959,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1818,Z5712,Z1818,Z1818⟩,⟨(R u112 Z2431 112),Z6596,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3454,(R (R Z7174 u10 10) u74 74),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3519,(R (R (R Z7204 u10 10) u74 74) u89 89),(R u65 Z68 65)⟩,⟨(R Z1015 u52 52),Z5005,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1873,Z5778,Z1873,Z1873⟩,⟨(R u112 Z2472 112),Z6646,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z297,Z3757,(R Z7346 u89 89),Z297⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5163,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z6020,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u51 Z2806 51),Z6796,(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨Z530,Z4100,(R (R Z7518 u89 89) u119 119),Z530⟩,⟨(R u32 Z1522 32),Z5305,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2223,(R (R Z6194 u10 10) u74 74),Z2223,Z2223⟩,⟨(R u116 Z3086 116),Z6923,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z693 u10 10),Z4848,Z7753,(R Z693 u10 10)⟩,⟨(R u96 Z1657 96),Z5555,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2338,Z6390,Z2338,Z2338⟩,⟨Z3317,Z7080,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3579,(R (R (R Z7247 u10 10) u74 74) u89 89),(R Z164 u2 2)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5060,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1924,Z5811,Z1924,Z1924⟩,⟨(R u113 Z2508 113),Z6721,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z328,Z3829,Z7375,Z328⟩,⟨(R Z1359 u74 74),Z5209,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6048,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2962,Z6839,Z2962,Z2962⟩⟩,⟨⟨Z557,Z4734,(R Z7542 u119 119),Z557⟩,⟨(R u96 Z1560 96),Z5430,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2239,(R (R Z6224 u10 10) u74 74),Z2239,Z2239⟩,⟨Z3137,(R (R Z6988 u89 89) u119 119),Z3137,Z3137⟩⟩,⟨⟨Z738,Z4903,(R Z7792 u119 119),Z738⟩,⟨Z1752,Z5602,Z1752,Z1752⟩,⟨(R u48 Z2361 48),(R Z6508 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3372,(R Z7125 u89 89),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3642,(R (R Z7269 u10 10) u74 74),(R u65 Z225 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5091,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1974 u118 118),Z5858,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u116 Z2666 116),(R (R Z6748 u10 10) u74 74),(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨Z354,Z3868,Z7410,Z354⟩,⟨(R u32 Z1424 32),Z5230,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2144,Z6098,Z2144,Z2144⟩,⟨Z2997,Z6866,Z2997,Z2997⟩⟩,⟨⟨Z618,Z4758,(R (R Z7693 u89 89) u119 119),Z618⟩,⟨(R u96 Z1602 96),Z5458,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2274 112),(R Z6306 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u54 Z3175 54),(R Z7018 u119 119),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z777,Z4924,(R Z7850 u119 119),Z777⟩,⟨Z1774,Z5661,Z1774,Z1774⟩,⟨(R u48 Z2404 48),Z6560,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3427,(R Z7148 u119 119),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z277,Z3697,Z7300,Z277⟩,⟨(R u32 Z1215 32),Z5137,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2016,Z5958,Z2016,Z2016⟩,⟨(R u54 Z2748 54),Z6770,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z392,Z3885,(R Z7457 u119 119),Z392⟩,⟨(R u21 Z1483 21),Z5265,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R Z2186 u74 74),Z6158,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3035,Z6898,Z3035,Z3035⟩⟩,⟨⟨Z653,Z4778,(R (R Z7728 u89 89) u119 119),Z653⟩,⟨(R u32 Z1640 32),Z5498,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2314,Z6346,Z2314,Z2314⟩,⟨Z3235,(R (R Z7051 u10 10) u74 74),Z3235,Z3235⟩⟩,⟨⟨Z920,Z4966,Z920,Z920⟩,⟨(R Z1843 u52 52),Z5727,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2435 112),Z6600,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3460,(R (R Z7180 u10 10) u74 74),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R (R Z7187 u10 10) u74 74),(R u65 Z20 65)⟩,⟨(R Z931 u81 81),Z4981,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u116 Z1850 116),Z5736,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2459 48),(R Z6614 u119 119),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z285,Z3708,(R Z7309 u89 89),Z285⟩,⟨(R u96 Z1232 96),Z5143,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2026 u119 119),Z5974,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z6778,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨Z405,Z3992,Z7472,Z405⟩,⟨Z1502,Z5278,Z1502,Z1502⟩,⟨Z2193,Z6168,Z2193,Z2193⟩,⟨(R Z3047 u115 115),(R (R Z6903 u10 10) u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z660,Z4799,(R Z7737 u119 119),Z660⟩,⟨(R u96 Z1646 96),Z5505,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2327,Z6362,Z2327,Z2327⟩,⟨(R Z3261 u119 119),Z7058,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,(R (R (R Z7211 u10 10) u74 74) u119 119),(R u1 Z92 1)⟩,⟨(R u83 Z1021 83),Z5019,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1899,Z5792,Z1899,Z1899⟩,⟨(R u112 Z2477 112),(R Z6691 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z306,Z3762,Z7354,Z306⟩,⟨Z1312,Z5185,Z1312,Z1312⟩,⟨(R u112 Z2065 112),Z6032,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2890 u118 118) u119 119),Z6803,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R Z535 u9 9),Z4200,Z7524,(R Z535 u9 9)⟩,⟨(R u32 Z1533 32),Z5310,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2228,(R (R Z6200 u10 10) u74 74),Z2228,Z2228⟩,⟨Z3108,Z6943,Z3108,Z3108⟩⟩,⟨⟨Z706,Z4860,Z7768,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5563,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2343,Z6400,Z2343,Z2343⟩,⟨Z3325,Z7087,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z182,Z3616,(R (R Z7254 u10 10) u74 74),Z182⟩,⟨(R u21 Z1098 21),Z5065,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u54 Z1934 54),Z5819,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R (R Z6731 u10 10) u74 74),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z336,Z3847,Z7395,Z336⟩,⟨Z1383,Z5215,Z1383,Z1383⟩,⟨Z2116,Z6064,Z2116,Z2116⟩,⟨Z2983,Z6848,Z2983,Z2983⟩⟩,⟨⟨(R Z564 u67 67),Z4740,Z7550,(R Z564 u67 67)⟩,⟨(R u32 Z1574 32),Z5435,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2247 48),Z6237,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3147,Z6999,Z3147,Z3147⟩⟩,⟨⟨Z749,Z4908,(R Z7812 u119 119),Z749⟩,⟨Z1758,Z5621,Z1758,Z1758⟩,⟨(R u112 Z2377 112),(R Z6530 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3380,Z7130,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3660,(R (R Z7276 u10 10) u74 74),(R Z244 u85 85)⟩,⟨(R u21 Z1162 21),Z5104,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1989,Z5865,Z1989,Z1989⟩,⟨(R u116 Z2671 116),(R (R Z6755 u10 10) u74 74),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z365,Z3873,(R Z7442 u89 89),Z365⟩,⟨(R u32 Z1432 32),Z5241,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2162 u10 10),Z6108,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3006,Z6881,Z3006,Z3006⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4765,(R (R Z7701 u89 89) u119 119),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),Z5463,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2285 112),Z6315,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3205 u118 118),Z7036,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4930,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u51 Z1785 51),Z5692,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2409 48),Z6570,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3439,Z7156,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3495,(R (R Z7193 u10 10) u74 74),(R u65 Z30 65)⟩,⟨(R u83 Z967 83),Z4986,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u116 Z1856 116),Z5745,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u48 Z2463 48),Z6624,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z289,Z3716,Z7313,Z289⟩,⟨(R u96 Z1241 96),Z5147,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2030,Z5994,Z2030,Z2030⟩,⟨(R u51 Z2793 51),Z6784,(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4056,(R Z7485 u119 119),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1515 u89 89),Z5283,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2205,(R (R Z6176 u10 10) u74 74),Z2205,Z2205⟩,⟨Z3052,(R (R Z6909 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨Z668,Z4806,Z7741,Z668⟩,⟨(R u96 Z1650 96),Z5534,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2331,Z6368,Z2331,Z2331⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7066,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z141,Z3557,(R (R (R Z7238 u10 10) u74 74) u89 89),Z141⟩,⟨(R u116 (R u83 Z1025 83) 116),Z5051,(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,⟨Z1911,Z5799,Z1911,Z1911⟩,⟨(R u112 Z2481 112),(R Z6700 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z310,Z3810,Z7361,Z310⟩,⟨Z1348,Z5194,Z1348,Z1348⟩,⟨(R u112 Z2073 112),Z6038,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2930 113),(R Z6830 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z542,Z4228,Z7531,Z542⟩,⟨(R u96 Z1547 96),Z5376,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2232,(R (R Z6205 u10 10) u74 74),Z2232,Z2232⟩,⟨(R (R Z3127 u53 53) u57 57),Z6951,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4867,Z7774,(R Z720 u74 74)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5581,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2347,(R Z6498 u89 89),Z2347,Z2347⟩,⟨Z3331,Z7093,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z187,Z3620,(R (R Z7258 u10 10) u74 74),Z187⟩,⟨(R u54 (R u21 Z1105 21) 54),Z5069,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1954,Z5833,Z1954,Z1954⟩,⟨(R u113 Z2557 113),(R Z6737 u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z346,Z3859,Z7401,Z346⟩,⟨(R u83 Z1403 83),Z5220,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2130,Z6073,Z2130,Z2130⟩,⟨Z2989,Z6854,Z2989,Z2989⟩⟩,⟨⟨Z590,Z4745,(R Z7563 u119 119),Z590⟩,⟨(R u32 Z1579 32),Z5439,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2254 48),Z6261,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3154,Z7006,Z3154,Z3154⟩⟩,⟨⟨Z767,Z4913,Z7816,Z767⟩,⟨Z1762,Z5636,Z1762,Z1762⟩,⟨(R u112 Z2387 112),Z6536,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3388,Z7136,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z263,Z3668,(R (R (R Z7289 u10 10) u74 74) u119 119),Z263⟩,⟨(R u83 Z1180 83),Z5118,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1996,Z5872,Z1996,Z1996⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R Z6761 u10 10) u74 74),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z378,Z3878,Z7446,Z378⟩,⟨(R u96 Z1446 96),Z5258,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2168,Z6130,Z2168,Z2168⟩,⟨(R u51 Z3017 51),Z6887,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z645,Z4770,(R Z7705 u89 89),Z645⟩,⟨(R u32 Z1629 32),Z5477,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2295,Z6324,Z2295,Z2295⟩,⟨(R Z3210 u118 118),(R (R (R Z7042 u10 10) u74 74) u89 89),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z883,Z4956,Z883,Z883⟩,⟨(R (R Z1814 u67 67) u115 115),Z5706,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2428 112),(R Z6588 u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3449,Z7170,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3514,(R (R Z7199 u10 10) u74 74),(R u65 Z64 65)⟩,⟨Z989,Z5001,Z989,Z989⟩,⟨(R u116 Z1864 116),Z5749,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u48 Z2467 48),(R Z6638 u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z294,Z3738,Z7319,Z294⟩,⟨(R u96 Z1247 96),Z5158,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2039 48),Z6002,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2797,Z6790,Z2797,Z2797⟩⟩,⟨⟨Z519,Z4072,(R Z7513 u89 89),Z519⟩,⟨Z1519,Z5298,Z1519,Z1519⟩,⟨Z2217,(R (R (R Z6190 u10 10) u74 74) u89 89),Z2217,Z2217⟩,⟨(R Z3078 u52 52),(R (R Z6915 u10 10) u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z679,Z4817,Z7747,Z679⟩,⟨(R u96 Z1654 96),Z5540,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2335,Z6374,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7075,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z159,Z3566,(R (R (R (R Z7244 u10 10) u74 74) u89 89) u119 119),Z159⟩,⟨(R u21 Z1044 21),Z5057,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1920,Z5805,Z1920,Z1920⟩,⟨(R u112 Z2485 112),Z6712,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z322 u5 5),Z3823,Z7368,(R Z322 u5 5)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5202,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2084,Z6044,Z2084,Z2084⟩,⟨Z2946,(R Z6836 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z550,Z4720,Z7537,Z550⟩,⟨(R u96 Z1557 96),Z5423,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2236,(R (R (R Z6220 u10 10) u74 74) u119 119),Z2236,Z2236⟩,⟨Z3132,(R Z6982 u89 89),Z3132,Z3132⟩⟩,⟨⟨Z735,Z4898,Z7780,Z735⟩,⟨Z1749,Z5585,Z1749,Z1749⟩,⟨(R u48 Z2351 48),(R Z6502 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,(R Z7120 u89 89),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3637,(R (R Z7264 u10 10) u74 74),(R Z191 u67 67)⟩,⟨(R Z1142 u85 85),Z5077,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1963,Z5850,Z1963,Z1963⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6745,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R Z351 u67 67),Z3863,(R Z7407 u119 119),(R Z351 u67 67)⟩,⟨(R u32 Z1414 32),Z5226,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2135,(R Z6086 u119 119),Z2135,Z2135⟩,⟨Z2994,Z6860,Z2994,Z2994⟩⟩,⟨⟨(R Z614 u74 74),Z4752,(R Z7688 u89 89),(R Z614 u74 74)⟩,⟨(R u96 Z1599 96),Z5453,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2261 48),Z6292,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,(R Z7012 u119 119),Z3158,Z3158⟩⟩,⟨⟨Z773,Z4920,(R Z7829 u119 119),Z773⟩,⟨(R u51 Z1771 51),Z5652,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨Z2401,(R Z6554 u119 119),Z2401,Z2401⟩,⟨Z3397,Z7143,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3680,Z7293,(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1206 32),Z5127,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2007,Z5951,Z2007,Z2007⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6765,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z385,Z3882,Z7452,Z385⟩,⟨(R u96 Z1457 96),Z5262,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2183,Z6142,Z2183,Z2183⟩,⟨Z3028,Z6893,Z3028,Z3028⟩⟩,⟨⟨Z650,Z4775,(R (R Z7714 u89 89) u119 119),Z650⟩,⟨(R u32 Z1636 32),Z5484,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2310,Z6340,Z2310,Z2310⟩,⟨Z3226,(R (R Z7046 u10 10) u74 74),Z3226,Z3226⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4960,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1820,Z5720,Z1820,Z1820⟩,⟨(R u112 Z2432 112),Z6597,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3455,(R (R (R Z7177 u10 10) u74 74) u89 89),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3521,(R (R Z7205 u10 10) u74 74),(R u65 Z71 65)⟩,⟨(R u83 Z1016 83),Z5007,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5784,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2473 112),Z6648,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z298,Z3758,(R (R Z7349 u89 89) u119 119),Z298⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5166,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2050 48),Z6022,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2807,Z6797,Z2807,Z2807⟩⟩,⟨⟨Z531,Z4116,(R Z7520 u89 89),Z531⟩,⟨(R u32 Z1523 32),Z5306,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2224,(R (R Z6196 u10 10) u74 74),Z2224,Z2224⟩,⟨(R u116 Z3092 116),(R Z6928 u119 119),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z694 u10 10),Z4849,(R Z7763 u119 119),(R Z694 u10 10)⟩,⟨(R u96 Z1658 96),Z5557,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2339,Z6392,Z2339,Z2339⟩,⟨Z3319,Z7081,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z178,Z3589,(R (R Z7248 u10 10) u74 74),Z178⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5061,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u54 Z1927 54),Z5812,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u113 Z2509 113),Z6722,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z329,Z3830,(R Z7379 u119 119),Z329⟩,⟨Z1360,Z5211,Z1360,Z1360⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6058 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2965,Z6840,Z2965,Z2965⟩⟩,⟨⟨(R Z559 u67 67),Z4735,Z7543,(R Z559 u67 67)⟩,⟨(R u96 Z1561 96),Z5431,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2240,(R (R Z6226 u10 10) u74 74),Z2240,Z2240⟩,⟨Z3139,(R Z6990 u89 89),Z3139,Z3139⟩⟩,⟨⟨Z739,Z4904,Z7794,Z739⟩,⟨Z1753,Z5603,Z1753,Z1753⟩,⟨(R u48 Z2363 48),(R (R Z6518 u89 89) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3373,(R Z7126 u89 89),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3651,(R (R Z7270 u10 10) u74 74),(R u65 Z227 65)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5093,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R Z1975 u118 118),Z5859,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u116 Z2667 116),(R (R Z6749 u10 10) u74 74),(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨Z356,Z3869,(R Z7434 u89 89),Z356⟩,⟨(R u32 Z1425 32),Z5236,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2150,Z6100,Z2150,Z2150⟩,⟨Z2998,Z6868,Z2998,Z2998⟩⟩,⟨⟨Z621,Z4760,(R Z7695 u89 89),Z621⟩,⟨(R u96 Z1603 96),Z5459,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2275 112),(R Z6308 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u54 Z3176 54),(R Z7031 u119 119),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4926,(R Z7851 u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u51 Z1775 51),Z5673,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2405 48),Z6564,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3433,Z7149,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z281,Z3701,(R Z7303 u119 119),Z281⟩,⟨(R u32 Z1218 32),Z5138,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2018,(R (R Z5962 u10 10) u74 74),Z2018,Z2018⟩,⟨(R u54 Z2749 54),Z6771,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z395,Z3886,Z7458,Z395⟩,⟨(R u21 Z1484 21),Z5266,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R Z2187 u74 74),Z6160,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3037,Z6899,Z3037,Z3037⟩⟩,⟨⟨Z656,Z4779,(R (R Z7729 u89 89) u119 119),Z656⟩,⟨(R u32 Z1642 32),Z5499,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2315,Z6348,Z2315,Z2315⟩,⟨Z3236,(R (R Z7052 u10 10) u74 74),Z3236,Z3236⟩⟩,⟨⟨Z921,Z4969,Z921,Z921⟩,⟨Z1845,Z5728,Z1845,Z1845⟩,⟨(R u112 Z2436 112),Z6601,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3462,(R (R Z7181 u10 10) u74 74),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R (R Z7188 u10 10) u74 74),(R u65 Z21 65)⟩,⟨(R Z932 u81 81),Z4982,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u116 Z1852 116),Z5738,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2460 48),(R Z6616 u119 119),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z286,Z3710,Z7310,Z286⟩,⟨(R u96 Z1235 96),Z5144,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2027 u119 119),(R Z5986 u89 89),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z6779,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨(R u65 Z443 65),Z3996,Z7473,(R u65 Z443 65)⟩,⟨Z1508,Z5280,Z1508,Z1508⟩,⟨Z2202,(R (R Z6170 u10 10) u74 74),Z2202,Z2202⟩,⟨(R Z3049 u115 115),(R (R (R Z6906 u10 10) u74 74) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z665,Z4800,Z7738,Z665⟩,⟨(R u96 Z1647 96),Z5506,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2328,Z6364,Z2328,Z2328⟩,⟨(R Z3262 u119 119),Z7059,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3540,(R (R Z7212 u10 10) u74 74),(R u1 Z99 1)⟩,⟨(R u116 (R u83 Z1022 83) 116),Z5020,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨Z1900,Z5793,Z1900,Z1900⟩,⟨(R u112 Z2478 112),(R Z6692 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z307,Z3763,(R Z7358 u119 119),Z307⟩,⟨Z1316,Z5186,Z1316,Z1316⟩,⟨(R u112 Z2067 112),(R (R Z6034 u10 10) u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2921 113),Z6804,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z538 u9 9),Z4212,(R Z7527 u119 119),(R Z538 u9 9)⟩,⟨(R u32 Z1534 32),Z5314,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2229,(R (R Z6201 u10 10) u74 74),Z2229,Z2229⟩,⟨Z3109,Z6944,Z3109,Z3109⟩⟩,⟨⟨Z707,Z4861,Z7769,Z707⟩,⟨Z1712,Z5564,Z1712,Z1712⟩,⟨Z2344,(R Z6494 u89 89),Z2344,Z2344⟩,⟨Z3326,Z7088,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z184,Z3617,(R (R Z7255 u10 10) u74 74),Z184⟩,⟨(R u21 Z1101 21),Z5066,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u54 Z1943 54),Z5830,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6732,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z340,Z3848,Z7396,Z340⟩,⟨(R Z1385 u19 19),Z5216,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2119,Z6065,Z2119,Z2119⟩,⟨Z2984,Z6849,Z2984,Z2984⟩⟩,⟨⟨Z573,Z4741,Z7551,Z573⟩,⟨(R u32 Z1575 32),Z5436,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2248 48),Z6253,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3151,Z7001,Z3151,Z3151⟩⟩,⟨⟨Z761,Z4910,(R Z7813 u119 119),Z761⟩,⟨Z1759,Z5623,Z1759,Z1759⟩,⟨(R u112 Z2378 112),(R Z6532 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3384,(R Z7133 u119 119),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z247,Z3661,(R (R Z7277 u10 10) u74 74),Z247⟩,⟨(R u21 Z1163 21),Z5106,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1990,Z5869,Z1990,Z1990⟩,⟨(R u116 Z2672 116),(R (R Z6756 u10 10) u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z366,Z3874,(R Z7443 u89 89),Z366⟩,⟨(R u96 Z1440 96),Z5242,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2164,Z6110,Z2164,Z2164⟩,⟨(R u51 Z3008 51),Z6882,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4767,(R Z7702 u89 89),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1608 96),Z5473,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2286 112),Z6317,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3206 u118 118),(R (R Z7037 u10 10) u74 74),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4932,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1787 u33 33),Z5702,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2410 48),Z6572,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3445,(R Z7167 u119 119),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3496,(R (R Z7194 u10 10) u74 74),(R u65 Z32 65)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z4987,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u116 Z1858 116),Z5746,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u48 Z2464 48),Z6625,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z291,Z3719,(R Z7316 u119 119),Z291⟩,⟨(R u96 Z1242 96),Z5149,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),Z5995,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u51 Z2794 51),Z6785,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z512,Z4060,Z7486,Z512⟩,⟨(R Z1516 u85 85),Z5288,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2209,(R (R Z6177 u10 10) u74 74),Z2209,Z2209⟩,⟨(R Z3073 u52 52),(R (R Z6910 u10 10) u74 74),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z669,Z4807,(R Z7744 u119 119),Z669⟩,⟨(R u96 Z1651 96),Z5536,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2332,Z6370,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7068,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z146,Z3559,(R (R (R Z7239 u10 10) u74 74) u89 89),Z146⟩,⟨(R u116 Z1028 116),Z5053,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1912,Z5800,Z1912,Z1912⟩,⟨(R u112 Z2482 112),Z6704,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z318,Z3813,Z7362,Z318⟩,⟨Z1351,Z5197,Z1351,Z1351⟩,⟨(R u112 Z2074 112),Z6040,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2933 113),(R Z6831 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z544,Z4236,Z7532,Z544⟩,⟨(R u96 Z1548 96),Z5417,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2233,(R (R Z6206 u10 10) u74 74),Z2233,Z2233⟩,⟨(R Z3128 u57 57),(R Z6955 u119 119),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z721,Z4868,Z7775,Z721⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5582,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2348,(R Z6499 u89 89),Z2348,Z2348⟩,⟨Z3333,Z7094,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3632,(R (R (R Z7261 u10 10) u74 74) u119 119),(R Z188 u67 67)⟩,⟨(R u54 Z1114 54),Z5070,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1955,Z5836,Z1955,Z1955⟩,⟨(R u113 Z2558 113),Z6738,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3860,Z7402,(R Z347 u67 67)⟩,⟨(R u83 Z1404 83),Z5222,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2131,Z6074,Z2131,Z2131⟩,⟨Z2990,Z6855,Z2990,Z2990⟩⟩,⟨⟨(R Z591 u10 10),Z4746,Z7564,(R Z591 u10 10)⟩,⟨(R u32 Z1580 32),Z5440,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2255 48),(R Z6280 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3155,Z7007,Z3155,Z3155⟩⟩,⟨⟨Z768,Z4915,Z7817,Z768⟩,⟨Z1763,Z5637,Z1763,Z1763⟩,⟨(R u112 Z2388 112),Z6540,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3393,Z7137,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z267,Z3670,(R (R Z7290 u10 10) u74 74),Z267⟩,⟨(R u83 Z1191 83),Z5120,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1998,(R (R Z5887 u10 10) u74 74),Z1998,Z1998⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R Z6762 u10 10) u74 74),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z379,Z3879,(R Z7449 u119 119),Z379⟩,⟨(R u96 Z1450 96),Z5259,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2170,Z6133,Z2170,Z2170⟩,⟨Z3018,(R Z6890 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z646,Z4771,(R (R Z7708 u89 89) u119 119),Z646⟩,⟨(R u32 Z1630 32),Z5478,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2302,(R Z6334 u119 119),Z2302,Z2302⟩,⟨Z3211,(R (R Z7043 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z894,Z4957,Z894,Z894⟩,⟨(R (R Z1815 u67 67) u115 115),Z5707,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2429 112),Z6592,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3451,Z7172,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3515,(R (R Z7200 u10 10) u74 74),(R u65 Z65 65)⟩,⟨Z1001,Z5002,Z1001,Z1001⟩,⟨Z1866,Z5750,Z1866,Z1866⟩,⟨(R u48 Z2469 48),(R Z6640 u119 119),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z295,Z3739,(R Z7343 u89 89),Z295⟩,⟨Z1255,Z5160,Z1255,Z1255⟩,⟨(R u48 Z2041 48),(R Z6014 u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u51 Z2804 51),Z6791,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z522,Z4080,(R Z7514 u89 89),Z522⟩,⟨(R u32 Z1520 32),Z5303,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2218,(R (R (R Z6192 u10 10) u74 74) u89 89),Z2218,Z2218⟩,⟨(R u116 Z3080 116),(R (R Z6916 u10 10) u74 74),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z680,Z4825,(R Z7750 u119 119),Z680⟩,⟨(R u96 Z1655 96),Z5541,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2336,Z6376,Z2336,Z2336⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7078 u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z160,Z3572,(R (R (R Z7245 u10 10) u74 74) u89 89),Z160⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5058,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1922,Z5807,Z1922,Z1922⟩,⟨(R u112 Z2487 112),(R (R Z6714 u10 10) u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z323 u5 5),Z3826,Z7369,(R Z323 u5 5)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5203,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6045,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2958,(R Z6837 u89 89),Z2958,Z2958⟩⟩,⟨⟨Z551,Z4732,Z7538,Z551⟩,⟨(R u96 Z1558 96),Z5427,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2237,(R (R Z6221 u10 10) u74 74),Z2237,Z2237⟩,⟨Z3133,(R Z6983 u89 89),Z3133,Z3133⟩⟩,⟨⟨Z736,Z4900,Z7781,Z736⟩,⟨Z1750,Z5586,Z1750,Z1750⟩,⟨(R u48 Z2352 48),(R Z6504 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3341,(R Z7121 u89 89),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3639,(R (R Z7265 u10 10) u74 74),(R Z192 u67 67)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5083,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z1971 u118 118),Z5852,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R u51 (R Z2600 u19 19) 51) u52 52),Z6746,(R (R u51 (R Z2600 u19 19) 51) u52 52),(R (R u51 (R Z2600 u19 19) 51) u52 52)⟩⟩,⟨⟨(R Z352 u67 67),Z3864,Z7408,(R Z352 u67 67)⟩,⟨(R u32 Z1419 32),Z5227,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2136,(R Z6088 u119 119),Z2136,Z2136⟩,⟨Z2995,Z6861,Z2995,Z2995⟩⟩,⟨⟨Z616,Z4754,(R Z7689 u89 89),Z616⟩,⟨(R u96 Z1600 96),Z5455,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2269 112),Z6293,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u54 Z3163 54),Z7014,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z774,Z4922,Z7832,Z774⟩,⟨Z1772,Z5658,Z1772,Z1772⟩,⟨(R u48 Z2402 48),(R Z6556 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3399,Z7144,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z275,Z3684,(R Z7296 u89 89),Z275⟩,⟨(R u32 Z1209 32),Z5132,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2010,Z5954,Z2010,Z2010⟩,⟨(R u113 Z2724 113),(R Z6768 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z386,Z3883,Z7453,Z386⟩,⟨(R u96 Z1458 96),Z5263,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2184 u74 74),(R Z6154 u119 119),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3031,Z6894,Z3031,Z3031⟩⟩,⟨⟨Z651,Z4776,(R Z7716 u89 89),Z651⟩,⟨(R u32 Z1637 32),Z5486,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2312,Z6342,Z2312,Z2312⟩,⟨Z3228,(R (R (R Z7049 u10 10) u74 74) u119 119),Z3228,Z3228⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4961,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1822,Z5721,Z1822,Z1822⟩,⟨(R u112 Z2433 112),Z6598,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3456,(R (R Z7178 u10 10) u74 74),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3522,(R (R Z7206 u10 10) u74 74),(R Z87 u74 74)⟩,⟨(R u83 Z1017 83),Z5014,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5785,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2474 112),Z6650,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z299,Z3759,(R Z7351 u89 89),Z299⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5173,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z6026,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2840,Z6798,Z2840,Z2840⟩⟩,⟨⟨Z532,Z4124,(R Z7521 u89 89),Z532⟩,⟨(R u32 Z1530 32),Z5307,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2225,(R (R Z6197 u10 10) u74 74),Z2225,Z2225⟩,⟨(R u116 Z3093 116),Z6930,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z695,Z4850,(R Z7764 u119 119),Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5558,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2340,Z6396,Z2340,Z2340⟩,⟨Z3321,(R Z7084 u89 89),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z179,Z3613,(R (R Z7249 u10 10) u74 74),Z179⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5062,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u54 Z1930 54),Z5813,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u113 Z2515 113),Z6723,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z330,Z3831,Z7382,Z330⟩,⟨Z1363,Z5212,Z1363,Z1363⟩,⟨Z2110,(R Z6060 u89 89),Z2110,Z2110⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6844 u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z560 u67 67),Z4736,Z7544,(R Z560 u67 67)⟩,⟨Z1570,Z5432,Z1570,Z1570⟩,⟨Z2241,(R (R Z6228 u10 10) u74 74),Z2241,Z2241⟩,⟨Z3141,(R Z6991 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z740,Z4905,Z7795,Z740⟩,⟨Z1755,Z5605,Z1755,Z1755⟩,⟨(R u48 Z2364 48),(R (R Z6520 u89 89) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3375,(R Z7127 u89 89),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3654,(R (R Z7271 u10 10) u74 74),(R u65 Z231 65)⟩,⟨(R Z1147 u118 118),Z5094,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1976 u118 118),Z5860,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u116 Z2668 116),(R (R Z6750 u10 10) u74 74),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z357,Z3870,(R Z7435 u89 89),Z357⟩,⟨(R u32 Z1426 32),Z5237,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2153,(R (R Z6102 u10 10) u74 74),Z2153,Z2153⟩,⟨Z2999,(R Z6878 u119 119),Z2999,Z2999⟩⟩,⟨⟨Z622,Z4761,(R Z7696 u89 89),Z622⟩,⟨(R u96 Z1604 96),Z5460,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2279 112),Z6310,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3181,(R Z7032 u119 119),Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4927,Z7852,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u51 Z1782 51),Z5674,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2406 48),Z6566,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3434,Z7150,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z282,Z3703,Z7304,Z282⟩,⟨(R u32 Z1219 32),Z5139,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2021,(R (R Z5963 u10 10) u74 74),Z2021,Z2021⟩,⟨(R u54 Z2750 54),(R Z6775 u119 119),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z401,Z3976,Z7459,Z401⟩,⟨Z1485,Z5267,Z1485,Z1485⟩,⟨(R Z2188 u74 74),Z6162,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3041,Z6900,Z3041,Z3041⟩⟩,⟨⟨Z657,Z4780,(R Z7730 u89 89),Z657⟩,⟨(R u96 Z1643 96),Z5501,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2318,(R Z6357 u89 89),Z2318,Z2318⟩,⟨(R Z3258 u119 119),Z7053,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z923,Z4970,Z923,Z923⟩,⟨Z1846,Z5730,Z1846,Z1846⟩,⟨(R u112 Z2437 112),Z6602,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3463,(R (R (R Z7184 u10 10) u74 74) u119 119),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R (R (R Z7191 u10 10) u74 74) u89 89),(R u65 Z23 65)⟩,⟨(R Z933 u81 81),Z4983,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1853,Z5743,Z1853,Z1853⟩,⟨(R u48 Z2461 48),Z6620,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z287,Z3712,Z7311,Z287⟩,⟨(R u96 Z1236 96),Z5145,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2028 u119 119),Z5992,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),(R Z6782 u89 89),(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨(R u65 Z447 65),Z4008,(R Z7483 u119 119),(R u65 Z447 65)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5281,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2203,(R (R Z6172 u10 10) u74 74),Z2203,Z2203⟩,⟨(R Z3050 u115 115),(R (R Z6907 u10 10) u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z666,Z4804,Z7739,Z666⟩,⟨(R u96 Z1648 96),Z5508,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2329,Z6365,Z2329,Z2329⟩,⟨Z3264,(R Z7064 u119 119),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3543,(R (R Z7213 u10 10) u74 74),(R u1 Z101 1)⟩,⟨(R u83 Z1023 83),Z5026,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1901,Z5794,Z1901,Z1901⟩,⟨(R u112 Z2479 112),(R Z6696 u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z308,Z3764,Z7359,Z308⟩,⟨Z1325,Z5189,Z1325,Z1325⟩,⟨(R u112 Z2070 112),(R (R Z6036 u10 10) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2924 113),Z6805,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z539,Z4216,Z7529,Z539⟩,⟨(R u32 Z1535 32),Z5362,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2230,(R (R Z6202 u10 10) u74 74),Z2230,Z2230⟩,⟨Z3115,Z6949,Z3115,Z3115⟩⟩,⟨⟨(R Z718 u74 74),Z4862,(R Z7772 u119 119),(R Z718 u74 74)⟩,⟨Z1723,Z5565,Z1723,Z1723⟩,⟨Z2345,(R Z6496 u89 89),Z2345,Z2345⟩,⟨Z3327,(R Z7091 u119 119),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z185,Z3618,(R (R Z7256 u10 10) u74 74),Z185⟩,⟨(R u54 (R u21 Z1102 21) 54),Z5067,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z1946,Z5831,Z1946,Z1946⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6733,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z341,Z3854,Z7397,Z341⟩,⟨(R u83 Z1394 83),Z5217,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2121,Z6066,Z2121,Z2121⟩,⟨Z2985,(R Z6852 u119 119),Z2985,Z2985⟩⟩,⟨⟨Z574,Z4742,(R Z7561 u119 119),Z574⟩,⟨(R u32 Z1576 32),Z5437,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2249 48),Z6256,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3152,Z7002,Z3152,Z3152⟩⟩,⟨⟨Z764,Z4911,(R Z7814 u119 119),Z764⟩,⟨Z1760,Z5625,Z1760,Z1760⟩,⟨(R u112 Z2385 112),Z6533,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3385,Z7134,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z261,Z3665,(R (R (R Z7287 u10 10) u74 74) u119 119),Z261⟩,⟨(R u21 Z1164 21),Z5107,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1993,Z5870,Z1993,Z1993⟩,⟨(R u116 Z2673 116),(R (R Z6757 u10 10) u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z375,Z3875,Z7444,Z375⟩,⟨(R u96 Z1444 96),Z5253,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2165,Z6113,Z2165,Z2165⟩,⟨Z3009,Z6883,Z3009,Z3009⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4768,(R Z7703 u89 89),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1627 32),Z5475,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2287 112),Z6320,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3207,(R (R Z7038 u10 10) u74 74),Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4953,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1796,Z5704,Z1796,Z1796⟩,⟨(R u48 Z2411 48),Z6574,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3446,(R Z7168 u119 119),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3510,(R (R Z7195 u10 10) u74 74),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z4989,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u116 Z1860 116),Z5747,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u48 Z2465 48),Z6626,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z292,Z3733,Z7317,Z292⟩,⟨(R u96 Z1244 96),Z5152,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2035 48),Z5997,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2795,Z6786,Z2795,Z2795⟩⟩,⟨⟨Z517,Z4064,Z7488,Z517⟩,⟨(R (R Z1517 u85 85) u89 89),Z5291,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2210,(R (R Z6178 u10 10) u74 74),Z2210,Z2210⟩,⟨Z3075,(R (R (R Z6913 u10 10) u74 74) u119 119),Z3075,Z3075⟩⟩,⟨⟨Z670,Z4810,Z7745,Z670⟩,⟨(R u96 Z1652 96),Z5537,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2333,Z6372,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7071 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z148,Z3560,(R (R (R Z7240 u10 10) u74 74) u89 89),Z148⟩,⟨(R u116 Z1030 116),Z5054,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1918,Z5803,Z1918,Z1918⟩,⟨(R u112 Z2483 112),Z6708,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z320,Z3816,(R Z7366 u119 119),Z320⟩,⟨(R (R Z1354 u74 74) u89 89),Z5198,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2076 112),Z6041,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2936 113),(R Z6832 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z545,Z4320,(R Z7535 u119 119),Z545⟩,⟨(R u96 Z1549 96),Z5418,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2234,(R (R Z6208 u10 10) u74 74),Z2234,Z2234⟩,⟨(R (R Z3130 u53 53) u57 57),Z6956,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4870,(R Z7778 u119 119),(R Z723 u74 74)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5583,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2349 48),(R Z6500 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3335,(R Z7118 u89 89),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3633,(R (R Z7262 u10 10) u74 74),(R Z189 u67 67)⟩,⟨Z1133,Z5071,Z1133,Z1133⟩,⟨Z1957,Z5837,Z1957,Z1957⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6739,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨(R Z348 u67 67),Z3861,Z7403,(R Z348 u67 67)⟩,⟨(R u83 Z1406 83),Z5224,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2133,Z6076,Z2133,Z2133⟩,⟨Z2991,Z6856,Z2991,Z2991⟩⟩,⟨⟨Z600,Z4750,Z7565,Z600⟩,⟨(R u32 Z1581 32),Z5441,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2259 48),Z6282,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3156,Z7008,Z3156,Z3156⟩⟩,⟨⟨Z771,Z4916,(R Z7827 u119 119),Z771⟩,⟨Z1765,Z5648,Z1765,Z1765⟩,⟨(R u112 Z2389 112),Z6541,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3394,(R Z7141 u119 119),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3675,(R (R Z7291 u10 10) u74 74),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5122,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2002,Z5946,Z2002,Z2002⟩,⟨(R u116 (R Z2677 u115 115) 116),(R (R Z6763 u10 10) u74 74),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z380,Z3880,Z7450,Z380⟩,⟨(R u96 Z1452 96),Z5260,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2176,Z6134,Z2176,Z2176⟩,⟨(R u51 Z3019 51),Z6891,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z647,Z4773,(R Z7710 u89 89),Z647⟩,⟨(R u32 Z1632 32),Z5479,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2306,(R Z6336 u119 119),Z2306,Z2306⟩,⟨Z3222,(R (R Z7044 u10 10) u74 74),Z3222,Z3222⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4958,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5711,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2430 112),Z6594,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3452,(R (R Z7173 u10 10) u74 74),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3517,(R (R Z7201 u10 10) u74 74),(R u65 Z67 65)⟩,⟨(R (R Z1014 u19 19) u52 52),Z5003,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨Z1871,Z5753,Z1871,Z1871⟩,⟨(R u48 Z2471 48),Z6644,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z296,Z3756,(R Z7344 u89 89),Z296⟩,⟨(R (R Z1275 u9 9) u17 17),Z5161,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2047 48),(R Z6016 u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u51 Z2805 51),(R Z6795 u89 89),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z529,Z4088,(R Z7515 u89 89),Z529⟩,⟨(R u32 Z1521 32),Z5304,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2219,(R (R Z6193 u10 10) u74 74),Z2219,Z2219⟩,⟨Z3081,Z6917,Z3081,Z3081⟩⟩,⟨⟨(R Z692 u10 10),Z4831,Z7752,(R Z692 u10 10)⟩,⟨(R u96 Z1656 96),Z5551,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2337,(R Z6388 u119 119),Z2337,Z2337⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7079,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3578,(R (R (R Z7246 u10 10) u74 74) u89 89),Z161⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5059,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1923,Z5809,Z1923,Z1923⟩,⟨(R u113 Z2507 113),(R Z6720 u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z326 u5 5),Z3828,(R Z7373 u119 119),(R Z326 u5 5)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5208,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6046,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2959,(R Z6838 u89 89),Z2959,Z2959⟩⟩,⟨⟨Z554,Z4733,Z7539,Z554⟩,⟨(R u96 Z1559 96),Z5429,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2238,(R (R Z6222 u10 10) u74 74),Z2238,Z2238⟩,⟨Z3134,(R Z6985 u89 89),Z3134,Z3134⟩⟩,⟨⟨Z737,Z4901,(R Z7791 u119 119),Z737⟩,⟨Z1751,Z5597,Z1751,Z1751⟩,⟨(R u48 Z2360 48),(R Z6506 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3352,(R (R Z7124 u89 89) u119 119),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3641,(R (R (R Z7268 u10 10) u74 74) u119 119),(R u65 Z221 65)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5089,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R Z1973 u118 118),Z5857,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u116 Z2665 116),Z6747,(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨Z353,Z3866,Z7409,Z353⟩,⟨(R u32 Z1420 32),Z5228,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2138,Z6096,Z2138,Z2138⟩,⟨Z2996,Z6862,Z2996,Z2996⟩⟩,⟨⟨(R Z617 u74 74),Z4757,(R Z7690 u89 89),(R Z617 u74 74)⟩,⟨(R u96 Z1601 96),Z5456,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2273 112),Z6296,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3165,Z7015,Z3165,Z3165⟩⟩,⟨⟨Z775,Z4923,(R Z7849 u119 119),Z775⟩,⟨(R u51 Z1773 51),Z5659,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2403 48),Z6558,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3424,Z7145,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z276,Z3688,Z7298,Z276⟩,⟨(R u32 Z1210 32),Z5133,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2014,Z5955,Z2014,Z2014⟩,⟨(R (R (R Z2731 u85 85) u118 118) u119 119),Z6769,(R (R (R Z2731 u85 85) u118 118) u119 119),(R (R (R Z2731 u85 85) u118 118) u119 119)⟩⟩,⟨⟨Z391,Z3884,Z7454,Z391⟩,⟨Z1466,Z5264,Z1466,Z1466⟩,⟨(R Z2185 u74 74),(R Z6156 u119 119),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3032,(R Z6897 u119 119),Z3032,Z3032⟩⟩,⟨⟨Z652,Z4777,(R (R Z7727 u89 89) u119 119),Z652⟩,⟨(R u32 Z1639 32),Z5487,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2313,Z6344,Z2313,Z2313⟩,⟨Z3234,(R (R Z7050 u10 10) u74 74),Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4963,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1840,Z5723,Z1840,Z1840⟩,⟨(R u112 Z2434 112),Z6599,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3458,(R (R Z7179 u10 10) u74 74),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3524,(R (R Z7207 u10 10) u74 74),(R u1 Z89 1)⟩,⟨(R u83 Z1018 83),Z5015,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5788,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2475 112),Z6652,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z300,Z3760,(R Z7352 u89 89),Z300⟩,⟨Z1307,Z5183,Z1307,Z1307⟩,⟨(R u112 Z2061 112),Z6029,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2865 u52 52),Z6799,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R Z533 u9 9),Z4148,Z7522,(R Z533 u9 9)⟩,⟨(R u32 Z1531 32),Z5308,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2226,(R (R Z6198 u10 10) u74 74),Z2226,Z2226⟩,⟨Z3101,Z6931,Z3101,Z3101⟩⟩,⟨⟨(R Z697 u10 10),Z4853,(R Z7765 u119 119),(R Z697 u10 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5561,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2341,Z6397,Z2341,Z2341⟩,⟨Z3322,Z7085,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z180,Z3614,(R (R Z7250 u10 10) u74 74),Z180⟩,⟨Z1095,Z5063,Z1095,Z1095⟩,⟨Z1931,Z5814,Z1931,Z1931⟩,⟨(R u113 Z2516 113),(R Z6727 u119 119),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z334,Z3832,(R Z7393 u119 119),Z334⟩,⟨Z1373,Z5213,Z1373,Z1373⟩,⟨Z2113,Z6061,Z2113,Z2113⟩,⟨(R (R Z2971 u50 50) u57 57),Z6845,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z562 u67 67),Z4737,Z7545,(R Z562 u67 67)⟩,⟨Z1572,Z5433,Z1572,Z1572⟩,⟨Z2242,(R (R Z6230 u10 10) u74 74),Z2242,Z2242⟩,⟨Z3145,Z6992,Z3145,Z3145⟩⟩,⟨⟨Z747,Z4906,(R Z7799 u119 119),Z747⟩,⟨Z1756,Z5606,Z1756,Z1756⟩,⟨(R u112 Z2375 112),(R Z6524 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3376,Z7128,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3656,(R (R (R Z7274 u10 10) u74 74) u119 119),(R u65 Z233 65)⟩,⟨Z1148,Z5097,Z1148,Z1148⟩,⟨Z1977,Z5862,Z1977,Z1977⟩,⟨(R u116 Z2669 116),(R (R (R Z6753 u10 10) u74 74) u89 89),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z359,Z3871,(R Z7437 u89 89),Z359⟩,⟨(R u32 Z1430 32),Z5239,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2158 u10 10),(R (R Z6104 u10 10) u74 74),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u51 Z3004 51),(R Z6879 u119 119),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z628,Z4762,(R Z7697 u89 89),Z628⟩,⟨(R u96 Z1605 96),Z5461,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2280 112),Z6313,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3191,(R Z7033 u119 119),Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4928,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1783,Z5678,Z1783,Z1783⟩,⟨(R u48 Z2407 48),Z6568,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3436,(R Z7154 u119 119),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z283,Z3704,Z7305,Z283⟩,⟨(R u32 Z1221 32),Z5141,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2024 u119 119),(R (R Z5964 u10 10) u74 74),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u54 Z2754 54),Z6776,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z403,Z3980,Z7460,Z403⟩,⟨(R u21 Z1486 21),Z5272,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2189,Z6164,Z2189,Z2189⟩,⟨Z3044,(R (R Z6901 u10 10) u74 74),Z3044,Z3044⟩⟩,⟨⟨Z658,Z4782,(R Z7732 u89 89),Z658⟩,⟨(R u96 Z1644 96),Z5503,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2319,(R Z6358 u89 89),Z2319,Z2319⟩,⟨(R Z3259 u119 119),Z7054,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z926,Z4972,Z926,Z926⟩,⟨(R u116 Z1847 116),Z5731,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u48 Z2456 48),Z6604,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3464,(R (R Z7185 u10 10) u74 74),Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37375 ok37375)
