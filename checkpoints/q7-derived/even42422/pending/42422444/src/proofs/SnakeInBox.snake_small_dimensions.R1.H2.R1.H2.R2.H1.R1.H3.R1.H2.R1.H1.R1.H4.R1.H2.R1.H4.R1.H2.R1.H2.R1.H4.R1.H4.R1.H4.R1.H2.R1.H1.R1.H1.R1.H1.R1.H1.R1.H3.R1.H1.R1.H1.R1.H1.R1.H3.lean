import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s12174 : Store4 := (node (node (node (node (node (lf 548875) (lf 110514274869385) (lf 3326211) (lf 548875)) (node (lf 14161240211) (lf 134704470319301) (lf 3211639) (lf 14161240211)) (node (lf 11812577420) (lf 16980353181) (lf 1117005965339246659) (lf 11812577420)) (node (lf 8389107741) (lf 132506722107568) (lf 115461874925636) (lf 8389107741))) (node (node (lf 92919001325701) (lf 120960239378628) (lf 3522847) (lf 92919001325701)) (node (lf 101165338640520) (lf 135804116164807) (lf 954842291477438480) (lf 101165338640520)) (node (lf 16174686383) (lf 1827033) (lf 1135043457082949752) (lf 16174686383)) (node (lf 12819226783) (lf 9298262528114529304756) (lf 137454523727976) (lf 12819226783))) (node (node (lf 10403029131) (lf 5436448841) (lf 3547567) (lf 10403029131)) (node (lf 120956816408716) (lf 14564368537) (lf 900806791725080606) (lf 120956816408716)) (node (lf 1499191) (lf 62129453998121) (lf 135249326424076) (lf 1499191)) (node (lf 1728707) (lf 1121531563521802424) (lf 1728707) (lf 1728707))) (node (node (lf 783713206245908618) (lf 120410953392339) (lf 3539297) (lf 783713206245908618)) (node (lf 1425576) (lf 1126020867820241050) (lf 819754092724666420) (lf 1425576)) (node (lf 12416622745) (lf 24428642416) (lf 1949806) (lf 12416622745)) (node (lf 1630279) (lf 8389615733) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1204363) (lf 128106595147913) (lf 3195149) (lf 1204363)) (node (lf 47830836387863) (lf 1098999269854716114) (lf 3449251) (lf 47830836387863)) (node (lf 1433647) (lf 8523603999) (lf 1117010363385823299) (lf 1433647)) (node (lf 16980091067) (lf 16846348531) (lf 135253084520516) (lf 16980091067))) (node (node (lf 110512261177481) (lf 114912858267791) (lf 3309861) (lf 110512261177481)) (node (lf 118759605084296) (lf 9076798002144061571270) (lf 711652308504789016) (lf 118759605084296)) (node (lf 16174686353) (lf 1777873) (lf 107761266884616) (lf 16174686353)) (node (lf 1564857) (lf 136905775308983) (lf 137455463252086) (lf 1564857))) (node (node (lf 86321394720901) (lf 16174948559) (lf 3342661) (lf 86321394720901)) (node (lf 17044242358287) (lf 67626341195859) (lf 1116979577060089886) (lf 17044242358287)) (node (lf 16577405111) (lf 1621361843598065704) (lf 107761669537806) (lf 16577405111)) (node (lf 1459212463857246274) (lf 1702429936633724986) (lf 1459212463857246274) (lf 1459212463857246274))) (node (node (lf 927837191354310794) (lf 8043744303020015894674) (lf 3260771) (lf 927837191354310794)) (node (lf 7046766601) (lf 8389369941) (lf 1135007169977540662) (lf 7046766601)) (node (lf 1531963) (lf 1648379043718479918) (lf 107762206408726) (lf 1531963)) (node (lf 963883583378350274) (lf 139105000128732) (lf 963883583378350274) (lf 963883583378350274)))) (node (node (node (lf 13221568645) (lf 8560262142083443769540) (lf 3277079) (lf 13221568645)) (node (lf 118209782161559) (lf 65426781003799) (lf 3391869) (lf 118209782161559)) (node (lf 12819226767) (lf 14967070879) (lf 1135043453861691459) (lf 12819226767)) (node (lf 16980091037) (lf 68727597867093) (lf 134153707094086) (lf 16980091037))) (node (node (lf 900812294115631236) (lf 131406606491791) (lf 3309867) (lf 900812294115631236)) (node (lf 120409073901723) (lf 5973385289) (lf 1116976278525206552) (lf 120409073901723)) (node (lf 1482805) (lf 1990885) (lf 134149546344456) (lf 1482805)) (node (lf 1515697) (lf 1117028513516011702) (lf 1515697) (lf 1515697))) (node (node (lf 7527046286980976582788) (lf 14027432081) (lf 3277139) (lf 7527046286980976582788)) (node (lf 999886538786652302) (lf 121510733439131) (lf 1080956277062393896) (lf 999886538786652302)) (node (lf 1107989974287310998) (lf 1117024664621449416) (lf 135249460641806) (lf 1107989974287310998)) (node (lf 125908377247941) (lf 140204578791643) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 114908697043081) (lf 1744981) (lf 3211625) (lf 114908697043081)) (node (lf 15637881001) (lf 14832853197) (lf 1080973869248479299) (lf 15637881001)) (node (lf 8254873627) (lf 1080995317913600174) (lf 135249997512726) (lf 8254873627)) (node (lf 1646665) (lf 69827243729007) (lf 1646665) (lf 1646665)))) (node (node (node (lf 22541666230281) (lf 6241755205) (lf 3522841) (lf 22541666230281)) (node (lf 963870386017198226) (lf 119311441649815) (lf 756683906732064784) (lf 963870386017198226)) (node (lf 1071961176731410574) (lf 17114587343) (lf 1116991675178090548) (lf 1071961176731410574)) (node (lf 17114325179) (lf 136905641205973) (lf 130855977467986) (lf 17114325179))) (node (node (lf 1812062219) (lf 1071978771065200782) (lf 3277107) (lf 1812062219)) (node (lf 8043618172539877081226) (lf 14564384969) (lf 927827290380328988) (lf 8043618172539877081226)) (node (lf 12617973941) (lf 15638241477) (lf 82472767504396) (lf 12617973941)) (node (lf 581699) (lf 13872496543863466033208) (lf 581699) (lf 581699))) (node (node (lf 113811198713999) (lf 1728595) (lf 3318163) (lf 113811198713999)) (node (lf 19596214312) (lf 138003407855771) (lf 112161729380419) (lf 19596214312)) (node (lf 12416639145) (lf 1117024664621220008) (lf 1605700) (lf 12416639145)) (node (lf 7822338331541218279556) (lf 9372081034555501002938) (lf 7822338331541218279556) (lf 7822338331541218279556))) (node (node (lf 936845489248256136) (lf 12544308438262711230546) (lf 3244399) (lf 936845489248256136)) (node (lf 19998818314) (lf 16980353237) (lf 1117004865827602499) (lf 19998818314)) (node (lf 137451705696443) (lf 7584211049) (lf 127553684439066) (lf 137451705696443)) (node (lf 57729259970569) (lf 1148553160883421374) (lf 57729259970569) (lf 57729259970569))))) (node (node (node (node (lf 17314627594) (lf 128107132035271) (lf 3350935) (lf 17314627594)) (node (lf 115459056910483) (lf 134704738771141) (lf 3252619) (lf 115459056910483)) (node (lf 103365905588364) (lf 6376087639) (lf 1135020364117164099) (lf 103365905588364)) (node (lf 12685107381) (lf 16577896691) (lf 127556503011396) (lf 12685107381))) (node (node (lf 110511187370117) (lf 120960239378572) (lf 3178789) (lf 110511187370117)) (node (lf 118757524684936) (lf 118211661586583) (lf 1080943082922860560) (lf 118757524684936)) (node (lf 11879686313) (lf 1827025) (lf 9371927876426256826426) (lf 11879686313)) (node (lf 17114325167) (lf 1684412239320891446) (lf 134156391448686) (lf 17114325167))) (node (node (lf 10403045515) (lf 7583965201) (lf 3178821) (lf 10403045515)) (node (lf 120958896808090) (lf 16711885001) (lf 927828389891956766) (lf 120958896808090)) (node (lf 4228309015) (lf 66527500509225) (lf 1163278) (lf 4228309015)) (node (lf 46734412161093) (lf 1121531562716496056) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 927828394321764490) (lf 118211795902611) (lf 3162467) (lf 927828394321764490)) (node (lf 1491112) (lf 1126021967331868826) (lf 1116991671687995444) (lf 1491112)) (node (lf 16711622837) (lf 24428544076) (lf 1998964) (lf 16711622837)) (node (lf 1468220762355195970) (lf 14020088513050675216444) (lf 1468220762355195970) (lf 1468220762355195970)))) (node (node (node (lf 1597587) (lf 128107132035269) (lf 3293453) (lf 1597587)) (node (lf 1252047977422454807) (lf 1761367) (lf 3187075) (lf 1252047977422454807)) (node (lf 7449468943) (lf 14967070935) (lf 1117024657037197379) (lf 7449468943)) (node (lf 12685058205) (lf 16577880275) (lf 115462009143366) (lf 12685058205))) (node (node (lf 110512261243017) (lf 131406606491847) (lf 3326245) (lf 110512261243017)) (node (lf 1269787) (lf 9076798002144061571222) (lf 94568201084952) (lf 1269787)) (node (lf 20535754804) (lf 122060556402896) (lf 108860778528776) (lf 20535754804)) (node (lf 1564849) (lf 140204310192311) (lf 1564849) (lf 1564849))) (node (node (lf 7526974222789667537028) (lf 14027448465) (lf 3211591) (lf 7526974222789667537028)) (node (lf 10551960982613777399822) (lf 67626072694811) (lf 1134993975838007326) (lf 10551960982613777399822)) (node (lf 12819292311) (lf 136904835899593) (lf 115458251046926) (lf 12819292311)) (node (lf 117111747322053) (lf 140204713140459) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 9346855575561) (lf 8929188018558074372242) (lf 3309923) (lf 9346855575561)) (node (lf 11879653513) (lf 6241820701) (lf 1080966172667043898) (lf 11879653513)) (node (lf 483355) (lf 132507191861423) (lf 127553416003606) (lf 483355)) (node (lf 113263121064130) (lf 139104999932092) (lf 113263121064130) (lf 113263121064130)))) (node (node (node (lf 13221601413) (lf 8560262142083443769480) (lf 3293463) (lf 13221601413)) (node (lf 118209782210711) (lf 119311441748167) (lf 3416479) (lf 118209782210711)) (node (lf 16040583343) (lf 14967038159) (lf 1144050653250650179) (lf 16040583343)) (node (lf 12819325111) (lf 68727597867061) (lf 135253218738246) (lf 12819325111))) (node (node (lf 900812294652502148) (lf 1071978771065200838) (lf 3326251) (lf 900812294652502148)) (node (lf 6862900449933387776138) (lf 5973385241) (lf 1134990677303123992) (lf 6862900449933387776138)) (node (lf 466997) (lf 1990891) (lf 135249057988616) (lf 466997)) (node (lf 104466222612656) (lf 1144050111280234678) (lf 104466222612656) (lf 104466222612656))) (node (node (lf 25840603766799) (lf 16174948553) (lf 3293523) (lf 25840603766799)) (node (lf 999903581552459926) (lf 138003542139035) (lf 1116985074618228776) (lf 999903581552459926)) (node (lf 3825655833) (lf 1117024664621449384) (lf 107762206408726) (lf 3825655833)) (node (lf 117111747289221) (lf 138004481663163) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 792713258540826760) (lf 48933972369477) (lf 3228009) (lf 792713258540826760)) (node (lf 15637749897) (lf 16980353243) (lf 1117002666804314179) (lf 15637749897)) (node (lf 138001394393243) (lf 1144046262788145326) (lf 137449020801046) (lf 138001394393243)) (node (lf 44535120453701) (lf 1148555360443678942) (lf 44535120453701) (lf 44535120453701)))) (node (node (node (lf 40133852274697) (lf 5167947789) (lf 3195163) (lf 40133852274697)) (node (lf 963870386419851410) (lf 135804250415255) (lf 94567664214032) (lf 963870386419851410)) (node (lf 11879702701) (lf 14966972575) (lf 1135006073687605300) (lf 11879702701)) (node (lf 12819292335) (lf 9298276040563618513108) (lf 130857453863016) (lf 12819292335))) (node (node (lf 122891) (lf 1071978770998018190) (lf 3309875) (lf 122891)) (node (lf 1279072875734867994) (lf 16711885015) (lf 1080949679992627228) (lf 1279072875734867994)) (node (lf 16376070325) (lf 16443547845) (lf 115458116829196) (lf 16376070325)) (node (lf 680003) (lf 136905775554793) (lf 680003) (lf 680003))) (node (node (lf 113810124955787) (lf 1522263958689046594) (lf 3375457) (lf 113810124955787)) (node (lf 2392116) (lf 1126021967399051474) (lf 116559775957059) (lf 2392116)) (node (lf 12416639129) (lf 16846282987) (lf 1622086) (lf 12416639129)) (node (lf 8412634141899923931268) (lf 9372081034554964132026) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 936845489248239752) (lf 119311307530437) (lf 3285391) (lf 936845489248239752)) (node (lf 19998916618) (lf 14832803997) (lf 954876376337989699) (lf 19998916618)) (node (lf 137451571470490) (lf 132507124957392) (lf 134150754304026) (lf 137451571470490)) (node (lf 114912455614661) (lf 3252619) (lf 114912455614661) (lf 114912455614661))))) (node (node (node (node (lf 1138821) (lf 114912455614601) (lf 3547567) (lf 1138821)) (node (lf 1237015) (lf 134705007206597) (lf 3342711) (lf 1237015)) (node (lf 12617883788) (lf 6376087631) (lf 1080980466318344259) (lf 12617883788)) (node (lf 12685107373) (lf 16846332147) (lf 130855037943876) (lf 12685107373))) (node (node (lf 110512261111941) (lf 1695823) (lf 3195173) (lf 110512261111941)) (node (lf 118759605084310) (lf 135804653068487) (lf 1116971880478695440) (lf 118759605084310)) (node (lf 11879653521) (lf 1810649) (lf 76974940848136) (lf 11879653521)) (node (lf 17114325151) (lf 1684415537855774774) (lf 135256305746036) (lf 17114325151))) (node (node (lf 42333143965709) (lf 14027448525) (lf 3227973) (lf 42333143965709)) (node (lf 120958896808076) (lf 14564270233) (lf 954849988058832926) (lf 120958896808076)) (node (lf 7986405399) (lf 1621361844068098120) (lf 82472901722126) (lf 7986405399)) (node (lf 1459208065542299714) (lf 1121530463204868280) (lf 1459208065542299714) (lf 1459208065542299714))) (node (node (lf 927837190414786698) (lf 120410953375891) (lf 3195235) (lf 927837190414786698)) (node (lf 1491118) (lf 6241869909) (lf 900819985864613942) (lf 1491118)) (node (lf 12416524441) (lf 1957999) (lf 2015350) (lf 12416524441)) (node (lf 1468220762757849154) (lf 139105067245789) (lf 1468220762757849154) (lf 1468220762757849154)))) (node (node (node (lf 106662426919044) (lf 114912455598217) (lf 3293455) (lf 106662426919044)) (node (lf 1252047979033067543) (lf 65426781003847) (lf 3219847) (lf 1252047979033067543)) (node (lf 11879702671) (lf 14967070927) (lf 1135039055815114819) (lf 11879702671)) (node (lf 16980091061) (lf 16846315731) (lf 127556637229126) (lf 16980091061))) (node (node (lf 756688309946753156) (lf 122609439662223) (lf 3244331) (lf 756688309946753156)) (node (lf 32437673631771) (lf 9076798002144061472918) (lf 900803493190197272) (lf 32437673631771)) (node (lf 20535787572) (lf 2900034) (lf 115457848393736) (lf 20535787572)) (node (lf 1548473) (lf 1144050661371822294) (lf 1548473) (lf 1548473))) (node (node (lf 7527046280383705464964) (lf 14027432137) (lf 3293511) (lf 7527046280383705464964)) (node (lf 87421577519247) (lf 12765696389844770185242) (lf 900812289283219496) (lf 87421577519247)) (node (lf 16577454263) (lf 132506789159081) (lf 127552879132686) (lf 16577454263)) (node (lf 125907840344261) (lf 139105067163867) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 79724190736521) (lf 8929206032956583854226) (lf 3342691) (lf 79724190736521)) (node (lf 15637815465) (lf 8389369885) (lf 1116994970222878778) (lf 15637815465)) (node (lf 1007675) (lf 1144046262788374734) (lf 130851950936086) (lf 1007675)) (node (lf 117661167575234) (lf 139104597278908) (lf 117661167575234) (lf 117661167575234)))) (node (node (node (lf 107761535877253) (lf 8560262142083443753096) (lf 3326231) (lf 107761535877253)) (node (lf 819742003801809042) (lf 135804250415315) (lf 3441021) (lf 819742003801809042)) (node (lf 16040452239) (lf 17114587351) (lf 1144052852273938499) (lf 16040452239)) (node (lf 12819325103) (lf 66528305913909) (lf 137452242026566) (lf 12819325103))) (node (node (lf 1138699) (lf 999913480378695822) (lf 3162419) (lf 1138699)) (node (lf 8043492070650799079562) (lf 8120901657) (lf 94568469520412) (lf 8043492070650799079562)) (node (lf 499765) (lf 133056612303042) (lf 137448081276936) (lf 499765)) (node (lf 1597507) (lf 2039929) (lf 1597507) (lf 1597507))) (node (node (lf 43432789811215) (lf 14027399313) (lf 3424597) (lf 43432789811215)) (node (lf 999903581552427150) (lf 138003676356819) (lf 1134999473396146216) (lf 999903581552427150)) (node (lf 8120639513) (lf 1080992018976014504) (lf 1228822) (lf 8120639513)) (node (lf 125907840311429) (lf 9372081034555501134042) (lf 125907840311429) (lf 125907840311429))) (node (node (lf 936828446616682632) (lf 51132995625029) (lf 3178861) (lf 936828446616682632)) (node (lf 1044936280432255112) (lf 14832853149) (lf 1135017065582231619) (lf 1044936280432255112)) (node (lf 138001528610971) (lf 1144045712696787118) (lf 107762474844186) (lf 138001528610971)) (node (lf 57729259987013) (lf 1148555360443547838) (lf 57729259987013) (lf 57729259987013)))) (node (node (node (lf 40134926016521) (lf 114912724033677) (lf 3293467) (lf 40134926016521)) (node (lf 1261056277933662230) (lf 122609976631495) (lf 900799095143686160) (lf 1261056277933662230)) (node (lf 11879702697) (lf 1585318752055656528) (lf 1117009267364134996) (lf 11879702697)) (node (lf 12819292319) (lf 9298276040563618513076) (lf 134155988795496) (lf 12819292319))) (node (node (lf 221195) (lf 1712209) (lf 3326259) (lf 221195)) (node (lf 103914386186381) (lf 14564384921) (lf 1116978477548462108) (lf 103914386186381)) (node (lf 16376103093) (lf 66528037642313) (lf 127552744914956) (lf 16376103093)) (node (lf 1614019) (lf 136905641238713) (lf 1614019) (lf 1614019))) (node (node (lf 113811198697611) (lf 1522266157712302146) (lf 3408225) (lf 113811198697611)) (node (lf 12282355881) (lf 999920078253867162) (lf 131952938975299) (lf 12282355881)) (node (lf 16711622839) (lf 16779165931) (lf 1720402) (lf 16711622839)) (node (lf 8412670170696942895236) (lf 9298289549712696230074) (lf 8412670170696942895236) (lf 8412670170696942895236))) (node (node (lf 10403111059) (lf 121510330785989) (lf 3342703) (lf 10403111059)) (node (lf 163831125229578) (lf 16980353229) (lf 981897974504865859) (lf 163831125229578)) (node (lf 137451705688218) (lf 132507124957360) (lf 135250265948186) (lf 137451705688218)) (node (lf 119310502125765) (lf 3293443) (lf 119310502125765) (lf 119310502125765))))) (node (node (node (node (lf 1204357) (lf 128107668906183) (lf 3211529) (lf 1204357)) (node (lf 30238650343447) (lf 990910679573217476) (lf 3408249) (lf 30238650343447)) (node (lf 103365905588364) (lf 6376087583) (lf 1117009263874179139) (lf 103365905588364)) (node (lf 12685107357) (lf 16443662547) (lf 134153572876356) (lf 12685107357))) (node (node (lf 92919001391241) (lf 131405666967751) (lf 3227941) (lf 92919001391241)) (node (lf 972878684850667656) (lf 135804653068439) (lf 1134986279256612880) (lf 972878684850667656)) (node (lf 16174686377) (lf 1810641) (lf 1114120) (lf 16174686377)) (node (lf 1564861) (lf 140204444672215) (lf 137455329034356) (lf 1564861))) (node (node (lf 1207006482650996746) (lf 14027448521) (lf 3293509) (lf 1207006482650996746)) (node (lf 1302559) (lf 1794139) (lf 1080950779504255006) (lf 1302559)) (node (lf 12416639127) (lf 1621357445551554600) (lf 84671925010446) (lf 12416639127)) (node (lf 1459212463588810818) (lf 2056315) (lf 1459212463588810818) (lf 1459212463588810818))) (node (node (lf 927837191354318991) (lf 8929206034056162730178) (lf 3228003) (lf 927837191354318991)) (node (lf 1384489) (lf 6241869901) (lf 954863182198366262) (lf 1384489)) (node (lf 16711622825) (lf 69826572574799) (lf 2048122) (lf 16711622825)) (node (lf 118211393167559) (lf 139105067245757) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 9463472261) (lf 128106595131529) (lf 3211543) (lf 9463472261)) (node (lf 1252047979033116695) (lf 47834326425623) (lf 3244411) (lf 1252047979033116695)) (node (lf 16040468655) (lf 17114587355) (lf 1144046255204073539) (lf 16040468655)) (node (lf 12684992669) (lf 2007157) (lf 130855172161606) (lf 12684992669))) (node (node (lf 900803498022609028) (lf 131405532684431) (lf 3260715) (lf 900803498022609028)) (node (lf 10404369013426501148682) (lf 5973401673) (lf 927825091357073432) (lf 10404369013426501148682)) (node (lf 20535787574) (lf 1925349) (lf 127552476479496) (lf 20535787574)) (node (lf 1548465) (lf 1144050661371822262) (lf 1548465) (lf 1548465))) (node (node (lf 7527046286980976582794) (lf 16174948557) (lf 3162451) (lf 7527046286980976582794)) (node (lf 105014032031887) (lf 138003542139091) (lf 954855485616971816) (lf 105014032031887)) (node (lf 16577388695) (lf 136904835670185) (lf 134149948997646) (lf 16577388695)) (node (lf 112713432342661) (lf 139105067032763) (lf 112713432342661) (lf 112713432342661))) (node (node (lf 114908697059465) (lf 8929206034056095482002) (lf 3178857) (lf 114908697059465)) (node (lf 12416524425) (lf 14832853205) (lf 954873077803057219) (lf 12416524425)) (node (lf 8254873627) (lf 1144046262788374702) (lf 134150485868566) (lf 8254873627)) (node (lf 117661570228418) (lf 2089087) (lf 117661570228418) (lf 117661570228418)))) (node (node (node (lf 1122313) (lf 1679437) (lf 3424537) (lf 1122313)) (node (lf 963857191877664914) (lf 135804250415303) (lf 3383707) (lf 963857191877664914)) (node (lf 131404458745999) (lf 14967038111) (lf 954862088592457780) (lf 131404458745999)) (node (lf 12819325087) (lf 68727329169461) (lf 127557442535506) (lf 12819325087))) (node (node (lf 106507) (lf 1071971074416623758) (lf 3195187) (lf 106507)) (node (lf 8043618171440365453450) (lf 14564384981) (lf 900805692213452828) (lf 8043618171440365453450)) (node (lf 958517) (lf 16443580645) (lf 1146892) (lf 958517)) (node (lf 565315) (lf 66528440393833) (lf 565315) (lf 565315))) (node (node (lf 9961593105864873598986) (lf 16174948497) (lf 3359067) (lf 9961593105864873598986)) (node (lf 2392104) (lf 122610245066907) (lf 102266124656698) (lf 2392104)) (node (lf 12416639157) (lf 1117020815994978472) (lf 1261594) (lf 12416639157)) (node (lf 8412670172896167502018) (lf 9372081034555501134010) (lf 8412670172896167502018) (lf 8412670172896167502018))) (node (node (lf 936845489248256140) (lf 64327135158341) (lf 3244397) (lf 936845489248256140)) (node (lf 19998916654) (lf 14832804045) (lf 1144024264971190339) (lf 19998916654)) (node (lf 104466222637210) (lf 1974385) (lf 108861986488346) (lf 104466222637210)) (node (lf 40136939708425) (lf 1148555359906676926) (lf 40136939708425) (lf 40136939708425)))) (node (node (node (lf 1188989886728896521) (lf 121509793800333) (lf 3522845) (lf 1188989886728896521)) (node (lf 1261056277933662216) (lf 122609976631447) (lf 927820693310562320) (lf 1261056277933662216)) (node (lf 11879702673) (lf 1827037) (lf 1135023665873649748) (lf 11879702673)) (node (lf 17114325175) (lf 9150688575524852891828) (lf 135255500439656) (lf 17114325175))) (node (node (lf 9597722763) (lf 5436465225) (lf 3350935) (lf 9597722763)) (node (lf 121508719730843) (lf 14564368585) (lf 819741998096760862) (lf 121508719730843)) (node (lf 134153036562613) (lf 66528037642281) (lf 134149814779916) (lf 134153036562613)) (node (lf 1630403) (lf 1121531563521933528) (lf 1630403) (lf 1630403))) (node (node (lf 113811198828687) (lf 1522266157846519874) (lf 3440993) (lf 113811198828687)) (node (lf 12215238824) (lf 1126021967399051418) (lf 138550008840259) (lf 12215238824)) (node (lf 12416622761) (lf 8389533773) (lf 1900648) (lf 12416622761)) (node (lf 8412670172895966150788) (lf 9372076526007534436538) (lf 8412670172895966150788) (lf 8412670172895966150788))) (node (node (lf 14161207443) (lf 134705007206611) (lf 3162487) (lf 14161207443)) (node (lf 12617908397) (lf 14832738461) (lf 1080977167783411779) (lf 12617908397)) (node (lf 4094124061) (lf 132507124760752) (lf 108864805060676) (lf 4094124061)) (node (lf 128106595147973) (lf 3318163) (lf 128106595147973) (lf 128106595147973))))))
set_option maxRecDepth 524288 in
private def p12174 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x91c04981ec800700ec001425384a60dea203c31701a10c461b783750c020382023c1410131007e023801f080e1022058c197062202c406943a9875218f21e1c2bb078510c61ad8430869f059c1a7466b862a19aa033c06700ca0c5c049819d0086034a335c19f07560fd2094c12900f5102e023840b0cd505f617882f704d905ee078814901c504f60bd81a702f904ee09e81ad02751a061118013044119fe23284610c451826036802e8903118424083490c120e8a2ffc3b706f2142a02bc0430bfd00e601c80568cfb0a8c137467b82820eba061c0c3009d179600785e48cf30d0406b467788d60d8a20dc0c9007202bc20d808e88d30a44234467583720ffa339c16d0b7111de0a284768ce3003c2f5442d885a19aa02bc0c900ad19be0a880e28887110c0e3445b8922116a336c16d006e118a335c03701f119a60ae83c28ccf001403b8075024a00ca2eac32506420b0415e85d48ccb0bbc16f466382420dfa330c02b02ca02a232fc33b050607f400981dc8cbb0e3416c808104d9196e08f807a8cb3055c0a8465783e207b232ac14101c5194e145865184e209aa327c2d9010218b2326c145025d17ae0e085ea8bbb07042ee464b81a601a2324c095057a0aa2323c0c7011d191612481ea88fb100c23e4259841e0962028c24503ad013e0288005009d190e1c6826d04d60a4c16a4641844e18721efc3df07aa06241f6463f831a0fb231ec15d0781046e0a085be81ff012c08d818f01fd18ee1c68203040e0b54316826d053a09fc195463986760a040ef4637828a16fa31ac62f04d90b5616782d5065518ce1ee83ed034e0fe2318c28104d618be00381de8c5b0e34137462b81e2051c0714629817a02ca313c24906fd18961ad84208c470de41a34621821e17d607680e088630e142fa440d881a10c230fc0110402077230ec1fb03d50f6e0ff81ea87b30f6c19983d88c37042c07c42598022096230cc1ff03d9185e2d981e28c2b0ce400982590c27076c15b82f7065518461aa835102ce183e15d83c08c1b06f419c83348c1706b407f46098282039c071447188e20cb2303c0cd00c1181607280e1019e05640a8417582e605d40d94603843e077a300c249024e0e022fbc0e901ad122e24580d68817102c21845cd822a03821fdc0e501c6042407383fb01f116fe09b8497825612562df80da891f05ac231448d81ae03e4245c0e702120382241c041002606f40064421837a0e14210447788ca12041d1447188a6096a237c1bb07fd11660de85f6888307042e6443f802212520e4c1b70391071e0db81c6838b06dc0e241e38372078a20fc441083d000e21f8002887b10fc21e4415887e105220ec4590839104e22c8412881711642054457892e115a235c48308ed11862468470880f1234203445d891611ba196c46b06590c76230831c88b7117418e440188b60c72001c4010005096e0dd825a84bf06ec12f4433837a10ca0f2c1b903c9040e0c2810284b306f412c41db837a076a0ecc1bd03b1077e0de81de84d707041354269838209a2133c1c104cd075e0de81d683db06fc0f641eb837e07aa136c1c104d909be0e0826e882f06f420b4463825e10bc07d4439865a123c23140fd825e03f4217c42f087117fe06680628bf708bc0f745e5807e01b4026432380fa03342f1423b808617ea11bc23b064608da2d7c01104250f261f883c8881b11642064523876e0e8a211c0db065a179421142cb87e20b2c2914479890611e2247c48b0846035a1e4c3c90b5e123a2fec07d019a026a146c1b9051a11a6234825e8bf70334034446d88da0cb22f7c24d05e20caa20bc011067217ba048c09102b617e204ec31d082e02722fcc2bd014917de11181d88bd701042f545f5866e0cd22f9c1bf002208040ed442186760cd2202c40508411256100803082e305c407d4493840200ba244c0430925117e020800c814f02440534417882e122422f4455892a11521d2c3a5086e120624684808be30ccc1cd45ef841e076a2d9c5b3065917b6231832c8bd7020400645e9801e0032249c07d0019124624984908bcf10ac06d444788b2111a24ac489092910662028418804b00940064443865a110c2f2c48b08c517160b685c48bc7010c05c45e1819a02d22efc2a303dd177604080430019176e18c832a83df06fc0f745d385ea174a2ecc1870baf064c0d945d58b9a0b72081c11b0205174e186832a8b9f06f418685cf0b95174612983808b9f0bbc17881de86d30de41b445cb848e172c19545cd84d209ac1c682de83bb06f40ee45cb83fa08d22e4c1bf0019170e1ae833488f70e241d6441b8836103e246840e84b30ce40ee408384b2020a1a7c34f078910be23d842e83d306fc0f44475891611d2232c4650659104623d8410889b11642264433807e170a201c403086510b61fe843087f710b406b83fb084d10ae201842a84bb06ec12e45b78b6e113a229c45908a511a6196846908a311ec22845c783fe0d422e2c1bb04be04bc2298459087516e619685b9025d170e009800c8b8311a419645bf886a16f624584228b7704dc09645b988d211ec21c45ad8b5a03ea2dbc48b08850ffe196846b07fb0ffc1fe80028b6b00fc00645b388ca112e246844a8b570cb42d580fc8b63120c21645af87f6119e233832c8b5b0cb42d5c42d0906119a108c1e70421) (ReplayFast.packedGroup 6 0xd42166c28b0c8d0b260dc83fc84eb0cdc1a742738022124a0f9c3870c6107960df85b48287051424740df81e6038a001c43d00061b82041c5bd0282037c06b400387120a3c0418003078e06dc23885c1065a09d41398451089a097c0f280a5060a08fc065c2cd08ae1002001c0030acd022e0a6811101c9000e21e86e107120a3c21e81b70ce60cb42368471028611342098453000609d413980a504be07dc0f982c9063a106420280cb01150e26005855a86ff0d5c1acc12706fd0d3e1c183bb0735037e07380de82e300f40b8434587ca0f62143c12500f109de18a83f284330e0c1dd868483870e0c0e141c58d9e035a0e1c3bb0dda0e7417c8286801706dc2d6800b0dc904ce01e848e801710f40e280ff0016070c19a8133036e0e1437083590acd070e0e281330dc20a440a2833301fe06dc24b81310caa11dc13883b4826704cc0e18564838b158c09ac2770269070e07f800b066a0e0c1c485670ac604b609b812c826704cc2b24135826e113c2f3828b0892195a099c1330b6e0ccc09a838f089e16fc145814103da0d3c07141358db6158409a80ff0666158c1ae81c30776079c23d83b1079605041ce8131092d04d6112855f036e17b434c85bd091504ce139827704e203fc36d86e3026604d42af41c387761ab41ab81270c4d04d6199856306ba0eec1cf839b02620f2c33d8496826706dc1bc85ed038a108c2de845d08ea070c09a813301ae0d1407383b901c6121c0a084910ce60862371c5610db71b8c2a1834d845e173403386db069a07aa1dac3b5073d1bbe1c186ed87760e7a375c20306fd1a161d883ad0d0a07ba0ccc19907f11b6e117811506e21a1a20ec3a10736058c1e14359828a19ca0a3c14706b10d860db841c84330d8c1b0821907c50d3e1a783b0887b06dc2d6412b885610f409540ff8cde03fa230c4610c451116116822906550c5e152822d03dd03fe07f86e4825f0c5c03140af815e04ba217c4450391048609086bc81f705b409740678bf608bc08a86870b9a10bc07d8066885f17ec11781150d0e1734033802903d503fe21780fe8cab0a44238442f84ee10bc227828b0caa111c0e381f103da156a32ac1370ca903fe36d81b70bda16f40e285f701ae1b8c10b821b0a4e039c2a1853701fe0382371c1b702b11a160cf8684838b06dc0e24207840e16ee14b81ec885f1b8c09b86ea810702ac0428082813f05ac04f842f0b751bae0dc84228dc71b8c374c33b0ac51b8e37185588dcf165c0408578813f00f404f46e38dc61b940dc85ac8dcb157404085568dc71b8c0dc85ad0dc11b8e147844f0c2e1b6a370c5570dbf01f42aa46dd889a029236dc563066e157a20ec21b038902be057841d08750d2622e834882b300ec1ff415381ca056407040fb824a19e204fc16b01f5022e045808f02a6027a1b6c32f06d919e6070846781ca056407a444f84ee113a0e2c32d08ce17b4223846b0b7a19e40e246cf8d9e0d8a1d2c14507491b660a780e28daf0af405145b38b66079236ac2770ac51ae635c803081ff01b4003800901fe179233bc31f064e08ca050c0a10059111633b84448da70de40fc46798cf20d8a0f2c28f03c91b460d080d2814b0a3c0f140a18142029416280308ccb0c343324121820a03cc07080e304ae0482367c46b084d110e0db84428b5b00f40b585ac8cdf00f40b5846387f6050423140ed835606c4076866e8d97064c36546cd86620a4c34a826a8d07051c34180e28d970654072435981de038a026c04b031e0132090c1e702420d6208fc11f00f10d660f3835904920dac1bf46c98526081c0f6412182420d62363c2f307d104ae09b812a8cab10a421d812b82560362227c13704b6113c2de80da8257039c32a812a8d8b059c1e246c3852607b2360c207053207b235fc2ef065510d62de84350b751af610481ec8caf195c0e346bb851e185a096c16d025911c60dd84708d2f064c0a8440b806e102a144c2450511182600786088c630cec318467d80fe19f2049c19d01250ea60dc8696869f0b0c1a7425785760ea2094c25702511ae60b280a48d6f092c03b42e3837e0cd209fc183027d0a261938329048e076c0ec833b05110b86171831f05c11ad60a780e48d6706c40d7813889030edc24046b1826e108a357c38b054209ba356c33707760d42218c43107810e661cc83c48b6f07ac0f781f1051616da10ac6a70429185e0dc81f50c2d10c61fa843107f1024e049831701a51aae141828506551aa60a786868d4f07b412381ee8d4b00440ec434785e2088a0fcc1f901d217dc1a3846188c21092351c20103d9178600380050bc1180e00986028d430ccc197839b02c60e8234fc1fd03b91a7600785b48d370bf41f4469988ce11e41b4449583fe0ce41aa412d892a04b20afc15f02ae038a0bbc11102ed041610481ea820304040d78104806700cc01682b904aa0caa34bc1b70afd1a5615f82b703d91a4e18f8327047116de12d85b7038d0dce0cf831507560fe21b8c1ef06e20dcc1ad866a8ba3174432283808d230aec1df468f82960392346c24906f5085610a81ec87d70bcc1f5437582b6038a1b6c36d06ea1a2e090838088130c2c204445b88b60f8a344c2fb01891a1e08a80e48d0b0c641fb468382ca0252330c2c50cc1180607980e088130ae42f74237833a0c6c11b823901aa)) (q (ReplayFast.packedGroup 6 0x58c06083b107b1030603d834905020cec1c283cd07360aec1d0865d059e0994060834b002205840bf83d3084105fe1c783c7020205fc25a40518c3a07ec028417f820206ec26b84db09be12ac0bf82b304f10f361f283e7079a10821f3c0bf092611721a4c1b70ab101ee03d8345836e189428c407b837606e42c58385036e0d1419482b905760adc28c833b0cbe0e6c2f381d680cb019403d865b0356192a1a2c1b7037616041a28313037616640f583db03e208042cb84610a590d160dd834907ce1664046825506560ed41a24255848a1872046c33b0be60234355828503f6076c009861d020211141258254811b17cc0dd852d03ae07c40ff808c87cf06dc28c434982d2000423142558746126a046c4610b2d00660db858703e2162410182550b0610041db8523011a129423f80190691011625a804509b10e8e0dd853b0a5a01ac2a5408d811a12141d142e585ca032a161c0370856100c246404b80da012a12bc25702ba0b0c0f642ed85da116a1cec38507ce0e7228cc1bb0b0110c61898062866703fc198844d088e0ccc0f143ad81760eb218ec0ff0639107e147808e863b0a8409442eb802608740ec40ad85d60ac418e841f015906960d28430886b009c04a416182c202a2034c04300d1052612880748083010435a8149019a18a206cc43501b1145e24780e087ff00dc1ff439583fa1b0a01cc10b00710e4e28b83930a3a0e5c2904393872a0e4c28f45178a3614641c88516881b0c9415e860908b100e62df840d00710dd60fe85ba81a3101c068831b03dd05960b28374892303940a9867903560542243c3790192131a1bfc0e90be10c0610f81d884a71a8c0fe80a283230644180411b84a61a340f540ff86fe046c37480fe86ff03fc19d80010d62158a08dc11b07f503fe07f855886a30dfc1a840d9826e036216ec29901350a1e186828705ba0bc42204149821a0524243447d829e026a23dc293057e1012216c0110d46080414483f503d50a26144861c81b303a406c409d856602721f5c03708590c3e198830e83870cdc0e1403b80760faa235c07d08f5082e10585ae817f0a0405f424780fa1242105c3390415064e0c986588423091c1084409861a102222ac3370ddd0f3e11781ea831306241e743578716115215fc2f106ad0a1e15f846a831b0eec1c1833707360634377402984aa00a41434297800e11f2019c033005d01de14b832a80670cac15e807700ea04940194613807a11ba234c2d50c59066618a8198876b0bc41da42e9837611a216ec2f1061a0b7213cc2e904f11846137814d85ae0caa0a4c14d029206ca0f2c00f03c9183e00383f503d917c61bc81f104a6134433f45e787ca088a2dfc03b01f111f60ff85be80cb018c368806487d7042c30d847d06d10f3e1e783ea8733004c1cc45e588020efc13d81dc8b6706ec2d94405850210120c1c1b90659057e0c186cb089e057a137c26f04da178614e827d0655057e0af81b288171acc20545db83f60caa2dfc33903da07ac10585af86720fd222ec33b05020e1c0eb845d03b903160c380c4858308ac160405984960162242c4150909121e045844f03650c46088868e8227044c188819f01c90a6e04a829b0151115600382a1083309bc1f1c26b03de1a9c18682ef0d2a0caa06ac0d5017109e61f1845504f1102e0c1841886af0c34122832a85870b0c1e0435386ae1bac1a943f586260e221d5c33900221af412c85f3020a0adc17b831304160caa08fc1ff054207b202cc059023d01ce092807286df01ac20541a180c216b4034414b8d1e052c0d08094832f02d40cb80b686670a2c32881c6815b05fc05641298662121c13740bb83de1a9c2ed40ad815a02ea04ec2eb0139045e10081ea817f0cec1c38634812709f42eb85bf064e0c9418f81bd03ce0eac30181df0c6a16bc002801106660e341c582ad0cee08d40498129022e155c2db8323017e05e2094c32703ce0c7c19282ad0cee08d42f0812900f60dbc0d583f48bc301840668556812702ac3108687022a01ec0498060875709f42df85d703ce0c9c192831f065e0cc419c826d00fe0ab433b82350d0e04541d583108baf07640eb80070b8f0cc413645bf84ce09a4198862e82cf0ce42e3849502ce183c30c45af83be16bc0eb45bd865e17c20cbc19701a916de2f0848888d70bdc0c7c24d0655012e007803f0bca063c0254431874e0aec18a843107850d8e1bc862306c611ac23945b5865e1842230c0e908c217da2d6c24b08450e961d2864c892f04dc2b74493849a088a160c2270655056e04b809b0582056a248c0cd012d123e07580ef0365082e122820b03b5122e18981db048a0e221cfc26b0cca09ba1ccc33903b6087430a434b873e09aa187c2ef06560c3c18683b3075a07a40ae834b0731121e0f7830d0d4e09ac36686be88bf003c22f447b819a17f423bc09702b7056c0544475871a099a22ec00703a609b222bc1650bf1114616080a2889f038c08e80e4889303ac08680e084230ae41084423824a01ea180c30107d909fe13f8404814f056c053441982ae175a053c2bd014d0c3e177830f0655104e124836b0cc5102617882de880b0e1c136440185860efa14cc299015202521dcc387050209aa1dac30b06550e7e1cf81dc8763060c09c439f83be102413643898c2607721a7c2030c8a) (q (ReplayFast.packedGroup 6 0xa7c03f8065015901ce00c81610546115a027c3490032058414982a301aa178422b804f04e6092c08b404f80320354002828104fa0fa402780730181021e002853507c214cc34880870a5d03062b185670a6e149c2a183e10181035603a816101aa07fc00c829d052607ec19580bf0802013c0618073020f02fc2af85650a6e149c2a18563076e058a05fc33b070e107417e82f3017d0356027801902c2030c0398075011a035407781d7020e11ec0f5410780ea058400c804f018601cc06a80ef03ae085c073810702ce0ddc0e2410b82020e4a083c07502c2006402780c300e6035407781d7053a0a4c348805106560bf4081c13b02020e4c2b140ef80320a8c22b808d000a0cc419d833903aa07ac13686910d8e03ac124803881d7006c06e856301d613e41af850a81d70e44282833d09dd03762d083e10b39006e2598511094e13d4286801b067a14ba06ac08d03ba0764198817d03d6091422c40c380220804069861f011a076422c833102f9030603584a6816306e42c88593041e1004061404f8032013c150816080eb06e400c82a10ab50196009833b050218e403d818f03b9013e00c8075009e01940388160815b06e42c980050b2a16441f080b1065609f406080ad04b2100417980c3810e1632058c21d041a105c04e40ad84fa171c03d407185260a8c14e820101820cac038845704e5019603a804f003206dc1d485890a920a8c2b480ef0ce203cc07581450786101c2ba85830ba2032426384c9097e0de419e80dd0b0a13041088370809f00640db81b90a5614a4056829d00ca00a402740ad853a019405840758032005c03a8161015a0d24058c0b10183004c13e8300816307ac00985eb05260a74195821d0c82092c05880f508ce06a408c40b1835e048c06140ad803201d40b08017036e00a42ac804f853a0a4c0fd832b0bc2087c03d833101fe09b417a804f0246182c07a409d837216342c981b70afe00142ca86910b220f841db85110d8e0fa417c82fd0bad021e1db851080eb06e403a855a80f709f4301407580320a741a4806583fe0e6201cc3810d16049c0704005800a00660dd855c800b058403d828b05260a8c14e82a1000a00e400c832a80ab1904195403b8076142c279834109a500ee01d84cd067a134201dc343067e13c200cc227036e07ac32082050b1215a40a28018807306d4002835b071a058419a80ff05420a8c14981b705160c9c167864304de0be42c4856907aa0f741f78169074900160db800502c20a8c2b482a10b1201ec31b8586800b0e3400282cf064e0584150829d05460a4c03d83c7000209f4137865d0012001c07f8297011a077c301861f0d220dec0f3821705fa0bfc03286d700ea101c01c803b013a021c25080550989021e0438055094a0e44253409d8aa2151c0a18544810f13241c884ca8077168c29f85310a9e042c1b74039898613f428084fb097213fc2578503093e0c1c15a83910302090c176400582c20a8414e82a3052601ec1958087065e02b41308263013a07ec30e8225088a092412285b503b6001400980b10072065c34481a7030e035201cc543007615e401c859a807700ec2b040b18a8a15b401d856a813b021c0b08293053a0cac15082a3036e0272056c087065e0584149829d06560a8415181b700a202762b481b70b12058403d828b028a02741028019803214a204ec16100f607ac12485b50d220692043c161010e0dcc14e82a101820fe2043c07b071a058414e82a10346098416c82c705260cac151828b010e0f5c04e860d03f61a4417580ad027e02c40c283930af615bc2d28145026502c616c826100f605841518293053a0cac150869103f60bac056813f016207ec175861d023611142af81030b4615ec2b784870a9d040e1c98103020e048c07040d383f6095435240ad836206b408380d3015a0e4a069c1ad0362041c1be859d0b460de426e409d871a0f5c0b481b70aea16242b486cb013a06b40a9814502ee106c2a440ad82ae057a04ec1b70b0e0e341eb809d0326057a04ec1b70ad216240a8814509d2139c1cb84e0810f01ec1c68161053a0a840d182d905260cac15181b70c7e0fb40d381af035a034c0a880870c1a161c2c48569028a04dc270408780f605841508293078206240c88261047a0a8c1be81a503f617e40d5855f010e0cf4282850f098e13ac05684ba810f13dc25684ef098212dc272830902aa021c04e41ab899213b42898507097a13cc056c309015906960db85830b0a161c2ff858883470f7c0cc863280ef0a9403b419f83fe0ce41a8416380d61292046c00701fe077203dc1b7037201ec04681630afe0a040d183cb06b616f41d3819e8347058c0dc81b7084215fa0cfc1b902c6067c2c6808d036e15fc140865d0aee01ec18a858f07f206641bc81ab06fa05ac275419f82c606e404681b70afe01ec1c2860d05020c541e583d10b7a09d420282bb00fe0ab20bfc1ff08b9058e03d808d05420c540db816307f218942ac416380f6067c060c1a301c9023603d834506e606ec2cc81b70a320cec0dc858b062a0e140da83350796030414186ab04aa0232060c33b062a187c2de86a105760e9c0d283c305560a5c14c407b8692030403d833b0502004c301863903ba087415c832b053a05860dc855a818301ec1c2834906760a041e683a10736) (ReplayFast.packedGroup 6 0x38c0cd815103620462022c1fb03d900e600980010032006c014801f054600c42ef831b00721a9c19540398032000400f801b005200c42ef869300be0382009c0010032007c00982c103de000400c801f00260a7402a4031854601fc00e4013803209f41938001003600a400f85cd01c2038c087807900620f6c0f78669000a19ac1b6801280630c9c00d85cd0002006401480e1021e01e4071827d003e024c1b582d505e61254334803103ce029c05f80ea8063000400c801f0036125433482f304fa07cc033807b0205006e027803903de006c2fd822b0062172a00dc01b0002006402786190d4607bc00f8045010a124408e80f5035200c422281188037000402786190032007c0f986c5003600ee13e803a808b000402786a30c3200e400c81f3027607bc330801f0d8a011403f8099003a08dc0188444808b125c09384e28063013c00c80010c321a8c03381ef007207ec00f81f30d8a09f4049807b05e6174c2d68071020214fc00080448053007c00885f3022e0804018833101fe092c01481d8808b011424d406781fe04a2029c1f3003e10041e28357071605740ef83b304fa02ea01dc38b075900e602781ec805309f42f084690c220e7c0f4401f84f607f404686cd03ad007623b809a80370d5c18e81de8027180c0834001837606e400d858b000202741a44001802606ec00d81b90b160d243518349003606ec2cb8001003a007c10f80e7002606ec033801b0a9606e42c5834903da07bc0f885cb00520894115831b0b32188c1bc84730946131c23c805306d1007e00d81bb0692087c29680130372162c03380e909a20de42cc81ed03de08ac2e5401d807600e2000c1bb003614b42cb806702920e8c00e806700360e8c03581f1037614ec29682170002039c00f406b803606ec00981b903da162a01dc013037606e400d858b048a0352009c1bb0372006c2c5834900ce013c009821d049e094424a843f0b2e14b41d1801d81d2126200dc3490112058400d824d03fe01d401d401b803605841a48067003a013c1508013043a093c1288495087e02b42a7853f0d2201aa056c33b05020142035c59d0a6201ac058401b803a013c00d403b8102042c12681cb03fa0534134401b871e05841a480050542004c00d824d049e1254348803b01b900760b08349011200740e581ec803b0204085826904d60b5c198805106561a0434f401b871e05841a482a10036004c193824d049e094406983e909ea1254253801d010d004e1a4807503fe004a00dc16105460a4c150834905ee072c2f083e9049e094424a843f0d22114400d408982c20d2404480ad049a07fc03a40ad80ce0d2408d8089080e0a8414e804f000a004c193824f05be125422e869107d200ec2a685790ad6037405640898692019c0f7808901920bc418685cb03d903261c582450d5e099c07f81cb0c1d02261a486190692046c044825303d9022609181ef00ce0d2408d81ed039a072c0e785cf04d2034406184010192158c2aa855f01120edc2b2408981121422064c1bb096212a409380c90afa1b9c1db857a824f15c42b583b70add048e033854282370a8c0f7807f054607b40e5828704d1019e0db80670ab103be03f815a80cf06e42ad8067013b03bc12281ff00261862033c55f01de091403a80670bf60582033c0ef0236049c03382f704f611140b0406781de091403a811b0372048c033823306420c3410980c3013a1642033c0ef0236091403a8123039e073411681fd0bde1114061826705fa0e2c1bd85e50a1a142c0338504824f0de42b04123848a0234134830d057e0e54119411b81de09140db81bb0372162c28c811b002607b2044c0890991046e0dd80ef0372162c1178599036e146410b820103fe14b42cb80e903e20d8a04ec1b9071e099c23a838b0b2a0f8404e40ef81de07bc0b0410b85e20bdc13440ef869205841ed861d00e9007600e84d481af00442ee40d5849a07a2061c281070e099a060c011001902c6251849d067a1292056c0c909950196032850c80eb01d40b0409d8d3602c203ac013039607340e782b9009e187c00c829d05420cac17e80bf0bca01bc2af807501d2021a03ac0e90a6101be26784d509a6019e1c885628027004c0e881d307ea07ac0b040138372019c00983db0ab5004e03381eb011a06ec0dc858b00de004c0ee8331067609b404e8295076901be0dc81bb0b16088c1a3817d04fe0e2c04e406780320c4c046804f00ce0bc40be827f071601bc15180738ac6155431b856480df19dc2e6823480cf0c4c1958293052a1a0410581dd06760272032c51506ce140a027c3490032013c1498160809f013c00c806f064e09f40b082a100ca01ec03383cf011a075c1ac817d05fa0e1c2b181670d2201c609d810a80cf0064037827d02c20a840ff80bf03e2039c145855f0aca158c06b848108490196027816100ca0ce4033807103e2157c29384610ac101c6032806f064e013c0b080ff0866108c00c833102fa0a8413e80ef03b101be00c804f02c20a74222861d06550196039804f00de019400882b9056e1032032c04f00e601bc00c80650bc20582032c0650032030c038406f80220834037802e80e306e400285950022013c00c80e701ae109c2d885dd02e215da032c04f00e60064304803f00ea01c403682b900ca0ab4189812e80cb)))) (q (q (ReplayFast.packedGroup 6 0x50407d8437081e1554147808f0b8a031c163805680cf159c022c0fb0876016c0354019803201142b28061828a155201cc1450072022202fc0990a71016e01b8536803302c4315801901be01260a0804480330334024803300320252024c043019a00740298056804f04540a985cd0d0e010c02f8449004e008e02d81510d2e08c40ce8022804f010c066805700c20124013824680bf173408a80430cf21244092860680bb031c20f4021804200c2023c271008d016e302806880af02e42ec80b480a7012416d832108d5014606680430646031405a401d863e0c94154801c805b00b40b281b2806303340a7847d0d060a6a015c5c901fe077434f8603062e176a00fc08d008601f421980cd003e00c43418109045a0b740a0814f01fa05a4011c023005500c6018823a809f0b1c06380c880930c2c16d83250551011e0bd8052807b07dc039844b03c6194c221403b89120054066803f064616dc0c3804902f206540304021829e1ad436c803b089e00840a580cd023100ee0a786d90042025201ac16d023900ce06686490bf900c632d80568057010c19180ce80470b6c17a80b2803f06840704011840e05ec009838304320eec0e183af069e04e40c5840b00ee063417780b68017002c33785570026004407f842c802300440df845f001a00d402186a30402004c008828903d60c4c00f823900a20cbc1d581130046051c08581af0d6e09cc04883fa801702b43378557037e1564005845f0a6e0d842af4025813614da011c1bf0022004c21680ff001a08040f682890036043c333401f857a0c9401940138026007c2ab40138046004c1518059048e03ac0f6401f804600ac055801f037e004c03f8059004a003406382a30772013c0f781ed072a111402f81cf007a00ec072809302de050416380ae8057008c015804f00260a8c31586c100fe02a402380448057008c03340258026016402d85de803f004c03f82a3037e025c01880ef0baa007a011c013054607b40f7807f00b206fc015800d004a008c070805f012d00ae00982a303da07bc03f805900b6017404b802b01c1019e009807f054601640f781ed042a08b41928695058a091c220404f80ce004a01dc09f0b4d004e009805906ae1774037400584ee00140f74017806e045a009c059069a158402c83650026005c1ca808d009e0f6c01d80cb020d013e009801700b219bc02785570102120c06b8491021215cc05180370a71013e0098017009e0272067c151019e02e200bc0170aa9032e040810100b100e601b8540802f004c1b2835d002e00e404ec11b0b4a04b42d4401780de02742c4859f002e1b4c299401780b202040f0801706c2032a04ec013023501be337855680271554337838d00b2004c1ca808d020a155a009c3650cde01bc1c680590d9203b42ab80430102193c16c865d0026027408182fb05f202dc0698175065e03c41a9406f8cde01bc2ab859f0b12016432e8271010207841bc842f03f2086c065406f810a02fc20a8169028a01642ab80810c9e0b6416685e280770e540378103067207fc01d411d87e20e9208dc145008b01142b3405980b2150a08bc3fb028219b2087c1650bf1042e0d9810f0a2d010603e80408207040c1df410581020412080c3870202106404ec2930139041e0b3819f0c4e06c41e041058c220b441374103878218f407880e282030204168827e81d70b14235408d84521872032c28f00ca023423840dd8a7a1a7429740a1801e01b405040db807a155a06ac0430181032e2c9853303ca1502046c1f10119027614e809c8053032c06d4013805218ec00940d387aa06641ee40cb8852111c22981c9038e096c065825c81a3149c068855a81970c0c17382af0482032a060c1bd018101562ad855900aa149a046c271011903460df85e8819305a42f140c381ce000205fc14500e102ee0a2804480df01bc0274067871a019a058c10d0be902b6079860102420824082833708260d52053c12b0109028e0b6808880730e1c01c409d8656080c0094001800210e204dc00107fd026600083ea811300042d5408780020f22042c00108d901ee00085c080f300042f6407580020cb2039c00108c901c600085b880df07fc19c828102fe0f6c20481d680a300443518201091607aa027c04f00a101ae00083fc8027004c0f64067854619f403f83e280cb1b740c140598002056202ac011040207b414482a50711014e0c6813908a9014606181f3072a0afc0f7404f85420a74149833b050202fc028832a808b00043394013802607aa01dc34f06a100e619b82e2805f053c06f4029859e09fa00fc2a300fe09a200dc6b9005d006619080a880270a4c222400586320fca000c1b70ab2058400c80050542011400c800507160a84000801f002603fc357830f04d5004e00c800506ae0a8408f8001003e077c0ed8053007500160008019003600a400f8013009e01542f0800503ae07fc2b0852706fe157a002c0010032007c02780550bc20a741958013000a09dc01c801b00520cc407f833b067209bc2b183bf06f60bcc043806f01d2166c06e806480ab00e430e404f83de00e60008019009e07cc01c8072809f013c000801901260bcc193801f05aa09f400d80290072028c00981e703ae0cec19c83bf06f603ac02c80e0809f000400c801f088a006c01c801301c2) (ReplayFast.packedGroup 5 0x420180e701d2038c070858302120444086835301f2095c1de80db00fa0542006c009001e003400dc00101d2157a007c1e10136149401f80d0801b00140048019037e19bc2ab8043001a003c2aa8565010a051414882e9017e1054027808e8033002400c829701fe10b4042842b0abe17dc29340198866009200bc0db0591002600b80090cde1b9200bc55b0012000c00283c7002e19bc00c828f00ea16cc238844d08a6029412f82b1047e0c1417240198aae01f42a940178012019433786e0802b030c2e6400980121572008c08b078e02c40bd83bb066e007c0d9839d04e204c401440098012156a007c0b100860334315831102ea06cc05980bd00290026002800900de022c021801101aa112400b806d001e009c0d68173017a012c02080b705a60884194824d0035005e00880d5002e00cc06186d8802f1804084806a802300942198017002200ca00bc433008d00460668020801301bc00481410186038a004c565051a01c403d82c702d2104419185e300ba1552002c0050ab9001e0b6802c800b00c42b38011005e0d340028375011a0c5c195829701fe07840018007001205b402a855f002e036401582850ac50016002802305c2155c09e801880471b7c2b080230ac900be01780318022000c2ac402f8ab6184c00880650dc20042016c085080603dc0848079010601c2013c48f0059008e148803480431ad436c8683021a03d200fc08b016205ec0c681b2803b10f42ac40118aba004400e40198aca15842b3816b0595004600c8043069a007c045831707ee008400585610a4e156409a856300221b4c2af40218866005e2b380170a6d004619b8010803f00641a6800b037e15942b0856702da007c05f80870aaa0b1c01d401f8ace002c2198537006e19b400f8060803300642ad401d81b611ba00cc06f0086006408a801d0182180401086a900661572010c019003a04543008026803b006400e86a90aba1a1c08a8153004210cc0218567006602c402b40218d0e0504033401d803204540a986870086007401140198aba00640178021006200ce2aa855f0d761562018c43300b619d2010c08b00860334018814f0db2008423e848f086a0a9c03182330cee091416d804d00a100be0178019006615542b3828f0176167c30b8588806710cc0178567008a0504019810901c900ce02f816d007100be00e8043019a012401985fd01c610d4218401d819a010c00e80530646014405a80bd0d9605e200cc01902f601a430080f3005e0424050806a80d30064034810900e6011e293855903ee110c02386d480e710cc035c0990a6d01a601880b102f6010c072856700af)) (q (ReplayFast.packedGroup 2 0x704002800701fe170a003c00103820d7419a8013013600240038594801301d40e0803d066607d406e400580020e1c0e083370b85000e2ac8001070e070419d85c280031574001800500120064000800b026a158c293801d0022006a001c0190ab100062ae80090016002400c834d001a03fc0018529010a) (q (ReplayFast.packedGroup 1 0xc00380010026156c0008387007a02140e082c30a4e1a7429b40078002004c2ad80750ab20004140865d002d0016040806e800700540018001070e) (ReplayFast.packedGroup 0 0x2c80a70ac6000c00280008007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12174 : (runProg 5 (evenMask 217) (s12174,get4 s12174 0) p12174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h21 h37 h50 h51 h57 h67 h74 h82 h83 h85 h89 h101 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6201 u10 10) u37 37) u74 74) u101 101)
  have u80 := (R (R (R (R Z6202 u10 10) u37 37) u74 74) u101 101)
  have u64 := (R (R (R (R Z6203 u10 10) u37 37) u74 74) u101 101)
  have u128 := (R (R (R (R Z6204 u10 10) u37 37) u74 74) u101 101)
  have u18 := (R (R (R (R (R Z7207 u10 10) u37 37) u74 74) u82 82) u101 101)
  have u25 := (R (R (R (R (R Z7240 u10 10) u37 37) u74 74) u89 89) u101 101)
  have u54 := (R (R (R (R (R Z7267 u10 10) u37 37) u74 74) u101 101) u118 118)
  have u17 := (R u49 (R u18 (R u1 Z840 1) 18) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u22 := (R u54 (R u21 (R u18 Z1102 18) 21) 54)
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have good : Claims4 f s12174 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1848,Z3327,(R u1 Z14 1)⟩,⟨(R u65 Z450 65),Z2170,Z3852,(R u65 Z450 65)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R u112 Z2390 112),Z4639,(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u32 Z1535 32),(R (R Z2892 u118 118) u128 128),(R (R Z7741 u37 37) u101 101),(R u32 Z1535 32)⟩⟩,⟨⟨Z181,(R (R Z1971 u101 101) u118 118),Z3467,Z181⟩,⟨(R (R Z612 u74 74) u80 80),Z2229,Z4023,(R (R Z612 u74 74) u80 80)⟩,⟨(R u96 Z1236 96),(R u112 Z2473 112),(R Z5506 u22 22),(R u96 Z1236 96)⟩,⟨(R u96 Z1606 96),Z2997,(R (R Z7807 u37 37) u101 101),(R u96 Z1606 96)⟩⟩,⟨⟨(R u65 Z225 65),(R u48 Z2041 48),Z3620,(R u65 Z225 65)⟩,⟨(R (R Z719 u74 74) u80 80),(R u112 Z2281 112),Z4215,(R (R Z719 u74 74) u80 80)⟩,⟨Z1360,Z2647,(R (R Z7014 u37 37) u101 101),Z1360⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z3101 u128 128),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨(R Z347 u67 67),Z2110,Z3764,(R Z347 u67 67)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R Z2346 u101 101),Z4423,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u96 Z1451 96),(R u54 (R (R (R Z2756 u22 22) u50 50) u53 53) 54),(R (R (R (R Z7268 u10 10) u37 37) u74 74) u101 101),(R u96 Z1451 96)⟩,⟨Z1765,(R u54 Z3163 54),Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1854,Z3373,(R u65 Z28 65)⟩,⟨Z519,(R Z2185 u74 74),Z3861,Z519⟩,⟨Z1148,(R u48 Z2411 48),Z4683,Z1148⟩,⟨(R u96 Z1549 96),(R u113 Z2930 113),(R (R Z7746 u37 37) u101 101),(R u96 Z1549 96)⟩⟩,⟨⟨Z186,Z2010,Z3495,Z186⟩,⟨(R (R Z617 u74 74) u80 80),Z2236,Z4055,(R (R Z617 u74 74) u80 80)⟩,⟨(R u96 Z1247 96),(R u112 Z2481 112),(R (R Z6840 u37 37) u101 101),(R u96 Z1247 96)⟩,⟨(R u96 Z1644 96),Z3035,(R (R Z7817 u37 37) u101 101),(R u96 Z1644 96)⟩⟩,⟨⟨Z284,(R u112 Z2064 112),Z3641,Z284⟩,⟨Z735,Z2307,Z4243,Z735⟩,⟨(R u83 Z1395 83),(R (R Z2652 u50 50) u51 51),(R (R Z7129 u37 37) u101 101),(R u83 Z1395 83)⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z3131 u53 53) u57 57),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩⟩,⟨⟨(R Z352 u67 67),Z2131,Z3771,(R Z352 u67 67)⟩,⟨(R u18 Z1005 18),(R u48 Z2360 48),Z4507,(R u18 Z1005 18)⟩,⟨Z1466,(R (R Z2810 u51 51) u53 53),(R (R Z7354 u37 37) u101 101),Z1466⟩,⟨(R Z1812 u115 115),(R (R Z3205 u118 118) u128 128),(R Z1812 u115 115),(R Z1812 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1865,Z3427,(R u65 Z65 65)⟩,⟨Z548,Z2205,Z3874,Z548⟩,⟨(R u83 Z1191 83),(R u112 Z2431 112),Z4723,(R u83 Z1191 83)⟩,⟨(R u96 Z1561 96),Z2958,(R (R Z7773 u37 37) u101 101),(R u96 Z1561 96)⟩⟩,⟨⟨(R Z190 u67 67),Z2023,Z3524,(R Z190 u67 67)⟩,⟨Z660,(R u48 Z2253 48),Z4111,Z660⟩,⟨Z1307,(R u113 Z2508 113),(R (R Z6860 u37 37) u101 101),Z1307⟩,⟨(R u96 Z1652 96),(R Z3049 u115 115),(R u96 Z1652 96),(R u96 Z1652 96)⟩⟩,⟨⟨Z299,(R u112 Z2071 112),Z3703,Z299⟩,⟨(R Z772 u80 80),Z2328,Z4299,(R Z772 u80 80)⟩,⟨(R Z1409 u89 89),(R Z2675 u115 115),(R (R Z7150 u37 37) u101 101),(R Z1409 u89 89)⟩,⟨Z1755,Z3145,Z1755,Z1755⟩⟩,⟨⟨Z392,Z2136,Z3794,Z392⟩,⟨(R u83 Z1024 83),(R u112 Z2376 112),Z4575,(R u83 Z1024 83)⟩,⟨(R u21 Z1486 21),(R Z2836 u115 115),(R (R Z7375 u37 37) u101 101),(R u21 Z1486 21)⟩,⟨Z1818,Z3222,Z1818,Z1818⟩⟩⟩,⟨⟨⟨Z158,(R u54 Z1941 54),Z3439,Z158⟩,⟨(R Z562 u67 67),Z2224,Z3987,(R Z562 u67 67)⟩,⟨(R Z1198 u85 85),(R u112 Z2435 112),(R Z5440 u22 22),(R Z1198 u85 85)⟩,⟨(R u96 Z1602 96),Z2986,(R (R Z7799 u37 37) u101 101),(R u96 Z1602 96)⟩⟩,⟨⟨(R u1 Z205 1),(R Z2027 u101 101),Z3559,(R u1 Z205 1)⟩,⟨Z670,(R u112 Z2273 112),Z4159,Z670⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R u113 Z2551 113),(R (R Z6924 u37 37) u101 101),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z3075 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨Z336,Z2083,Z3756,Z336⟩,⟨(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50),Z2340,(R Z4335 u22 22),(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1444 96),(R Z2679 u115 115),(R (R (R (R Z7249 u10 10) u37 37) u74 74) u101 101),(R u96 Z1444 96)⟩,⟨Z1760,Z3154,Z1760,Z1760⟩⟩,⟨⟨(R Z404 u80 80),(R Z2159 u10 10),Z3821,(R Z404 u80 80)⟩,⟨(R (R (R u21 (R Z1065 u17 17) 21) u22 22) u53 53),(R u112 Z2386 112),Z4611,(R (R (R u21 (R Z1065 u17 17) 21) u22 22) u53 53)⟩,⟨(R (R Z1514 u85 85) u89 89),(R u54 Z2841 54),(R (R Z7462 u37 37) u101 101),(R (R Z1514 u85 85) u89 89)⟩,⟨Z1834,(R Z3262 u128 128),Z1834,Z1834⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z1850,Z3328,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R (R Z455 u74 74) u89 89),Z2176,Z3854,(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z1145 u85 85) u118 118),(R u48 Z2402 48),Z4643,(R (R Z1145 u85 85) u118 118)⟩,⟨(R u96 Z1546 96),(R u113 Z2921 113),(R (R Z7742 u37 37) u101 101),(R u96 Z1546 96)⟩⟩,⟨⟨Z182,(R (R Z1974 u101 101) u118 118),Z3488,Z182⟩,⟨(R (R Z613 u74 74) u80 80),Z2230,Z4035,(R (R Z613 u74 74) u80 80)⟩,⟨(R u96 Z1238 96),(R u112 Z2474 112),Z5746,(R u96 Z1238 96)⟩,⟨(R u96 Z1607 96),(R (R Z3023 u51 51) u57 57),(R (R Z7812 u37 37) u101 101),(R u96 Z1607 96)⟩⟩,⟨⟨(R u65 Z231 65),(R u48 Z2050 48),Z3632,(R u65 Z231 65)⟩,⟨(R (R Z720 u74 74) u80 80),(R u112 Z2285 112),Z4223,(R (R Z720 u74 74) u80 80)⟩,⟨(R u25 Z1372 25),Z2648,(R (R (R (R Z7045 u10 10) u37 37) u74 74) u101 101),(R u25 Z1372 25)⟩,⟨Z1723,(R Z3103 u128 128),Z1723,Z1723⟩⟩,⟨⟨(R Z348 u67 67),Z2113,Z3765,(R Z348 u67 67)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R Z2347 u101 101),Z4459,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u96 Z1452 96),(R u54 (R (R (R Z2757 u22 22) u50 50) u53 53) 54),(R (R (R (R Z7269 u10 10) u37 37) u74 74) u101 101),(R u96 Z1452 96)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z3181 u64 64),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1856,Z3378,(R u65 Z32 65)⟩,⟨(R (R Z534 u3 3) u9 9),Z2189,Z3866,(R (R Z534 u3 3) u9 9)⟩,⟨(R u21 Z1164 21),(R u112 Z2428 112),Z4711,(R u21 Z1164 21)⟩,⟨(R u96 Z1557 96),(R u113 Z2933 113),(R (R Z7769 u37 37) u101 101),(R u96 Z1557 96)⟩⟩,⟨⟨Z187,Z2020,Z3496,Z187⟩,⟨Z618,Z2238,(R Z4063 u22 22),Z618⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z6848 u37 37) u101 101),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u96 Z1645 96),Z3044,(R u96 Z1645 96),(R u96 Z1645 96)⟩⟩,⟨⟨Z295,(R u112 Z2065 112),Z3644,Z295⟩,⟨(R Z748 u16 16),Z2314,Z4247,(R Z748 u16 16)⟩,⟨(R u83 Z1403 83),Z2668,(R (R Z7145 u37 37) u101 101),(R u83 Z1403 83)⟩,⟨Z1749,Z3133,Z1749,Z1749⟩⟩,⟨⟨Z354,Z2133,Z3773,Z354⟩,⟨(R u83 Z1021 83),(R u48 Z2361 48),Z4539,(R u83 Z1021 83)⟩,⟨(R u25 (R u21 Z1483 21) 25),Z2823,(R (R Z7371 u37 37) u101 101),(R u25 (R u21 Z1483 21) 25)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z3208 u118 118) u128 128),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1869,Z3428,(R u65 Z68 65)⟩,⟨Z557,Z2217,Z3875,Z557⟩,⟨(R u83 Z1192 83),(R u112 Z2432 112),Z4727,(R u83 Z1192 83)⟩,⟨(R u96 Z1599 96),Z2959,(R (R Z7774 u37 37) u101 101),(R u96 Z1599 96)⟩⟩,⟨⟨(R Z191 u67 67),(R Z2024 u101 101),Z3525,(R Z191 u67 67)⟩,⟨Z665,(R u48 Z2255 48),Z4115,Z665⟩,⟨(R u25 (R u18 Z1309 18) 25),(R u113 Z2515 113),(R (R Z6861 u37 37) u101 101),(R u25 (R u18 Z1309 18) 25)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z3051 u115 115),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩,⟨⟨Z308,(R u112 Z2073 112),Z3704,Z308⟩,⟨(R Z773 u80 80),Z2331,Z4303,(R Z773 u80 80)⟩,⟨(R u32 Z1419 32),(R Z2676 u115 115),(R (R Z7178 u10 10) u74 74),(R u32 Z1419 32)⟩,⟨Z1756,Z3151,Z1756,Z1756⟩⟩,⟨⟨(R Z400 u80 80),Z2138,Z3795,(R Z400 u80 80)⟩,⟨(R u83 Z1025 83),(R u112 Z2377 112),Z4579,(R u83 Z1025 83)⟩,⟨Z1502,(R Z2838 u115 115),(R (R Z7376 u37 37) u101 101),Z1502⟩,⟨Z1819,(R Z3258 u128 128),Z1819,Z1819⟩⟩⟩,⟨⟨⟨Z159,(R u54 Z1943 54),Z3443,Z159⟩,⟨(R Z564 u67 67),Z2225,(R Z3991 u22 22),(R Z564 u67 67)⟩,⟨(R u96 Z1229 96),(R u112 Z2436 112),(R Z5441 u22 22),(R u96 Z1229 96)⟩,⟨(R u96 Z1603 96),Z2993,(R (R Z7804 u37 37) u101 101),(R u96 Z1603 96)⟩⟩,⟨⟨(R u21 (R u1 Z206 1) 21),(R Z2029 u101 101),Z3560,(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R Z694 u10 10) u16 16),(R u112 Z2274 112),Z4175,(R (R Z694 u10 10) u16 16)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R u113 Z2556 113),(R (R Z7009 u37 37) u101 101),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3080,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨Z341,(R (R Z2107 u9 9) u57 57),Z3758,Z341⟩,⟨(R (R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22) u50 50),(R Z2342 u101 101),(R Z4343 u22 22),(R (R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨(R u96 Z1445 96),(R u113 Z2718 113),(R (R (R (R Z7257 u10 10) u37 37) u74 74) u101 101),(R u96 Z1445 96)⟩,⟨Z1761,Z3155,Z1761,Z1761⟩⟩,⟨⟨(R Z405 u80 80),Z2164,Z3823,(R Z405 u80 80)⟩,⟨(R (R (R u21 (R Z1067 u17 17) 21) u22 22) u53 53),(R u112 Z2387 112),Z4623,(R (R (R u21 (R Z1067 u17 17) 21) u22 22) u53 53)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z2887 u118 118) u128 128),(R (R Z7465 u37 37) u101 101),(R (R Z1517 u85 85) u89 89)⟩,⟨Z1845,Z3322,Z1845,Z1845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1851,Z3339,(R u65 Z20 65)⟩,⟨Z512,Z2179,Z3857,Z512⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R u48 Z2403 48),Z4659,(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u96 Z1547 96),(R u113 Z2924 113),(R (R Z7744 u37 37) u101 101),(R u96 Z1547 96)⟩⟩,⟨⟨Z183,Z1977,Z3489,Z183⟩,⟨(R (R Z614 u74 74) u80 80),Z2232,Z4039,(R (R Z614 u74 74) u80 80)⟩,⟨(R u96 Z1244 96),(R u112 Z2477 112),(R (R Z6723 u37 37) u101 101),(R u96 Z1244 96)⟩,⟨(R u96 Z1608 96),(R (R Z3025 u51 51) u57 57),(R (R Z7815 u37 37) u101 101),(R u96 Z1608 96)⟩⟩,⟨⟨Z262,(R u112 Z2058 112),Z3635,Z262⟩,⟨(R (R Z723 u74 74) u80 80),(R u112 Z2286 112),Z4227,(R (R Z723 u74 74) u80 80)⟩,⟨(R u25 Z1376 25),(R (R Z2649 u50 50) u51 51),(R (R Z7060 u37 37) u101 101),(R u25 Z1376 25)⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z3104 u128 128),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩⟩,⟨⟨(R Z349 u67 67),Z2122,Z3767,(R Z349 u67 67)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R u48 Z2349 48),Z4475,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u96 Z1456 96),Z2787,(R (R (R (R Z7270 u10 10) u37 37) u74 74) u101 101),(R u96 Z1456 96)⟩,⟨(R (R Z1791 u3 3) u51 51),Z3190,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z1857,Z3388,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R (R Z536 u3 3) u9 9),Z2203,Z3868,(R (R Z536 u3 3) u9 9)⟩,⟨(R u83 Z1180 83),(R u112 Z2429 112),Z4715,(R u83 Z1180 83)⟩,⟨(R u96 Z1558 96),(R u113 Z2936 113),(R (R Z7770 u37 37) u101 101),(R u96 Z1558 96)⟩⟩,⟨⟨(R Z188 u67 67),Z2021,Z3521,(R Z188 u67 67)⟩,⟨Z621,Z2240,Z4083,Z621⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z6856 u37 37) u101 101),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u96 Z1648 96),(R Z3046 u115 115),(R u96 Z1648 96),(R u96 Z1648 96)⟩⟩,⟨⟨Z296,(R u112 Z2067 112),Z3649,Z296⟩,⟨Z761,(R Z2319 u37 37),Z4275,Z761⟩,⟨(R u83 Z1404 83),Z2673,(R (R Z7146 u37 37) u101 101),(R u83 Z1404 83)⟩,⟨Z1750,Z3139,Z1750,Z1750⟩⟩,⟨⟨Z380,Z2134,Z3774,Z380⟩,⟨(R u83 Z1022 83),(R u48 Z2364 48),Z4543,(R u83 Z1022 83)⟩,⟨(R u25 (R u21 Z1484 21) 25),(R Z2834 u115 115),(R (R Z7373 u37 37) u101 101),(R u25 (R u21 Z1484 21) 25)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z3210 u118 118) u128 128),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z1870,Z3430,(R (R Z87 u74 74) u82 82)⟩,⟨(R Z559 u67 67),Z2218,Z3876,(R Z559 u67 67)⟩,⟨(R u83 Z1193 83),(R u112 Z2433 112),Z4731,(R u83 Z1193 83)⟩,⟨(R u96 Z1600 96),Z2962,(R (R Z7775 u37 37) u101 101),(R u96 Z1600 96)⟩⟩,⟨⟨Z194,(R Z2025 u101 101),Z3553,Z194⟩,⟨Z666,(R u48 Z2261 48),(R Z4131 u22 22),Z666⟩,⟨(R u25 (R u18 Z1312 18) 25),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R Z6862 u37 37) u101 101),(R u25 (R u18 Z1312 18) 25)⟩,⟨Z1659,Z3052,Z1659,Z1659⟩⟩,⟨⟨Z309,(R u112 Z2074 112),Z3710,Z309⟩,⟨(R Z775 u80 80),Z2333,Z4307,(R Z775 u80 80)⟩,⟨(R u32 Z1432 32),(R Z2677 u115 115),(R (R (R (R Z7180 u10 10) u37 37) u74 74) u101 101),(R u32 Z1432 32)⟩,⟨Z1757,Z3152,Z1757,Z1757⟩⟩,⟨⟨(R Z401 u80 80),Z2141,Z3810,(R Z401 u80 80)⟩,⟨(R Z1041 u82 82),(R u112 Z2378 112),Z4583,(R Z1041 u82 82)⟩,⟨Z1508,(R Z2839 u115 115),(R (R Z7445 u37 37) u101 101),Z1508⟩,⟨Z1821,(R Z3260 u128 128),Z1821,Z1821⟩⟩⟩,⟨⟨⟨Z160,Z1963,Z3447,Z160⟩,⟨(R (R Z588 u10 10) u16 16),Z2226,Z4011,(R (R Z588 u10 10) u16 16)⟩,⟨(R u96 Z1232 96),(R (R u48 (R Z2471 u16 16) 48) u64 64),(R Z5491 u22 22),(R u96 Z1232 96)⟩,⟨(R u96 Z1604 96),Z2994,(R (R Z7805 u37 37) u101 101),(R u96 Z1604 96)⟩⟩,⟨⟨(R u21 (R u1 Z211 1) 21),Z2030,Z3561,(R u21 (R u1 Z211 1) 21)⟩,⟨Z705,(R u112 Z2275 112),Z4179,Z705⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z2645,(R (R Z7010 u37 37) u101 101),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3093,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨Z342,(R (R Z2108 u9 9) u57 57),Z3759,Z342⟩,⟨(R u83 Z967 83),(R Z2343 u101 101),(R Z4355 u22 22),(R u83 Z967 83)⟩,⟨(R u96 Z1446 96),(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R (R (R Z7265 u10 10) u37 37) u74 74) u101 101),(R u96 Z1446 96)⟩,⟨Z1762,Z3156,Z1762,Z1762⟩⟩,⟨⟨(R u65 Z443 65),Z2167,Z3825,(R u65 Z443 65)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R u112 Z2388 112),Z4631,(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z2888 u118 118) u128 128),(R (R Z7466 u37 37) u101 101),(R (R Z1518 u85 85) u89 89)⟩,⟨Z1846,Z3325,Z1846,Z1846⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1852,Z3352,(R u65 Z21 65)⟩,⟨Z518,(R Z2184 u74 74),Z3859,Z518⟩,⟨(R (R Z1147 u82 82) u118 118),(R u48 Z2405 48),Z4663,(R (R Z1147 u82 82) u118 118)⟩,⟨(R u96 Z1548 96),(R u113 Z2927 113),(R (R Z7745 u37 37) u101 101),(R u96 Z1548 96)⟩⟩,⟨⟨Z184,Z2009,Z3491,Z184⟩,⟨(R Z616 u80 80),Z2234,Z4043,(R Z616 u80 80)⟩,⟨(R u96 Z1245 96),(R u112 Z2478 112),(R (R (R (R Z6756 u10 10) u37 37) u74 74) u101 101),(R u96 Z1245 96)⟩,⟨(R u96 Z1643 96),Z3031,(R (R Z7816 u37 37) u101 101),(R u96 Z1643 96)⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),(R u112 Z2061 112),Z3639,(R (R Z270 u2 2) u22 22)⟩,⟨Z724,Z2295,Z4239,Z724⟩,⟨(R u83 Z1394 83),(R (R Z2651 u50 50) u51 51),(R (R Z7074 u37 37) u101 101),(R u83 Z1394 83)⟩,⟨(R (R Z1736 u2 2) u50 50),Z3105,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩⟩,⟨⟨(R Z351 u67 67),Z2130,Z3769,(R Z351 u67 67)⟩,⟨Z989,(R u48 Z2350 48),Z4487,Z989⟩,⟨(R u96 Z1457 96),Z2795,(R (R (R (R Z7271 u10 10) u37 37) u74 74) u101 101),(R u96 Z1457 96)⟩,⟨Z1796,Z3191,Z1796,Z1796⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1860,Z3424,(R u65 Z62 65)⟩,⟨(R (R Z538 u3 3) u9 9),Z2204,Z3869,(R (R Z538 u3 3) u9 9)⟩,⟨(R u83 Z1181 83),(R u112 Z2430 112),Z4719,(R u83 Z1181 83)⟩,⟨(R u96 Z1559 96),Z2946,(R (R Z7772 u37 37) u101 101),(R u96 Z1559 96)⟩⟩,⟨⟨(R Z189 u67 67),Z2022,Z3522,(R Z189 u67 67)⟩,⟨(R Z644 u9 9),(R u48 Z2247 48),Z4091,(R Z644 u9 9)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R u113 Z2507 113),(R (R Z6857 u37 37) u101 101),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u96 Z1649 96),(R Z3047 u115 115),(R u96 Z1649 96),(R u96 Z1649 96)⟩⟩,⟨⟨Z297,(R u112 Z2070 112),Z3697,Z297⟩,⟨Z764,Z2327,Z4287,Z764⟩,⟨(R u83 Z1406 83),Z2674,(R (R Z7149 u37 37) u101 101),(R u83 Z1406 83)⟩,⟨Z1751,Z3141,Z1751,Z1751⟩⟩,⟨⟨Z386,Z2135,Z3793,Z386⟩,⟨(R u83 Z1023 83),(R u112 Z2375 112),Z4563,(R u83 Z1023 83)⟩,⟨(R u25 Z1485 25),(R Z2835 u115 115),(R (R Z7374 u37 37) u101 101),(R u25 Z1485 25)⟩,⟨(R (R Z1817 u67 67) u115 115),Z3211,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩⟩⟩,⟨⟨⟨Z141,Z1924,Z3434,Z141⟩,⟨(R Z560 u67 67),Z2223,Z3881,(R Z560 u67 67)⟩,⟨Z1194,(R u112 Z2434 112),(R Z5436 u22 22),Z1194⟩,⟨(R u96 Z1601 96),Z2965,(R (R Z7797 u37 37) u101 101),(R u96 Z1601 96)⟩⟩,⟨⟨(R u21 (R u1 Z200 1) 21),(R Z2026 u101 101),Z3555,(R u21 (R u1 Z200 1) 21)⟩,⟨Z669,(R u112 Z2269 112),Z4151,Z669⟩,⟨(R u25 (R u18 Z1316 18) 25),(R u113 Z2550 113),(R (R (R (R Z6909 u10 10) u37 37) u74 74) u101 101),(R u25 (R u18 Z1316 18) 25)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3054,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R Z326 u3 3),(R u112 Z2076 112),Z3733,(R Z326 u3 3)⟩,⟨(R (R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22) u50 50),Z2334,(R Z4327 u22 22),(R (R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨(R u96 Z1440 96),(R Z2678 u115 115),(R (R (R (R Z7194 u10 10) u37 37) u74 74) u101 101),(R u96 Z1440 96)⟩,⟨Z1759,Z3153,Z1759,Z1759⟩⟩,⟨⟨(R Z403 u80 80),Z2144,Z3813,(R Z403 u80 80)⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u22 22) u53 53),(R u112 Z2385 112),Z4587,(R (R (R u21 (R Z1064 u17 17) 21) u22 22) u53 53)⟩,⟨(R (R Z1513 u85 85) u89 89),Z2840,(R (R Z7453 u37 37) u101 101),(R (R Z1513 u85 85) u89 89)⟩,⟨Z1822,(R Z3261 u128 128),Z1822,Z1822⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z1968,Z3458,(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z591 u10 10) u16 16),Z2228,Z4019,(R (R Z591 u10 10) u16 16)⟩,⟨(R u96 Z1235 96),(R u112 Z2472 112),(R Z5492 u22 22),(R u96 Z1235 96)⟩,⟨(R u96 Z1605 96),Z2996,(R (R Z7806 u37 37) u101 101),(R u96 Z1605 96)⟩⟩,⟨⟨(R u65 Z221 65),(R u48 Z2035 48),Z3613,(R u65 Z221 65)⟩,⟨Z707,(R u112 Z2279 112),Z4207,Z707⟩,⟨(R (R Z1359 u74 74) u82 82),Z2646,(R (R Z7013 u37 37) u101 101),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z3099 u128 128),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨Z346,(R (R Z2109 u9 9) u57 57),Z3760,Z346⟩,⟨(R (R u83 (R Z984 u81 81) 83) u115 115),(R Z2345 u101 101),(R Z4363 u22 22),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R u96 Z1450 96),(R u54 Z2748 54),(R (R (R (R Z7266 u10 10) u37 37) u74 74) u101 101),(R u96 Z1450 96)⟩,⟨Z1763,Z3157,Z1763,Z1763⟩⟩,⟨⟨(R u65 Z447 65),Z2168,Z3850,(R u65 Z447 65)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R u112 Z2389 112),Z4635,(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u32 Z1522 32),(R (R Z2890 u118 118) u128 128),(R (R Z7733 u37 37) u101 101),(R u32 Z1522 32)⟩,⟨Z1847,Z3326,Z1847,Z1847⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12174 ok12174)
