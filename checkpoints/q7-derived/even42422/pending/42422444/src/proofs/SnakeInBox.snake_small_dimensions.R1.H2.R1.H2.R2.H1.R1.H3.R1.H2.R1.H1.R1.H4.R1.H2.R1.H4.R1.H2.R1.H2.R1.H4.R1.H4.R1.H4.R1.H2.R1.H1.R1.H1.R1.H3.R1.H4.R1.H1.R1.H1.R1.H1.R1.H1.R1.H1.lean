import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36894 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3211639) (lf 909818389160575014) (lf 1335435)) (node (lf 1071961176664227982) (lf 1134986279391297552) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 999913480378728590) (lf 738678859104550926) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 2007157) (lf 882783596853936142) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 107212852936732) (lf 1126035154961088554) (lf 1187857)) (node (lf 1515577) (lf 900812289282998302) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 945847192018108454) (lf 1761367) (lf 1761367)) (node (lf 13946306041455445885018) (lf 7453223277486374420500) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 51129237069845) (lf 963864889196724268) (lf 1107996566926999622) (lf 51129237069845)) (node (lf 4228341791) (lf 8043618180232095678508) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 16778535034) (lf 6241869853) (lf 6241869853)) (node (lf 3473689) (lf 7453232287984164061210) (lf 3473689) (lf 3473689))) (node (node (lf 97318121824421) (lf 981894683016511560) (lf 97318121824421) (lf 97318121824421)) (node (lf 57730333745223) (lf 981886981804605498) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642313) (lf 9395814412) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211591) (lf 909817289648717860) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597722763) (lf 3416479) (lf 135251071254566) (lf 9597722763)) (node (lf 11879686313) (lf 1080947481909264408) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 1157562552718147598) (lf 14027448525) (lf 14027448525)) (node (lf 139104664461525) (lf 1071934784022134798) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 29139004497941) (lf 89620667678748) (lf 1044946171204288562) (lf 29139004497941)) (node (lf 12416622745) (lf 963869282075574302) (lf 12416622745) (lf 12416622745)) (node (lf 5973401673) (lf 141303216980010) (lf 5973401673) (lf 5973401673)) (node (lf 14020102025499227422780) (lf 1098959680723828756) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 52228882915343) (lf 981880387217866798) (lf 1099009158747635782) (lf 52228882915343)) (node (lf 1056831) (lf 8043618181331607306286) (lf 1056831) (lf 1056831)) (node (lf 6375989279) (lf 8781289767206029213708) (lf 6375989279) (lf 6375989279)) (node (lf 3490079) (lf 945840589646479386) (lf 3490079) (lf 3490079))) (node (node (lf 8560118009301034123428) (lf 963883580894396494) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1486246156383649867) (lf 9298276015816687157320) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1117020815994978472) (lf 9003056020057410568204) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3408207) (lf 107763145932836) (lf 3408207) (lf 3408207)))) (node (node (node (lf 95117487743115) (lf 774708755769425936) (lf 1071964470836232234) (lf 95117487743115)) (node (lf 64324987412517) (lf 1134992876326076444) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823505596499) (lf 1098959680723755028) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775308983) (lf 8560199055398266290190) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1491096) (lf 116561319460894) (lf 16778215474) (lf 1491096)) (node (lf 138001528610971) (lf 981901273039798302) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885001) (lf 1098986069003108385) (lf 16711885001) (lf 16711885001)) (node (lf 1056893) (lf 1044916484390305812) (lf 1056893) (lf 1056893))) (node (node (lf 1368227) (lf 1080962877555081268) (lf 9224471026222716846154) (lf 1368227)) (node (lf 1515697) (lf 819754096684089396) (lf 1515697) (lf 1515697)) (node (lf 663585) (lf 693631313126834188) (lf 663585) (lf 663585)) (node (lf 3260715) (lf 10335338522) (lf 3260715) (lf 3260715))) (node (node (lf 11068316686594672459788) (lf 1135024764781297750) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 51132458688581) (lf 1135020364251758670) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129856700463) (lf 6051225688587089690638) (lf 62129856700463) (lf 62129856700463)) (node (lf 3440987) (lf 115459727441956) (lf 3440987) (lf 3440987)))) (node (node (node (lf 3154255887) (lf 734172511369134104) (lf 1107996566926999594) (lf 3154255887)) (node (lf 1098981675319459988) (lf 9150422815860589019164) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 102762974726248130400632852) (lf 1157562553523453978) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775456441) (lf 9076870019049658892302) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 50029859676187) (lf 954870334661230632) (lf 9076743947946906239044) (lf 50029859676187)) (node (lf 8389107757) (lf 1080956278002286632) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066907) (lf 141303753916486) (lf 122610245066907) (lf 122610245066907)) (node (lf 3358983) (lf 9076870022348193775636) (lf 3358983) (lf 3358983))) (node (node (lf 3154452519) (lf 954865386523361338) (lf 135256305746036) (lf 3154452519)) (node (lf 125907840344261) (lf 9298276005921082507318) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 9395585036) (lf 1876131) (lf 1876131)) (node (lf 3506487) (lf 134150754304026) (lf 3506487) (lf 3506487))) (node (node (lf 61026049777679) (lf 756683904920043536) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523139655) (lf 141303619682337) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161131920359472) (lf 738668407570071566) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3342691) (lf 1044926379994726438) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 581647) (lf 3424633) (lf 8560199068592405823526) (lf 581647)) (node (lf 3288719377) (lf 756688302966554648) (lf 3288719377) (lf 3288719377)) (node (lf 1071978770998050958) (lf 88520215838734) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727329169461) (lf 1044913185855193102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10035389081661512728588) (lf 810737553593761820) (lf 13153894450) (lf 10035389081661512728588)) (node (lf 8120639543) (lf 810742494416699422) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151174) (lf 1157559255793827878) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139105067163867) (lf 7231871355800711905300) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 85837127663781805736280076) (lf 1135001675037114412) (lf 1071972167417741382) (lf 85837127663781805736280076)) (node (lf 8523341879) (lf 9150503889449974857772) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 1126035157578367094) (lf 8389369933) (lf 8389369933)) (node (lf 3277083) (lf 9224119719063502241818) (lf 3277083) (lf 3277083))) (node (node (lf 11879653543) (lf 1135017068199903304) (lf 11879653543) (lf 11879653543)) (node (lf 128107132035269) (lf 1135009369135480890) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361843598065704) (lf 1125976880844423180) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3457353) (lf 1098968476816850980) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13624270987) (lf 3539325) (lf 4698030122) (lf 13624270987)) (node (lf 16174686377) (lf 774704900767727644) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 88520618491924) (lf 14027432137) (lf 14027432137)) (node (lf 9298276040563618382004) (lf 882783596988366862) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1243039680132481045) (lf 95668450738206) (lf 1107996566926999602) (lf 1243039680132481045)) (node (lf 16711622809) (lf 900822184887795742) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 8657616946) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609606975676) (lf 81368558485524) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10551960982613844549658) (lf 1135002774548742190) (lf 115462277578826) (lf 10551960982613844549658)) (node (lf 401441) (lf 7600959373956556062766) (lf 401441) (lf 401441)) (node (lf 14967038159) (lf 6051198665889813790732) (lf 14967038159) (lf 14967038159)) (node (lf 3227941) (lf 1098962979258777626) (lf 3227941) (lf 3227941))) (node (node (lf 1342104577880981547) (lf 1135020366734786638) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 113813212455051) (lf 954875279644983372) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255299691) (lf 137448349712396) (lf 8255299691) (lf 8255299691)) (node (lf 3227987) (lf 945846087204782116) (lf 3227987) (lf 3227987)))) (node (node (node (lf 112711552835723) (lf 837759150552727568) (lf 111055641034794) (lf 112711552835723)) (node (lf 93091568025198314593222676) (lf 6862963500321660567580) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1089988771796639938) (lf 747686059164614682) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 136356019486902) (lf 9224281842053018107918) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1253401) (lf 131952334995486) (lf 1126035154961088562) (lf 1253401)) (node (lf 1126004373065261210) (lf 1135026961187029022) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1794139) (lf 111059332055110) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 1107966880113016852) (lf 2105593) (lf 2105593))) (node (node (lf 160532187643941) (lf 837769597188259894) (lf 137453047332946) (lf 160532187643941)) (node (lf 2105521) (lf 918833288486420532) (lf 2105521) (lf 2105521)) (node (lf 2105567) (lf 738667309400621068) (lf 2105567) (lf 2105567)) (node (lf 3506477) (lf 1125984577425817626) (lf 3506477) (lf 3506477))) (node (node (lf 103365905588388) (lf 1135039058432458864) (lf 103365905588388) (lf 103365905588388)) (node (lf 100344237589254090412032012) (lf 1080981566769725526) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503584176538449985582) (lf 7231817309306648477710) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3375457) (lf 127554355527716) (lf 3375457) (lf 3375457)))) (node (node (node (lf 3154370575) (lf 878296495538143256) (lf 1098993765584617514) (lf 3154370575)) (node (lf 65424767508531) (lf 9298077833243826683932) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311307530389) (lf 90168611094564) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905641107641) (lf 6051225691885624573972) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1270064576834289691) (lf 1116985077504344104) (lf 130855037943876) (lf 1270064576834289691)) (node (lf 12685107357) (lf 6862999537914772619308) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855819) (lf 17248632906) (lf 138003407855819) (lf 138003407855819)) (node (lf 3375377) (lf 738675004639838234) (lf 3375377) (lf 3375377))) (node (node (lf 100617059377319) (lf 981891933633462330) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026932878649893058) (lf 9150485882748046737466) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990851) (lf 909804095509250060) (lf 1990851) (lf 1990851)) (node (lf 3375425) (lf 9224443978236673507354) (lf 3375425) (lf 3375425))) (node (node (lf 97318524477583) (lf 837748699420672016) (lf 97318524477583) (lf 97318524477583)) (node (lf 61029271330887) (lf 747686058225090572) (lf 61029271330887) (lf 61029271330887)) (node (lf 132506789224625) (lf 8781388847497343172622) (lf 132506789224625) (lf 132506789224625)) (node (lf 3285391) (lf 91264163135526) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 13490135185) (lf 3539321) (lf 115459861659686) (lf 13490135185)) (node (lf 7583703085) (lf 837753097467183128) (lf 7583703085) (lf 7583703085)) (node (lf 7583965263) (lf 909815644944941070) (lf 7583965263) (lf 7583965263)) (node (lf 1675407238955171892) (lf 1107963581577904142) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 9731956877) (lf 918823944650850332) (lf 111055641034802) (lf 9731956877)) (node (lf 3825541145) (lf 963864884028997662) (lf 3825541145) (lf 3825541145)) (node (lf 14564384979) (lf 17247551530) (lf 14564384979) (lf 14564384979)) (node (lf 1135045111048782010) (lf 9002758786880050085908) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 103914386186381) (lf 837765199141748782) (lf 15570108486) (lf 103914386186381)) (node (lf 12819325111) (lf 927836089694666796) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 6124958620587021942796) (lf 6376087639) (lf 6376087639)) (node (lf 3440925) (lf 909811792090578970) (lf 3440925) (lf 3440925))) (node (node (lf 15637749927) (lf 954875282128011340) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 927851482857455688) (lf 15638012101) (lf 15638012101)) (node (lf 128108474212521) (lf 9224281840953506480140) (lf 128108474212521) (lf 128108474212521)) (node (lf 3195211) (lf 909817289648783396) (lf 3195211) (lf 3195211)))) (node (node (node (lf 24740957921293) (lf 3441023) (lf 130849266090026) (lf 24740957921293)) (node (lf 1378133375436881971) (lf 900805692213149724) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027399313) (lf 81368558346260) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 9224254820455253835790) (lf 2023543) (lf 2023543))) (node (node (lf 117110136316053) (lf 102265520603166) (lf 1098993765584617522) (lf 117110136316053)) (node (lf 33539064422427) (lf 963872580610506782) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120901657) (lf 141303216980018) (lf 8120901657) (lf 8120901657)) (node (lf 69826975227999) (lf 9932521492) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 270367) (lf 900818892459933748) (lf 8781695125257353756746) (lf 270367)) (node (lf 1564857) (lf 9298086850338686091310) (lf 1564857) (lf 1564857)) (node (lf 778321) (lf 7231790286609372577804) (lf 778321) (lf 778321)) (node (lf 3211559) (lf 7453367395972985421850) (lf 3211559) (lf 3211559))) (node (node (lf 1342130966965370923) (lf 1080980469741125716) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 120410416439435) (lf 1080976069211586636) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255266859) (lf 666610813532012558) (lf 8255266859) (lf 8255266859)) (node (lf 3391829) (lf 1098968476817080356) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112711552966797) (lf 918823943845543952) (lf 130849266253866) (lf 112711552966797)) (node (lf 103915996881045) (lf 6862999529118679597084) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972369477) (lf 84667093229594) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445950943320) (lf 9224317870850037137422) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10330573028833030774804) (lf 774711505823563816) (lf 1071964470836248644) (lf 10330573028833030774804)) (node (lf 4094124085) (lf 6641602578033813061672) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694859) (lf 141302814277702) (lf 67626072694859) (lf 67626072694859)) (node (lf 3285391) (lf 9076707892761608142868) (lf 3285391) (lf 3285391))) (node (node (lf 125906229469349) (lf 1080963977066709046) (lf 9224480037820018114642) (lf 125906229469349)) (node (lf 1663171) (lf 837769594705231926) (lf 1663171) (lf 1663171)) (node (lf 1777825) (lf 747674506776330252) (lf 1777825) (lf 1777825)) (node (lf 3227955) (lf 8781596019677272358938) (lf 3227955) (lf 3227955))) (node (node (lf 846773498580074636) (lf 136350381621368) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 112713566560397) (lf 9298276025712291807322) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436268750) (lf 8559982882616152113166) (lf 131957436268750) (lf 131957436268750)) (node (lf 3490145) (lf 137449960325156) (lf 3490145) (lf 3490145)))) (node (node (node (lf 113809185431691) (lf 837759151089598488) (lf 15972810794) (lf 113809185431691)) (node (lf 12416639143) (lf 8855419025868775440412) (lf 12416639143) (lf 12416639143)) (node (lf 119311307415701) (lf 17248321572) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445854496202495295672) (lf 7748326146669990330388) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102265051635850) (lf 878300894926897196) (lf 9003083072441500418116) (lf 102265051635850)) (node (lf 16980091061) (lf 7822230229749414133804) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967331868874) (lf 17248698450) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3490065) (lf 8560027925209495666714) (lf 3490065) (lf 3490065))) (node (node (lf 100067236438178) (lf 1135009371618508858) (lf 100067236438178) (lf 100067236438178)) (node (lf 5302198343) (lf 8855364999165921312826) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 1098955282677383180) (lf 16443580645) (lf 16443580645)) (node (lf 3506497) (lf 7453232293481722200100) (lf 3506497) (lf 3506497))) (node (node (lf 131404458746023) (lf 6641602564839673528336) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967755) (lf 88520081850380) (lf 131405666967755) (lf 131405666967755)) (node (lf 9445818464106941382832) (lf 7453232281387094294542) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3457393) (lf 1071947978161668134) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 13423018128) (lf 3277179) (lf 127554489745446) (lf 13423018128)) (node (lf 11879702701) (lf 7822194189957278826520) (lf 11879702701) (lf 11879702701)) (node (lf 5436448785) (lf 1071934785297694734) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028053) (lf 909805195020877838) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11879456909) (lf 981874339434151964) (lf 134148203790386) (lf 11879456909)) (node (lf 12416639145) (lf 981880382318559262) (lf 12416639145) (lf 12416639145)) (node (lf 16577716439) (lf 141302814277674) (lf 16577716439) (lf 16577716439)) (node (lf 2072701) (lf 909808493555695636) (lf 2072701) (lf 2072701))) (node (node (lf 846764701413228692) (lf 927848737299611694) (lf 15972810822) (lf 846764701413228692)) (node (lf 516157) (lf 1135001672554086444) (lf 516157) (lf 516157)) (node (lf 6376054863) (lf 7453124193896525578252) (lf 6376054863) (lf 6376054863)) (node (lf 3359007) (lf 1125984577425588250) (lf 3359007) (lf 3359007))) (node (node (lf 128105521160357) (lf 1135019267223158860) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 8043744296414825070664) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 9076743917160580661260) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342667) (lf 1107975676205875236) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1206988891270283277) (lf 734172510832263184) (lf 107756837699626) (lf 1206988891270283277)) (node (lf 1482805) (lf 963856087935860764) (lf 1482805) (lf 1482805)) (node (lf 50033618231379) (lf 945837291111456788) (lf 50033618231379) (lf 50033618231379)) (node (lf 69826975031351) (lf 1071934784022298638) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 954862087519273109) (lf 112161125400606) (lf 1108013059601662002) (lf 954862087519273109)) (node (lf 67623924949019) (lf 1135009369000722462) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384921) (lf 945863679390810145) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186097745982) (lf 882786895523250196) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1319069) (lf 954870335466537012) (lf 135253487173706) (lf 1319069)) (node (lf 1548473) (lf 9298239972726016966702) (lf 1548473) (lf 1548473)) (node (lf 761889) (lf 81373255860236) (lf 761889) (lf 761889)) (node (lf 3522857) (lf 9224254827052323602458) (lf 3522857) (lf 3522857))) (node (node (lf 33538124898341) (lf 116559172321364) (lf 33538124898341) (lf 33538124898341)) (node (lf 8634058123378647646346) (lf 9150666037728258162766) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250187) (lf 81373390077966) (lf 16846250187) (lf 16846250187)) (node (lf 3473751) (lf 111061680865316) (lf 3473751) (lf 3473751)))) (node (node (node (lf 918828892453707914) (lf 963859940119330832) (lf 945866977925742634) (lf 918828892453707914)) (node (lf 846777897163456660) (lf 7527109337371195686940) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 64327135158341) (lf 10335035418) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955257345633878072) (lf 134149948997646) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12416393365) (lf 900812295390167080) (lf 7748542345840383574084) (lf 12416393365)) (node (lf 4094074925) (lf 900812292907139112) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608357357961242) (lf 2105414) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3449251) (lf 9076743921558627172372) (lf 3449251) (lf 3449251))) (node (node (lf 1026919682362613922) (lf 900822190994817082) (lf 9076870068527682142312) (lf 1026919682362613922)) (node (lf 178125984563269) (lf 954863185017077814) (lf 178125984563269) (lf 178125984563269)) (node (lf 2900074) (lf 91268860657676) (lf 2900074) (lf 2900074)) (node (lf 3391797) (lf 127553684439066) (lf 3391797) (lf 3391797))) (node (node (lf 25841409253391) (lf 702640708720492560) (lf 25841409253391) (lf 25841409253391)) (node (lf 114362968260748) (lf 1135043453995942008) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407344681134) (lf 9076491716680959082510) (lf 131407344681134) (lf 131407344681134)) (node (lf 3195235) (lf 882796790993469478) (lf 3195235) (lf 3195235)))) (node (node (node (lf 113259362508938) (lf 954852741401444376) (lf 1099009158747635754) (lf 113259362508938)) (node (lf 135802505322663) (lf 1080949680932519964) (lf 135802505322663) (lf 135802505322663)) (node (lf 972894631594852500) (lf 882796797234806822) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 69827377979451) (lf 6125057704176870785044) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 119859250946186) (lf 918828892922937388) (lf 1044946171204288582) (lf 119859250946186)) (node (lf 9298010295745849426076) (lf 9150395803058917769260) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1126020317460381850) (lf 1157560359734657128) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293461) (lf 9224110711864247484442) (lf 3293461) (lf 3293461))) (node (node (lf 57727112241189) (lf 927851485340483656) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 8043744288718243676218) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 107761535320076) (lf 16443547813) (lf 16443547813)) (node (lf 3227973) (lf 9002758795676143108132) (lf 3227973) (lf 3227973))) (node (node (lf 1071961176731410598) (lf 8043618164838932889616) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609439694991) (lf 1157559254048997388) (lf 122609439694991) (lf 122609439694991)) (node (lf 16443662547) (lf 8781397854696597929998) (lf 16443662547) (lf 16443662547)) (node (lf 3178869) (lf 7748515307749944885286) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 1597579) (lf 3252619) (lf 11140644902) (lf 1597579)) (node (lf 1450033) (lf 702645106767003672) (lf 1450033) (lf 1450033)) (node (lf 1071971074416656526) (lf 738668412871671822) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 68727597867093) (lf 78070023536654) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175854093) (lf 756694358065217564) (lf 107756837699634) (lf 26939175854093)) (node (lf 3825655861) (lf 927833887449874462) (lf 3825655861) (lf 3825655861)) (node (lf 52232641470535) (lf 17248337958) (lf 52232641470535) (lf 52232641470535)) (node (lf 13946297033705294348346) (lf 7748371182666264117268) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 33537051025421) (lf 981891932693938220) (lf 1126010965704917062) (lf 33537051025421)) (node (lf 8523341883) (lf 9297996777246626889772) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 17249026170) (lf 6241820749) (lf 6241820749)) (node (lf 3490073) (lf 7748380193164053757978) (lf 3490073) (lf 3490073))) (node (node (lf 101716168335525) (lf 1080973872671359048) (lf 101716168335525) (lf 101716168335525)) (node (lf 12101460473106039095364) (lf 1080966173606936634) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 66528037642281) (lf 1071933684510670860) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293511) (lf 945846087204552740) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10403029131) (lf 3441021) (lf 137450094542886) (lf 10403029131)) (node (lf 11879686289) (lf 1116976278928293912) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 725164212334313492) (lf 14027448521) (lf 14027448521)) (node (lf 139104664330421) (lf 1098956382189010958) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46731190542357) (lf 92369915805726) (lf 13556596786) (lf 46731190542357)) (node (lf 16711622837) (lf 981883680853491742) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 141303619682346) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025498824769596) (lf 1107966880112787476) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 52231030431771) (lf 981891932828155950) (lf 1126030756914511942) (lf 52231030431771)) (node (lf 499745) (lf 8855274920576303972398) (lf 499745) (lf 499745)) (node (lf 8523603999) (lf 9002650696090946486284) (lf 8523603999) (lf 8523603999)) (node (lf 3522847) (lf 1044919782925025306) (lf 3522847) (lf 3522847))) (node (node (lf 32438747504683) (lf 981897981551394894) (lf 32438747504683) (lf 32438747504683)) (node (lf 1486246157188956235) (lf 1117002667207360584) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1117024664621220008) (lf 130851279847436) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3440975) (lf 8781532974780047196196) (lf 3440975) (lf 3440975)))) (node (node (node (lf 112709673787531) (lf 783715955024183312) (lf 1098986069003108394) (lf 112709673787531)) (node (lf 64324987412501) (lf 85770362929180) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410953392339) (lf 1098966829697499156) (lf 120410953392339) (lf 120410953392339)) (node (lf 136356019716310) (lf 111060204470286) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 1753240) (lf 117658683621406) (lf 1108016358136594482) (lf 1753240)) (node (lf 104466222637210) (lf 981902372551442462) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564270233) (lf 1157560357318737988) (lf 14564270233) (lf 14564270233)) (node (lf 1056889) (lf 9932685332) (lf 1056889) (lf 1056889))) (node (node (lf 1351717) (lf 1116991674574110772) (lf 9224480033421971603530) (lf 1351717)) (node (lf 1515681) (lf 8043618184630142189620) (lf 1515681) (lf 1515681)) (node (lf 106390194915959185433296928) (lf 7748326142271943819276) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309867) (lf 1071941381092065306) (lf 3309867) (lf 3309867))) (node (node (lf 97318390243469) (lf 117658683949142) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 963886876946251860) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076637231) (lf 6125012664882062114830) (lf 61030076637231) (lf 61030076637231)) (node (lf 3490139) (lf 8781596025174830497828) (lf 3490139) (lf 3490139)))) (node (node (node (lf 25840603766799) (lf 89620398456856) (lf 1126010965704917034) (lf 25840603766799)) (node (lf 9002857885867424645268) (lf 9297996768450533867548) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400518164) (lf 747687708901818404) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775325369) (lf 9224443971639603740686) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 50031738724379) (lf 963862690173468712) (lf 9224317900536851087428) (lf 50031738724379)) (node (lf 8389107741) (lf 1134999473530830888) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356811) (lf 1044946175029739594) (lf 138003676356811) (lf 138003676356811)) (node (lf 3383707) (lf 9224443974938138624020) (lf 3383707) (lf 3383707))) (node (node (lf 3691323431) (lf 954870335869190202) (lf 137455329034356) (lf 3691323431)) (node (lf 125908377215173) (lf 1116992771602710582) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 1071933684510441484) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 135250265948186) (lf 3359035) (lf 3359035))) (node (node (lf 91277957943850287122169870) (lf 774698303697960976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028197556295) (lf 141303753916449) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192074449) (lf 738668408912248846) (lf 132507192074449) (lf 132507192074449)) (node (lf 3211625) (lf 11140415526) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 581671) (lf 3449251) (lf 111061815083046) (lf 581671)) (node (lf 7583703087) (lf 774702701744472088) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 78073983025166) (lf 1712209) (lf 1712209)) (node (lf 1675407239156768852) (lf 9529802766) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 82209907429036952849072140) (lf 837759151358033948) (lf 1071964470836232242) (lf 82209907429036952849072140)) (node (lf 3825639465) (lf 837764092583575582) (lf 3825639465) (lf 3825639465)) (node (lf 12617996333166656897094) (lf 17247387690) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 139105067032763) (lf 7748380189865518874644) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 85837127663781805736230924) (lf 94568939765804) (lf 1098993765584617542) (lf 85837127663781805736230924)) (node (lf 4228243487) (lf 9298077842039919706156) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 5460875833932270125068) (lf 6241755165) (lf 6241755165)) (node (lf 3293467) (lf 84665751126042) (lf 3293467) (lf 3293467))) (node (node (lf 128104984289447) (lf 109962102554696) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027399365) (lf 918844283602698312) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803301) (lf 7748542315054057996300) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490121) (lf 1107975676205809700) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13624369291) (lf 3359103) (lf 111055640870954) (lf 13624369291)) (node (lf 16174686353) (lf 783712100156686364) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 141297176625172) (lf 16174948557) (lf 16174948557)) (node (lf 9150688575524852891828) (lf 7453367389375915655182) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1243039680132513813) (lf 107214061027358) (lf 1126010965704917042) (lf 1243039680132513813)) (node (lf 9150418326558640242840) (lf 918836583665713182) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973385241) (lf 141302814277682) (lf 5973385241) (lf 5973385241)) (node (lf 140754468946108) (lf 909808493555761172) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 86441664369572614550798350) (lf 95668451393582) (lf 8781596046065551425610) (lf 86441664369572614550798350)) (node (lf 1056817) (lf 8855337970971087274030) (lf 1056817) (lf 1056817)) (node (lf 122610177982670) (lf 6124985642184786214924) (lf 122610177982670) (lf 122610177982670)) (node (lf 3260709) (lf 1107970178647736346) (lf 3260709) (lf 3260709))) (node (node (lf 10994736881380318609451) (lf 113260637438030) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 129207314784459) (lf 981896877409255500) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960523) (lf 9224443970540092112908) (lf 7449960523) (lf 7449960523)) (node (lf 3277139) (lf 1044925280483328036) (lf 3277139) (lf 3277139)))) (node (node (node (lf 95118293082253) (lf 878304191582781456) (lf 115454224416810) (lf 95118293082253)) (node (lf 101716973625493) (lf 8043555121041219354652) (lf 101716973625493) (lf 101716973625493)) (node (lf 1089990970819895490) (lf 141297579278362) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 135805928128694) (lf 115458251046926) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1261056276323049492) (lf 136350381572126) (lf 909834881834991684) (lf 1261056276323049492)) (node (lf 137451571470490) (lf 119855223881758) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626206978123) (lf 141300800766022) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105585) (lf 1125981278890934292) (lf 2105585) (lf 2105585))) (node (node (lf 160532187676709) (lf 927841589735833654) (lf 9076870056433054236754) (lf 160532187676709)) (node (lf 2105505) (lf 1080962875072053300) (lf 2105505) (lf 2105505)) (node (lf 1826977) (lf 7748371178268217606156) (lf 1826977) (lf 1826977)) (node (lf 3457327) (lf 111061009776666) (lf 3457327) (lf 3457327))) (node (node (lf 96768634421388) (lf 131952335110256) (lf 96768634421388) (lf 96768634421388)) (node (lf 12249052440094493409292) (lf 1135024762298269782) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132507192090799) (lf 693632412638461966) (lf 132507192090799) (lf 132507192090799)) (node (lf 3408225) (lf 130852890460196) (lf 3408225) (lf 3408225)))) (node (node (node (lf 5301854223) (lf 783715955561054232) (lf 1126015363751493674) (lf 5301854223)) (node (lf 34638307680295) (lf 918820094346887196) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470319301) (lf 11006148641) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445854497302812360888) (lf 693635709294297108) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 102814874558603) (lf 92369916510248) (lf 134153572876356) (lf 102814874558603)) (node (lf 16980091067) (lf 7379508371979579588652) (lf 16980091067) (lf 16980091067)) (node (lf 120410684874907) (lf 1071967772794011722) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408145) (lf 738675005982015514) (lf 3408145) (lf 3408145))) (node (node (lf 819750800968704162) (lf 1080966176089964602) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1026937276696404162) (lf 900822188511789114) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1990819) (lf 945832893065084940) (lf 1990819) (lf 1990819)) (node (lf 3408193) (lf 9224480007033692536858) (lf 3408193) (lf 3408193))) (node (node (lf 131403519221927) (lf 927820693310259216) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197523471) (lf 1157516373094875148) (lf 61028197523471) (lf 61028197523471)) (node (lf 1153054011731804368) (lf 747675606824828942) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3309935) (lf 909818389160411174) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 13490266257) (lf 3187075) (lf 8781596026274342125606) (lf 13490266257)) (node (lf 3288670225) (lf 981868287690522648) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 1157552657113350158) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028083) (lf 1125977980355821582) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 97316511015053) (lf 927831143905607708) (lf 115454224416818) (lf 97316511015053)) (node (lf 8120639529) (lf 981879282806915102) (lf 8120639529) (lf 8120639529)) (node (lf 16577667287) (lf 111061479538730) (lf 16577667287) (lf 16577667287)) (node (lf 1135045110511911098) (lf 81367216242708) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 103914386137229) (lf 900815593925050414) (lf 1071984262045827142) (lf 103914386137229)) (node (lf 12819325103) (lf 9298140892434703007788) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 639588115719241740) (lf 6376087631) (lf 6376087631)) (node (lf 3473693) (lf 945840589646413850) (lf 3473693) (lf 3473693))) (node (node (lf 11879653541) (lf 981896882039767116) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 9150539933640156676168) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803273) (lf 8560235083095773691916) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244363) (lf 945846087204618276) (lf 3244363) (lf 3244363)))) (node (node (node (lf 42333143965709) (lf 3473791) (lf 134148203626538) (lf 42333143965709)) (node (lf 168228903354419) (lf 918820090991067164) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948497) (lf 81372518072340) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511255) (lf 909805195021041678) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 117110136348821) (lf 107214866432030) (lf 1126015363751493682) (lf 117110136348821)) (node (lf 34638576115755) (lf 981886979388424222) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384981) (lf 135247849472033) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634747998) (lf 1071938082557018132) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 270365) (lf 918833290969448500) (lf 9224416983027188301898) (lf 270365)) (node (lf 1564849) (lf 927837189206294574) (lf 1564849) (lf 1564849)) (node (lf 778273) (lf 666609715362562060) (lf 778273) (lf 778273)) (node (lf 3408169) (lf 7748515301152875118618) (lf 3408169) (lf 3408169))) (node (node (lf 1417261) (lf 1117009266760155220) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456770) (lf 1117004866230616140) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7181262891) (lf 666610814874189838) (lf 7181262891) (lf 7181262891)) (node (lf 3424597) (lf 1107975676206039076) (lf 3424597) (lf 3424597)))) (node (node (node (lf 774704907479523466) (lf 927831143100301328) (lf 134148203790378) (lf 774704907479523466)) (node (lf 134702859460773) (lf 8043591149838238384156) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327403610195) (lf 84671052955674) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955258445950943288) (lf 127552879132686) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1253525) (lf 783718705078321192) (lf 1098986069003124804) (lf 1253525)) (node (lf 4094124077) (lf 819747499614322728) (lf 4094124077) (lf 4094124077)) (node (lf 50033349713947) (lf 573473) (lf 50033349713947) (lf 50033349713947)) (node (lf 3318163) (lf 9224281845351552991252) (lf 3318163) (lf 3318163))) (node (node (lf 125906229502117) (lf 1116992774085738550) (lf 130857453863016) (lf 125906229502117)) (node (lf 1728707) (lf 900819989488533558) (lf 1728707) (lf 1728707)) (node (lf 2105553) (lf 747674507313201164) (lf 2105553) (lf 2105553)) (node (lf 3277107) (lf 9002956948562189631514) (lf 3277107) (lf 3277107))) (node (node (lf 1433647) (lf 138549404876924) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1135026961321525338) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957436268718) (lf 84671925010446) (lf 131957436268718) (lf 131957436268718)) (node (lf 3514795) (lf 9224443983734231646244) (lf 3514795) (lf 3514795)))) (node (node (node (lf 113811198713999) (lf 878304192119652376) (lf 16375513130) (lf 113811198713999)) (node (lf 135802102669479) (lf 9150566931048665137180) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771093) (lf 1107975676205760545) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056315) (lf 84672327663636) (lf 2056315) (lf 2056315))) (node (node (lf 119857237680266) (lf 819749701120606252) (lf 9224444001326417690692) (lf 119857237680266)) (node (lf 12684992669) (lf 7896017206044386557996) (lf 12684992669) (lf 12684992669)) (node (lf 999919527894007962) (lf 1098993765584617505) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522833) (lf 90170288537626) (lf 3522833) (lf 3522833))) (node (node (lf 1384489) (lf 102265521160250) (lf 1384489) (lf 1384489)) (node (lf 5839069255) (lf 927843786276061242) (lf 5839069255) (lf 5839069255)) (node (lf 15638241477) (lf 1107962482066341900) (lf 15638241477) (lf 15638241477)) (node (lf 3522881) (lf 7748380198661611896868) (lf 3522881) (lf 3522881))) (node (node (lf 131403384938639) (lf 774698309201002512) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858300559) (lf 76974471561228) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011328954544) (lf 7748380186566983991310) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3482023) (lf 1107976775717503014) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 13423149200) (lf 3309947) (lf 8781695105466144456742) (lf 13423149200)) (node (lf 11879702697) (lf 819738703521300504) (lf 11879702697) (lf 11879702697)) (node (lf 7583965257) (lf 1157555955648282638) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028021) (lf 945833992576712718) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14026940557) (lf 981891931620196380) (lf 135247849635890) (lf 14026940557)) (node (lf 12416639129) (lf 837768490630152222) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568621101266) (lf 344097) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 14020102025499227619420) (lf 945837291111530516) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 846764701413228684) (lf 954858789453594670) (lf 16375513158) (lf 846764701413228684)) (node (lf 516153) (lf 9150404811357684154414) (lf 516153) (lf 516153)) (node (lf 8523604055) (lf 7748272099076415275020) (lf 8523604055) (lf 8523604055)) (node (lf 3408159) (lf 882790193923768346) (lf 3408159) (lf 3408159))) (node (node (lf 15637749925) (lf 112161125810252) (lf 15637749925) (lf 15637749925)) (node (lf 50033081294923) (lf 9298122893429356281928) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621449416) (lf 9224317869750525509644) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3457357) (lf 1125990074983792676) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1207006484530069517) (lf 89619861585936) (lf 909834881834975274) (lf 1207006484530069517)) (node (lf 31339638579237) (lf 981870486713778204) (lf 31339638579237) (lf 31339638579237)) (node (lf 1522266157846528083) (lf 1157540562887917588) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1684415537923154006) (lf 1107963581578133518) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 116560313385109) (lf 113260637044766) (lf 1126027458379579442) (lf 116560313385109)) (node (lf 67623924883483) (lf 102263037575198) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564368585) (lf 1157552660737228868) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711701987074490430) (lf 107762072190996) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319065) (lf 963869287243235380) (lf 137452510462026) (lf 1319065)) (node (lf 1548465) (lf 1080959576537169966) (lf 1548465) (lf 1548465)) (node (lf 729169) (lf 8781316788803793485836) (lf 729169) (lf 729169)) (node (lf 3162411) (lf 909811792090808346) (lf 3162411) (lf 3162411))) (node (node (lf 24741897609229) (lf 116561319805012) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478159274122) (lf 9298239990318203011150) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 8781316789903305113614) (lf 1957999) (lf 1957999)) (node (lf 3490135) (lf 8781559996377811468324) (lf 3490135) (lf 3490135)))) (node (node (node (lf 918828892453732493) (lf 981891930814890000) (lf 13556596778) (lf 918828892453732493)) (node (lf 1098981675520925860) (lf 7822257242551085383708) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 46734814781461) (lf 10805788698) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554793) (lf 135249460641806) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14564139161) (lf 918826693899681832) (lf 111063828348996) (lf 14564139161)) (node (lf 4094074909) (lf 918826691416653864) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357895706) (lf 130852689133638) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3482023) (lf 9224317874148572020756) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682631049378) (lf 900827140340645946) (lf 134156391448686) (lf 1026919682631049378)) (node (lf 178126521434181) (lf 9150548930943806783542) (lf 178126521434181) (lf 178126521434181)) (node (lf 1925349) (lf 8781397853597086302220) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 8781695098869074690074) (lf 3424565) (lf 3424565))) (node (node (lf 61026049810471) (lf 6862891436130552741904) (lf 61026049810471) (lf 61026049810471)) (node (lf 112713499443340) (lf 88520619204628) (lf 112713499443340) (lf 112713499443340)) (node (lf 13577380161132323209264) (lf 9224065669270903930894) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3228003) (lf 91264163069990) (lf 3228003) (lf 3228003)))) (node (node (node (lf 927837190414786698) (lf 954870333587488792) (lf 1108016358136594474) (lf 927837190414786698)) (node (lf 16577454263) (lf 1134992876461064220) (lf 16577454263) (lf 16577454263)) (node (lf 1098997070630109332) (lf 91270270205990) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 68727732002875) (lf 738671706104954900) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1286173) (lf 927836092177694764) (lf 13556596806) (lf 1286173)) (node (lf 1564735) (lf 810742499382820908) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 17248927854) (lf 6241869909) (lf 6241869909)) (node (lf 3375385) (lf 747682203357724698) (lf 3375385) (lf 3375385))) (node (node (lf 10920724719606218145828) (lf 927851487487967304) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 48933166964805) (lf 8855419042361449857082) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 8781532961585907662860) (lf 15369543845) (lf 15369543845)) (node (lf 3293509) (lf 9076545771971115532324) (lf 3293509) (lf 3293509))) (node (node (lf 1071953480082833550) (lf 918813497277120528) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131405532717199) (lf 725160913396727822) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846348531) (lf 9002758783581515202574) (lf 16846348531) (lf 16846348531)) (node (lf 3277173) (lf 107763280150566) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 13020446858) (lf 3309943) (lf 1071947978161831974) (lf 13020446858)) (node (lf 3288719405) (lf 6862891440528599253016) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297806) (lf 747686058359308302) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867061) (lf 909805195020812302) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 44531361898509) (lf 774708756574732316) (lf 909834881834975282) (lf 44531361898509)) (node (lf 3825655849) (lf 963862685005709342) (lf 3825655849) (lf 3825655849)) (node (lf 65427317907539) (lf 1071947981584711718) (lf 65427317907539) (lf 65427317907539)) (node (lf 13946306040904549089338) (lf 90169885884436) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 85837127537679366701088780) (lf 1080958479508570156) (lf 1044950569250865222) (lf 85837127537679366701088780)) (node (lf 4228309039) (lf 900814491930394668) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 1157560360137310318) (lf 8389369941) (lf 8389369941)) (node (lf 3522841) (lf 91269800181786) (lf 3522841) (lf 3522841))) (node (node (lf 11342766245) (lf 1080973874818842696) (lf 11342766245) (lf 11342766245)) (node (lf 12101532535098593321030) (lf 9298276008120105762874) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 62129453998121) (lf 1098955282677547020) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375433) (lf 11006197796) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13624254603) (lf 3473789) (lf 9224443984833743274022) (lf 13624254603)) (node (lf 16174686381) (lf 1134990677437808664) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 1157515274120101908) (lf 16174948559) (lf 16174948559)) (node (lf 9298276040563618513108) (lf 1107963581577969678) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 46732801155093) (lf 94568939094046) (lf 1071967769371164722) (lf 46732801155093)) (node (lf 12416524441) (lf 837769590141796382) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 141304022384682) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245757) (lf 1125981278890704916) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10551816850933027127310) (lf 1080959579020197934) (lf 1126034055449444422) (lf 10551816850933027127310)) (node (lf 466993) (lf 9297996778346138517550) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 9076437672385918910476) (lf 14967070935) (lf 14967070935)) (node (lf 3178789) (lf 10335174682) (lf 3178789) (lf 3178789))) (node (node (lf 58827026571307) (lf 1080977171206242382) (lf 58827026571307) (lf 58827026571307)) (node (lf 1486246157188972619) (lf 1135017065716875336) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 9150666052578913616040) (lf 134149814779916) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457359) (lf 9002893903664964468772) (lf 3457359) (lf 3457359)))) (node (node (node (lf 95118293049483) (lf 810737552788455440) (lf 1107993268392067114) (lf 95118293049483)) (node (lf 64324987297813) (lf 8043537106642709839900) (lf 64324987297813) (lf 64324987297813)) (node (lf 133605361377491) (lf 1157559254585868308) (lf 133605361377491) (lf 133605361377491)) (node (lf 136356019716278) (lf 8781559984283183562766) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 14362787992) (lf 119857706909726) (lf 1126030756914511922) (lf 14362787992)) (node (lf 137451705696443) (lf 1080983764853276702) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711884953) (lf 111055641034785) (lf 16711884953) (lf 16711884953)) (node (lf 1056881) (lf 1071938082557181972) (lf 1056881) (lf 1056881))) (node (node (lf 29140078370853) (lf 1135006073083625524) (lf 127557442535506) (lf 29140078370853)) (node (lf 2105529) (lf 9150422829054728552500) (lf 2105529) (lf 2105529)) (node (lf 1827033) (lf 84671790792716) (lf 1827033) (lf 1827033)) (node (lf 3326251) (lf 1098962979258941466) (lf 3326251) (lf 3326251))) (node (node (lf 103915460010125) (lf 119857707204698) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 1080980467258097748) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438094895) (lf 693632410759413774) (lf 69826438094895) (lf 69826438094895)) (node (lf 3539291) (lf 9002956954059747770404) (lf 3539291) (lf 3539291)))) (node (node (node (lf 43432789811215) (lf 107212584501272) (lf 14093533226) (lf 43432789811215)) (node (lf 1499191) (lf 837755301054070812) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 90163309215777) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641238745) (lf 9224470993237368012814) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 50031738740763) (lf 981891932425502760) (lf 127556503011396) (lf 50031738740763)) (node (lf 12685107381) (lf 7527055302971760164908) (lf 12685107381) (lf 12685107381)) (node (lf 122610245001371) (lf 1157552661139882058) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 9224470996535902896148) (lf 3178765) (lf 3178765))) (node (node (lf 3691372583) (lf 963872585778118714) (lf 9224480053213180903534) (lf 3691372583)) (node (lf 125908377247941) (lf 1135007170112225334) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 1125976880844193804) (lf 1925315) (lf 1925315)) (node (lf 3506491) (lf 137449289236506) (lf 3506491) (lf 3506491))) (node (node (lf 91277957943850287122137102) (lf 783705503086919696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 43435743043599) (lf 639588115115261964) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192074417) (lf 7453223274187839537166) (lf 132507192074417) (lf 132507192074417)) (node (lf 3211631) (lf 1125991174495354918) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 144040721170446) (lf 3473785) (lf 8781559997477323096102) (lf 144040721170446)) (node (lf 3288703017) (lf 783709901133430808) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 88520216068110) (lf 5436465229) (lf 5436465229)) (node (lf 1675407239156768820) (lf 1071934784022069262) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10035389090458612408334) (lf 878304192388087836) (lf 1107993268392067122) (lf 10035389090458612408334)) (node (lf 3825639449) (lf 900814488306286622) (lf 3825639449) (lf 3825639449)) (node (lf 12618104422856315822162) (lf 141300398063658) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1135045111048913114) (lf 91269397528596) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 86322065875085) (lf 810743601377476654) (lf 1108000964973576262) (lf 86322065875085)) (node (lf 8523341871) (lf 918828890439909420) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 5682236762817187397644) (lf 8389369885) (lf 8389369885)) (node (lf 3375389) (lf 882790193923702810) (lf 3375389) (lf 3375389))) (node (node (lf 12416524455) (lf 109964250038344) (lf 12416524455) (lf 12416524455)) (node (lf 128107668906181) (lf 8855365006862502707272) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899593) (lf 111060070252556) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539273) (lf 1125990074983727140) (lf 3539273) (lf 3539273)))) (node (node (node (lf 909811796654784651) (lf 3383707) (lf 115454224252970) (lf 909811796654784651)) (node (lf 8855234388183685070992) (lf 810733698323562524) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027432081) (lf 141297176690708) (lf 14027432081) (lf 14027432081)) (node (lf 9298262528114529304756) (lf 107761669537806) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99516339658901) (lf 98966985670686) (lf 14093533234) (lf 99516339658901)) (node (lf 1531963) (lf 927843783054671902) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 1318962) (lf 8120901705) (lf 8120901705)) (node (lf 140754468896956) (lf 945837291111596052) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 10551960982613844549646) (lf 819754099167117364) (lf 9224317903835385970762) (lf 10551960982613844549646)) (node (lf 96718788214909369626001440) (lf 900815591442022446) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778333) (lf 666609713483513868) (lf 778333) (lf 778333)) (node (lf 3309861) (lf 1125984577425653786) (lf 3309861) (lf 3309861))) (node (node (lf 1342130966160048171) (lf 963886879429279828) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 120410282221707) (lf 9150666036628746534988) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449960491) (lf 9224470992137856385036) (lf 7449960491) (lf 7449960491)) (node (lf 3293523) (lf 11006427172) (lf 3293523) (lf 3293523)))) (node (node (node (lf 112710479126669) (lf 900809545336029200) (lf 127550328717354) (lf 112710479126669)) (node (lf 134702591025317) (lf 774704906270769180) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089990970954113218) (lf 141297579343898) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 8781596013080202592270) (lf 2039929) (lf 2039929))) (node (node (lf 10330573028833030774804) (lf 138549404860446) (lf 945863679390826564) (lf 10330573028833030774804)) (node (lf 137451705688218) (lf 131949851967518) (lf 137451705688218) (lf 137451705688218)) (node (lf 51133398212635) (lf 115459526115398) (lf 51133398212635) (lf 51133398212635)) (node (lf 3187075) (lf 7748542319452104507412) (lf 3187075) (lf 3187075))) (node (node (lf 99517413531813) (lf 954870335600754742) (lf 9224444009022999085138) (lf 99517413531813)) (node (lf 9445588753034933305504) (lf 1135006070600597556) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777873) (lf 90169349013516) (lf 1777873) (lf 1777873)) (node (lf 3506479) (lf 9224281848650087874586) (lf 3506479) (lf 3506479))) (node (node (lf 103365905588364) (lf 131954482593904) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912724082885) (lf 9298239996915272777818) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507191861423) (lf 7453178238191565750286) (lf 132507191861423) (lf 132507191861423)) (node (lf 3440993) (lf 134151425392676) (lf 3440993) (lf 3440993)))) (node (node (node (lf 43433863667727) (lf 878297595049787416) (lf 15570108458) (lf 43433863667727)) (node (lf 65424633258023) (lf 8043735265026314502172) (lf 65424633258023) (lf 65424633258023)) (node (lf 117112149942421) (lf 11007172644) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445854497302812229816) (lf 693635709831168020) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120407060603019) (lf 783720904101576748) (lf 135253084520516) (lf 120407060603019)) (node (lf 12685058221) (lf 7527082324569524437036) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855771) (lf 1157560357721391178) (lf 138003407855771) (lf 138003407855771)) (node (lf 3440913) (lf 7453223280784909303834) (lf 3440913) (lf 3440913))) (node (node (lf 95668787273890) (lf 1080971125435793466) (lf 95668787273890) (lf 95668787273890)) (node (lf 1026937276964839618) (lf 918836587021303866) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1597603) (lf 9395650572) (lf 1597603) (lf 1597603)) (node (lf 3440961) (lf 747687700915863588) (lf 3440961) (lf 3440961))) (node (node (lf 131403519221903) (lf 981863889644011536) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465358) (lf 882782501436162060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731804336) (lf 7231871352502177021966) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 3408241) (lf 945847186716246054) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 13490266265) (lf 3219847) (lf 9002956955159259398182) (lf 13490266265)) (node (lf 7583703081) (lf 83571339673624) (lf 7583703081) (lf 7583703081)) (node (lf 5436448841) (lf 17248141326) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576213) (lf 882783596854001678) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11879456911) (lf 954852741669879836) (lf 573490) (lf 11879456911)) (node (lf 8120639513) (lf 810743593928343582) (lf 8120639513) (lf 8120639513)) (node (lf 14967038163) (lf 111059332055082) (lf 14967038163) (lf 14967038163)) (node (lf 9298289549712696230074) (lf 882786895388819476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6936696433977169445004) (lf 918829992434565166) (lf 1099005860212703302) (lf 6936696433977169445004)) (node (lf 12819292335) (lf 1080958477025542188) (lf 12819292335) (lf 12819292335)) (node (lf 8523604059) (lf 639588116256112652) (lf 8523604059) (lf 8523604059)) (node (lf 3490077) (lf 10335109146) (lf 3490077) (lf 3490077))) (node (node (lf 128104984289445) (lf 1080976071694614604) (lf 128104984289445) (lf 128104984289445)) (node (lf 15638143177) (lf 9298113886230101524552) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803241) (lf 115458116829196) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260747) (lf 1044925280483164196) (lf 3260747) (lf 3260747)))) (node (node (node (lf 42334217707533) (lf 3506559) (lf 135247849472042) (lf 42334217707533)) (node (lf 168229171789875) (lf 927827290380025884) (lf 168229171789875) (lf 168229171789875)) (node (lf 8855378520966094717072) (lf 141297176854548) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827109511223) (lf 1044913185855422478) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 98966516727957) (lf 109962102112286) (lf 15570108466) (lf 98966516727957)) (node (lf 32439015923739) (lf 1080966172666970142) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384969) (lf 141303753916466) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634747966) (lf 1098959680723894292) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 270361) (lf 927840490224205876) (lf 130855440597066) (lf 270361)) (node (lf 1564833) (lf 9298140893534214635566) (lf 1564833) (lf 1564833)) (node (lf 761945) (lf 7453151215494289850380) (lf 761945) (lf 761945)) (node (lf 3424553) (lf 107762474844186) (lf 3424553) (lf 3424553))) (node (node (lf 26941055131685) (lf 1117009268907638868) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 1135019264740130892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846282987) (lf 7453151216593801478158) (lf 16846282987) (lf 16846282987)) (node (lf 3359063) (lf 1125990074983956516) (lf 3359063) (lf 3359063)))) (node (node (node (lf 918820095555379338) (lf 927848735286345744) (lf 135247849635882) (lf 918820095555379338)) (node (lf 134702859460757) (lf 819740902544556060) (lf 134702859460757) (lf 134702859460757)) (node (lf 51132995625029) (lf 1157536165243994138) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950812216) (lf 8781695092272004923406) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1515673) (lf 810740302842593320) (lf 1107993268392083524) (lf 1515673)) (node (lf 4094124061) (lf 8043618178033072422952) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694811) (lf 1318982) (lf 67626072694811) (lf 67626072694811)) (node (lf 3350935) (lf 115458653700116) (lf 3350935) (lf 3350935))) (node (node (lf 810742502202319010) (lf 100066497904694) (lf 134155988795496) (lf 810742502202319010)) (node (lf 1613893) (lf 918834387998048310) (lf 1613893) (lf 1613893)) (node (lf 1712289) (lf 7231871351402665394188) (lf 1712289) (lf 1712289)) (node (lf 3309875) (lf 9076743924857162055706) (lf 3309875) (lf 3309875))) (node (node (lf 26941189349415) (lf 138551552360572) (lf 26941189349415) (lf 26941189349415)) (node (lf 114362968260804) (lf 1117024657439916144) (lf 114362968260804) (lf 114362968260804)) (node (lf 1080995317913600174) (lf 8781343811501069385742) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3539297) (lf 9224480012531250675748) (lf 3539297) (lf 3539297)))) (node (node (node (lf 113811198697611) (lf 900809545872900120) (lf 16509747242) (lf 113811198697611)) (node (lf 16577405111) (lf 9298140883638609985564) (lf 16577405111) (lf 16577405111)) (node (lf 134704470204565) (lf 91270269976614) (lf 134704470204565) (lf 134704470204565)) (node (lf 69827377979499) (lf 9002704743684521541652) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 119859250954395) (lf 837764099630121004) (lf 9224480030123436720196) (lf 119859250954395)) (node (lf 16980091053) (lf 8043591158634331406380) (lf 16980091053) (lf 16980091053)) (node (lf 1126021967331868826) (lf 17248878696) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178773) (lf 8781388854094412939290) (lf 3178773) (lf 3178773))) (node (node (lf 26940786663461) (lf 918844286085726280) (lf 26940786663461) (lf 26940786663461)) (node (lf 5839118407) (lf 8043735281518988918842) (lf 5839118407) (lf 5839118407)) (node (lf 15638241445) (lf 1125976880844259340) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 91270471270436) (lf 3547567) (lf 3547567))) (node (node (lf 131404458745999) (lf 7600842263873569800208) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967695) (lf 1157552656979132428) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577896691) (lf 8560036925811680657422) (lf 16577896691) (lf 16577896691)) (node (lf 3506545) (lf 882796791127900198) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 13423149208) (lf 3375485) (lf 130853024677926) (lf 13423149208)) (node (lf 11879702673) (lf 8043618169236979400728) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 1098956383061966862) (lf 5436416017) (lf 5436416017)) (node (lf 136905641205973) (lf 1044913185855258638) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7674638256168252850316) (lf 1116982328255512604) (lf 137447141326898) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 900818886352863262) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 1318954) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227619388) (lf 9932455956) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 846764701413179532) (lf 954870335063883822) (lf 16509747270) (lf 846764701413179532)) (node (lf 516145) (lf 819750798149206062) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 8559928838321111941132) (lf 6376054815) (lf 6376054815)) (node (lf 3440927) (lf 84667093368858) (lf 3440927) (lf 3440927))) (node (node (lf 15637815465) (lf 112163273293900) (lf 15637815465) (lf 15637815465)) (node (lf 58829174317131) (lf 963880279876485192) (lf 58829174317131) (lf 58829174317131)) (node (lf 1117024664621449384) (lf 127552744914956) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3490125) (lf 7453367401470543560740) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1207006484530167821) (lf 107212047630352) (lf 945863679390810154) (lf 1207006484530167821)) (node (lf 33538661834789) (lf 1080949679992324124) (lf 33538661834789) (lf 33538661834789)) (node (lf 185823237144659) (lf 1157552657516003348) (lf 185823237144659) (lf 185823237144659)) (node (lf 1684415537923153974) (lf 1125977980356050958) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 116560313417877) (lf 113262784528414) (lf 15972810802) (lf 116560313417877)) (node (lf 94905178124558541550600218) (lf 981894675969933342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885013) (lf 13153894433) (lf 16711885013) (lf 16711885013)) (node (lf 2105473) (lf 909808493555925012) (lf 2105473) (lf 2105473))) (node (node (lf 1319057) (lf 981883685752750132) (lf 9076870052035007725642) (lf 1319057)) (node (lf 1548449) (lf 1116988373556199470) (lf 1548449) (lf 1548449)) (node (lf 1056857) (lf 9002677717688710758412) (lf 1056857) (lf 1056857)) (node (lf 3195179) (lf 945840589646643226) (lf 3195179) (lf 3195179))) (node (node (lf 33538124898317) (lf 1080981569252753494) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 1080977168723214414) (lf 1679437) (lf 1679437)) (node (lf 69826572574799) (lf 9002677718788222386190) (lf 69826572574799) (lf 69826572574799)) (node (lf 3359067) (lf 9076707901557701165092) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1171471) (lf 1134996725959720976) (lf 1071967769371164714) (lf 1171471)) (node (lf 1098981675520925844) (lf 8043618171436002656284) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 64327135158293) (lf 17248239642) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554777) (lf 137448483930126) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1269787) (lf 927833893154439208) (lf 9224281871739832057924) (lf 1269787)) (node (lf 8389107765) (lf 8855364989270316662824) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066955) (lf 141303216980038) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 130851816718356) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 918836589504331834) (lf 135255903092846) (lf 1368103)) (node (lf 178126521466949) (lf 981884782781349942) (lf 178126521466949) (lf 178126521466949)) (node (lf 1990885) (lf 76970511908876) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 9224416956638909235226) (lf 3359031) (lf 3359031))) (node (node (lf 61027123585067) (lf 8043483056850111528976) (lf 61027123585067) (lf 61027123585067)) (node (lf 114362968211596) (lf 141302814277665) (lf 114362968211596) (lf 114362968211596)) (node (lf 13577380161132323012656) (lf 6125057700878335901710) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3260771) (lf 909818389160345638) (lf 3260771) (lf 3260771)))) (node (node (node (lf 113261375783055) (lf 89620399243288) (lf 1126030756914511914) (lf 113261375783055)) (node (lf 16577388711) (lf 783718697226534942) (lf 16577388711) (lf 16577388711)) (node (lf 1098995421161226388) (lf 909818394999078950) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727731871803) (lf 7231862348601457147924) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 15944730714125) (lf 954857689941966892) (lf 1071967769371164742) (lf 15944730714125)) (node (lf 4228341815) (lf 819749698637578284) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 17248977012) (lf 6241869901) (lf 6241869901)) (node (lf 3408153) (lf 747682203894595610) (lf 3408153) (lf 3408153))) (node (node (lf 10920940896786848227366) (lf 954873083104755784) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 57729259987013) (lf 9150566947541339553850) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099005867796758692) (lf 909804095509413900) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3342661) (lf 90163309264932) (lf 3342661) (lf 3342661))) (node (node (lf 1071961176731410574) (lf 1080943083862753296) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131406606491791) (lf 693632416597884942) (lf 131406606491791) (lf 131406606491791)) (node (lf 16577880275) (lf 9224119712466432475150) (lf 16577880275) (lf 16577880275)) (node (lf 3309941) (lf 8781532975879558823974) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 319503) (lf 3408249) (lf 7748542329347709157414) (lf 319503)) (node (lf 3288719401) (lf 8043483061248158040088) (lf 3288719401) (lf 3288719401)) (node (lf 1071978771065200782) (lf 1157516373229092878) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 66528305913909) (lf 945833992576647182) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10035244966473436872716) (lf 783715955829489692) (lf 945863679390810162) (lf 10035244966473436872716)) (node (lf 3825655833) (lf 981877083783626782) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003847) (lf 1098969579348983846) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067229403) (lf 9002749779680795328532) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 85837127663781805736280084) (lf 1116987276527599660) (lf 14093533254) (lf 85837127663781805736280084)) (node (lf 4228309023) (lf 8855355984270085161004) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 1157562559563251828) (lf 6241820701) (lf 6241820701)) (node (lf 3244315) (lf 8781397861293667696666) (lf 3244315) (lf 3244315))) (node (node (lf 128104447402149) (lf 1117002669690388552) (lf 128104447402149) (lf 128104447402149)) (node (lf 12101532535098593321028) (lf 1116994970625966138) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66527500509225) (lf 1107962482066505740) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424585) (lf 1071946878649974820) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10403045515) (lf 3506557) (lf 107756703334442) (lf 10403045515)) (node (lf 11879653521) (lf 756690501989810204) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 747686058761961492) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040563618513076) (lf 1125977980355887118) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 46732801187861) (lf 107213926793246) (lf 1098989367538040882) (lf 46732801187861)) (node (lf 16711622825) (lf 981884780365135902) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 4698030113) (lf 5973385289) (lf 5973385289)) (node (lf 140754468946164) (lf 882786895388885012) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10551960966121102983182) (lf 1116988376039227438) (lf 1126035154961088582) (lf 10551960966121102983182)) (node (lf 466977) (lf 837765196658720814) (lf 466977) (lf 466977)) (node (lf 14967070927) (lf 9224011624975863758860) (lf 14967070927) (lf 14967070927)) (node (lf 3195173) (lf 1071941381091901466) (lf 3195173) (lf 3195173))) (node (node (lf 58827831877675) (lf 1117005968225271886) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416455883) (lf 9298113888429124780108) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 135249326424076) (lf 1925227) (lf 1925227)) (node (lf 3162451) (lf 909817289648947236) (lf 3162451) (lf 3162451)))) (node (node (node (lf 112710479093899) (lf 819744752043212816) (lf 1126007667169984554) (lf 112710479093899)) (node (lf 93091568025198314593337380) (lf 6641602571436743295004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 981902380739748034) (lf 738675003700289562) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1117028513516011702) (lf 9002920913168100835342) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1753270) (lf 119859854393374) (lf 1126034055449444402) (lf 1753270)) (node (lf 1126004373065261210) (lf 1117012562409111582) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9150562459341049888920) (lf 111061479538758) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105597) (lf 1098959680724058132) (lf 2105597) (lf 2105597))) (node (node (lf 160531650773029) (lf 98966986276916) (lf 130855977467986) (lf 160531650773029)) (node (lf 1450145) (lf 837768495193604148) (lf 1450145) (lf 1450145)) (node (lf 1827025) (lf 738667308058443788) (lf 1827025) (lf 1827025)) (node (lf 3391789) (lf 1107970178647900186) (lf 3391789) (lf 3391789))) (node (node (lf 846773498580074636) (lf 1117024659922944112) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132458639373) (lf 1135023662786642004) (lf 51132458639373) (lf 51132458639373)) (node (lf 13503521126143666798638) (lf 693632411296284686) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3318163) (lf 9224317882944665042980) (lf 3318163) (lf 3318163)))) (node (node (node (lf 43433863553039) (lf 774708756306296856) (lf 1071972167417741354) (lf 43433863553039)) (node (lf 31339772796967) (lf 7822338307344378200092) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771155) (lf 90164651393057) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905641238713) (lf 9224480000436622770190) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1270064576834273307) (lf 1080956280485314600) (lf 8781695121958818873412) (lf 1270064576834273307)) (node (lf 12685107373) (lf 6715425585324827770924) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356763) (lf 13557309514) (lf 138003676356763) (lf 138003676356763)) (node (lf 3326221) (lf 738675004102967322) (lf 3326221) (lf 3326221))) (node (node (lf 1324087980348211239) (lf 981886984287633466) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 954875284611965122) (lf 8043681238323460374586) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1925283) (lf 76970511974412) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 9076870025646728658970) (lf 3350935) (lf 3350935))) (node (node (lf 91277957943849737030778894) (lf 810727101253795856) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028197556239) (lf 1157503178955145228) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507191877809) (lf 90169483231246) (lf 132507191877809) (lf 132507191877809)) (node (lf 3244399) (lf 882796790993535014) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 11342651537) (lf 3506553) (lf 9224281855247157641254) (lf 11342651537)) (node (lf 3288702993) (lf 810731499300306968) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 141296774201358) (lf 5436465225) (lf 5436465225)) (node (lf 1675405039931916340) (lf 1098956382188945422) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10035389090458612408332) (lf 900809546141335580) (lf 1126007667169984562) (lf 10035389090458612408332)) (node (lf 8120639541) (lf 927836086473162782) (lf 8120639541) (lf 8120639541)) (node (lf 12618104422856315822150) (lf 10805100586) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1135045111048913082) (lf 8781397857995132813332) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 103914386186389) (lf 819750800632234030) (lf 1126015363751493702) (lf 103914386186389)) (node (lf 8523341855) (lf 8855364991469339918380) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 6051171644292049518604) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 84667093303322) (lf 3391773) (lf 3391773))) (node (node (lf 128105521160359) (lf 927853686511222860) (lf 128105521160359) (lf 128105521160359)) (node (lf 14564270277) (lf 9150512912042392404040) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899561) (lf 9076707888363561631756) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162443) (lf 90164651507748) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1155085) (lf 3408255) (lf 409642) (lf 1155085)) (node (lf 32439284441139) (lf 837755296490438684) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948553) (lf 882786895388745748) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040562678857908) (lf 8781532962685419290638) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 117108525703317) (lf 100066497314846) (lf 1071972167417741362) (lf 117108525703317)) (node (lf 33539064487979) (lf 954865381221548062) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973286937) (lf 2105394) (lf 5973286937) (lf 5973286937)) (node (lf 69827243729007) (lf 1044916484390141972) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1318945) (lf 837768497676632116) (lf 127556905664586) (lf 1318945)) (node (lf 1564861) (lf 9150512897748741242926) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 666609714020384780) (lf 778329) (lf 778329)) (node (lf 3326245) (lf 882790194058133530) (lf 3326245) (lf 3326245))) (node (node (lf 1342130966965354539) (lf 981901280086278228) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 129207314800843) (lf 9298239989218691383372) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255266891) (lf 666610812995141646) (lf 8255266891) (lf 8255266891)) (node (lf 3342675) (lf 1071946878650204196) (lf 3342675) (lf 3342675)))) (node (node (node (lf 112711552868493) (lf 900827137522073616) (lf 573482) (lf 112711552868493)) (node (lf 134702591025301) (lf 7600842270470639566876) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 882790198017556506) (lf 1744981) (lf 1744981)) (node (lf 66528440393833) (lf 9002956941965119864846) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1261056277933719577) (lf 10939777054) (lf 13153910852) (lf 1261056277933719577)) (node (lf 1548349) (lf 138546921832478) (lf 1548349) (lf 1548349)) (node (lf 67626341195851) (lf 141301337702470) (lf 67626341195851) (lf 67626341195851)) (node (lf 3252619) (lf 111060607123476) (lf 3252619) (lf 3252619))) (node (node (lf 125905692598437) (lf 963870386754863158) (lf 9224471030620763357266) (lf 125905692598437)) (node (lf 1614019) (lf 8043618185729653817398) (lf 1614019) (lf 1614019)) (node (lf 2105561) (lf 9002749775282748817420) (lf 2105561) (lf 2105561)) (node (lf 3162419) (lf 115459056353306) (lf 3162419) (lf 3162419))) (node (node (lf 103365704188044) (lf 1135043456478969976) (lf 103365704188044) (lf 103365704188044)) (node (lf 114912724082829) (lf 1080983765792981082) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411798191) (lf 7748326143371455447054) (lf 131407411798191) (lf 131407411798191)) (node (lf 3473761) (lf 135250937036836) (lf 3473761) (lf 3473761)))) (node (node (node (lf 96216999387275) (lf 810737553325326360) (lf 1071984262045827114) (lf 96216999387275)) (node (lf 11437512784544570728486) (lf 9298113862040845713436) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 134704470319253) (lf 11006910500) (lf 134704470319253) (lf 134704470319253)) (node (lf 9445854497302006923448) (lf 693635711173345300) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120409073885339) (lf 810742501865848876) (lf 137452107808836) (lf 120409073885339)) (node (lf 12685058205) (lf 7600869300864496861228) (lf 12685058205) (lf 12685058205)) (node (lf 138003407790235) (lf 1157552661676752978) (lf 138003407790235) (lf 138003407790235)) (node (lf 3457297) (lf 7748371185964799000602) (lf 3457297) (lf 3457297))) (node (node (lf 100066833784994) (lf 1116994973108994106) (lf 100066833784994) (lf 100066833784994)) (node (lf 47834058006599) (lf 8043708259921224646714) (lf 47834058006599) (lf 47834058006599)) (node (lf 1089999767986520226) (lf 1071933684510507020) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3473729) (lf 747687702794911780) (lf 3473729) (lf 3473729))) (node (node (lf 105015105872015) (lf 1134986279256309776) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929432590) (lf 76970511835148) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731607728) (lf 747675608167006222) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3441009) (lf 11140481062) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 11275534480) (lf 3244411) (lf 9224317884044176670758) (lf 11275534480)) (node (lf 7583703057) (lf 6641602569237720039448) (lf 7583703057) (lf 7583703057)) (node (lf 7583965261) (lf 1071945231530573838) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028069) (lf 78070023602190) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14026940559) (lf 963859940924637212) (lf 130849266253874) (lf 14026940559)) (node (lf 12416639157) (lf 837765192095219742) (lf 12416639157) (lf 12416639157)) (node (lf 16577650899) (lf 141300800765994) (lf 16577650899) (lf 16577650899)) (node (lf 1130536563082215610) (lf 81368558419988) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 720662262378037388) (lf 927837191689322542) (lf 1126027458379579462) (lf 720662262378037388)) (node (lf 105015844192430) (lf 1116987274044571692) (lf 105015844192430) (lf 105015844192430)) (node (lf 6376087583) (lf 639588117598289932) (lf 6376087583) (lf 6376087583)) (node (lf 3522845) (lf 1071941381091835930) (lf 3522845) (lf 3522845))) (node (node (lf 12416524453) (lf 1117004868713644108) (lf 12416524453) (lf 12416524453)) (node (lf 1044953874766045380) (lf 954873080621727816) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 132506789159081) (lf 8781596011980690964492) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293515) (lf 11006263332) (lf 3293515) (lf 3293515)))) (node (node (node (lf 42334217805837) (lf 3539327) (lf 137447141163050) (lf 42334217805837)) (node (lf 168229171806259) (lf 954848888546902044) (lf 168229171806259) (lf 168229171806259)) (node (lf 1728595) (lf 909815645347594260) (lf 1728595) (lf 1728595)) (node (lf 66528440148023) (lf 9530032142) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 116558702772373) (lf 109964249595934) (lf 1071984262045827122) (lf 116558702772373)) (node (lf 67623924949035) (lf 1116994970222805022) (lf 67623924949035) (lf 67623924949035)) (node (lf 16711885015) (lf 141304022384690) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186634616894) (lf 1125981278890770452) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270353) (lf 954862087988478004) (lf 134153975529546) (lf 270353)) (node (lf 2105535) (lf 9150666020136072118318) (lf 2105535) (lf 2105535)) (node (lf 761937) (lf 7748299120674179547148) (lf 761937) (lf 761937)) (node (lf 3506473) (lf 9076680874462378754074) (lf 3506473) (lf 3506473))) (node (node (lf 26941055131661) (lf 1135023665269669972) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 8855401038958056620110) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 7748299121773691174926) (lf 16040943819) (lf 16040943819)) (node (lf 3424599) (lf 7748542328248197529636) (lf 3424599) (lf 3424599)))) (node (node (node (lf 918828891648401546) (lf 954852740864573456) (lf 137447141326890) (lf 918828891648401546)) (node (lf 134702322458773) (lf 7379535384781250838556) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327672045651) (lf 1157552657918656538) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445145505848) (lf 130851414065166) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1777817) (lf 837761900606865448) (lf 1126007667170000964) (lf 1777817)) (node (lf 8389107771) (lf 7600959370658021179432) (lf 8389107771) (lf 8389107771)) (node (lf 67626072629275) (lf 1056838) (lf 67626072629275) (lf 67626072629275)) (node (lf 3416479) (lf 8781596016378737475604) (lf 3416479) (lf 3416479))) (node (node (lf 1026915284316102818) (lf 107214598553654) (lf 137454523727976) (lf 1026915284316102818)) (node (lf 46734412161093) (lf 927841587252805686) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153043564894748832) (lf 747674508655378444) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3326259) (lf 9224317877447106904090) (lf 3326259) (lf 3326259))) (node (node (lf 61026184060971) (lf 684626310210977808) (lf 61026184060971) (lf 61026184060971)) (node (lf 936861435992506508) (lf 1135039055949430896) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131957436039342) (lf 9002704740385986658318) (lf 131957436039342) (lf 131957436039342)) (node (lf 3162467) (lf 91262820892710) (lf 3162467) (lf 3162467)))) (node (node (node (lf 95667176464522) (lf 918823944382414872) (lf 16778215466) (lf 95667176464522)) (node (lf 12819292327) (lf 981870489130188828) (lf 12819292327) (lf 12819292327)) (node (lf 1098997070630109380) (lf 141298384584742) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69827377979483) (lf 9224065672569438814228) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 981886983818403978) (lf 900814494413422636) (lf 945866977925742662) (lf 981886983818403978)) (node (lf 16980091037) (lf 8855247897879028072492) (lf 16980091037) (lf 16980091037)) (node (lf 1126021967331803290) (lf 1157559260223012968) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277077) (lf 9002749782979330211866) (lf 3277077) (lf 3277077))) (node (node (lf 31338833174565) (lf 918844288233209928) (lf 31338833174565) (lf 31338833174565)) (node (lf 1468220762757857351) (lf 954865384040333370) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16443547845) (lf 882782497476739084) (lf 16443547845) (lf 16443547845)) (node (lf 3178821) (lf 8781397866791225835556) (lf 3178821) (lf 3178821))) (node (node (lf 855780697969049742) (lf 819734305474789392) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131406606491851) (lf 17248124940) (lf 131406606491851) (lf 131406606491851)) (node (lf 16846332147) (lf 91268994875406) (lf 16846332147) (lf 16846332147)) (node (lf 3539313) (lf 7453367402570055188518) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 109962438312080) (lf 3391869) (lf 134151559610406) (lf 109962438312080)) (node (lf 16174686383) (lf 918817895323631640) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 1157559254183215118) (lf 7583965201) (lf 7583965201)) (node (lf 136905641074869) (lf 9529868302) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1220629) (lf 1134996726765027356) (lf 945866977925742642) (lf 1220629)) (node (lf 12416622761) (lf 927840484519739422) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 2105386) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 1071938082556952596) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 34636696870927) (lf 963865988708352046) (lf 16778215494) (lf 34636696870927)) (node (lf 516129) (lf 7600896323561772761134) (lf 516129) (lf 516129)) (node (lf 8523604047) (lf 78074720927756) (lf 8523604047) (lf 8523604047)) (node (lf 3473695) (lf 909811792090644506) (lf 3473695) (lf 3473695))) (node (node (lf 15637881001) (lf 954876383787122766) (lf 15637881001) (lf 15637881001)) (node (lf 58829979623499) (lf 1080973870188331080) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080992018976014504) (lf 8781695091172493295628) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3539277) (lf 7748515306650433257508) (lf 3539277) (lf 3539277)))) (node (node (node (lf 86321394720907) (lf 756694357259911184) (lf 13153894442) (lf 86321394720907)) (node (lf 29140480991253) (lf 1116978477548159004) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823505580115) (lf 17248190484) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684412239320891446) (lf 7748542316153569624078) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14429905049) (lf 116559171977246) (lf 16375513138) (lf 14429905049)) (node (lf 138001394393243) (lf 981897974504865822) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564368537) (lf 17248583748) (lf 14564368537) (lf 14564368537)) (node (lf 1056895) (lf 945837291111759892) (lf 1056895) (lf 1056895))) (node (node (lf 1351843) (lf 981891933230809140) (lf 9224444004624952574026) (lf 1351843)) (node (lf 2105533) (lf 1135002772065714222) (lf 2105533) (lf 2105533)) (node (lf 729121) (lf 693631311784656908) (lf 729121) (lf 729121)) (node (lf 3244331) (lf 1044919782925189146) (lf 3244331) (lf 3244331))) (node (node (lf 90671650296583557193433100) (lf 1117010366271782998) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388921925) (lf 1117005965742243918) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574767) (lf 9224038647673139658766) (lf 69826572574767) (lf 69826572574767)) (node (lf 3391835) (lf 9224281854147646013476) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2080514063) (lf 89619862372368) (lf 1098989367538040874) (lf 2080514063)) (node (lf 1098979476296204436) (lf 8855274910680699322396) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 64327135043605) (lf 1157559254988521498) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775456473) (lf 9003083042754686468110) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 32437673631771) (lf 954855490918711336) (lf 115461874925636) (lf 32437673631771)) (node (lf 4094009373) (lf 9150512894450206359592) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356819) (lf 135248588226630) (lf 138003676356819) (lf 138003676356819)) (node (lf 3547567) (lf 134150351650836) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 927843788759089210) (lf 137454926381166) (lf 30239724216359)) (node (lf 117111747322053) (lf 1080963974583681078) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 945832893065019404) (lf 1876163) (lf 1876163)) (node (lf 3408183) (lf 130852219371546) (lf 3408183) (lf 3408183))) (node (node (lf 61026049810447) (lf 702640715162943504) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695823) (lf 2105377) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991730552880) (lf 738668407033200654) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3309923) (lf 945847186716180518) (lf 3309923) (lf 3309923)))) (node (node (node (lf 113261375774858) (lf 89620666892316) (lf 1126034055449444394) (lf 113261375774858)) (node (lf 1107989974287311014) (lf 837761893560287262) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1098997070629994644) (lf 1157536166049300518) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 69827243499579) (lf 738671707447132180) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 33537051025429) (lf 954870334929666092) (lf 1098989367538040902) (lf 33537051025429)) (node (lf 4228341807) (lf 7527109346167288709164) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 17248993398) (lf 8389369947) (lf 8389369947)) (node (lf 3424537) (lf 747682205236772890) (lf 3424537) (lf 3424537))) (node (node (lf 10920940896786848227364) (lf 963880282359513160) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 57729796874311) (lf 9298140900131284402234) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 945832893065248780) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 90164651442212) (lf 3162439) (lf 3162439))) (node (node (lf 8781505959783715618958) (lf 1116971880881782800) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065200842) (lf 1157509776159227918) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16846315731) (lf 78068681359374) (lf 16846315731) (lf 16846315731)) (node (lf 3342709) (lf 9002893904764476096550) (lf 3342709) (lf 3342709)))))))
set_option maxRecDepth 524288 in
private def p36894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cd466c8b570962286c00a8ad3001605f2942c293052a2b4c00a8a1a96af33d41c886cb16be4a0c2ed87ef0db2202437f8bdf0d922d8c3638b650d7a153c32c86010c0a11fc5a080cf0162286a2edc6cb16be1af42a985490bc2176c20b8411083e16ec5aa8b5713ee0f740488406a507085410b8ad3002627da940c217083e023a93fc13501a149f610b841f0bc149ee410881ea4f31b24365859ca3d715648f587d6a4ef1cb493ac7c70ef549ce2cd8cf6963b1b1c5b286c916c62d6430186cb16be16045a9858315a6005490980bb163949c636f8704a4df041c936c70f0dae1bf4068526b86b249a62ac87771a0f204c3eb4c89a48a0b225f0cc9f17ee06ec6384b1d867e0d2c08e8a5517f2311407e8b1d18bd2d4606980c0963b25544ab834b067e2d4408e8a55000a2fe44aa855306960d2419f8b1d004e02740b789f7030a00c40e38afc96a303743638b6517c21af404f8b5114aa307e28682e3020e2d7638a86dd104e1a8a5a8c6c716ca25544ab8349066e00140758b1d004e03b45a88b5d02e219f40fe8d070b6a1a4a58ecc8906920cdc0138ca3183e07dc0ec8b1ca4cf327c67d81db1905499615b91d6a4c7009c07c52619906497e0058cd8a4bb009c002525b848a052a92cc5950ce1495e915810aa46b152491a40eb81d6001292ac02300ad48a62a1922908c5493e2a1924f0d6d494e2de92518a8647f4927c82b0f91490e09c9242a49b04e417483110699492e91c84f2a2db0d04198916ca49315d40ac524784320732922c0230009490e2938556a48312ec23d523f8a92152c1a6523d86be0f5a2f9c6cb0be548ee3b5832ca2ef15648bb81aca473111c22485ff09ed48de1a7836aa443488419652358802101c2db85d2a467008c02952318bf6190a511c6bf0d86288a917c6df0fa948b636c8808a457150c38788210f9548a63e5922790421ec23e8c6dd0fa2150a3a4c2e10e9148962a284008e9314240e083cb0e921e763e9879ca4470cb48fe92218ed220ae416882aa43f3f1c2698fbea43b20843ac480381d21ea4383c8030e0d486e15c9026a43315cc1b5521788ea096a90ac5990ce1484e11082ed029a071a3adc80b0eb548462fd856ea41f0534906c2ed04b5482e38a832d0dba1dc263bcc7518ee0d32904c311058547de1a791f698571fa43a04c29985230ac1a65207874246768ce81aea40b1e4c3d452038f8e206a900c2e323f51d8e4168762a3ff16d42b743c987360f2235dc6bf0a3e1aea8fec6bf0d7547ee360850d065a042c3b591f990421c3a8fbc46d089547d641087eca3e71ea48f8c803102d47be2a187bd105a1f228ecc5790add1ed641687b4a34b095c0ad47d98fb215628bdc6cb0d8e2f042df8bba8f071f1c3c1474583b206c236ac6d50e8945ce2d98c0f874a1eae8ce81b08da31b442da86cb0ba20cdc36885b50d8e0cfc3d582c30d251eae36887ab07f6303a661c37906fa0da466147ab866e1b442da86c70a920cfc27985ff0f5532d62da8b618d9617423c9c8030f251b4636391730da22d843494cb1a3b232ba5b0c33f066e0b0a39fc73f028e1b3c3944b1b88b2476a397c6d50e5d1f762d691808da32d848bd84c922e605741a4833719e207e43ee86d119611f76363833f066e1eae161868e8da345bc0ae86c9068a0cdc2fd8cb504fe322c2ac81db0fba2c6c36887ab234a11028f6c35107a20db28f5c6cd0e4a052a39dd1c10e7547a622c843f06ba479e8c887a6a3cb204c37a51e381fa039a8f0c6050c06477e11a91d5087d1eb63e387aca3a7474c2ac51dd8c12476e2ac843f23a71f74667c7e90f552d868bd91d30bee17ec5b0800b199d2d8667e91d902ba0cdc1a2827f19f613245b086d10fba45bc2ac4b618d921b1c3a987ab04662d8421f4b1b8d9216b40ed8559163a2c6c3ee86330da21eac22051d984da33fa8e9d17b099245cc36486c70d1e0ab48e9826504da191467f51d7888208dc8eac7ad0f8e1d528e9c6c9046e1d5436987ad19e211048e984810c85474e11b87550da61eb42208cff090e33628bdd1730d8e17fc8bd868e9997002c66551d19a0a0f8c67051cf84da46be2ac91af046d2d86303860916c1473607e80aa981f001c0058c0ea39709b411b51c98fba15628e3c241238b46e48e1c14b0e9e47064098724a37f33f48ded1b9237746bc2ac51b58d921b1c1a2833f0c4e46d412c51b9848208d2372c8130dc946de8ba8792a36b1b24363846f0c4946ce12191b18ab208d48d7c7dd235b1fa43a951aba2f206ba8d4c5b3234f0ef48cc51a58c6e18e459e51a3a3120e928d0c55907c61f7c8cfd19b074945ee156917b19f546763a1919b8f8e1e5a8ccd189074545ee8b7917b193d465e2d6917aa31345f43c951738d8e158c2dc91890d2233a426485a718ba327c67d9195074a1e5c369874322e60ad4657519587c633623c8c7810f21464e1d1835d0f1e46464098776a31f0084048807aa31b0d7c1ea518b892e190a8c4c2ad193e33ec2d3917aa2e7327c8b98cfaa30f008400251858fb21e0640a8780a3071cfc0d751818ab245dc0d8517f90061cfa8bec6cf0fb71f6c2ac517ba2e645e62ac91778e7e45d640187da8e632054398517383b606c28b8c3e3074945be2d68c9ea2db05040fb516b883608542c285dea2d30d241a281690341459e2a9854f072d) (ReplayFast.packedGroup 6 0x180434e86d30bb608e412b8ba90ae232fc5ef8c7119ea33641cb837d172e2e8c5cf8ba50a0612a420b858302921c94366877f07d22b4c58243e984220b84351881f10461b5c36c87cb0fda1ecc2a185dd08c20fa4241837696b303445ac810a900320544004ba98da61b1c364869d029e18942fa85f9163a286c65f85530a9e152424d8b8b17860e5c1ab8ba8a307061452a4bb3887a475411946d38d3a154c2a786d3072e15c456cca1b24c129ae24d827f0ef7034c06246d38d3a1b2436386d30ef615e452a8627030a17d458e477b8d3a1b4c23786cb0d920d241a2877b0aba15c465f8cd919ea0df45cf8ba31752160c3228ad904fa06823bdc69d0d921b1c31385f5175232fc66c837d14d51b4e237844f04ae02c400e8173047232fc66c8cf118e20524392872d0d9a1b4c3d3877b087a2ec61b9835a8d3b0d3c34e4ba98a92153c24d8b9d17173364678848719fd2d262689264963b32bc67f8345066e4a2256dc58715c1295609f857902b126762c18ad88eef1b2436386270166189234ec47514a9053e0a786c917661b1c5da8345067e1a7412d91b719f91a763bb817315b61a723bbc14f18e21a744ce86c917661b1c5da87771752180c67e85db14aa2c7411c8cbf06f22bf41ac4777995e053c638869d0d922ecc3638bb5089e2d2465f835d161a1ddc11c8605047e1b3467e8c3f0e9e1e9c2b8862708de17d42fb8cf119fe340c21e843f0c6e19f411b4b49995e053c63886c917661b1c5da8b8b1692181411f8cfd08ea30fa5c5c345067e485c12c4b5f87220da2586c35d15fb49dc0a44adb8ae249e250dc6cb0d9206442ce49fb829e0d2419f81d117c22c32379c6df0de51a760a78ad3029e1b245d986cb17622c3467a85810b062e2c56d801317c21b2c5d889fb083e1b1c5da8b0d17be0b84108814f0d7a00bc02b8b5f011e009401186eb15fa1b5c40f869c829f266c3648bb30d962ec40a78adb0b06286c0ab857519e9287e1bb91850ab1286e3648bb30d962ec40a78adb0b06286c67a46cf8d9e460a50dc6c91436054c365814f0b39286e3648bb30d962ec40a78adb0b06266c3638bb51692056430285790aea33da0a7ca1b005e050c4ce86c917661b1c5da86cb17621af450f8b8b095a106c2c081c1161a05340a78b4906d2181416e828f0cb2201c36b87590492027c93991f58d921b1c2a786270bb617e423c4a6b8d961b242cd8cf48383084417081c10bc247d43a34a1f943600bc0a186c7176a1b2c5d8801313f604dc10b841f011e1bac36b8747143e2d240a68b0d05c2070250fc015143e004c4fd86c917661b1c5da8605143626744cd834b067e487404f80a114d6491408c521d8d922ecc258828f0d8e2ed416e81370286487250dc1430d922ecc3638bb50d962ec41a5833f250a16042c18b8b15b6004c4fd8a1b026e4a440a68b4905ba4a4c08e8a6b051e005450f84b1014248760688249243a1bf2949c6c917660a3c3638bb505ba1b2c5d8858315b616045c5809f04921d6436b86fd002a287c25880d0a523286c3648bb30d962ec494285811716160c56d801313f6266c1a5833f161a2fdc67e80310af229ac8d2811c94371b245d986cb17624a142c08b8b0b062b6c00989fb0d8e2ed41a5833f0c0a180c5a48ba9029a2c3450d8a6b01660472947c80d0cb14a362ba86cb0d92061c2ce5289990609fc13685a4a50b1b2467a85750d96066c2ce51b78c0a2d225d5d26906b91f5e3eb855896db15648db83a096c70d6493b814696bf1b245d986c7176a0d1419f86010c0a180c5a48ba904c6027c05980b114d6287c099850d05c6042c258829524d92d6638788210df92d4e36d87f0968301040024afd8ce61b1c5da8549067e0cdc16484f716da19f45d54ad386920cfc0e44a1b81f606cc018895780b62fda3c4c6cb0d92167400a859a8c5f19641c3880d0c531fcc3c445db8c5e157431445a58d961b2435e854f16be2d8c2ed8b53083612b42c08b5915a6255c50d8135052a169457e82110bc21fbc36c86ff0f0e034494483868b4b1b2c5af86c916c6176c5a985810d8e2d941a4833f250a18145a08cf503921b2c3648153029a1692944c355250f027c23f52838dbe1ce24abcad319fa4a0c5698b590bb61b245b186c716ca25544ab854f06920d1419f8605168202c423f82630af600141b4804903994a0e5698b590d962d7c3648b630bb62d4c2c086c716ca25542a78345067e33d467e8605168202c423f82630ae6066c0ab4ad38d961b242ed8ad325052d663638b650d922d8c5ac8603250b176c9418b1d19f94a0e3658b5f0bb62d4c3648b6316ab160467a4b1d8d961b24569c5710b3529562bb836c93ef009400245db8d962d7c3648b630bb6160c5699283250a00540098a1b13ee04d4258841f14aa2d549438349067e2fdc01a81cd15f929563658b5f0d922d8c2ed858315a6004c4fb801514364a14941895512ae154c1a5833f25120f741ec835f06c22fdc58e8afd00622954945c11b0056001258ec6cb16be1b245b1858315a61b1c1a4833f03a22c740a6862ea5131b2c5af841f0d922d8c2588135250f00bc5abc08f0dda1b6437f80ce8bb71b245b186cb16be1b1c5b286bd19ea0e4494185db0fde1b64404928516ae2d6430184a90cb12d5e3648b63250a33d41c886cb16be4a0c2ed87ef0db2)) (q (ReplayFast.packedGroup 6 0x1b645fb86d90d960d2419f80370db9021603a86d7103e1b1c3658bd705c614343648bd50d7a02145e286030d4504962bd836a810b050c03a86d7103e1d643a386c70d962f5c171850d0db2272c4e686c917aa1af41a4833f010a0eb40c2812516961814147869f048e00142d28027037e1b760e68b148b4b19cc365833f066e0b1c5c182b9056e312a1d6c6d90d96272c4e686c917aa154c1a58349133a168c5fa80fd0036315c92e809c824b021404f814300ea1b5c40f87470d8e1b2c5eb82e30a1a1af40a8814d030a2c540df81250c021a8a092c6cb139627342a7847f06d2049400241bf8d8e1b2c5eb82e30db2154c1a58349013a27f4018820f17d606fc90e8be6824b1b642a9802907b1021603a86d70e1e1b1c3658bd705c61434099833f066e041c06e82c316822b3203ac6cb02661b245ea86fd00ea2884041c4b1052a033a03ac6d90d921b2c5ea81251792128c03a89fd1842034c00780110b462fd461e80fd010901d636486cb17aa04945e4807505260eb457040758d96020c5a5812517921dac09986c70d962f5c17186bd0dba0cb43e586cb1396273400286c90d962f5425186c717ae143409986d90d7a154c2a48acd0a3a0c2c2a18b3b0832104c4fd8bbd00ea0ea420043ad8d921b2c5ea84a30f961b1c5eb850d02661af400a8b9f083a150c28e8acc824b1b2c3b586c717ae0b8c09986c917aa1af405f8acd0b4a0a24183832d01a61b2c0418b4b0e3604cc36c86c917aa154c1a58349075a1b744fe800f013a30842d1805d187a2fd407e81248dbb1b643658213041e2b849098b14875b1b2c008801513fa084c57040838e361bf436581330db21b245ea855306960d2436e8a21010614bc2518bc9017e2b342d28307025a017404e89fd0d961b245ea8083095a2e7c2518bc90dfa1b74510828f0ed61b1c5eb82e302661af405f8acd0b4a0c1c1968213002a2b82041c6cb0d922f5437e86dd14420a3c3638bd70c0a08e440386eb02661b644e589cd0d7a19645e780a7178a00140418c2113fa0eb45fc920f011d0eb636c86cb083210744fd8b9f06be0eb2907c6d90d960d2419f83370426083c1048ae1162a2cec00a8b9f038e10748c1808900ba07da610c00f00222672041c34b0d961b245ea86fd0dba28845e7828f0d8e2f5c35e876b0e360b8c09986d90aa60d2407e8085179202fc56685a5060e0494196805d01063082042c7cb0e361b1c3658bd70a1a04cc36c86bd0aa60d2c1a48acd0a3a150c093805d010a308604e89fc979f1b243658bd50dfa1b7451080d3187d1b7614781330962028406646d98d8e1b2c5eb86c917aa00bc36e8a21026a12c414a86d9169630841a5833f179e483c08c4bcf8d96272c4e68bcf0009483e36589cb139a49125e7c6c70d962f5c3648bd50db22d2c302804707d233f25a0c0df17051b665e786cb15c21b744e589cd068a0cfc00b920f0db209642bc8b4102ad2d6609a8b58a41f1b2c5e78ae1068a0cfc12e86d9813e1b2c56686c917aa1b745108295096204d44e586c717ae273435e833f066e033400286ff00461b64161876d17060b5c180832d042608344fe804116292f3e3658acd179e1b245ea86dd14420a5425881350d8e2f5c35e834524e6027c90b920f162a0b8406680c10dfe05a436c8b3b0eda0c2c102832ca42f49cc1f4809f0d921b2c5ea86dd14420a54258813513961b1c5eb89cd019a001437e80470dae29e405b850d08ea485a939cbcf068a0cfc0c28258a4db1b24363846b0bf21892930c32d019e1db4915c80b0dfd308653c850d014249b456d4c078eda0cb25e7c6cb139627340028bcf193e48746414bcf8d8e1b2c5eb8549067e0cdc0108023004a301c36882c909ee30845c1867d179d48763658349066e01740ec81f71675317e1af847e8f6704d4068808f0e231bfc40586ec8dc72f140598b4a8dbb00bc36589cb0d8e2f5c4e686c917aa154c00286dd0046009490e809f14f22b34099850d15b61c4436c87b30dc649cc62f85a507d202fc1ea8bc906aa11d4251846317891b8e36386cb17ae1b245ea86030c0a2f140588b4a8dbb00bc36589cb139a0cfc19b80050046009490e8a79159a48ac93985a5017e2f2428e92610d8e1b2c5eb82e30a1a04cc35e833f066e042438687150dc61b7438c882702521a7c180867305922e0a939c6c70d962f5c171850d02661af42a4830724e6042438687150dc61b7438c882702521a7c28b867309ee2f3a939c6cb067e0cdc930475d905a1d7262fc6cb159a0cfc19b8c5f24c3037c1618b82a4571b2c3638bd70d922f541a2833f0c02181412e8b4aa43b1b1c3658bd70d922f541a5833f0046011c08c83e9015e2f143018cfc97ff48ac08443ad8d96154c1a58349067e0f5c1d6802900560ea45e7809d02362ef44fe8a79159a01940708bfea42f154c3878adb005e0f728dbc80f230b1f4c3814bc3805200125d4c6cb03e6174a582c27d0c892b6e171810a933b1b2c4ce858115b52676365899d173d2b662a1808b0da61f3a3f6c69d0f911dfe1a5833f251602da36dc6ff10161f32369c6db0ddd1b3636f87c48d3b20b438c44838d8e1b245ec8bc70952105c5ef809f0d7a154c2a78cbf06ae2e941cb857f15b216445718215052617843f786d90dfe03440698a2487d3027c0a786cb0d921b1c35e85530a9e) (q (ReplayFast.packedGroup 6 0x20e2d1804919ee1bd436386c917b20d1419f87f10fee1fcc3ba87390106289400a8ae3052605fc0a180d3187a098c1228b4c81071c045ee86c70d92020c5ec46f580ea1b1c10a821715c6004c50045a380921b1c3648bd900ea1af45d2841b095a1bd451280d30b4633dc6098cd1187a1b741c3878b0fa61fd438285df22d6085c571800f14011c1636385530a9216ec1f5840717811b7602486c70a9e0d5422f86dc8b471b1c37a8a2501a61b245ec8ba5095a01d420d80490d961af41a2833f0b4606440cd800f04c628045a68217051e07fc2dd85df0b361fc42b987f30e324a3a0ffc5530a920d2419b81fe8deb1b1c36489d313aa1b2c06487050b46064400c86f500091c6602486c70d922f642a78345067e098c23f8b4d0c0e2f1a382c6c70d922f6435e8295174a12b409a80cf0e061f4c40786570c6201d420d87050eea1f5438c8543159e304c36385530a9e1524290851d0a2e04845e08bcb17a6315c20084eb09351c6603a86c7174a106c3648bd9095a04d414a80cf0e0a1dd43c683870192274c4ea834b0aa60d2400c8005013a010c0128bb50782339237ac55306920d2c04e86cb0d8e152419b8025080207dc59f85d724cd1b7e04f86dd88fe2f1a0ffc40703fe1b1c5e08075167e17043638bc10d962cfc2eb8067183518be3fa83e98fa61bc2082c217083e022a024c1050afe0fa402486010d8e1b245ec86cb0d7a0d2c19f862f0dea047453d8719144a0a5425886591012202c37686df026601d43638349067e280400b8217083e066c36e4719820a0fa43c446f5820a0fa436386f50f12289237ac02f020a15fc30086c70d922f6403a86bd026a0a5425886591012202c37686f52502280237ac6c9020a18bc1f486cb0dbf004c2ce44858d92121236ec08f0062074458c46538bea190a317c6c9020a0fa4242c6cb0b350f2627e83c8820b0cfc024834b020a047408c802313f5041624286c70d922f6403a85530a9e04142c083971749041636386c917b2041425882950eee29ea082c4850aa6153c1cb80490d8e121436f8a7b07d218043648bd900ea1af45d2841b0b0212b408285f90c4a113c3178ae3042a0a4c32c880910161fbc2f0462f987a1b1c5128b4d13a627540078005140218bc62b86dd004a00840548ce519322b3c60986f50b66038403288130f1e0e92317c6c700462fd4909803116310416363854f08f204145e344858d8e29ec09980490c021b245ec80750d7a0d544038653174a106c2c084ad187a33bc317838706360c941448293052a1e143c5878716ca2b8c512882d0fa6202c0078719101e1bb450080bf0ca2023c5e58acf01fa121409446538d8e29ec36386c917b2194c38ac293052a2b8c00a8a248ca7201c02486010d8e1b245ec80750d7a194c51284b1103e160c57180131402085c20f89570caa26745da835f178e028c61d871518692676099803316ad255e03a841f042e1b1c3648bd9096204cc404880f10161f4c3768703011e034401980a3176a0d7c5e3481f8d8e1b245ec8653144a12c43bbc1330c021af432c880f0fa61c0c0674653900e04cc1f486010d8e1b245ec80750d7a004400a8a0115c6085c20f858319de334438a8cf90ca617d4404862510160d7c3768bb50066023a38ac6c70a9e1524318848709362f2a36fc6c714f60fa402486010d922f6403a86bd04720a3c8fa83550dbe28943178715174918be20d8581095a18ba38ac3e9009247d436386c90bb629ec1af8011002a2ed45008a5500662b4c4ab46df8092028461f43e98d8e1b242b8857713f9041661e8cbb08b633ba024c6c713a627542a983e90092156c2ae85770dbe27dc1ea404980921b1c4e989df020a17e48da41059442286c2a78549068a0cdc08285f514d50416510857f0d8e275430083e90e2a207c4ce802f013e274c2a480050eee00940218a7b09e62b3c500810517a5288636387150d9227f65ec80750aa6153c1cb8b5517491c5636386c90a9e152440384750c4a17d424d8b8b1795012602483e90aa61c5423a83dc8e2b012436486c706920cfc2ed8257038d1c3e2b8856e80930fa402489fa820b01d420f8217026e1b1c35e85530a921404070810518aa1c5438787d310421fd437585df011616ec1f3805d080a2f024fdc6c713a6275400249f380ca2b3a4efc5792349273609982e30a1a2d7456d499d813e1b1c35e80dd0046043400289d3114204cc60f481f8aa60f72403c57724d91ec609f80048ed704d414a84b1019a46dc32c4759904e1f4c38a47478bea15ba36fc5530dbe15ba371c5770add0eb61d68a7714ca039452143ad875a2aec0708b808dbf15dc1ee46dd97ea315c07e8c3c8db30d7c1ee45a58b4a1b6415c82bb19151b6665282b5196d1b5e36f87228b4b312c63082b718990eb607180df15950dae15d81ae848f053c1a4833f17ee073412389df006e27ca123c033006a293203ac33f0db20d2c365807514f2047412383e90236272c4e68553000a00ac1ec424799fa0cfc36c834b0d9601d453c811d0d8e2f5c3648bd50c06181437141bf826649ba042c4a902660a54051926e80eb1b2c36c833f069201d40e88be1162901d604280750dae1ec436386cb17ae143436c89cb0d922f542a98349067e06fc1ee835506be15ec5e286030952118c0518a21002a07340ab41bf829e) (ReplayFast.packedGroup 6 0x4c4094412b826204aa046c137011904b6098812c8e731b1c39c4777827a1dda38cc13d0e312f2609f924889070b742414105826e0412366c5010d992f1e362927c978b10a491e4bc1869e48625dec78922f5046609c811886d30d3c1b4409d827a027208bc139022d045609c8114823704e408d43b786a20eda2f8c6cb0be117be36585ee8bdb1b2c2f645eb8d9617aa1b3c34f06cd0db61a7836c88930d4c224444786a6111a5dcc5b307452ed6362916a88970d4c225444d86a611321d9c35107650eee1a883ba82db05040b643b586a20ed21dcc35107711ab636386ac8ce31b24338416f828205ba0b8c14102e105ae0a0816a8cdf1b24337466d8d9219b2335c6c90cd5055e09f815682b304fc0ac4155827e05520adc13f02b51aae36386aa8d531b1c35446a78d8e1a9a380c34f0e011db60be832d0eda1cd64058734974b08dc3a981ae8ee70cb42a1922f0ee51da63b4832c973f0cb43ba8772973b08dc0d8875398561d4a5cdc0210122015a5ccc1ad02c2051a5c8c5af0b62416a5c7c02700fd2e3624384d117130e943f3d205088110262ac91750fcd100e0f081df1fb508062048547080507ee0fd833304012e0e06180d308fd2dce2d58ce88b9316a42e447f1883e150c3e787f30fe249f25b8c725028d2d960048c1496bf134c8d14b5d8992468a3cbc68524061e5a5acc00918352d5e2d48cfa96ab132415691d6969b154c2a78363072d2d2e6488c9906fa32325a0c64f0c7d1ee63d287f30f7128063658a011682161c2c18b8c96831b2c3648bb90b0a2e3a59fc4eb07752cee36384e90d1920663f488188da313bc3684a018d961b245004b33a2f21d12597c5ab23411c962ac8d070e492ca626a8b8096331b2c3638075179a19e45bd4b1589921102310c6cb0c412c4e3638b9d173219dc5cd4ae38b521abc40b4ae18b5e135c1d24adf8992205e342917d102d2b7626a8a6495b72efc59785bf17712b5e0dd81ae959f0f7c566c1d30bad2b2e0058c7695771a148f9844094f716fc8c04a798f121b2c5b885bf16e529de13291ae94d7121c532d1d3088127562d889d4949b16c48c04a258b661b1c5998b31144319e433b8c0e94032b7456f858115ad172635785c88fcb20543f247e18fc215624feccb1190527ee33f867d008127ce8ca8cfa93ab0aec8c0499d8b662db24abc5b3240d207e15d91aa901b135c6814809999631fa3f6c37d06b11fae580867916251e262e285c100e91e1626b877f8b5e4662310cb29172216fc5c640d18266028c14880d08c2b1854310856e8eef088c04e45c78b56171c1d0919b0fd5036606c80ba8e730bdc35547238852155a2efc6c50bbd1c66218809c8e2b1b1c151861b0cd9047609c811c8e0b088c0e6470385c61a82380c57316bd1bfe2a383d88deb12d429484230aad1bc62c9859500351bbe1ab841507951b76098840d00da1b6e2a187ed02591b3609982d501c6041a2d1c12909b21b34391453b826e00cc285810a890b04cc16f80310215120e36085050c121a8a1a5c241048a3aa20ffc5f906a611bc22540cd8a861b6c0664083812a064c00d40418106010401089fa8107154c04181ff07ae010401489fa83ff010436389d313aa0d2c1a4833f176a073458c8bf7006e29ec92e811a8107020c1c880830ae61212041c9fb0082017436386c917b201d41a5833f0042009c08d8a7b0266020c2c08583174a2b8c00986f5002a2804512841f052a12c404686ef0fe61c0406880a3178e0d7c12341d187b20d9a041ccab00821b1c19f8337004e0b0c62b8c99056a2e22024c29302fd010636386c917b201d402085810b062e9457186f5002a004c5128a01026a0a54258841f16ae1b1c03a86c917b201042c08ba50b062b8c0098a01002a289437a834b067e00bc024818503fe16ec041809f023a29ec01880a1163205345a6408380ea107c36386c917b228942588295026a1af406887030fa61fd42ee4049805e01d436386c917b201042c08ba50b062b8c0098a01083e005451284b1052a04d42a9854f0afe0e5c37a89d313aa152404180d10dfe202c376808d009207443bf840113e62f020e8c02f0d8e0d2419f835f03a1012602486c7068a0cfc6228263184a2d341208c2c81070124363834b068a0cfc04f811d04c629ec0508b4c80831b1c3648bd90b461c542d186f501060e4429d86c70082280409b84830fa61bc404787050fee1dd439c87f10fe6203438186c917b21af436e8ae3002a066c51284b101a2196404f87188e0b01d435e85e08dbb00bc363855306920cfc0bf814307ba07460e88bb5006a2c62241c6c7008228042d18083072214ec37a86c917b201d435e87370fea177c2dd81ff02ba0644571829302f901062d1808307221b1c3648bd90696154c1a4809d002600445718a2505261c1402086c7176a012403a8cfd197e120c36e8c3e80831b1c3828bb50d922f64258802f0092274c4ea854f08fe027c002803f008229ec58c850b05be2d62382c6c713a6275402180048dbf028c2838b588a77012436386c917b201d41a585530a9e0d2429d8537083e105c5008bb5013a004c008804f009a00bc5718a25163229ec14982df16b2028c36f40838b461bd403a86c70d7a0d2c2a9854f0a920d24609839719a21c1404185df083e104420b8a0117822ed404e83d10801)))) (q (q (ReplayFast.packedGroup 6 0x7e40fb83fb0ba12cee2ff8b3aa6730d44002533790321d0299ac459179d4cce1e18b6ca663239c47585bf11a54c9649585bd12491e268bf879303621e241d2473f8e7e06ba394c1470e5a4c94394532f8d3a04b259ac6c7163216fc59a8b20a65b49ec3b84bc7978e18bc082532b889e49a6934835a966b16fc59a519fa33e1d0a588c2b7235d2b6e58886cb0d922b6a994c4d108814c9e2688a64967316f459c5325a33645fc1d2932393f606ba8ddd1bb04652cd633c8b3496470e9c2784b1f963e1b2c59385bd16454c862d58b6ca63f0adc2d891cea63b19e48f0531ba30a033a98cc7d90f9e162298bc1db22ed32660dd8c98a62b2d4c4194b2d89920ab43484b2b8cee468a588c7890d961b2459b85bd16792c3e3c486cb161e16fc58846218d9618843c48b2b0b7a2cb2989c1bb16e149ae15b8ba4899f0df493543cb8a121af433b84cf00ea105c1e587d1095a12a41ad5311853a19ba192c1370f961f24369922b011a0c9493f530f822e046c17780baa61b0ba408d530b85e60732984c21f0bdd4c1e2ff84ed08954c1618a9303853609fa652c1d319494c061f183a0a5ff055c0ac81b304724aba91cc2b524714bf634f927b24754a3e132928ea5f7113c264844aa5f309940b752f783a609945ce4a7794ee05c265bccb702b54bd6240929aa5e715d42b752f189da4a6a977c00b21054bb60058d76a5d70b0c34b4ff580123fd2974c35324894b9e1a9925ca5cb0a84971c29701814b86176821906994b7e959868ea5bb06cc96dc19b0aea055a0b3c26d02cd4b661368232a5af193c30652d5885617ca969c49b01854b4622c8e90a59f09940ac8157047206cc119875303594b3611285eea597030425c849aa593034c05d51efa3de13620c3c18702d94b1e91086b8a58b1754115807aa58704fc1a7925ca583092c0ac424d849a295295fc44f257b132421f52bb885a1dda5eacbd50e861d545fc4799890210f2349c6930f314ae60e981b0a56f1a5c34692b585d61ab2959c2f10d594ac614e866ca5534aa402a46cf8d9e1ca2957c1af255b1d4c11a52ab856a472a954c2f3039146ce15a91b2a54f1324225844f06b94a960048ddca547028493f52a189be155a94fc57706d14a762358448a53717fc2265299849e18aa94bc023252b043407952938b6a1c3a0c7c18f04e205ba948c11101e14a3e11c8232a5170f8c5b65289885617ba942c4250bdd176e11c85daa5030e9493ed205087d49e60f99277832205b2939c5b50dc5062e0f5818b02d949be07981390aad49b622e843c8e1f17dc3874c8b89a6322a92cc39117811a4e36a81ac8d231a4c2b18690a4af077c0d65249877a1c0291ec3e306ed48e61368b9ca45f1c84196521d87be01fa90cd22d10611d963908764a42f1e943e55215877a113c1b6520f896e19b2903c34f0ae615ba901c0d3003948061208232a3f709fc14d80c2a3eb024400d4bd58f5a466c2698bb9087e0ef42278bd4a3e71dc48fc86cca3b309940b9816ea36b193c30751a599ee45ea5e7cbcf0ab146860c2816ea32b1f6c8e4917f235a2fe28bec18502ad33de15f8cf6a2f717dc8bac5b50d2d45ae126818314a9341e121823299f315ec0ad4cf785820d32677c4c501753396128815a99a307ac0c0816c999706140aa4cbb830a05b265bc239046932c62128cab845217ca652c26502e132663ed917f035a074c3eb91c102da32360b9814699170e9490287fa98ff07cc0b64c6185ea1ab262bc23f1855315622e8243176531361328c3582e205bc0e981731869312e615814b04ca1ca40b8917f03a606b2622c4d30ff60ad43d491d7187b45fc61dc2650362074c0b84c358e7e06b2616c2411857470c1194c25828e06b4610c17303a605b260fc02318270d3c00246e3869e17dc3714bf9856a2fd611a81af04722fae0d9815a8c7f193c3ec88010c7d2f9e17381cc97bb116421e46dd86161b725ecc0d3016d2f5e3e8883497ab15ec1b64bd3827e49125e7c7ad08792f368e987fa8f231e441d04b3f8c1208d2416c13f0bee4762410c023021a03da40ac4d3056a0e9411b88138eae1e62405c4d307491fee26984408ff317745a987ca8fe7110426486968b4704c42d147e98266495a0e8c34f03a11f8e1a992388fbf04cc8fd46df89561b7a042c5070109070636081c08fa704cc90047c780562cfa068c4ab01a11dae361876a8ddf140c37747038d821c0a3e1c6c924b11dd636492148cb31b0c32c46578d86195a328c6c30ca104260998108820f04cc083410b8266042a35bc6bf0d6d1ae635f86b88d671afc35946b58d7e1ad2043c137010d022609b80888cab1b0c32a408f826e023a045c1370115178636285e0819704d406540cf826a033a34fc6c10d3d1a8e36086a28d371b0434d46a18d821a822eec6c50bb91c5e3ba87168f771f4c3e1478b8fa61eea3b3c7d30f151c863e987208eaf1d9c3ab46e78ece1b9a385c7c70e151be63e386f88f4b1fcc3d2479b8fe61e6a3a5c7f30e951ede40587b68f0f202c3c347bf90421efa006c82d00191ef641687bc8fab1fa43fd47098fd21c2237bc7e90ded1f3e40a87e28f9b204c3fc45598fbe15622a1c7d50a851f2e3e785428f931f342a147718f96150a3b7c7c90a850cb63b8832c8dc31dbc196400d8dc200325e5c34f230d049e09881268253) (ReplayFast.packedGroup 6 0x287c0b9824714f618842ba8c710ae233f42c48191166d16263028724829f1b2c36486c7029e16245d78a49175916262ae855b0b7e16f42c48acb981e340a524c6050c062c32406cc710d921b1c5f08bf7028e0f0c3968b0b161249d4301835c8c43091c53d8a1f0d96154c1a48345101a15dc2bc83d503422b4c64f8cfb18e232fc3108be117ee30d41e19169029e2b942df8b068c4333d467d85530a920d2419b8b9b149210140fe86208e4b1c940a4480d99ea33ec67e8a1f101a091c2bd8a7b02e632fc524855d0d924c643278cff0c8612042ac8783247a3362524c37d19b120366388cfb15962f842b0855f248a091c53d8559233631744f983a514922032565c24714f61f5c8e08c8d143d2aee269843e94f72dcc67d4361848e154c1b083d494931b1c2ae855b0d1a13241238b7323451e26363855b0aba1a3c156868d0992091c5b987890fb5289691687c8943f091c67d8b730aba156c2a9854919d20ffc4f98c9f143e303c6818a25267a09945888cae943f074c0b69266940332bc15b8c9e93f711641ad4807a35a08ca3f1c023021a01623e7c1b316e11b4622d8baa848f33641238cfb0ab61b2c2e883fb16c918ee02086cb0d8e2ce459845a3821a02f2123c55d0ab61b2436385a31a061a343688c83160a091c2d18d030d8e15742ad868d22de33c426491c9199e2e2c22045a3848e33c43e78c5d0b46327a2edc5bb16ae1b2436386af0fb21f848e4804110021d5c667863b088210f430189fb089e33f42ed82348f9f00ac3e3c5610abe00122d2c6af1575168e2d680dd0a920cfc19b867309aa0aec27a82c9170229ec58c43b183be46021d4c02b09d60ee2123c55b1676157c1a4833f066e091c5b087c7059216941d481fd07622d6466e43b194f22c7a1d4c5610abe2f0a123c55b167610dc2b0855f0d961b1c2a98349067e0cdc3e78497058a00140158029004a0ea41d885a5246a0274923811b048e168c5f0857b0fc5168e57f8b0314922c0454585090a2a19dc070830f0b451f8e5f0857519ea336465f916706fa169419f8337058a1b245b58b69193e33fc6818caf0c6a16c48d747cf8ac2157c2ae844d07620012329c02b2671175e58791768b131f6c8cc917f13f606c203ac65319d201d42bf85530a9e327c67e85b30bae32fc1cb85890f9e4d0467847cf8d92201c3e7918b19fd1f3e4038353193e16cc66c86c90d8e193c4c38ba317421f642b78acd0f02340c1bb85b513e516262a785530afe175c1cb865319fa33a464f85b300ea1b24363854909021f8c1a988070c8633fc327898717462e843ec856f159a1f3c68185890b6a27cc0b983ff1401201e64f86c9067e0cdc2fe85ff19fe340c1628caf0c9e0adc5b447e3890232fc67e86c90d8e153c6788b8b08ee11643f086430bf632bc5c98b97172a1d5c5958d028baf194c67e8ce9193e16cc03a86c9195e1f842eb87570902201c61f87e31716190c2fd86491a06099458847e38aa61524236844906da1f8c2b592e907b1201e2408c9f0d921b1c1218233046a099415682b7056a19246818c5d171613b434845d7993e16cc66c86cb0fb21e04004800b06ee305464183df13e607cc2eb465399d2336464f8a1f100e194c657880719e20d3c2d9800b0012320c60a8141188a497462e46538d9212043298b8a943f33a464f85b300ea15fc36486c70aa6153c65f8397143e17e49954a1f997e1b24363932b0a9e15242fa85f709362e2c68184f1162527f62438bce9013113c1ad437f8c66287a03ac6cb0aa6152403a837f15b616d42e985d103a60f7c2008ba910121b242a78549068a0cdc5968acb0bfe17ec24d8b8b04fe27f45ad4acb86920d1419f8337181e2b2a596cb2d19212b6e03a85530a920ffc67d837f19d227cc56d81d3193e2cb62d986c70fc2156436a919b03622cb41d24b378d961b241a4833703f2499c59b4bb78daa06c25a5c07100091af612091ba8b8f02fc0b740758d9201d41bf85fb0c8a4d4c321437fa572340a03ad2b91a064d4436391a909921a3466c858100ea15942da837f0c66193c2a9854907fe169c2bf86cb0a9e171c5a58c971942328c1f1880709362eda2e3c5530a920ffc36391a909921a4415687e10ab21b548cd93230aa60ef41ec8ce900120e840d883e303a6463c60d437f8aa615241ff858100ea46a428a84ad25721b2c36386bd17c633b46708d0523a20dfc6618bbb077a13fc2e387d1061a20d435b5355830a00729a9c3790aa6336499183d90012305404880bf003146a68d48ce8a6a317dc2fd8cfd0c9e33fa8d4ccd9193e46a49914bff82660b7c01b8bfea63b04a436b8542965719dc33c86c90d8e4c7411a8cfd047217d43134acd8cee19e42d786cb16561f843ed83df0daa1e240d88acd19f54ae66748c9f25720ef466c932386f20df499152b98b5e15648cd87e10daa2db44f985af0d960e845dc83df13f64ae42eb532386d232fa567c5af0fc21f6c36a879326461b2c0d68acf07494d3e3e687d6829b05340e4534d856e06c2607c5b30d8e303a3d5c7ab07414d2e369871e981f1a3434784c9055a303a9a4c1a100354d1e1228148a68b06ec92d53438b662e729a0c45924d11a4e2d9869307412f4636486c717a219e45be44098812172299fc5af16d94cf61a4833702de07e2995d32b0c494cee3658349066e)) (q (ReplayFast.packedGroup 6 0x13542204bbb804e047407841cf802e007421887768397072c19d81ce975f0d0419c8297039a05525d6c01d002e12d42188260975316ac9804ba3842e107c2ef4711852a12c4067871101192e861a983510a5210042a6849a972f0d4c25a849a972b018c185812c97270d44211840097170d3c2a38545072d2e1e1df83c10f912e161a7835107a92dde26a843e8387070c0e2825e96e710f48f3835a8e6749ec3994b1f963e17c45b5c43300352da62db83fb076d2d9613b817096c306148be8cbb19a205640f88b590081061e0c28575030e05648be816f062a0a5c0204b5b8af605625accb4716af005c38c9354967b2cf45ab83e707d642425abd0a507ca425a5a6cccb052e46825a3c29b02dd2d16355862c967b388470b83e31c312cee10e807301392ce634886970bee1ab259bc5d10bb2087c2f94b358966098257fc52515fd2cc61e18358965b13449404b2ba65a1a7a594c4d1087d2c9e0cb8156964b065c0ac4b1f885e17c258ec185162d2c660f98170962f055c176815896270b940ad440588421012588c6450c9612dc3384b0f854a0302585c5270a521132584c48719152c1e274929a960b10cc581c22b0bdd2bfe25a833e95fb0a64572c22105ce097a56fc4d70d092b6e22f835a95a704f409d8185002d2b3e16280f0959b10bc2f54acb896629e6294826094ef16c45884a638ba61764658816c940313a41dc47e5804202445cd805505e604623d8c5d100e6174a3bac64125611d6625b866e8e4714d429e853f0cf20c0c97e46f5892e17f422446c9854e1dd2363c50d006e04243ac86a08c9308442ee463b85ea1aaa2e5c5cb0bdd18de2f985ef0bb71aac2da870f0d59162608980b48aaf1c0423f454f898a19c22a4c5b50d55010602092e0879701048d2434d808249ba1a4c04125410d160208cf6867f0104391433780821bd2166c04124850b2e020924c84c301042ab425f80820d320d5c2b7057639b20a7c2cb065e0b32059c2610672097a03ac48706ed01060208c7100ea32bc19f8cfb22de327c0a791c90fb646bc8d6917f04ca08d4059823917d606aa020c075195e0cfc67d916f00820cdc2fb91be80eb32bc64f804100ea1b1c15682b50d2213bc62e433f808232d41a28074866f01d402085b90d8e0cfc19b868d0d1e13bc161404180ea0d242b1804116c20d161fd863a808333ec1a480410bea340c5ab87e10eae33fc19f8337058a0d141e58d030d92327c65782b70bb608dc31b8b8680830cfc19b82c5008102ce0e9817124cd01066818a0119fa1b241a28b8700820f2c21b8d0316ae01d42a786030c0a1f945bb8b47005611ec0598adf01ed0d161e58d0316ae0d2436486c7067e0cdc2c485f5058a327c6578cfd056e192464f8d030692162465782b7079617d467e833f066e0b1421b8b5700ea0d443648549068a19dc8f08bd109ea47740158b450f62096a324cb850d9246bc3f082650eae192411a84810c0e2f3a1e5c3491a06298c67885fd079633ea531c34914c617f46784a6394c633c402083491a061b241a2833f066e17e41628c9f195e33f458e82b7251a2e1c12d8605168d298e67a833f066e0b141a48d030d9233c42fc8c9f195e33f467f82b70c9e2e1a526c59115911b2e0708a62869301d41a8814f0d960d242db85d30ade050499d47e598ba340c2a48cf109ea2ca21a4c34919f6327c681833f066e32bc16282b714f2327c6818caf0b930adc526434999f6340c64f85b1067e0cdc65782c5056e0d242e481d314ed17261ef85c88e7b2b2c59245c9993e340c15b85b10d9206c45ce873d04ca1f9432285c919fd2b2e593867716410d2667d807506a2053c3638349066e07e49338b2712222c9433b856f075e2cd2549c17316e127de1a889f68ffb1eb43fe4a7b856e46c2524c7570469288657e835a943f02440294a1b8a460c3c92749ff861e1ae24f9c26509023152406c4ed01e51f3e5148a9301c62a2a3cec44309e51e2604880188e4b1b4c3894621857606c203ad25f0c42053c03a8cf48c431884641463b96ca3362310c14f1435175e01380788b232dfc06f8a74848f0adc5ce414f848e053c674436184ca19120a7cc9f0ab61b2c0a785d107be15742e981d3181e340c2ad86cb029e17441ef85d303a6327c2a9836118ba157c2b092448aa7135c15d917286c3156c365814f0ba6074c2e883df0aba0d846078c9e86c30d846818c9f17c22b3c0a743618af60d84681855b0d96053c2e883df267d0d8665f83c317ed053e1b08a1f0a9e053c2c885530af60e5a1b0c14f143e16441b085530a9e0d241a2833f002600540e48397169a15dc2eb8be100b6495408c825b0175175e2a982470a920ffc19f8349039233ec5b985d7193d162667d8d0307971abc67f414f848e33a43108575048e29ec50f817318e21f3c50f862113e633ec12385530a920d2419b814f07fe2ef431d819103f1053e1238a7b19f6327c50f81730c4215d42a9857307aa15c467e8cbf101a1c945108c71029e00bc2bf85610abe1b2419f83370796162458b81a3170e1e246444729a38205221e5c24714f633ec64f8a21077e2f7c50f81730aba156c6078d030e5206d42f087f507d21e744ff860502921cb493a919b07960e924ffc6c906920cdc59e8bbf03fa0174039810513fd28862ae855b0b7e16f45108aca8e4b) (q (ReplayFast.packedGroup 6 0x40e29189fe82030cf42ed40ff8276053450e80d116fa12c414a831b0272297409e89f9156604bc10b841f023e040407f81030f65047e09d8a1d027a27e4559811f0e210406090841f042e1dcc1968101230a49fa090c2170246048419683e9230a1b82068c31b029a04ec50e813914ba04f44fc8ab3011215441a1812f067a0b6c0688291051a2b545a1916916f60eb420f852306fe1ab433686c90b2218c45b3850d095e286a1bfc13b143a04e452e8ab3025e180430f861b16ea164428384ab16550c6e09c86bf075903460a6871505b60c6c09d8a1d027229745598089025e0cf4196923b230a49ec33a8ad501a22dd41bf86ad0b2214343814675829a1c5416d831b011219d238acab302721ac618783ac85b704e40a68a5d15660cf416d82e316861c542c846758276287409c8a5d027a27e45598551025e0cb491d918524f619d45b386c906fe2dd42558a4a8ceb46141f484af14750dfe30086190b22143434f431b827a27e4109821715aa45a45bd414d811204f4097813906fe053406f82d513da0c6c297853d0a6a12ac25784b115822af45638675075a1ac44088b9f0426085c5438597158920462a88291051a2a1c551861f0d911ac62a88343106e20a435b86310cda180430c8a608ceb04e4522431b829a037c044813906362a1c1d6837f052204f406f89ed04260b540978555068e1afc1818811173e0cb407e883707d2023c298841f0d722b142e5c5bb0bdd0c6e0a680df027a27b41bf8089025e04e419e88990b960c6c1438295051a2a9c5638aa322d22b1420f83ad0d6218c43208ac30a361adc41a87d10cea1c5630d86ac8d6304e406f83ad027a27b420f82d50aa20d0c09787150cde4ac433a8ac90d2215fc3008d090d3e20944138b530fa21ac45d145cb8272172c522c3030759172e0a680df113204f44f68089025e04e419e8555068e2914104821715322b142e585ef0b2e16ec2e68abd157e0eb459c841d0a3e1aac35c867517ad298634f8ac8948b053406f8a6115460dfc097889905aa301c9158b9f10520cf452286ad0c46292c5604a61825e053406f889905aa301c91592a306fd292e051927e948b053406f80890cea1c0c56445978aaa0d1c2cb85f2947710744eed27f01fa023a44cc6c50d862b148b48ac6829b0dfc09e812f02720cf409d8a3b13ba0c045308a750d5a053430d861914a602e453682d1051a02942558bdb102229148b48a71042e2fc2408c21317e1053609c813d13ba0d1c2aa8a6114ea0dfc5398295096205342f98a71042e1b0c19e86ab0d5a17dc51d8301011204bc34b83ad0b4e16e42918c9d05622e7c41b86b90b7a468c673414d827229cc361833d0d561ab43008a3b060204f44ee889b113204bc2aa83470afe4a4c2b886590bde20445388217173e0b4c1688a4b14a605342ce4a618d3229360448a138d223402503c7c9140b1edc24647f7827a27a410b8ab48fd704e455b80e114c11b2e09c86ca8e7b04e409d8a0501c22842370c10501fa49fa33ac0df0a1a2b221bfc1390276284c06f8a06864b1b0c14a84b1144a195a044c33d0ce61aac09e812f027215541a3813b075a1afc5268e7d156627e45bf8a5d143a148c28686e106fe083c10b821304121fac5bd8ad50e7a4b342f985950b2e17345be8b6716de12c420e80650f960c9436980fd01110dfe09c8a5d067a19cc3558b7f0a1a0b8c5598523061e04ec50e813d13f21afc0978555068e2d3c1968b9f106e47f431887f716f617cc1bf8b7d0b262d9c20e84af0ee50dfe09c8a5d067a19cc3558b7f0a1a19d455985230276287409e89f90d7e04bc25887d1083a104c1bf8cd48fef04bc5cf87f70276287409e89f90aa20d0c20f8ba30ee615fc258866f16f92d3e5598523061e04ec50e813d13f21afc2a88343025e0a441438295051a2b545a78b7d168645a45bd841f22de19bc67886310c822dd48fe8b79093e2f5a8b7c57f0b32177c5b387f5095e1f428b4c555068e459e2ca85f28dc30cf433986ab02720eb45268e7d14ba2dfc1718ab30a460c3c09e89f90d7e15541a385bb0bde2dec2df8217083e1cf409d8a1d027a27e4559812f068e0cd40fc81fd00ba3e945a7816915aa0a4404686d30dc13e961438e87a45e04b2526c1390cfe19e45264e7d827219dc365c6cb15713416243926c8f230f8c91b836d06f20ef43c8923c9a07029c1ae4cff99fe3a1c22d8fa499ff116422e8e7c99fb06ec0a34cfb826604dc09889d9002228c201cc133026e00e2659c2f7015e0472639ccb3048231ca67bc4a10a32150a67ac051023933c6151861f0ce133b613e8b1899d30ee421083ba99c310942f84cdd8af611b41b64cd98156330e0718234997f1d443d48235087e08e465ac44f017932c62d685588ac7158c22643b587a20ed2657c5b9256d2bf6188815b15fa2952565c4210bfe4a6c565844a9947116c21f4ca18b6e0eea092c34f0249327e37b872a992f149c1dc4c9186020af43b2812a991b15541ea8c89827a04e402a45a58b521692641c13b04fa0302638c13d00f1317611f8c55a38608d261fc23f2361306e11f8234982b196c3134c0f977216cc8ce4bf7820e04a434e870c97e349fc9158c0697c7148c187812a97c30b8c34f4bdf8ae2196c2d04bd180162fc259dc42716752efe14f829702dd1e76292879c977b) (ReplayFast.packedGroup 6 0x2c71c4a4d88ee12fc05a43a58b660e92525ce43148b16cc7054a4184824b6251dc4b9017528de01283f1079e0eda519c49108911f3e27487cf15960eea518d27d074528be1be9268944b39742d78e42943b13442d791da94371204132864d0c8d284e15c84d523ad280627a804893ff0ae426a91de93bf382c2d88e5c93bb087c0fb49db826a3e923c8c5ab0f2122660c28b568fe31b143f84591826a164216bc13705ad155e25f8556911b04c450d48298a162ffa1a6c023069920562d98814864b04d41924827881e33da412c18516b120465698b608ff315e457e46fd8bf24a72358c2170df9082e10586b08fef0a645d747eb8b6a4842363c2e10d8d0f2620683c88d970a9c36545db8962176a16dc41f05b51f9e2868be08fbf16d42e843b5804a0ed23e7c5b914011f0e2fd864a8eeb16cc1d0475d854e1f0a39ec2f319e91c9625e8cf0830f2b4c0c346c989821b222a7c2a90a9d1c8e25b87748e2b15ec1b44711827e277a381c42701391bf620f808b0c5e0b6a376c27d02e11b8610c81f68d9712f43e140b1854202c412e46b18b82177a351ce351caa0f8c720467584360c540b481f68c6f0d0419d82588bbb033c137875d0df5176e14a86568b2f49fc23192270df91646258829524c113fe390812c899b48ac06744618a1a1a8a204c5ff0add0fa606f8a52875b06ec8f5437f8b5a4c5a18ec5a908110c6e1fd8ca085b7085c2ee42d7842e107c3fc42b1856e16c48d54049827203d40248c5a84c71f1436b8128823f1c9404741018ae2196c2cd40ff8ae2196c2ce40d18fce0e8a05cc4d1233102261f381df0d2501262a88343027a04bc09c833d0276022406880b901ca038c50189d9009228f43628217083e03fc08085bb075a047c18186ab0d7229044178833105613fc16b927b16a61dbc34f85df096218042bf8671147d0536606800b18090406044833d02021ab45094123a4f61a82080c0ff0272034405c80e5027a038c4ec8049147a107c10b86c50276280c044812f0c02040452084ff05ae1a7c41387d1095612c451b8a3f0c3e28b41d6828d0e45040607f813901a202e4072813d01c627640248a3d083e085c362813b140604bc080861b0c4628fc51b8295096213ec3e883ad06060cb41588c9c82030cf435580ff0272034405c80e5027a038c4ec8049147a085c362813b140602240978555068e0cd451682d1051a0eb459c83030b720cb45cf83e9106e1ae42df8a2b03fa0174082802f07b2073451980350f9d03fe068813906fd0126068813906fe034405c80e501c6053407f8139110221fc2aa83470bde17cc0808a4105ae13fc360857f027a04ec044812f0fa2150c3e488270e6e49c43c3869f009228c41c38355024628fc8b4801e8247180409d81391406154414a860324fe4a1c51b40498c02053409c888110fe15541a385ef0be60404520857f027a276409d8a0306860cf40918597147e289c14a860504260124516927f0286027c131414d827604e450184af096228c40918a3e81ff02e406880e501c604e4440887f0aaa0d1c2f785f30202290416b86c10b7604f44ec813b1406022409785310826107451a8a310b9a048c1d68a2b147e0c0c1048295258d02e60688089027a04bc09c833d0aaa0d1c39e80b9116628bc4f488b1063603fc3f58295029a14c420f8413156a2ab42f785cd0c6e16ec1d68a970d960c3410482e3258d0536068873d01fe1fac2588295063604e405c8a2f0a0204f44f48089025e15541a383ad0a2a1f442a1883505b617bc2dd86b9063a053216dc0d10e7a03fc3f584b1025e04e405c8a2f0a020c6c1d685150a860a5409e89e90fee053693886f313b903fe18d80b901a204e40a682db01fe0dfe28a83ac85b702e409c8a2f01a21cf42a88343095612942578aaf15622aa41d681230fee0b6c1bf866f0ce233c4320861915362a9436582dd01420a3418487de86ff048c3fb8ab5029a04f44f48347066a15fc2cc8a7f0522023c37683e90e6a1fd40be85df02ba16ec2df81f9152d0b6e09e89e9027228bc2aa802f00661b6455541238aaa0d1c091414d827a27a42aa8347083e107455a8aa90247164c2f940ff81a204e405c8a2f0a0204bc3e88543104e49c40688139017228bc280873d01120cf407f86010d5a1c0c36540ff827228bc19e8be115721ab430c861b155e2a6c1468a4a8173034439e813d025e04e419e813b01c2145c4ed83ad0d7e03fc52f841f149a1aac3568b390c0216e409187eb0c32186c52d8a51017213ec25580a50ee230dc91384d308c1048e19e8a4d0d562ce42dc855b0d5a180409e813901a203844ed80ff14be107c1d686bf0a2e1cf42aa82950962053416d858114ae048c09c80d101c203fc52f8517075a1afc09e89db083e0cf452686ab16721cf42588c9d0b4e022409787d1106a1f8408186d50b7e06c216dc12f19c619642668a24829b193409e813913b6297c20f812f0aaa15fc2cd8659101e1f44091c4fd09f629648c68a5a8243203c32c411f867a16d459c40ff82720344070888d111602242aa83470bde17cc0808a1281a304e40a68ab30d6204e40a68a5d156625a44b38555068e03fc5bd85ef0be604042c882e30a1a16ec09d8a1d01a22df42588295063604f44fc8089025e0eb429186b9106a20dc3e88b9f082608245b785cd1641))))) (q (q (q (ReplayFast.packedGroup 6 0xd440a085b90e1d4d0e15a9342a7e73e0412b8e98a7e3066c0ac4a1b88b20904307843d143608ca9f7c65b24614fb611c80bca7d716c40d853e982822f0e1a88bc2982b17d460a53e7890e4ec62d583e30ab22f3c3c1923d06ae2db21cfd3b1073d42e61be90b8875b16b41d653e580163f5a87ec5b30b5a43f29f1c00b1fc54f862d98fb8a7bf002c7b64a5f94be328a9eec5ab25014f6e1be848716e54cb62dc932ca31716e48c542ab833e0aaa9ecc5ad22311d8e3b182bca7af116c5d853d588b628729e9c4b30c8d4f460ac815b0306070a9e7c27903de05c29e6c2290bdd4f2e0038e3ca793398c2d58e488e8f16dc3a345a5890e169297ed2fd02154f1e269906297631f5c5e7919117614f169e291030b66415a9e2c5b10b5e4122645c48707c6322a9e1c4d52205474e2438bbd0b5e474a340c6af0d010e7e22d87af0efa1f84651839f06b94f062d787e0a77f001c70351cd889e47329dec29904fd4eee00e8019044e06829dcd1ad0b5a47229dbc0071b894d669ac905aa76b0f0c6ac53b389e601229d8c23f150d30f615b87db187a29da9d7c4790c59479e8f380a8a75b4eb483585a920cd4eb62d885ad22994eae7db85af1f8d4e969d290590b5e41aa9d2c5b10b6644b239dc1bb19fa1cec67b4b91a74a2e4483b53a9a74e457e2d785ab22bd4e9e89d85a922694e962d885b322754e8e15c907699e3064467853a1878606ec607539f8e0e039a9cec4d1056e45ca9cdc241272130fe15b8c3ea7331ed4247539782c608ca9cac0071c9528062d784d116350b1e19a833d058e2802807c4d3201d4e4e12189fe993b32740a44807900e45ba9c8ca870fc14e3e15d8ae2a71b035c00e538b8cb604042d0822925094e262dc83ba96cf2b4c5b3537f8bea4dfa9c3c2b9046d4e168fe9383825a4e0636b8836a6ff196c315537d800e37329b7cb770f524dbc3d7537b8cb6190a9bcc4d7074545f60038e3e8c7718ec3134b67963a32ec0c2917d02de056410c831516cd4dde15b8f08a6eb2efc020537384a6056a9b8c62d0c4a0a8c3ac536fa2fe1d5c5fc536d856a0ae47c644098b7210229b5c0071b654da60038dcaa6cf001c70b4fb184863ec29b2c74f0f9a46d22c8c6c30b21456e7e5857922b54d8e6f385791cb14d8615a8bb7a35e1f840b28bb6a6bf0b9412e535da6563eea9adcac726b316b489a535782e61ca29aac5ab0fc14d4e22f8e9aa6a316cc56353419ca615c472c533fa22215c488d4e6f9cde476611f91d8a35346a411b533d8666072299dc5ab0b6641c299cc5ab0ab14cb627783b8a65716b4563532385ea1a3a98bc09100a94c06145876ca5fb1d2c38952f9856e08da402c7ad10094bde18a81f69007200c21f520ba41614ea970c2b920ad4b662a683d50fc94b36115822900354ae614e8670a56f09948d050dba1b615ec7dc52b18012379a8ecc7e123761cbc8ec518da31a1f828aacc4d18ad2b0e2d98ac29cfb39f42bb857322a948760e9921c8ea70ad467b875323714a8e7dc8579226d46de2ed91b7019d4a866a28b9b1ba54a761b88358a51b052c0d38234a50f16cc940c4d30ab2468c3d68fc986ea1fea6decdbd1f9149f680c8571203d297e3d68a5ea4e341b42b890729f933f342b88fc8a4df44bc2ba8fb8a4db44bc2b891369577116455d526780123792930c00b1ee147668ec916ea4bf35342bd8d78a49f3e842bb8fcc9ee7002c7b9524d8aee35e2921c17919f948ee7cb857b211148d612290bea3cf47943a751e1802e1c6400e51b188b646c28eec5791a99474612082b5037631528e1c23f1a7946fe120823f1d4146c622c8ea0a35303a48d2c70b0ea946761218abea31f099458c518d8e5e45ba8c5c4ef077545be11f8148a2d3074c3764fa5856a46aa73ed0eb0ae24392720d0471e720ad48474e3582e20a640b64dbd8af215d48aa4d09830a31fa680c27d234133de15a81ae99eb13248ed4cf182de4bdc0b64ce7892648c25b1c01706f205cc5b14ce384fa05ba586c45b047e2c3264fc23f2375327664f80a898b7087412f4c3ba23216b48274bff88b2116c7634bf183662e6a5f0c6ad0d1d2f6e259847897af04640294baf8a4e13da5bec42107a92dee112822b00ad2de61dd852509e92dd617681c896df096c17780b696cf2efc12f4b6181f6039a5acc37d0b6249a25abc4b308fd2d3e172825a9463134c5184b398136015a595c5ad0fc12bf68e491a3199e0dd42204ad5986a09945d24acb8322026c1c9801a956f03bc5644aa38622097a528c3cf04c128b61888ab687d329441f48a2d01c62a8a1f4c0e507d129465288b4301c22a6a564c2e902312b1e15a8ac58fc246bc36a8c3a95870ad48de4ac1957a39142d68e04957f0ad411a4abd8b5616cc7064a79877633a453c4ab984e22aca55bc31302e12ad62a6847e956706340b74ab180aa0bcc02b4aaf88fe1122556c3e31c851336266871c955706440b74aa782762a9a554ce210482397a553c139016929d653a8dbd047e388a552c77d06b92a66132816a952f0524403c8070e552a1e397875714b929d612082451b6129ce1208a5c94e347048c887cd02920d6c2c3860e94db134c15a91de94c3134c1d14a5f8e5a1d5452ec14902e64be41194a5b8aba09f43e1816f0c8a124c2c78a59854e19c2529ca531bf1295e0ed8e0694a7) (ReplayFast.packedGroup 6 0x28f2191c133007e04c40aa813713b2003c513809919f61d6c19181330262289c2a0853f06520c9c0be87370ece0dcc1c2475b82aa00fc09981310e0b02fc51c432382ba4bdc0b08a2a838f15fc2c38a3f0c821d620aac133026a00fc0988a02822b3edc08a412f81d604bc0028867034621aa097c869034621b2075c87110e6001201fc135064604c4075803f0046208a075c137026204d419189d701d6282c179870481d704c409a832310ca218c01f8c9b025e03ac50888a7287104be0d981c719361fdc09b8131026a0c8c4eb886510c600fc097815505de14e450681a301d628420e3c131026a0c8c4328863007e326c3ad81c7141620f417482ef1422283c0d18a0d1982229e92e8674907b00fc1918131026a219443180eb19360c8c09881350eb6071c505813713ae04bc50881a3141a14e414b82991982283a0e3c2f3038d1d6e09b8131026a0c8c4eb8c9b044608745058a0d0346284401f8131026a0c8c432886301d50c8e06983228a730c5462d4323864600443ad803f0a7202fc098811d06760bcc6328a91151a009c3818cd3151d1cce11181c68a731d6c96881b306460044007875b017e326c0988155107a0ba43998a9d15422a6c0d18a95167614e454f483d8eb60472399c2e9036605540988733187229fa399c1b302aa068c61c8131150229f45428b3b150614e61b78bef0376319a191c75b007e04dc09888a713ca047419d82f305d20bdc17789e913de04c409b89e713c60c5441e883b0a720ca4193832301da49744f6867503ee19f44f0815d028a05ec39986a081db03b400248a78eb600fc64d8131026e20f441d80eb13d2068c4f182f302391d6e01f813702621d6c01f829b1412229c0888c9b025e04c404c82cb04be0c5450a88b3034622aa50ac1311936008c9229393034622a2453c131114a229c9224a09807e04dc098804b0eb720ec41e924480e30bbca1d403f80e200fc3ad809114291d6e3ad8a08942b04dc098883b107a0012460c8c1117e0012504c071026204d4411c86510c60012038c03f193604d409b8131004201c441189d700de28340d1930d1421208e01f80210eb7034c08b424990461d6c1244071807e008409b813100e2278c179811a80e300fc0108095261600fc0388095026a04c4505829b00220b2c0988a8b151a2a3c09a8a0b1936316415a80bf15220dbc653403f9412034c5048b4d142a326c08b803f013230bc14d82cb0262311c0d19393916222cc0024c4782623192617cb4d022e026401f8a09188e0bbc6174c65914a229c0024c2f969a045c504803f013230bc623c29b025e04c412f8315188d30be5048b4d022e013404c803f002204c419782f7185e311e45588a9000930be0fb8141185e12fc3e3800506d20d4c23c4c2f82620d9c6238c65185e2304a034c6586a6501a623c7c7280e15a43164b4d826e04c45a689e905d204640698a08969b28545048c9b01a604c409b89e30346279433a89e102320bbc4f3815518c9285609b813105e6285441d883d023601140024a09826a04dc09889d714122856179804b0235282609b8131026a275c64d8329064e0c7c299812f14164e4c50881a3141a19d418a821d03fa07dc50485bb02ba2d3412f82ef141e05140bd87351996311c41882bb0d7228525a6c131026a282c64d8297169a283c632c145188e0ad4632544985d20b0a3bbc04b0eed50e60d18a0c99e7013408d4cd386de334a660cc39141132e6216804d07b131ae1ab8f30988310cca1c4c39828a31aa617cc2f197230e422f8cf2985f3104617845d1981310622c845b1881511e1778258a88b0884985544385ee1ab29c9c2e924114b46177811ca43f0c2c0954aa3852e2a8a8f3c2b5255a33da86cc45d0486479c683501788ba4e4a807c1f116c9401e22780ba839f034c0e74fb7823602d2661ccc3087d3cce6e78e3f09ae3942798cf311e66134c26a90dc9e67438c26b90d89e633ce479984d11e613bb67db8ef91dde13447764fb7a43e135c26a8fb69e033c0480b8f0309ae401a780d00f09aa1344780500fa01e3c227ffc3a709ed3fe69688ff91ffe117474452d1a8864b44745544388be116c80a544185a250f2a1fc4330be150f61458768a87702b408c543984560272a1bc5f9089550d618a821f04bd50ce2598a78a86316d4346542f92ca0dd44af542d89661494130542b8c4a0bc412c5415a82a48daa14c42d0031509e2119425884e0062a11c4b728395086677862a87470f0c1d1541f81ae0312a0ec4c50185506e0048fdaa51716ac9455419858a0c44063541781e6053a902c7fb240a298294ac001252950561b68aff0895504e2b0829f05461682a08c931126a0dbc49d540f966a48daa06c1411fc5502e1e88368a81341040f08fd8a02707640ef9012a80f0504002535388b24d4aa02c1d903c240c252ac25714a9500e67483dc93b70c1c4ed46dd8a421b723f8c1370fe10b5e36282d6911b1afc446526b8b6249aa9acd33b26b110261a884088f9f16e43e74825868220924e6c6c1139930562b88c1486d716c41b5540182824ba2310c5b10c41082e208820aa65b00ac996518b8056462a51bc5b7146d4ffe09d8139016e309a9fec10d01e14fee150825a89cb13941dd53f98b6643ea9fbc2e705854fd62d68b2b0daa33da9f6c0fb27d931162d98c448e1f)) (q (ReplayFast.packedGroup 6 0x45d24f1c52906d2108440f49e1975e11324ecc5f908d6007a4ebc339053e3eda4bbc4d1234525d67ab82b71e41255e3fc83b9009a02da459c0071c0522ae05a80b70472113c5d9401f803e1122453c423085e1f7a440c97512ee15ba434ca3704c1007e00f941490cb007c9ba4539803e14e240fc01f281d11c600f84709017007c59a4807803e50d23fcc01f28651fde00f8a788feb007ca1647ef803e2a8a29fc01f0a7d1f3e00f93d08f57007c3e747a3803e29420e1c01f03851e1e00f8bac8ea7007c57f46cf803e1fe2349c01f15c9010600f80408797007c1e54349803e0d221a2c01f06890cfe00f833e866f007c19b4261803e098212fc01f04bd187613e816f0c8e163c153861d097a19c2068c5af09a2034218dc0290635173e1f18ae08aab4cec1d045518b661eaa2a5c02916d10d1e0dd86cf19f90d0e33c8610867b0f0c5dc433583761d4a163c70b23c505a623a836c827b090454b413ba3824d1a09cc45b16e501f62d5880a80c306ec4ab401f803e32b2024c1bb103d007e66a813b003e030c19a813d00920d0c060849704fe00642a8813d0aaa04ec4344049803e0d4c1a1813d066a04ec09c80c1002e030c1328173092e09fca038ad300fa0124013806080931fd4024407d8686007c09d80c1066a030c24b827f15a60d4ca03813d002e05cc132813900fa00a4030407d803e04e409d80c104ca04f400b817301860d0c19a849704fe2b4c03e80618012018203ec01f06a604e409d80c104ca04f400b817301860d0c19a849704fe2b4c0b481410a960cf42aa834724ba01f427b83ff0b6a1b8c636814d184630a46218ac3186d053611f880680c32fec6008061100d04e609c813b08da02da030cbfb047e300200fccd5003e1fdc641814c803f335400f86930fee04ec060827d00164ffc3d18c26803f335400f87f71906002c643401f8fee0b1c64180610aa20d0c09e8555068e04ec2bb85790ae20e5c00f40618b9e320c66a814d02760304061848104ca320c2aa87ef0002000c011802b0fd601841ec886506da113c23a87870016309c11c823f02b6318a432c00b18f232149d88c7c8b9f173c3fb401f8342007a2e7c13b018209f409d80c3090203041328cd5067a0cd416180490992173c00591d718920ad463a47f78aa2152c09d92d28feb0cf419a82c28fdf04e40788b5501e51e8e553844f04721e1e09d80c1018609942408bb28d2704ec06089f301850b1e1638139067a0cd445982c5005603c2163c54b058d173e09d80c104fa32040058ccc869b16cc0d640618fee2b4c0308343067a0d1c19a813b0182030c13f8497069a07320a6c00b190102261de8c0e80c3022409e806100ee31c42e783df03a605341a18139067a0d1c19a87870d26219407880f3055a13248b987ef18ed1e1e45388ab11651a4e1a985ff11010536663800b18f901860308cc700123042030c7a30a96155420083350dc2053403083e5000e31ea030c1b30fea1e1c03086928f0f275c1de8c890f0d275e09c8a4f00c628d23fac13d13ea01a44f547ef8016323a3d1c7ef191d1e1e0198bd117d1022619e8347039a04f409c8055077a152c2aa83ff18e206cc04487f5192502260448cdb19d61e1c60b408993ae02243d18c0c93af31f40038c10914f152c19e8335114d22ce2a5833d066a0b14278804890cb152c19e833510c922ae09c833d066a203456748a7859213dc024434d8a96008c1a648818fee04fc19e83470ade07342bd8c8c90e716b492b434d89e60d32436d19f035921a600b8191072d219616193b2907b17eca1847f7867a0d1c0e4434d8aa2152c19e8555066a01241a682c28feb1fd466d8c0d0112323a3fac7a30fdf002460447a38f0e305c60281db07c61a4a3c3c3e501121a4c0ec8c8488e311c413047058aea4fc2381c0bf0039150625e8cee8a7f15d45e48ae502b514ce25e844887df05bc10d8170870b06240f4816c865312e425f8448864f37c46fc83e31bdd0c8e15d82b71dd10c7e28f86bf042e16f491141c788f24a7c23d417f82fe3cec9e190f682ff05fc88784d71e7905fe26984d11e9105f63b881558f7e136a01fc17f007e04cc09b813113b2220443f815500de00120aac133007e04c40aa813713b2003c513817f012e025443f8cfb1102326c2a0853f06520c9c2998a2b0e0628f40e387a3063e05f4382832282fb21fc440805d070a1e34941817d03b60fbc191476786de0fba0e3c131026600fc0bf8767146a071c5214767826604c443f8881026e2d2c4ec431f8afe17ca0e3c787245a00fc09981311456055409b89d9001e289c0bf8cfb00ba0a6c2a0853f064e0c7c29985c50ece18c48fe88330f4a0fbc1b78a39038e190432b8a3e8ecf1c141c2857f0b0e28fc26293108e0704cc0988a2b026e27642a0853f06520c9c2c2870302fa076c2ef87f50ece002c1c247038b0a21fc44087350fde082c191cb4b146905fe0aa803f193615041948133026e04c419189d919f6003c6208a27147a16143fb8a350e062cec1118a2b145205fc39a87ef0bc105fe194832702fa05fc0ec81bb17c91fde09881330fee290a411c21d03f91c161b787048fef16142a0853f065216f42ef87f50ece0dc41c2475b8b7a177c1b9d3150d710c8e0aa803f026604dc09889d919f6003c04d8099144e0c8c2bf85850be6) (q (ReplayFast.packedGroup 6 0x4ac38f8b53174616f457d46bb88160bd417582f115d20bdc52380df0d8604cc35d8cd50d3a1dbc2568aeb085233bc57646bb8d8604cc57884a91d6d074617a82eb05e22ba418082f7148e037c3618133059e1b6457986bb03a21c348fc882b0d3a1ef4095806513e2334c57884a9010a1dc450b840f00222baa669c2f505d60bc4574830105ee291c06f87f515ea2bec33f86b907ce136a35dc2f105ea1b6457982f7148e141c35d84b315e1074617882f505d62ba418082f7148e037c3618133059e041c66d8af1095233540e88cd313e1336e17882f50db22bcc1758ae906020bdc52380df059e12cc405849519fd1b6617a82eb05e22ba418082f7148e037c3618133059e0cec25181290e361a7436b91f91dbe0424413876f005e2bac208840d15ee2bb436c8cda9dbf0bc417a82f7148e0bac57480df060204a438e87b70946141c57886bb09762bac1b7848f0c662bea35dc2f505e20bdc523850115ea098417a82eb05e22ba418082f7148e037c2928af315f618cc76f86bb106a1c840944edf85ea0bc419d85bb0b7a17bc57b4eb78ede1a7466a4e758a1e149c2948afb15ea2bcc33f8df38c661ada67fc1290e3647e434e86c302662fdc084809f08f233fc3b784ad09622bac50b835f15da004401989f099ff103c2068aeb06be2bb267dc6190cd933be17a82eb05e22ba418081290e3647e436b869d0a9a102c17b8a4702660b3c2858bf70212027c01989f1086610c42138af715d62bbc36288270ede2bcc25684af15f2285c30c8cc1092e11ea627c0df15110746167871b23f2042401786d705ea0bc405388f1089e286417b8a8d00222bac2538ceb0a861b1457b84331882497462781d107b933ae17a82f10676102c20a841b15da2bdc66dd2d524b20f7266acae90602037c0944c4f9432029c576869d00220d9c575841506ae129c627876e9433286450b80a315e1286605380a114312fee2548bfa99a704c4209806519a5281e21c8511140d334e29086da9053037c28e8828999b00845cd82f300a9331e1b4801b281632e2660c4c5055219b23b3c5190ecd32b609a84b10fa1324e1b7848e93eb107c4fa4c8f9f5a413c646c1bb1b010746227837917860742644c4b904c1321e1de835706ce35e2642cdf320263f7a641c1e103b6384a640c2e50626097a63ed1ad199e206411a843f0c121a0a63dc31510c931e61f181db22e531de260842304c131d62b385d098e30854106890498db245c4d285bf135504be000812e85bb0b4416e897098cb20d43908be298c737748de8dfa98b7019c1934c598ace178c2e84aa991ce20fc46e81410002159c09f88eb0ba216f40fc88d300f6019c5548de898930aa414e80c0988f25e4218885298870ef4000813f0366051401a80571a9930e6469814511d930de447889706de224a617c0a501422252614c2d501be2fda613c229028204fc25c82a504c2178c0d04c2382824ef260bc12927021ada608c6c5042a1da2606c51d0a46270a5fdc607051e19525a5c13f015a09623a0c7410a52031c3a08bfb07fa149c2948b4b0ad611341ef8b35028200041328c0d0186076c14d914b04fe205418880f91ecd2fee00587410a4e14a45a58b3517f6031c606c56b028200042b380c315ca0a6c13f8311122203e434b82b5056e3daa5a5c1411696300606380c306224c0a5fdc1d91c751d063a08be900022b9403f4b4b8ad600042b3869701f22fea3a0c00117d201fc0e98079043a149459a8b4b0ad6159c60086970d1a0ab418982eb036248fc3a091ad1812099400582372135302606a80c09803149459a8001180a03e46008bfb1ed6125415a915109a6259a602c001029e0c4c4f64c018a4a2cd400080f915162fec15b849512ce13447aa4bfb966a43245458f2a97d3002c0038e3a97cb27742e84b4d8ad62d325e8c471246d2eb62b5846908912cd659a940c96d3159c57285d896ab086c0fb4b4d897612d42244b4b8b6641d259ac00b20a92bfe005940c95cb05040619305018d1a862b584490a4a112a20cc4190a12022c350927b0dd52b4e0ec81db0d612b3e09f81410002003c15280d703420984110842100ad218605380a510c12a9e0008567079e0edc2138054951b2a3447749cf939e26dc3038944954715ac2b0813f01660a84a154aa18002259c0709392953f1584214842b0b3523a647388e90b02236254ec9730b8a2442548c13f15212a6e1218f9695230c8c5484a9599fe3e7c7e2845f1d052a4609f8f9b26da3be2547c0071c292a2e26b8a8a951b23f4053888495170aec4b34a85a6a640f422e8e94950746c48214a819cea08fc7944a7f8e861c2c0734a7d8ac200041b680591af2369422f8d3894f30004007805494a30bd409f82250391293e527823f2469293e75882411dbd290e75b82411dc928fe000813f05ce282402a822303910fb6206839b07d928f612282bb125d28e60a0821903f128de0dd8d58946b4ee411a4a2ba78e41aa514cf1109a23c4a513c001282d285684483c3214528462dd86b8941f36a46b682b71ac12836005817e941700c401988f8941304fc0e54a038ce60b12067c295019d27d610b808c93e70cec1a0825c822b11b400f404581a602d402282f3022927be01480251a3d27b607982e9058927ae06980c293d306240c6825e93cf0bdc08c49e58bf6) (ReplayFast.packedGroup 6 0x13240428af903a219cc3528afb0606098c576850b019a2bcc22184770242147c5778427084627c402d8aeb06d200cc2c085731b42364c30887fd0875048617a82f10242004a131c40b085a10a421089f115d62bbc10b85810a3e1d6a0e8c6a705ea004c0e8842d0a8e0bdc13184f109ee11ac91983da84c70bd417881d111de23c41d5861483a30bd4178808515f2004c2a382f7148e2bb428586a703a2110c2788afb04c614bc09042638886004c2a6854709360bd417582f115d20c0c17b8a4715da142c3628013081604cc3188263075e2bbc28f925284c70bd417888f111de18520e8c2f505e22be457980cd15f5048635d8a88819b128c362801308160bdc17a82f1148e04cc1758ae9060618cc28d832524a216042de8aeb08462bba042c6c50c321a9c19c80130a9a33ec31886190ce2102c17b82f505e2291c09988ef05d62ba447886730d121a1c9088afb240e1634181847715d610dc2218af30942146c35b8831106a1edc3e884890a160dbc576842115dd004e17882f511de0bdc52382eb15d223c419c833b002614b429b85070a022bc457a8afb0606021457c84bd0c32098467d86710a4e18c42bf8aef019a2bdc2de91fd10662d4c2ef82150d4e2b44344858f242103360df85ef0fd61a9a042c2f505e2004c29684cd1511004e17a82f115f60bd4178808515ee04840098aeb04c2033425e8af90b020742066c12104c20bd4178801315d6021457b841b04c60bdc523829115f216040664291893a04cc25b84c515e6285c50c851b0f9248ac06541078a861c5c6278106819b048413082f505e207441758ae90606004c57584ad010a2bdc20d826305ee291c099832515e612e450b8a1905220a5409980cc864b146c31987d1106a203c35b86510ce6180435341d185ea0bc40098aeb010a2bdc20d81211016098457984bf0a3618cc1928a16810b0bd41788afb05ea0bc40e88af902420bac574833b060609842f985ef0afe16ec042880b097e2bcc50b851b0c6647f490c85da810b0cec17a82f10bde16ec2f9857f024209841758ae90606004c57581d115f212b413182f7148e04cc0428af3098e146c319925123fa107441889f1245a195c149800f15a1021617a82f115e20bac57482f7148e0b3c25c8a171512037c04242918a462a220e8c33b0be6048413182f505e2004c575859515a22bec14881d10cca0982148c1210cbe09820e8c2f505e20bdc523813306720b3c907866d19822bcc24e84bd142e286428d8af105221b7c93f802f245633ac3e441bf8b1617ca090c2f105ea0bac57482f7148e313c287801315d604cc19d812113e22a2418081bf106e07441318543081e106c5778af70a4e2bec57a85ef0cfe2842131c2f105ea1afc57d41d18a8a143c17a82eb05e22ba419c84a7095a12845788af915e633ec292863115ea2bec33f86b6837f0b3c19d87170dae042466d802f00ba0272090c2f705ea0bc452382eb00262bac20e850f06762a2466a81210e3e1b643698af913ea023457b821322ce2b42090c41d0a1e04cc0328cd515de1a742948afb15e61afc250876e80270bc417a8afb059e0bc417a82eb15d20bdc5238133002627c40908261189e06fc084803315da098c28786bf0b96149c3a98a8915de2bcc5f181d108261c7c34e8af90ede1b4c24f84a513ea2bc450b8af70c32164c2a745cb859e0bc417a82eb15d20bdc523801313e204841308c4f037e04240198aed04c600bc2878af50cfe172c26d83990dfd172e17a82eb05e22ba4181833b0f8a1eec379883513ea1ae42e58af684c700bc54482610a1e0c040328aef066e149c5798afb15ea19fc13184d909b610e41cc8bc515e106fe5748a4704c2313c287870d0d3a33fc544412185e20bd417b8a4705d62ba4167849d0982130c3de8af90242285a009c2f705ea0bc452382eb15d20b3c0088a170026127426087bd15f2048614a8c4f037d004e17882f50022285c17b8a4705d60b3c19d82611cea1c6402e801315a20a44656809f02422862656cae9148e313c0df8107094a1c34579869d19dd048617a82f1067639d40098ad10e3209840088a1706720484656847f06be1c04576867115f21b0c25884370a1e0bdc17a82f1148e04cc1758ae906761a9c2f9867309be2bdc57a841701c647ba656c2f10522098428782f705ea291c099833b0c0218642358af907ba1b0c2588aed072e15fc32c880f0fa2103420b8aef15ee0ff42f741218522098428782f505e20cec23c924106be1c04300861915da17cc57c8af70d86160c2588417195a048273ac261005e0bd417882cf05ee291c1758ae9189e0424386869d1512143c17a82eb05e22ba467fc301025133be2878ae90a4a2a241f48cdb860204aa669c109020e00cc50c801113e11b6626682f505e21aec0e88aef05d62ba418082f7148e037c167871b0e4247e441a81071cea1b6457582610f7b12ec2618a188db30b3c26682f505d60bc457482f7148e037c38d91f9021200bc36b86bb03a22bbc3618133067612b42a1841d082a106c4f88aed15ee02742f783fb07b1133617a82f10d76074457782eb15d20c0417b8a4701be14d4283850115e22bd42938261097e285c14a84cd02511aee17a82eb05e22ba418082f7148e037c2a3854d0d76142c576833f085a10ac2108aeb13e22bdc577858100ca)))) (q (q (ReplayFast.packedGroup 6 0x18c34e8c030ed1021e35f85f3045208ac10182610a1e29440438c3911da247c469891b10860b6424f828b026e22a4187832d180e1e2c39a848f001605ea043c6bf0be608ac19d820304c2143c5288001027e0c3401f8077010e0a2c44188d105b205145428b9f0e6a20dc0bd91fd03b607846ef48d1914a2e54420488385161afc34e8721288220d43cf86b7140623d2043c22904560cec10188d117c620fc451871f00c61b4c043802f006204744414be3845608a441f8b9511452f166248759283a19ba5e0c567166e17aa30bc40f0d7e147c30b4b3f86ae140c2554107882a140c0834a858d7e0c346034a838d7e4b1a3cdc4c5055219ba377c2a702b6068230bc503094e1f2c3cd86ee8c1b1f343064549950a2a0c83441bf837e0cec3568b3f0a92185c3f585ea837f2cfc2a481bf0fd617c25d1cead1d6a11647534a95828a2a525b7cd4f238635c259fc5f306761aaa309c4d1102d152659f8b6f0cd6184c2b785f30bd60cec2a44b6f868217ca5b2c6bf0a3618e49284b3f8c2e06fc1a0866a8c370a8c30d825a962f0c3c35b4afb876e138c63b47798ef21e4c5d44af784c215142a383490bfe2bda56dc37d15b504e61be813895f3149c03f4af7892a113257ac501022a15ac329446b88d650da579c10d01692bc601487aa95df4d3c8da411f841e047a31bc6370ecd165e11f8cd8895712ac2cb4aed884610c403c4aeb89320982574c699199e46b42da85fb107a1a3c26482ad167e10fa573c3f3076d2b462ff811495131244a0f4a7ba46e29762ae844892ef16bc4bb4a4d8b5e0f944bb4a47962e0732519c5b50fbe176410f92f6943311649ed4a178aba05bc0ac816d18f6055a508d3cf07de097a4f8c1ef16c923c629284f6904f16c453d480b83e2298a3fec2b7255d1fe62ff835323fd1fbe26a84d720b11f262ad8be08f8b1534912438d83220e323dec21903911eee24080c68127008404987b584be0d149484093804207b404980768f3f083416c832c8f1b022c9a58cda8ecf0b943f7448b8ede1ed4245475b8a4e108413042498c12120c05382488e47130433647178a52207a389c0250f551c362bd8b668de712f49e946eb8016413a371c23f14b91b7e0048e0a8db316e4371438d82da0d3c1c88701003610b4a03806f00860e3236bc1e902d51b36197833b03ed19a62fb866908e64a62365c46914651aee07982e902391a2612081bb1855193e32793188d0f06ec1a6467f852e09fc197825a8ccb16d43ef8b370bce4b5232fc2770181195e06986508b97034c05d80b7177e172a328c01d002e10c41cb462f81a6112405d80b7092a0bbc12d861d853e1e1a2edcb6f0175172e177825a8b1f009c525458d86760d0412d458b81a602dc05d810f25c6096a2a1cfa90482442a280c55d09d61404226453d8aba125c30e86f48a6f125c880452f88de4c1a28ad30f016d14062ae855b09d600ac266c7f90895131e25c80b6895f025c03c44a989d2112a252c51b1be51216114829904bd047e2428031023d11862da85d28877103c3b343db8a4601b42e2938487930c1c290812c875f0cbc19d81fc8757491c10c832f03f90e3610e809c8707002c7a0432b896a0982192c3110d250bf61a9834f149a02f2148cba30c5e27d2142c5290185098e2fc846f08910486171846082131afc2df841724a1041e2538357245103361c68bc0810b1864338401385ea0bc417582f706720b3c5748a470266004c205808515e2141c09080cd13e210cc2188427085a2bdc5758aef15da1b141ab810714320a4400787cb15a218a42c28386820f0bd41788013019a27c40428af108662bdc36282cf06720bac57482f7148e0484283840b0266041c17a82f1002603344f8842705222bba066c2f705e20bd41758013010a0204167833915d2291c0908af10a0e102c09980cd15ee10bc212842b15d60d9c5778aed00b60d5c148803317da04242a140cd86720b3c574812115e2141c20581330d8a03340198aed08422bbc148876f0d3a335454440cd842e2bc4283840b011e1bac8fc80cc82432bc4283854d0a5e129c2548aeb15f210a42118431085e2bb457789f115ee2bec18185bd0242313c66941218e1a1c4c4158b5323fa2e8c318857f0cdd021600982f705ea0bc4523813305d62ba4167808515ee10bc219842b15d627c457681210a7a12b425084af15f22bcc50b86190e461b2c2a7855715ce2b4404f82fd04260a14905412185ee0bd41788a470026021457b842b15da142c2128aef086627c42058133059e048404f853b0e261c5c36982630a860a462908a8884c70bdc17a82f1148e004c0428af708562bb421989f10066102c195808e82430bdc17a82f1148e004c0428af708562bb4285843313e200cc2128aef085e2bac2a6840b05d62ba416781090f3e04843c6835507060f241b78af515e6074622181c682430b3c17882f505d62ba417b8a470026102c0428af7086627c42158aed0066142c2a6842f15d604242128aef02662ad423c861915f21b0c2a188270a262bcc2218af482131c5c066cc4f0211021617a82f115f60bd417582f115d20bdc523808515ea038c28080130a9a0ce4181867f0a2a033457c861919f618c435b882f23f21efc36684d9013e10dc23d40cd8a2a0482042c44f0026153417b82f505e2291c1758ae90d32) (ReplayFast.packedGroup 6 0x19cc91885670ad61a3c32583110d1a1a6c0e082e1018613140a0800105ae0dec9bd8389070e0b0c19d8cd30be61094219807914650e1e2738261114e0e1a1c4c56b0ac204fc31689eb0c6d0dee62485670ad61a3c346869b098a19c41c4841b06f60cec66985e30b2609844be88f7131224c429382e9111e029c01b86090c2d0dee2628c490ce2097c2f2837a883704fc5a74389989219c42b0847708f60da41c484710b26149c63a42d7a462312406184c505ae106c3808670883715841b683690ce648c42b3856b0d1e192c188868d0d36070417080c3098a18c40a080010c024dec23a8acd156e0e2c0088aa104c2143c29384e700f20b0c0fd82cf0d6649ec34f889f1212272442e89a9125200dc03386b085af48c42b3856b0d1e192c06184c50ac204fc16b89eb0c6e4eba16bc6732462159c2b5868f0c960c44624868d0d3607041708561018613143188141000219c423b85e906f60cec16782e505d20afc0fc80bd05ae167c57d801109e6143c293841b0f1622944518c4310750b5e2cc800f05ad106e09884c508ee312433886310ac200042b386730b3e2a5457d8011061e13cc293878b15520a2c6388a8286f7131462486710ac20b0c12f84e70c5209841c9859e85c331242b585610ace04fc44088b911f2266460682e10fce18043648b4f13610706918856b0c96159c34783110186131434686310ce6106c300850903820dec45c8c0d0fcd0dee300869b00021d7416180dd01de0164550837b18f61f2e45288cd0d8e21fa3aec3790ac215ac172862d070f27ac0e341c1883614242b5937b0c020e1c2b3923118921a3c346864b06221a6c06184c50c620504000813f0ce613b437a826306920b0c30f8ab708160cec16780590bda06844d8837b154231ec45288cd114621fc45688c9006e05142c281c088370de42b083692462030c2628b83246215ac3258c490ace1a3c18880c3098a19c41c3856106f20da4346869b04ca18c40008673089217a42cf862905960164282800f0eba215c4ca841b13211d7609f904121163e8c87886891af518a62628c49033a19c22f4c5e7067617a416184e704c1179e0008567068a17bc9428547076e13ca1c3c56106f20da42b39231189215ac347868d0c960c4434d80c3098a18c40008673070e179c32d89b704be0b2c3b38cd3059e01643ae85e306f626c41a4841506ae2a8423b88bf111a26e21c3c56106f20da49188c490ace15ac347868d0c960c4434d80c3098a19cc2848671136e097c3b382cf19a61d742f189b104c20d24287847719aa0b2c2628477082a3124338857f154202f401f83870c522a5435f87ca952b04fc47589b912162a544a34cd5894e12844d64cd3828211843ef81f70a4e32f61fa8260936f15842f2859f04361182284c5670ad61a3c3258311018618c49bd85088d374fdc0778a3e8a1318041bc856106d2159c2b5868d0d1e19cc34d8c0d0fce1424867838121c91f9e4cd8999061e040c417883524f61c843f3812911220374a24450998f6140c2848aa1136e02bc55b469b8ac20de41b488cd1186233c45c84a10a3632f434d45e7a46215ac3258c490ace1a3c18880c3098a19c430086310282000409f86730bce097c0d082cb0ece0b3c173805913622a841bd8c7b114a21fc647803706fa367263dc41502623034446869b13a50dee09f837b0942323c4804aa18a12142c44f49b19172266c46d893311f204c4606830f0516083454145e7a46215ac32585670d1e0c4406184c506f21a3419d82c309ce09842f38461043a086c00d4991932222e463d899a81c72a8407180df1189215e1ab89ad10ae22fc4d889b90a3a2c5c4198b5305b5321e01b8c86992f1b1436189c685af25f442688b5111e25fc4c185070a3a127c16b44078002159c2038c970401273635c81030a36230a30bc133139a26dc4c489a91332185c4e94cb586261a3a656c15f0b8237e2655c31104fd0106189804098f7129c4464c799142221c1ed8892844b08942f84c4f8a464e0c35a47718a46041a34dc6c1082a14243b8927b0d3530ae2928260898313041cb4c07978a09622f0ce8b1d363b5c75f8c791d9909e6108841b0bc109ce13c827304bd2fb65b78243048234a25f1c5fd089929fe1b582bb14fd2db61e1929d16d92f160869232974f10f47034b2381a600624ecc57713b1296e52d87ea8dcb1b948c8803d06ba03ec65a4a8590621edc2474a6f8a8a2c8a534c1710341299e1f2939c8a0b29bc53385050a0e29a2533ca6f14ce14345d34a6f8a0614242858a6e94070afc34748d1945a097a441c1370fa11f0e30c8476810f508c6558087069e0e5c441461b800603c20dfc27b0f85021e0df813f010e1506178861a810f021c6248541010a4b22441c5f30456006a359c82f0e361acc467892b172a217a3c5c947126a22b41ed890c8e6b30e40a288a5121623ec1edc30b07b519065e286410181028605080a3126d021e0df8bc50e6a13142a782610932021a39ac1bf027e050462482290be608ac00b422984520682043c56b178a192c318865d0c320984287827b0be608ac10f8087108a24ec49b8947121a127c18688ad172a0f6c38e89350f6e149c24684391279021e2f9821f045208ac10182610a1e2944000813f010e242c475892b10be0b640a2828b026e01dc467830b172a)) (q (ReplayFast.packedGroup 6 0x19cc061827b04be0884567811b0446270c4b989cb1216266c4dc88a1093e1b14414422385c2088c4b080df1129088e111888d093e33544bf42238a0e140c4484109981a04c446b88eb11c6234c46c88df11ce236c18084a10a06042210ad231024602040e0813f0a8231242b5864b0c6200042b38673042a017403b842705ae4dec32e808704c2088c293869685af1ab40914223981a04c418882c304be037411182e1024e251c49589cb12161c84145830b0d8a1e7a0e0c1c108c109264dc8619015e11ea10ad231024602040e081730002159c10082150772101c57d84de842b30340988081027e48c409185410ad6192c31880010ace19cc1d3869706220b0c06e80f305c2251c49589cb05160c2c36281290e421e7c4858051039507062128087011b196c3564081827e48c40918541189215ac32586310002159c33981c10d2e14ac1dd82eb06220b0c06e80c3098a098404685d900fe02043c58131181a0b844d5892b167a0c2c03681290d3a1c8410a88eb05160924528890b0e6a300c3cf4249851626ac495806d0616159c2ec813f07120b5c11e8de8842b159c2ec831104be080c09f8325090a242c1c482d9183208546f44081800201fc2b385d90622097c1dd813f118a230c46788bb115a14444548081167a0c342e288a3064a121411388a5119220ec16c813700ce0c7c11d8de8811b05040008539100e01e43ef81fa810322ec467840b040622a418685c50d6e20cc3698b53010220ec033808c810308ac0408bb5119107062b5864b04f60702105cc49028204fc0d0857f0b2a082c464421584761da2109c90d11a6139c10a820d124a294447641c182461a2c09f92310a8231242b5864b0c62050433981c1042604c4606824908fe1afc1878b17106a20ac390812d00ba28cc0fd8c790f160bdc12f820309ce0f6c4af944111b9139e488944111a511fe3188001027e25cc4d58947114223ac18082d105ee0a2c16b8a51100e242c495807f0e6a01b40d18dde85af26ac09881410fbe272c608869d025a017403681fb125509261098123246231242b5864b000219cc16b89731356228417b825f090a088410d87df0712242c495807f00da092216bcc0d0ad6192c31882e1061e2c5c06e88350e4204b402e867518f227ac4f34213827e48c40918541189215ac3258631000219cc9c988c3119e21fc45d88ad0606146c17b86b704be20ac10988a3090a088410d82270fbe229403f8389115220ec033824983463832109c2030d7e0c0c01f9440838315ac32580c302461a2c31880010ce6070412484e70a360b5c1098631028219cc1878b1701be20d44af872107b604b4488805d146607ea16bc6730c62139c28d81c1018615ac325800105c2084e9c983030d6e20cc36988bb0282000400a8011114620ec03c8413042628cc0fd808d00ce22a2124c63102461a2c9188c490ce6070406184c51386233c4b989ab0a3a0c0416a80df049214d424f8bf71372027c30c8085072211fa124c68b12e6037c18089c30a3a04a438e87b70c620dd424741c18382270c46789731356262c28e830101be0dbc2508129091e1edc38e41c185ae139c0e08959049222d2273c8c312ca092606f82e08383000425081c1272622ec181836f150a1ada0e0c4a105c22c5c06f883112be1edc6494123a46215ac32586310ace19cc347868d0622030c26281c10eb6092417184e705ae14340918989138223344d484a106de2a1458b450d90fe225c16b8c37111e2c5c2508a8485c703bca2442d78a5a0b5a091c2490ace15ac34692310c961a3c18880c3098a07043ad86310ce61434273812305af14c428d851f05ae25fa091d2310ace15ac347868d0c960c4406184c503821d6c273850d05c604cc12486bf0c6219cc2cc8b17024620ba2ccc8c31176179c45a44e7989215ac2b08429067e139c27182c305ca166433884c106be18b22ccc42907aa0d7c92c42498ace15ac34692310c961a3c18880c3098a07043ad86311386233c4e989ab0a3a04c4360859905864fdc16782e505d2242c4a388a10a1a179c4c58429002a0d24475828b028a09244dc835f08ee4dec26045e789420dbc20785088b331b043ad89ab09ce03bc19f82611142262c205850d09420dbc284d3990edd07062b5864b0ace1a3c188868d0c6219cc34d81c106760b0c06e80ef0a0a1f2c170890b11421b1c4e945059172266c170cc0d061e305a0e0c1c10b7615842b39231189215ac347868d0c960c4434d80c3098a18c40a080010ce60b2c3b381f900b20b842f383890a4e098463b840b084e0da4284865b08ee14142cc89911101166605e8557126e22244988c8711dd155e09f8a4f1d0a2a6c7e64509828204fc9a442e18ad6192c2b3868f062207042dd814103f248c4624868d0186131409f834905c206842f683890846137e213801a871331b499285c50b82272a16bc9a111760b5c4d542e18dea030c32d838685af128444641c1a462312406184c503820b5c37a82e10ce20e1e4f5855686f7178c66942e18ace15ac347864b06221a3427682c30676137c9188c49018613141a486310282000409f937b03420b840fc8081003601dc63b8e5706f622a44218065122d0dee1bd806300ce22ea1bdc83b10be0f6c62340818102109c2188c47116a262c1ed891285c3229c5b58cd285af) (q (ReplayFast.packedGroup 6 0x2b94061829b021609fc34782fb065e0ccc13c82e10a8207241868349063e244448682d1057a037406f89eb0232221a18fc1c1125e23bc16982bd01ba037c18f8888838350340e0823d11ea0af406e80df13d6046444241c184761afc09882d9040a07043b481e1265d0d2609f8f7f090e3e0a186cc0d12e6242c4a382d9057a037406f831f11410b860618c0d05aa0c345a582e105a20af406e831f93d6046215ec1290eca0af2186c2d5000203c414780df114218cc44e42d592e618cc4b7428f9e1e121c78942798282020406380c3053609fc199832f05f6159c2b5810b0d1e2b941098215011a04c409f867325e211241948cfb04f21b0c319897312560b54311826305c2072408c82d1051e242c450820501be0b5e3b1876884f302042b58449018e0504061829b0ace042c347832919f609fc1978213011a25bc16a92f104c6046444e80df1e29084e0348215011a3034040856b0282159c09f867315ca031c061829b021609fc34782fb065e0ccc0e482d70f360c3413c8541042624ba13cc30d026208e4109891111ea081416c827902062a0c41a828b0e42235c5ca800f109109e648885bb153a16fc4af928512d5084e35f857f02620ad4094871f0d3a1c845a988350d720c7c10988ed002a1654489827912490c7e2dd81a30b8a16fc47d928512090c364b9892b0346242a16bc2d7061a18cc4b981a312550c364b781a3124d0b5604080c3018e050416a4301860208fc1208ec686033ec473f42e1928e18cc4a140698102031c0a0806901860b5614d827f065e159c2b5810b17c101a6040821500d2425406180c70536042c0a0827f065e0ccc16a85670ad61a5c243813f03920b5c57f80c30ad6000409f8f97215a06ec97883290692098c6b6809b17ad0b5e4858633120d0b562b3856b0d1e121c0a084c519f611240058fec851b035c130406980d204ce06b80c280d30a3409989c3011a3034339891f00d20c3c0a08dff1bd6076c9c1810280d30234034891e826702042b580010ace0a3403f8077084e09842938132851b02045724249853e106a111c4330ba1085604082150016447210ac08102824082105c3492535070611d823d1505048e18986cd0585023604688bf119e1afc461851b010215ac0a080010ace19cc57280c7018622a4132829b097e0c34085868f0d2e4e4c67d84c9119618cc25184a5106220dc91687b7091a048c7f9903503b6068c86188a514a2174a091c141027e10fc3d7875704660a3c168865518e609045cf8f7b03aa3e2a046c0810ad6159c091808d0267042434b4123810215ac2b381090d1d042e0a08caa82130504600408d9186127c46786bf0a360004339868b27260c0c04688cb0c6612944178831106a47e4913922d17f622b406182f1089e04fc55182a1013e02b412d887f0c0204cc16a85070fa2042c231840b005e0f141aa83dd1171023646780010d164e4c2b5844f0892230c0408141027e31242a088ad011a18e4457827f15ca030c197833311521e6c0e488a50346034c084902d1f0608fc74d4109890e113c92c80d32072116c74b408d818e19cc46788c30a360004345939306061adc4198b53106a04fc2a088ad1892127c35f8081028209fc57280c3065e0ccc45484c5042a07245b488bb114a082c2e281a311461cd47c340818ad6000433986310c9648c40918081011a230c467851b0d7e042445f849f03821a2c9c983030d6e20d4a0e82158a4e1d6c13088b90816109c28188831075070624f88cf0a3615ac2b386730d2e23141758311058613ec21c80dd09b228143e04109811a233c461851b0102048c918856b0c9618c400085670c3212f4084869717c60bac18882c308f603cc05780c2821312f430c86bf027e15044568561000219cc34585270eb64e4c63b826111720da418182d1084a109c55a86b7119220ec04f882f106e085c09b91f9173e14ec146887f015e218a046c081024648c4624856b0c9618c42b68673011a030c26281c102120854293875b04c2029c11189b9249603741704223818613146248619070e021210ac6310ad6192c9188c49024602040468315018613140e081090002159c339869717c60bac16180dd01e60b8412441c1862a15ac2b3867308160984293869705d60b0c29c880701ba0b844e5841f10bd04262b5864b2462312404683150262048c31885670ce6042434b82eb0586201c06e82e1138627144e5849f09f61b1450341098ad6113c2249231011a030c2628c0d0262020409186310ce61a2c293875b04c2109405384f301ba0b8428289c312e6272c281849f06021b1498e40a782820fc41f981fa811b3034040813f2462048c2a0856b0c6200042b38673011a0cbc19d82cf0d4a0bdc17586970186149c262854f18ee09843ad840b084e0dec03b820101a62c1c0e3822312e6251c45089b90602037c28380a717ed02366068081024648c4624856b0c9618c4000867303820854046868b06220b0c12f80dd01e6030c10182e1138a24ac475830b090a089c09489cb00ee217c38d871f0402018c20f87bf0da60e6404584db005e13ec65989b8811b0854918812301020704318856b0ac200042b386970a4e31dca0e82610eb61094213836900ee080458384ef0f86042404680810ace15ac34b852704c21094205875b246231dc624864b0c62) (ReplayFast.packedGroup 6 0x14b6000807f063e159c1db851f05860cc420d805100d215ac3b2868d09e61e742968ac9023602ec02b84b90d6514b62b08369000201646d180c1092e00dc007920f1882167c1c3852c8a3f01442b0800106760ce417582e505d201646d18037013a31042a6868b017a0304007859f0bd219c428f91528d1715842b380690ad61a2c346431f80a21f9c19d82eb05d21d8c18f47e780d2014416183310666106c3f3882f1052014418f80af018120be0008051017a02ec08d88290022015a414c6ad0ec51f9e25a800100fe12042b38119063e0ef4214875318be09843fb86a10fce1d643ae47e79baa2b0472292051c990c7e000807f00b21c643ae80371a410146034856b0002159c504805100960c7c25a843104c214943b2869701e60bd4904875980220302192c8af129601b4487431f863e007419284d9883e09e218fca0900a2012c027809b064a136404880690ad605040008567097229e413085290a4a1d941db831f0d2e03cc52882f50baa48241c483870c8a44c4837901b216e39547ad91590b66085491c44d980d2312425b8aeb0eb10c96504805101361584034856b0ace13642cf859b001e067c25b82610a4a1a5c19280c08a6b2cf4046891689b32824028856100d2026c528876504c212dc2d0819f09b214d218fc141063e07ea3e1c8dd00da228a3dfc1db1c011ef60a08def03b6380a3cfc9830b8225e2028c06900a21e2e25c84b50031107e14c80c0870f147c474431f8ad605042b386e1196a29442e84051827e1e7c52882f50f160142186c5b310d907066ef81db1bb9023e70781db1bf5023604681c080a301a43cf8a510ac201440478337027e0bd42cf82210391023e028857f0f3e0bd45288141000204fc03c81fb0eba0e246fc8e2109b207246308341044203fc13f8e6104da211c148895080a3050409f80510442068414c8b0e80a313643cf82f5141201a42b580010ace006c04780510ea603cc975408f8f8628e43cf8a510f7a1efc50480170712000401780690ad6159c1db830d04c2143c292869727ee037405f841f011e1ba434e831f122e22ec031921e863f000403b8141027e0e1c193831f1ca9107e00080770282210c4148852811f023c209841f13490c362b38001076e282451c879f14a2006c00b838906f201dc0178069028219cc20580bf061a1f9c374808f1086311c414c84702be0e1c19347e790561a74081895513560e1c1e447df81a604623dfc7bf00d11f4603c87cb87fa32f23e1c79f14a201a42b387bf0ba11ad608186b5119618d445747bd8f3e0bd45288a09005e04fc41f87bd11ce107c10b88a30ce6234c031808b0dd220ac998810311d51f060a08df51caa076c70447bf866e006a3cfc76504c213643cf87630f7e312429a801a8f7f050409f8a9f0036088424281a08f3f282426c800100aa0b8e2b585670d1a0b8c347478b839208642b385d28ecb01a42b585670a4a1a323b1c0690ad6159c3a9868c8ebb0e1c45d885300c6245a39ac8b11092018c488471b9cbe39147068ac31bd11b260cf85f28d8f2e8c22e845f210d1ade22d89fc8d67026c130465d8cba2e8c47e469f812e098234dc1411a2234541368d248d1712cc221879d08ee0f341b44675884a10ac1db465d827e34bc73d81bb1d25161e13691b68a1b05042868d1e8143161c050888886970c0484c834b1f1d19562f7859a8c6f252c48785c512a918a62b58561027e02cc12c86a50c49188e3528a028c2f00042b381ed258917b60f081df281917a62ab88d48143161c050886e8bcf0504a068ff912c223f40d1891a8b330fec8c5458790c230bc43c456d827e4fea29dc33b03f114d62b585670d26088434782f504bd136609f832f267900de26c803711f114c64d38583134914b6898906f21ce444c72a8d9f0b660f94999451f8a3e271c2c289868a3f160c2c389828a1b001c6ac450587160da201bc4d9006e2212273ce431c5a0f0c68f44d989ce00c426c44e7907200d444844db9d0a06ec69c44d9806e2142252c00b1ab100de505803710810826214842d0035023e047821704122492251c433085e0062246c0350d611216152801888ff04fc42c884110a621341b78c8e88c70a6415280c4880f08a400d42d18282159c21382d10ba90f161f684fd242d0e1e1c388a900ce20ea1c3c06d00ca210a1a4cc49028204fc2ca8228863f05e46f4430d828200042b388af1152057c1868431084610a441d88bb076e316a186c8c9281a15840a088b50b3e161410a8df485c310cc217801a85a308740fb42bd828200040fc81fb043a01e213cc141027e4eea10ac1d903be406a046c215028202346f54215828207640ef8ff083830704a0642138002025c03b41c1a80a37fa046c1db1c41020607982c280d30704046821313860c3c0348c0d010215ac2b3867315ca031c061891f0536042c3478965056a068c09489010e42294441a89bd0b7e1ae20e0c08d0426270c187821500d23034040856b0ace04fca06826d129e030c14d810b0d1e09e449d81c100163dfa13cc141053609fc197810b12ca04fc33f8b4b04b2188c44b809f135a141c61441c1828202041098069042a5034136894f01860a6c13f8333065e042c572891f011a270c1878c0d027e19cc0e481c084270854034808d181a02042b581410ace04fc3398213018e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1064308411f834a01a401882110a520144359813f0816109c10980371b460a24476888710862454285811f013e155c059890c851305042f68d1103b6344a0d2c2890ad605042b3832d033a0694034828900620cdc09f856104220b642138019000201dc0698201265a045a2b6cf8703b23dda28fc1bb20e1106e452806310810cb6144806900620cdc09f856105b2109c00c82a50282068419d832781a6047216cc529066e098425984b7097200641138b3b0caa29a419c829f01b20472144c069006214a419b801b0f0e109c64442838ad605042b381a5834a07e2117c52907fd084603480310a52108435941e38016179a018c56b0ace00c415e81a5865e023e3568cb480630144000813f00fe069406e828903c6023c47688a9122e243c4218131060e1484209820f02561c7c34e86d3011600c444380c1045e243416c82830ed2307460582411805023e14481a5231601443398211055a000403f808f03810846000807f0382106c06e80f1042208bc0604211925e24d4456821111dd08be177856c83c70a240d2918b01ba000403f805100d219cc0f180f901e218dc2648535045e0c9c0e0422f827e243c488822f121a02cc177825b053e02b43c343279582050420d832d0a3e0c9c8d18df08a3f2b0428f45318f7e38ba196c8af11e6252c4a482118a420b4c0d18c9083c7069414480dd057e0cb41408c4904221f9c0f1408f811e000403f808d158246f2108c2ad000201fc0d2918b05122b0409f82111bbe07048c04211865a312414481a5000201fc028841b11da22a448b890f0422249c61c82d90a421b0c15289db10d5106e0468241011d078e000807f00a2243449a88ad125a23bc4a181c102620c1c29082050d86487c38f869d0e961da40dc81e30b8a251a196c289034a0374000807f00a2050420d8345044e08ac1968531011e07041208941126a24b465688d48383050409f81c11bd1023e0a0808f1cbd14c647688a9122e243c48688d3124a04c4183852105060b64608869d02550cb609f8de1011a30e44864289834a462c000807f051214d218fc765256a18da144c325034a000403f813f05120ab411780f10a5a02cc2c682ef0ada096c086829f23c10a26192875d034a014414488a9122e244418382bf0a620844196831f05020a0c20d852c865b23b416c832d049214b2108c05111da080c1068211068a234c492819f287d14c648b918b07d60f9c3ee9048865b23b4000807f027e0b7c16c88870a5a02cc2c6856d021a478218fc8a90a4204c43398a8312550a2619281a5231601440a085ed060a0a2418f88bb114a081419688a302be40341f29004865b0144452875d0ce6089c1a2828118920a9414f88cb10c614b4361813505b21da441586b5119d0c7e2f683250eba0694028806d11f60c7c196834518921d8c2b0814111ba16740af853120350cb62f6875d028204fc113858d11ba14b40af81451eed0c7e2b08433045617c41a28c49033e1d642d04289863e22c20d2c289034a2c143ae431f80da257a0d2c00100fe387c18f800100fe01440d2832d0b8223b44548917121e1484117890d0b86371406f888700e203022e1c30702620b4c0a0813f056a370c6e08bfd0256099c0da922e8b83050470582b503b6370a28fc7d702be1ca2196c13f1222257c2e1832d03b6383c8de8dde865b050409f8c62834b04fc0d24289863e000403f8051027e147c2f485c1065a0a240d2cdd51c1a37a472f82b5048208d447a8911235a06948e442898cda0a2447d89171296068c117940d126a057c14f88dc8b83000403f8e1e865b0c7c28f85e9000201fc028813f1cae19b414488fb122e22ec4a581a3045e371449a80df04b60bbc4494289992e0cb446489c7120a254449281310a420c1c14482d3040a3a1a196c13f0b8223b44548927121e0b4c10881310a420c1c144822f065a276c486872110d602cc09580ad01be221a336c96b122217044af45e9800201fc2b58567027e193434783890d3237547108e0d1bd2397c15a85e88a3f0c7c31b80690ac21d74336869b0a3e312425b8671062e167c113825e8a3f1a6c034831f0c6e1d7433680510ec615842cd8325070e147c29687e78ada030234dc31f0ad6159c34d879d85e21a3a34dc33900d20c7c31b875d0cda0c9402885610a5a1a6c25b86710b3e1d8e00780c08d370ce419d8561027e166c53483870a3d19b625a843104c118de034856b0ace149434b451f8282147c10ac5ed042a41ba28fc13f122230e41178f94863f0144034831f0a3e1d8c31b8389000201fc09f866d00b231043ae80371a2a348c6878d131a1a2b0c68c466d80020ba456482c302360cc402b841b086609842598a3a8c6f1d8c18f805100d215143b282eb05860cc431b84990cd918de1c486370ad6191434d8b5115911a6e000807f00b231043ae80370d351d8e3b192b50ec91d8e18f80690d6610ac1c4451f80d200042b383b707761a2c1c4842b18550c7e000807f00d2159c18f851f07761a2c615842d0c1b1d7472b451f863e000403f80690a6a147c3ae842d0c1a1c6e3b286b384c21a2e25c80c08c1b000403f85350a3e04fc34582eb05860cc420d860d0a591a2e0048fae8c1b090400491208a5b243449a806d1159147e09f871b1ba90c7e18f800100fe147c356852c8bd346e4120860d0e9d) (ReplayFast.packedGroup 6 0xc4c65c821f0fa207da0aac0690002159c1bd87d102aa13cc34f415580020dec03f81f50fa2185c2dd80690ce610cc130850f0a4a18dc17182c304be0374624815486f7017c03481410ace0dec130863709e60b7c1c3c31313b90dee2b382e10ba10c966f381bb1a3d020602f80690ace074c183808105be1754080c2e104c1020600081d3060e01fc080805f00d2159c19282610a4a1d9431b82e30fee0dec04081698712395a040c03105c601442b080010bde0ccc5bd8081033e05a408e437b806200040e9807f00a215ac2b0813f07b20f541bd835f1cae0e2494485eb06660d0411585930586301c315437b8ac248dc30c85a117820e1c3e043258002074c183807f0202017c02882090002159c1db8b390ac214140cf430780be01a42948261064a01a2080c1d300be01a42b3810105be09841838325866e137a183c5670baa10cc3ae42df8a521762080c10103b217b40a0901c82030cb42f6805f00a20004080826105be109c21080570836147c6d142dfa81a0cb42f681d30ac21d743e18431086605e42cf906e8203503419685ed03a6014403485290c6e1f0c0af83250202229403688fa82031d7428f8da3028a14b404c876680bf01a4000810100be074c16f85470a5201fc9e683891cae0c1c0049050860f0504183432d8bda050409f856c833f070472b8289033e06ec70542df8202017c0a082df0bda41c4183c1d920390b7e080805f04c2074c10981411bee382c0ed8e56833f139c47c405f80a201a40008567033e017c3fb84e304c20b7c33a892485bf098410980010ace1fdc47682df122e1d6c21389151086015c01a850c85bf098445480010ace0f7c1db8429085a210c3ae801913ea02fc374890f0d3a0f2202fc19f11520144476810100d219cc02f85470a1e14a448b892b061e4f34492838908221ae44198b530c91017e028819f02020984109805f084e0a5e48b829705be44641f390fa85bf0fac1f2913485b33f2c7dc83e31f59017e10988a900be101448b875d052f38dc5568e5680bf210c476800100ae245401a805f1a3d067e080803100a215ac2b081410002159c09f81fb043607e41978331062632d40d086370d2e09845768097003201e4942938b0eb6166c02b8cfb0a82034c08e8037094a0b62080c0690ad605040008567027e067c294832d04c21a3c1118427084a10841f885d303a6086c8b681a1066e0144000805700621a940348561027e00642cd810119f6150424d80d3260e047401b829700120b6609f8c8f151a34ca14bc1411496349468a8d111a2648e4686419f8ace176410d829704c218dc171831304be067c59b42978ace17442ec8141000204fc1118c5922da08a2124c8ef10ce029447e4135826204d44314031860e0b7c14b803104920b6419686ad0ec90b7e19782de84931ab403484b909660c1c14b856b0ace1a343478ab7049202ea168c2d1139e180c4a14307852e0dec20f803100d20a5c183837b06420cb425b80c119ce042a196c0010ace098411185c302820cb2111c3f504461f421bdc307052e00c403481410002159c25c800f0fa20c8461385d3065b0c4c5aa432180d2159c29482e30832020218fc4b3098d0c1e03482d90972159c2b5868f052e0c1c0608c23065e1ab2183c069096e339a16cc5670ad61a5c31b82970062050409f826105b20cbc19d833906f606820aac1551172266c6328102852f0c7c14b415582aa0c1c095871f0e421e9441a86b913560fb44e241559176231427e83ed073605543d0430782620c841878307135627444e28955081a0f1414d84b110f90a5e0348297096a0cdc018856704c210bc2e842d18c12273a14bc069052e0cb419d82d10d5a1c6a279c5290ba10b46196833305a200c2196c03100d20cb425c84f3065e0b8c13082d180360b8404b82d089e701a419684b90062159c29d825f0b8a098429484f28b8b00c42b382d90626170e2e985c1884a176229dc0d50659020603480010a4a0202279c63708330c4c2ec432d852e0302171c76505d618da16fc2f705c50a5e3818068823f3a440058ec6806301a4018811f05320a6c14b87650f0d0a5e08f83390d59084649a85c5121902060408636823f01a4018811f04ca0144240856b0ac20504000856704220ccc19d827f093202fc249849704c20b7c15682c30d5a0b8c34680b5099213bc23d80a1052e178402c836d23ae197216fc21106760b662b5856717c10846018856b0ace084412f831117c10a0e291812c842300c4034856b028200042b3832f04fe126405f8493092e098414182eb05ee1a5c07884f3052e0842141c14100620cbc13f80690932124c1308497017e15ac2b3868d0d1e0afc2798283052f10b4214801885070504018827f00d212642498261017e00042b38211876e0cdca12411f8ad6159c09f858d052e1d9c3ce825a8063047c03480310a520144000821100ae109c35941a5828201cc0fd411f827e047c0d2858d05050696339806900a200c410881a5023e0b6419b856106d215ac0008567016a02f425c84770886203434b8141062614ec16142d9828207ec02e8b3b006e0cdc2b08369027e02cc16c8b5705be29f449b42df827e2fb45b782451a8d0b6609f80b3006e15841b48d2d1a5e34f469d8d291a6216b45f691c911de2114498888912661f5416f81b506ae)) (q (ReplayFast.packedGroup 6 0xd8c340857d24ee0644338436381a619b455c82550c020d542b9857b24be36742ed8241089e0d8c33a826504fa08cc9b28da68ceb157c2b08005164605c4037869b1a3d18de33a869b1a3e358434f86370cdb12946ac46378cea1d3c8e087570d5a18dc336814902e605bc0b68c7f04ca074c6d185ad17391ab61aa82550c0215fc595857d1a12368a34fc69b1ac2347c3a791c10eae095492f8d79048215cc0a48d9d02e605e45958d5918fe368a34dc0091b0119d612a91b9046e353413284a52342356212ac67504aa3692340ccbb030a19c2336c6370482180a252c00b1b01095612a8d8086ef034c3384255a3ba1804301855d06fa09546ca837709021124131844f1a720d6c3be872f0eae002c3368d5886ef180412a8d950c060df48ee8377094a113c237835b001634e43be8d590eae19b63718d6c894b12940058d5906ee47740a4817302de09546ca855d089215c41aa8491073b02fc32843778c02180c1be87270e5a47043c092750fae0ddc3f68009073a19b44f78d8c894b08e48ee8d6d047e4b2469c4255894a180430191dd06fa35b412a8481090e369c671827d02e61dec69c845b047e288212ac6010c060df42b0855f02722dcc69c844f000a034c05d865f04aa17744f486708ceb49346d24671803a005c037821d0e3119b61de855b07be0e741db8d8c8cd3121c56e465d83121b5a32cc3e50649195601587aa8c931b2c32b464180621faa31bcd9d0c5315d46a6461d88b22ec2308c5b32721180e30e862924fa49c4308926d1b7a39f42b0855f230e180c1e1933f0c6e49d48cd835906e21dd231bc72d0e8633f461086868c23184493e862980164cfa308c6110c3b4d04004933e8c2f00aca034611805218262af94068c0736942b88d9c8beb0c4c1d782c28be312e461545eb885a30aa2f4c4a116c90a7e14f8c808bc3013c95d45df8a4204a2245c51906de1284245427380461bb4948827288bf117c75f45dd93d205b22eac02327f902260298055036602222e2c46d08de15f21fcc3f904c1170e1fb82608b43393c00390148b3b0a945a3458f8b0642cc26b909e8b07134c26a90aa8adb09b40a645418572292229dc08b003514d62d885b321b914c654387fe89cf139c927450d89920c6a281c2450759117639591ad0e5a1be422e8cc30155004e27780130d21139e2bc90ea89bf137c2988dec89bf50240ec81df1ff9131e313862d097a4c42257c5e50b390dce294840085b70dcc16d44ab885e164c04344a9843208745eb427383d209cc508441f84fa031a127c24f01b1106e14385dc883311cca104413840214d2208c6010d8d10161878c4e817316bc05c43ed8b5e2cb2168c44f05a10f262d48680878b138c434438786a21d1a1bdcd0910210c962d78b8c85070c3c141430794de1d6a171c42b07a90a5e015858e841f17d49bd42098bfe12a2101c4bd19f5021625e8084826b149c7ff410789760cfa081c5b70ba1040632d85f50ae21894178937e8117072c11092a881032cac36a887280d312dc130405f847e37a2026c315018100c62b0856b00d200c402f8545096612dc25c862b02020134040803100d2017c25b8561096a12e433480518ac2006413c81a50b9a166a026c081006215ac034805f096e158425986250d4a18ac0288545096a153440f84b9093a00042b3813f009a23b4493886b12260a54045891507aa0f741d3802f0c3a096404f89571086107410787b2811701a402f84b9096612dc2b0856b006218ac2a2808b02031874314408b80d2017c259804d1236140c25a891306ae12e443584b7124e0a540188601013e12aa026c081006215ac034805f096e158425986250d4a12e409a862b00a2151425a854d103e1274300813f0ce6022c14f8259013e0c7c00c8279044e15fc2cd928504be16ec17d804d02aa0404188810711f222e44cb899b12ba081408186c30411041e083898b13a2080c4dc41078d7e041c45a88f7130e2564081820504130a541699220820f041c46588bf04070a5459f41078d7e148c0818107106226cc91682950cb1055609a886310ea21e4511887d0ee221da026c04d07b90406080927f0df64614415880f0d6a19644e84101850e0a544a9408b80be151403484b90f0d0206034805f0062151425b85610ad612cc31586250d4a12d42a684b90ace02042cd85a128264f342ec88070d1502063c3829f04f1017e028800101160c1c040805f020210cc02b8155114a23ec032884082030204183808b00ba01a42b382610c6e040416f8b030eb904060a0838680bf0204183805f006201a42b080010ace10ac61582610fee1d941ea8bc124b20e4430c85a081030c1c045805d0102017c02880690282159c339810104c213cc0fd88d31152245c492875d071224ac6388411020620cc5a98bb50bbe244c2bf8583124e00443204101860e159c2a385d10201055609f8009191d022e02f806901160cdc29484df04c1022e00081550116040431b820300fe0c4c15e4203828207ec0b441018102017c1308209000212bc2b38001076e05040fd82968117017c080815501020144000813f0a8e143c31b82e3261217bc47688a900fe245c4958333040608ac18782c310860374209812b0e3e1b4c045802f06430c94705415580d20504000856702aa31d42158261185618dc19082df0fee) (q (ReplayFast.packedGroup 6 0xa740d280310a4a124427a401f8062053c181829d034a149427a844312c215ac2b0801f028204d419b895d12b20d5c9778fe6834b00c40a7830312220a74042856b034a115429380a709ea14cc13044558062053c181896512be0dd422a451b839623d47cb84cda05e12b60dd8d6c88ab11541bc8001010a159c1db83bd053a069418187f90062053c2b0813f1e3a40a4310874324ea1eb41ac84cd210647b42564455860600c40a7895f000202142b383b712ca25cc28d86bf053a06943fc856b0ac22564250836f081e329c78e90290c421d0c93a87ad099a48dc22489612106424c22a9393061e01ac36d44cd877a113c25e8b7706ba424c84183cd0d3512b6647848b839623d20d2c031029e0c0c4b28911053a02142b5864305aa122c29380a709ea09842248759169a0ca48468959034a42e484d448b92ca257c1ba909a8913190c57241a58ac2166c2e681a500311176248826087c3245c48f836f12250a76018814f053a0c0c4b3429d8ff202140d5829d07c2074c4ea8f2487c30c0c04281ab053a159c00083bb0ff200c40a7814112220f8426a8fed03b6076485783fb1c350f861818031029e244404281ab053a050477e81d903b6371c22e8f26860700c43e1429d8ff23c2c26a902c835715ac0008567099a1132042c7f90062053c04281ab053a0c0c1e0c031175d0a7684881ab82820f04042856b006206ac4f0852909ee0a720d5c03109f206ac14ec00b07c10216018808509f206ac1f0800b053906ae01884f9029e3c7c0d5858f12cd0a763fc8031029e204438d8966810b1fe4018814f010a0a7484883038606259c26b8f1c87c31fe4018814f02823bf4545940c860700c438d429d810a1fe4018814f02820a741818a8b0783002c7f5430382824f9214ec14100163bf20d5c7f91e3e0aec8154085886e19ec3fc8031029e132427b85250d42113c0428f1f205642442d882bb12be1d044b24085889e143c33d87f90062053c2d78085138625944d088c30d7e0c0c38d867902620f941f089c1091618644df8bab24d20f0425686da810b1fe42d7844f0a1e151c33d81ab0062053c2b58001053a18c43218c490f9a02142608633101e1b0433e939312b204c41b784a109121edc5c39192901f00c40a7897113120dbc38d47cd841e122c018814f0ff218cc33d85af0e82425233ec0310e821c6a319c95f135619e44d4448b80621a9a14ec44f0ff200c40a7867d0916257c4d586790c7218cc4d4894b134e0a74101448b8ff216bc33d8741194e32a48cc9269077e0f04245474186de49a233ec1410e823fca33dc1ab0ff200c40a7856b0282159c33d8f1b210a409c7f3895f151613dc29285470a8a259484183e306de422c4ac85d1072e164c16a86430e8109162b0923706da12d419f41ab8ff200c40a7880f03561f3412288110cfa259a408c4d109ae3c8233ec80f03561f343fc8031029e050433e8a8b1fae2036005871a8cfb050477e800b1e3909163fc80310ad6158409f811508d620340598811048a24f433e86a71289091640687f90062053c122903315162a02408c7f90062053c4b3892f09ae091479447cd8ff200c40a7856b0ac204fc78f902b0576259c2c7811508d63aac05987cd214d06ae40787f90062053c2b58561027e13e427b8525022a007c37e844f01660d0c0d58f1f20563aac51e90a68f9b09144974343827e02cc018814f0e360d2c49741ab82824f943fc85af027e02cc018814f285e0aec0d58f29048a1f5c4a387cd0685203e018814f027e3df4548880f12be13dc292896506ea3e3a407c7f90062053c09f8ee91efa2a2c7c8480d8ff200c40a78e6d15163a4a402c5670bb2104a3fcc03121811fae2b583290fcf124406147c38f861f749d18f148fbb0adc15a8f648f8740bc86082bb1e491efe63e91c88b87190c95c864a8ac708640fc832f03910ea62b183a8876716dc1d983f10b851ece17586aa87f30ae411a43f387e60fe23d2c46d14ba0db20f0c7a503c2077c7ee47a59be2076c70247a18b7632140f08a568f3b151423d47758b6e0edc1dc83f10d351dc601887f88ecb404c726475b88da29ea3acc4650d351c6e38d902925c23c3a38dc7590e360aec84e47599e3a0adc7a4474793e60bb40e640fd81fa29fa223c46d088d1ca667c8b2726bd1c9e21483968e370ae415a90568e3336540dd8fc08e0708845f346e3866e502a36bcbbb1e5d1b4e1c5809700311b1e5b080bc8d6b0db43a992368d670e2c130456d82f215b2356c02915cd1a7e0e992768d37137413046819c8219ee33d82bb056e3c6a33dd21b1e1919d605f86708307219437041818302060c12f42538302060c2bc87cf04a6097a31bc1bb0e5e1b5461246298122333222fc5f70d4a189a22ec02907f601fa1b1d0cf17fe117c88542558a5201e20d3c1a71ad9090e5ee88051681069e2b0855f0cda0d8c69c81a706aa15cc92f80050c5205cc12a824302921cac3ea872d0f5a47046ce86370cea369c29e8d811b2a00248c6845d052e351233ac2ad04aa15742ad92d70fae1a6433d868f1b5118a612a816f04ca1a7c68341a786c634e433682550c0215740d3857d0c120614340816f0192035c05f826521b22abc6ca41a784aa0d8c69c82430cda18dc3148aab04ca315c8dd81a71ac10d8e33682550c0215842af800501a6) (ReplayFast.packedGroup 6 0xc40a78067078203844b380af014637140838735053a109c20040e18146038c9db803101460382057c0a3006202bc38d800b01c7007c018814126ee5032057c14103f616ec03385cd00621b341e0814f00024e4c4b3897312d604c428b830f01ca13f420b80e310920b6c33b80ae81cb00c40a780670782259c0e980a307be25742108401053a0234083855126f9038e4b9814103f616ec8b686cd084e004429c840112b2252429485e912c902be35589708147019c00f8031029e15ac2b0814101460ad408b80e5078210044b38427084610844ac836912ba038c44581350e6a1b3408c80af089631ac4b041358062053c051801f056a039403383c112ce045c2008427084a25ac211856108420da44ae81350b7600049c9851701c6222c27e8849042e1b1409b840b0ad6123447a82f30232046c057802f0896258456c8f3108a23cca09ac849006205040fd89110e6a137c19f83c309ae2b4c6fe40e5803e028c15a8031029e019c08b856b01ca0ca4130842312b206ac09a895d02820fc42b08369014e244426f835712c2110c4b284a1084a25ac213884900024e4c39a851d034a098c2bf8bc7078e1fc2131c1c1003e00c40a7854f0e4a1f04131892f06fa08fc6d941a592b225ac2b0896f0b3616043e040e5822e007c05182b50062053c2b58561028213d4181896704c212e425f84c512ca25844b7843901c6222c03880e50c56181c2d04117803e028c15a80670062053c0a080010ace15142948527053a25944b380e3111606941fb83b903f62444144843912c202bc23c83d1022d0a260a087a10ec90696018814f003e0ad4033852712ce0a7404681a5151613548be41a580ce0a740468031029e007c15a852712ce001c72484d31e65028e00f80670062053ca068289034a0f0405189670572001c70941a58512007c0338303072e115415c828d0062384c033814107ee07ec0d285ed08ce22a222ac06705120c0c1cb940d0062053c0a0896708aa09841fb81fb1222117426a8c8320f911760a087a120cd11561448031029e12e425f896512c210e4703800920950e5e293845c860700c400085670a8e13d4674428980ce007c018814f0ad615840a0813f06520a741308425084610841b48397099213dc05383f108aa25ac4ac895d12220a2426f835712c20c0c1968dde860708fc120830308fe3a7c237907888ff16a42df88168513019c1f880a70842109c018814f10922574497891100e2222c55380330512358a22ad40d079f00c4406439780ce15ac194829d04c200c40a780010ace33a407183cf072e039403887c31115039649788ad01ca24f21e7c01f0062053c09f936d1f1a3e0426b8966872f15ac225801f0062053c11f824106060ae44b3888b09ae02bc74c430380623a94237907e853b15ac58540e1803e050415b8ddb000e3c22033c30300cd02161a486f1072e006a033c0850062053c0008567027e257c07083b707760a74488845508fe11741e78067091511fe018814f010a257c07080010ace0edc1dd829d122211544b284dd12e6176454e939300da38e4726848707b51176018856b09ea0ca41304067836600042b383b7027e0f3c216842900ce11fa22ac13f0be20f3c21681cb109223d4033c06706410a762b3800101c20eec1db8085028207ec2e8845d085617c2070c0e1053a115422ec3a7018d11560188001029e4e4c4af81410ace24442ec8a9d00da294a19fc14103c23912070c0850062053c4b3895f00024e4c290814112e60cfc18781fb22da0e9c2dd8949040620d439080e0840700c40a78967003e15ac0a086b923fa19dc318826d0c6a25c4780896f0406112a070c1410d9a0c3c018814f0506177c03280e11092222c008800f24060462042c031029e000428d8455010a4e4a22ac1410ace07ec0268be4810b02142b384550bb2069222ac01f00621174a0684cd0572418c7098c8308a9146e042801f0ace030c060829d074e176419f81a508ba119c15c84cd9e2237142f6845488cf50340188f1919060394490445d803e00c40a082b5056e3d347848ddb03b611561f38916834b007c01881a5056a0adc7b443a78282159c0fd86cd22da201c2e8433f8062053c4af85671222176454e806d1baa39147318a8b1c190a7601888f0834b007c0188f17057241f2083c031014628a478c40a38fde00c4515408d806213e400f814f02823c04a068967056a4dda042c0310002159c0428b79018502162b3800107760edc26e87eb04c20cfca14407b8146222a00fc567003e074c03d808d0bb2007c03d808d053a021401880010a4e04d427a87eb0ee901ee00f81d3053a0214018856b074e13d403d83f306520694061407b834a15ac14e8031003e074c1d384f5089202142b3814f00020edc03d8303020e10b44ac895f12ca09841b78bad08ce0d0a1d3c00115f1069600f81d3053a021401880010a4a13d40d283a708aa01ec24885ea88ab021414e81a5074e007c0e985670bb20232124c24903a6068c0978961014a24ba0d2c085053a00c429284f5003e11740008567076e1ab41f8808c803f0a740428031029e00042b3813f06060694292801f076e115425b87a30a3511561818031029e0a740d28001010a159c00f83b70ea62564292813f12de115461587a308562a7c0e5896b11ea16042668f9488ab)))) (q (q (ReplayFast.packedGroup 6 0x14419b80cb18ed00de00080cf003e038c0788051098a14a41308421084e28fc01b80010a520984210842700aa03aa071c051098a033c2948261084e108400f856b0ac2000407180f9025e044408782f305ee0bbc0e8862d0252155c01a412f80a21314067852904c2109c2108001027e0c9c084c53b00ad038e02884c5019e14a41308425003e00c4000856701de1fdc60285d304260802067c051098a042413080cb819e032c17480e28213034c0288c49003e00c42b08141000204fc21084270036042439c808b24aa4b4408e832f06760ba43778129006a155c60a827f018d00d642288ef006a24ca094c031027e35346b68a0f1a7208fc4974109800210842138055027e072c083c03701d7050433640e3803e000429380f2819700c4a0c80ce80a304bc08481350456038c2a68107003a1b2402840af85a203ac49b40518282042409a822b020e007409f81a10afe0144071849d003e00c42b585610002030c06089e30966124c2488c2302160bec19780f101f20c1c065862b0176047402585e7015e04da065c01f01ba050409f867f04b2180404f815501961dac37d89d111961a742918128826f24dc497890d11de068c2a44135820e0064097c0d701c504b64f680f88213041c084938d01c504262b081070b36038c06b84d881c7041c084807f019e098421380e300350426083801f0ac2000408480cf01e2098421284270b36006c0838141027e068413c833b159e0c9a084c107006215840a0813f021214a41308425084e166c00d81a102570ccc19d82c4821315ac06386430215041e2b583370846041c13086430212033a083c3370986030a075c2d1139e18144d940e5827e3a84819823f1f11038e213848481470adc05140cf803e000429380f8814b0924097891b014a2432057c00b069502360dd926a80ff00c41988339058901ee94780ba80cf08444a3401f803e0f3c033401f80ce007ca0682b501c501ce28c836f08761ee424740678062053c4b980670c620232033c031029e25cc0008031029e4e4c03d85bb00ce01742b38523061e0234141871f0e421d2c41a86b900e6244403f82130ba60fec1fe83c104c2259c33b897114a223d410281e5015e259406184c505a902be03d806707fa0984018814f07f60f044b38491141901ce0008031029e4e4c033805d02820234039894905061c74915831515ca09fc05f8c4901d625bc25880ce80e70004018814f27260c3c291807b0b76019c02e85670c7218d4141896512de1c8425b8c49106a03943e8822300e609842928ca1040502360008031029e4e4c187852300f616ec033805d270901ee033807b011a029c063408d811a01ec063408d8062053c03d80670ad602bc0838643018613141f983c113c202345068966820f05048fd40af8062053c03d896500024e4c28e806700ba15ac17d832f06620ccc18a812d12e62444109869d0e4220d409580c3072e11344b380d700ce00c41f9808d020e05fc05781db090e27347a884d7225504ae4b986bf12ca147409880310ad604fc318864323fa16fc4b58ce10692083c46b825b0d52081c49782dd2879029e000807f062a0af203dc031029e029c4b9852900f6244415e83330a8e257c09585bd0bde25aa095c031029e01ec48880a70a520af418a8949066225cc0009393061e14942a285670fee143c033805d040620d4070c7210505029e03380a704c2025c0708067020b000403c40e1814e0984018814f00f624444b9806700ba00042138425084221244b5939301c2041437481178d3a0a0a070c95d028204fc01a856311e9029e018814f12e6000425c80eb01c2252418480a681c300c40a7807b12220c5408b82bc80f7019c02e8031029e00042b381d301c225cc03f821300ee4e4c0728529093a12e425984b701d625844b78295022e0cbc248828307fe13d438e83b9245633cc03d927e822f12e4294849318461e1a070c1d300ce00c40a780e110e212e4072c00100fe084c294826081c3032406040af806202bc59a81db22ca135c7b340afa0c2076c89e40a7803e00c40a7849d0926124425984b7096a13d4122896f12b2259c31a841b015e029c79b90f509aa4382057cf47224e135488640a7850e0df42c340a38b622cca033c0a30186028c0608067066e028ca1280670a520cdc05380a304c21fac24980af05320072057c0af0ace00040338529006213d41dc8261096e12cc2b083370e2e053c2b58141027e09fc19780e10bc233cc18f82590c56078c1a140e181460062053c0af0146019c0a081fb22da029c02683f704c2030c060849304fd02be0518067015e0dcc06140af8146509c03340a3814602bc070940d00163c3a057c0af00ce15ac0a081fb014e0fdc13084b9098a1222070c0af0146019c07280e1000e038a070c031029e0504488873503b217b42138f07072e0fdc0d5896704c23c0c25c84bf01c103960518067003e00c40a781411bb6370c15b891103b637541fb83f1072e09840d58967097212fc6e780e192ca10e44b040af8146019c018814f0ad6050400083c1015e03849c98967122204c428b830b01ca045c6e68ddb0256370c5fe84d109961a740ed8f33053a278420083371b96102c213842512b21dbc424896b07020a4208bc0e5015e00c40a780e11222019c39a81d9084e023414e840081cb) (ReplayFast.packedGroup 6 0xadc9f5406d82da4c2407f406984fa2aaa033c4870c7d017e00089f680a30e3c3594037a46212f42e1403580022f2c32e89e9280e097c0b582a10ce100c6023811a803f02640c48016800300c400084a3003e017c01b80310282025c01a401f806e017c0a0801f0bae00d60fd83891cae001c80e4001806200dc2b38035085617440188035085a00dc0008079028207ec3ae842b025100d601885610a0a03540288001006e00c40a0803515da004402f81fb0eba04a202fc03718e900d600080370ace0edc0188435012e003c2e885610b3e00dc0a0806709be00d44d2897911ba161410a87c0806b019c2b0859f00be01a446c88a306fa01b401a4069828207ec01b8069116a1e7c0368df902f202da034c37d0b0a00d403688c880cf05040fd85610b3e00dc48b89251226234c2c2805f8d46017c89883e52225017e1f583e721f1014600080370ace0edc018801f0ac2050409f842f05c210cc1b4822900f2178c0fd808b0eba495405040358f7a38e2018c07f018e00dc2b38073074e17640188333006a17bc1c44035800201a400f8031062203c414d80d3027e0cbc12c803700e60e9c03f80d704c203ac402852b09c2159c2ec80850eba02940078104806300dc03983a700fe01a406b826101d6201400f852b09c2034c2b385d9053601442b585610282000409f827f0c8600c4078803500be027431685c324b202bc09b806706021d741f0800f0bda041204ec13f288d021603980370ace0e9c2ec814114a5017e01a800100d2007c01880f100fe15ac0a0829b04fe190c01b8073074e035c06985670bb2158439e877706da1d740428168806b0004034801f006203c403f856b02820a6c13f8643006e01cc1d380d704c214ac27080d30ace17643ce865b006a1ddc11280a6806b01a4069801f01ae098401b807f0a56138423c8001006203c403983a70ace176401a833b023a026402b875d06be4b340b4403580fe15ac0a08069053609fc321801f01ae098401b852b09c2034c3ce861f0cb6000401880f100e60e9c07588050ace176409f825f03422c7c0888389013a368c37f810500be00d2018c07f0ad60504034829b04fe190c01b8073074e035c13080eb100a007c29584e10992034c2b385d9006204fc15680ef05961d9c16282e70196113c3ce865b03422c7c1c4810500be477c72640cb80fe15ac321803700e60e9c03480d704c203ac402801f0a56138406985670bb201442b0813f0c5a170c92c80af0196003c033852d020a0c042f683e080cf01a406b826101d6034c01b856700e60e9c2ec807f016e29d4a0880671c71032e03480d704c203ac000805307ae041a057c03700e60e9c03485670bb2164c00880a787121832050c321033e23b203fc073006e159c03484b904c21494018801f000203e460285d900fe1d7407785ef02d101fe03484b904c203ac03985250062007c00080f9180a00dc2b385d90142104c03f80f305d22d2c0778561027e0274052800f198e4a5424c84950bde2f6c1c48105014e37a2050c069097209842928031003e000407c8c05006e0284008875c814301cc03484b904c200dc2b385250062007c00080f9180a176407580b7092a028403f80f305d22d2c028856b0ac2034c053847b08f2189c1c8879a814f007c03484b904c2000429280f900fe03cc1748b4b006e159c0188c050bb201cc028856b0ac218b46608a75015e019c72f40a180d212e4575407380d200dc00f8031000201cc25c82610a4a2e3c60280f880e701a40398011019d01ce0348051006e007c06580e518921314130850f026a033c5c7800f15ca00dc00f8b8f014a01742b586310c96029c29c85bb059e0bbc05086c1023e049c03988b51316256433c84048197032c072c037003e15ac2448b8e819703bc03f805d00d2014401b801f01ba00c426282610a1e03941a48b8f06260af464082c50b760b3c17380c7021618c405086c1023e049c0398931116a262c46c80cb11ed049e01b801f01ba26ac45d893511ba032c47d411f803e037446189c31276240447180cb8262049c187828b041a48ba050c037135226244e08073894201ca034c0a11892032c077801f0002030c03480f305960302077c0310255039601b801f0002159c03c8b8f06261ec415e40cb803e000407c80a1018601a62928068816f00dc09f8de9038237946f183e3122d029609f82f300961cca050c01f0062000405080f301f20ba406540a1816e014401b801f006215ac2b080010ace04fc06185250fea1ad409782610c4a02cc05780c1023e02840778493092213c41db873d014a0c54611801c814b04fc0598137014a039208fc141023d02de028856b0ac204fc05b862501764b8c2ed412f8a4a0caa05bc0b70fea030a05bc0b7003e000407c40b7803e02dc0878031019704bc16240b7806202dc13081350196289a09ac01f000203c205bc0b7016a050409f831f08e604d433f941e826b04fc2c6801f0ad60004379876701e104be18880c082530e245294051806201443554105806e05042968105047e30e474f81d91d1d0416018813f1f760cb47d78fd31f86299c7c3405f80be36ea075c037003e00042b384e481c70f8c99940cf806e0412065c5250185014600f800105ee0bac0784037819600dc02880cf0a5212dca128260819f032c01b80c28197)) (q (ReplayFast.packedGroup 6 0xc04094834b02fa16cc84a81631d8505f674b9029207208fc013845b02c616ac6ae809102fa41441ca87d08697058481c83c31d2e116c1ae877d0eae40a411f9397161905d609482bd001605d20bec78923ea03240b98c9c82eb19cc06e81751d7a424411f90f72196037475e845b19924244662816302fa0d2a0bacc9b207640ac82c8c9502ea3a621b0ccf524c50bde6b38ac31b0904a60058128826b02445b1878882530e2484a82bd00ce04a4883904f056a16cc56191cf223a04d488d42e18e5e1b545cc42238b6603aa094c387057a019c111839706c204a40058573069e0bdc320905324b2090422782e086c30af4033839704460d84094c5b302510d860058223069e070415e8067072e0bde1b290508447002c1cb8387057a019c82782f704462b0c8694223856a134c111911a85ef17dc2d982b509a6473c17b911d0902196c1b091d6872f002c1c4c2bd21f50e1e00590948703121c5e6436f878647a21b2c5ab025304a49248a3086bf132459742118fc208448dd4163847e46340b191ba82c306ec2d987e126261b540b0834c86971cb43aa928c86930a9c32242118e5e058c0a4417781a62bca0bac23f08b605f4396875522de052c0bb8175042105f693a87ad06ba0d6c21e817d087d0846119823504d608421a1c5a3257e20820bec51109fa128420a817c860f16d42fd9323060d0cfe0038e1e80fb0f8c03e432d8b6a1704230432b890227aa193c3c315490c960d091e0863f0cec2c68fb680871c041c88042861f109420043078bf616d45f042e189a629b421f91d505c10c0e8bf8cbe8603002c1484137826e48c217dc2650f750bde9f7911c85c340a48298a4120a90b760038e4285b7002c84942d7889e10e436342d58a960fec33242d389d20c6a15ec00b05790b4612082b523890af60f18290853b0d440e5429582e64c4a148c0071c6d0a3e1b283b28257113c095428da3360e92144c2410759092622d810481df03bc6e7423183a62a62108c2d305ad03be0e58d42819f13248fb406780ce08a47a58f150b663bcc792827d23b22d4473940cb869e083c10840679ec608a47a580cb01de033c147824905120a441c682bd0fb61f848bf875700ce0a5414e823105190a560778289071a0af403387e10eae1f6c8bf829504623d8214ac2951e91019e7968f291e3a089403386591e4e099458c8dc6852310dc7748ef91dee0c8c77687be84930a3c06582291e9603bc067829105a21f6c3f0917f0eae0b54146824904620a72124c2491e510b5616887e10eae1f6c8bf82d505163d5c1188f5285ab0a2c79042498fb61f84146917f0e5e1d5c124823184820adc9a68ca5046109267368f1d268a34fc0a0824885a33ba477c8ef71dde0c8c1c68ef10fb21f848c088010eae074c0b6817102e609943278d0716820de473484810eb50a467738f131e1647641458e6a851f032c1148f4b01de033c1478291006215643d6828d2652121c7378f1c857b3cfc7ae8f23090e19640938b491ba2463c7ad4291851e032c7a580ef019e0a443f087570062047c7908975183639c2148c11f1e250a3e06582291e963bac7738ee91df20a3c26884870cb2049c9328dc1231e3bd2147c0cf023e3bba146ce7723b23cb2144c43701de0a3c9938f188197033c1148f4b051a3d8c7798f25019639cc11f82908197032c77982890aee083c23a8f5f1e82121c3c8429d95024e4214acab901a627f422785da8523032c9c8428d819e08a47a58f4f13b23c9406582891de50a2e23685ca85134e6c7b040cf819e3cd2131c5ab0489033e7a08263019e08a47a580cb27ae39cc143c27d16a109e6089805284c7033c7a08ef31e6a3d2c114826304f23dac7a584d10b5e15648d187ad06ea4ca213cc48702163cb49d880091ed2376c58c80ef04ca27f49c880a7089e08e49648e7684c708a47a58f630196121c2ac87830f5a4f9c4fe93350882113c26480751ebe3c947b082631eb101d61be84cf073601d2131c5f70ae2062c9c882390c5618b433386a511a245ea122c3e327622ec421c91a2820f1de43f640a1892e0282067cf4f1e6a3d2c08380ef048a1f8436a8f5901de3c547a084cf0f8600241de83c3019e06ba124c0091b8d091612282291e963d9478a93c10daa03bc792869f269909167a781079e6a3d2c2ff80cb06a63d040758106845716bc3cb83a484530e0c782422587c625da111c24108b2477a10ac23f0465000600086d88427000460942118002296a107c00124e50836000838681db000407642038002194a0f1c001178507460008408839700048c341c180024a4a0d5c00125d1069600092e6833f000460f4189800249720b4c0010c2905560009244828300045e540058002001209fc0010add04de326860a826b125c107412ba34e0db2052c0a516a104a62279258824f0f8c192411f8dfa23c4235411d81a602ec2278a1c821716bc085411b856e473a085c487264d041e0008d45230e00246e9410587862eaa07fc3c30fd903be2d785b31e3103ae1e180e5a3324bec5d540cf83664a82065c5b31e2902162278084816f15e45b340af88b227f2018c0010aee0d3c069800508ea0db45ec80bb05de00c2021c0431645029e11f845b176502965919203044e0a640d040a18bfa09f4325409d80024bca042c239259101fe236862e80e7) (q (ReplayFast.packedGroup 6 0x476469a428d89a24be45a4875506ea0a32287c091002d091e13282cb0992091c2878a770b0a089408593d71dc1161685486b71d55143e2c291d908b64314855850f2191161676982451dc5091e2c28247210a4234093908a8b0b437487a90f307c6121c5c44581851615ce9f4856f83e638d463f8b19070a15b601382cb00ee122400780c28ad71a7c31040fd837603f22b3c1bb06d5136626c90648ac74764816456189b63a722abd0af218a3acc818908b216e116c5ac455397fe10fa2a8d1d91db629dc74d406d83222f7c1c9806c858b0b1407942cb81f20b2c079453b804e1aec9314537802e167412f453385163eb21e4c699079114b626b8b2e8a570d4c0e5451b89a21dfc90a91da8a33035c24980c289ef135415c85a489131494278428b9f960a2c7c2441586a613d2145d2b1051613dc20a835303960f8c2448d4c84571abc26b822a85170a2c7d042c585d228b416244f789ee499c27b8f9109ee16b428c8067056a002c5628f708a33069420a4517892e27aa164c2e90591145622784c9286d10567e584151f81143e2d589fc882b0a2c20a82631f4112a60698aab032249dc13b8823002d10567c284150a1e3e44033800b0951143e2878351001213d46f0450f8012017c0f18dc106424fd220ac50f0b5a002400582031f2237947b884150a224f5c740451181a62d44132827704e20e14455810f04bd143e14582031f3910562408487083e3ef21f9d2cb018d0b66236858a85173f2c1458f9684570aec115428b9f0a0b6427b828b07e6019c20a81410a1d10562848415001639e220ac00b0829142623680d30a2910564ec84151ef10fce27b82d905160694287428ba56216b40d289d900ce0fcc1458e8487e727648d98fcc85b30fcc16c8f7287e70b649ef83f30a11143e00592a487e713dc1a783f307c616b45af450985b213dc93042d99f0a3f0427b9359069e3ee416c85091f9e4ac4376818903a63bcc15a84d322e514267dc834f16120fce03380090312379a014c02907e64e22282c189006104562bb85f9022913f61a784f4882b105459544f783c64ac2232c3510c2d082e232820a89eb00a400244e580163eb2082c4590209132e0dd84ca89c31b740744373856a16cc1b944d98e32050472544cda6a2019a21dc0d30875132e6268688898b06cc8d68cb6817b095c05e44c3800e00dc6f344b98376020225bc2b7235512a62548f70896b09945a844a9a6ba3e02251d00706b512861f39320893b17240b28a76891f07643104373a392468c384806b01d10c9618f832506e6478200fc65f003e097a246c2bb068d122e8c0921d234512261e1899c890b16cc2d890aa88ff0fc47c0447b8d5e2b7a239c19302ad11ae2d993a688cf41fc9008f8c88bb135c40b445583a6154a228c3c30f09110e26b8ae2887732ec0c2867100090c76877831d21d910e6177825c886f05347684435a37e4e42219ca771c91106e2d4841a885708fc1fc441b856e0ec220bc5b1193110563ab919c882716c461e44118b6206ec61a826524d5102615c84d7235102f605e840582b251140ad424b84962f221f8c5af1fa10f861cc85af279107ae12f81eb0bb90f5e1208aee878f16cc2d79036875315ec394413586aa04d2147c465051d0e5619d84a886e70a944eb434b89d60ea217bc42306e50b862d79378853f086c14f4037828600da0d1c55d0f9104c609886da8253135c9c740a59f5a00de00580a5006e04a482640a5801604a415e803721f2002c01b839502520c040d180a5006e0e1c1ca812906020af40338ac3220a0d4c0e5911501a611bc28a41a3834a4412052c037070e04a41a58ec0806f002c01b82bd2092068c2ff8037078e04a418082bd05c21b2c57b8353039605746be924301a60694052872d0da614541bc92751012432a170c2bd1d79068e01b8395057a0f5a01bc00b06020b840d18179070e00dc17b83530396415406981a504da145454b846f0482414a17bc3c71d8500de17081a3078e04a474b85ff0dea125c237803685c3068c1c383010b66059c170800b06a6072c0b08d8685c30af4180838702f20f1c0d185b300160d4c37a849725e2019c15a873f03760b840e5846f05ed0b860e58d3282cf05e40b341a380160e548834167a39e1f643f0873105c2068c0b34095812a01da1e3c179070e0c0415e823f22de15b439686f907c20f1c1f8800b0a6e4bc4202806687e30f841e38395057a41621e3c38702f245bc39591ad0ada08fc1ca82bd07ae002c29b92f1078d0f861c3856d02f20c0415e83e107e2002c204806725e2125c82a4409a2de1cb437c823f080b0d4c82a81cb0dea47346ae43f186960e1a1f0c387072a0d2c005904a87af002c87b43cf8b4e04fa1e3cabf00cd0f0606b8726876f072c6c043b38396359a1d3d343243a2052095c4d30256476a1cbc49f0a110e560058397209e16cc3f082e1191a0e1c2d981631d8616cc3f082e103660c0415e8091072a2f142698066873705e498943958b6646643f083bd17e20b821b2c00b21f504d65d1841108b642c2094c3010252069409a8129060205d60138212826b002c86783970dd60c040948175001605846c0809102fa04d45e2417d804e043498b407b81a601ec5a84135877a06cc069813482eb002c0ba817d20963afc849834b847e16cc108417d82ea) (ReplayFast.packedGroup 6 0x1eb45de8481083e15643d68bbd16ee127c15d84d50e16039c28380fb01d214748cd809f00ba0c0c9408ae105c210341648bf302631fa418c8130859312041644303864635f41818ad6864712042438d8f0593031c132808c80fb01cc05393e900fa411c82b8f1920c640dc26983f3163233b41329081090e11043d787570062119a03ec0a704aa4fa4162807d163231fc033826502e633b41648485213a42ac1c090c885930ad411b874f0ea247048bf82c90b6633f46c842c9856a2b5c6c892811b110b160a784f90042050400286811e6225a203ec067058a01f42c7909d215635d486281bb07c645a4186407da7520ad42ac919b00fa06ec56a42c580ce4ea4162909d2156432464590c4858b019c9d48ac680fb36ac6c8807d1b11095612a8ced0a65095605382c5029e09547be8f8b1efe3b9c243828b231e284a12ac0a7058a0c8c9f484f91dda0b2458c806704ca09547d68375051a3e621bac487188a3e5a12ac2551f4d0b261458faf1f660b1e3578b80858b3e6c7da8ef905162c649f48f8d1f7e3114243827d1fa9091e9f493a484570a2c7d440a7814e01ca06cc3c7090a40aa053c027000a0d44053401d8b3a2efc0c6801d01b212ec328417193d214da053c2c5011312244f540738112029c7d4910f20963afc849823f056e01cc11a81d30e9e4d5c0b640a781124fa47d680a720ae3a5c824902909a203f481c81411aba05c4033871b024310ac08bd1a523c503f611f8a5e814f4fa404480a71f5a18c49e2817100ce13e40bf814f0e3608ac07e8ecb1d5230cc6188559188a1c2c8cd87ad01ce03a457082e11652142c290840d072d03f612380fd022e359c0a08120848f427411f8a6d23ce116c0dd90d702823622115d1031d7a045c8484171a7d205c40534121a7aa420a039c23f056e4ab403940a78112029c7d4910f20963afc849823f056e08d43a7875723820524595817318fe4422053c089014e415c9f4904909a23a5c7bf9029047e0484033871b085627fc3aa845b0e1640e48f181411ab90486053808927d2412474b905727aa05d481c40a781124fa41158067014e2c6413293c51f5a1c6c0908ea91d7a0e9c5d28021037634ca115c573014f4fa404493c5014e04847628ec91d523af435782b70c25048605393e901124f147d6812100ce05fc07e87e123b61d5c22d842b210605046b34121814e4fa404493c51f5a30fc84893d502ea420a08bc05d047e156480b842b16861c2c3a88bbf04b20bc407380e923e22dfc0908685022e2072053d3e901124f147d68ecb23b24272044d3e9014e08ac033824701123e0c82c8e9b20d640b421587552336173c676906681134fa412380a70456019c1638ced274a18c416480891d9a3b5c0c7d1890b9d022615d93a509f2063c26b80fd06ea02246b5437589ae0aec21585590ea21c2c8cd917f23e203a4570862107b61a12164cedb23b242ca123c0a727d208ac0338375059233b41f984d5048e11545978e9e88ab10dc3aa842b267240c221bd19b0f5a3f2457043f3a0c64f7483e4375845633b49f480a70456053c164806709f211ac1ba84d5057625a494083f287ff115437643f387e630f475543f389aa03f40e591d91ad10dd694090ab23b23b4a164cced051508ae9f48375274a08ac7c185631d3508ae9f480a706ea019c9d284f9058e063c1158b1918fe05cc16482bb09ae02241f993131a6d0fce26b826501fa29dc6b542c984ca1544859422b87e60aec26b8089059208ac76c80fd1b310b2676b80fd1b2d02260e58021012225a40448a2d05910fce8a68edb21660ad411f8a3484570f8c11542c7a7d2029c27c828b1dda3a0c58c82651dde3f1c15d814f1f2625a497c81cb0eaa0b1c6a54375814e4fa41ba83f300ce10dc58c848b07fe3a8c84085af23b240d2245d06120c62e443344437886e457c1c0907b044a420221bd06120c64e9c33443ff890e1fec3d7875704ca474c7528215206d0fce1ba80a705163b9c7c58f8d1632121c1328a131ef90dd69f480a706ea0fcc58c8c7f00ce09940b9928707fe1214854866921550ffe15a82370eaa1eb421b8487177a053476943f388d60fcc940806687e73d2c1f985832152429485582bb0b490fce15a855919e21eb41f9913d22863b4411f854116550fce2438bbd227e3b4c2c3823f02820eb46c84375814e4fa41458b1904ca019c12a83f106ea3e643348f9a86eb20541ba8c4484ab3e447df8fbd03d3121c50940a7a7d2029c0b8cced03d1029e0b8858127d215bc0138213058a132424480c704ca029c9d68e9b193e40b2053c255014e3a7c75281271d45029e05383f3042a1d543d693291946121c82243f3a062049c81a40a7a10240dc053904684ab418474c902b2076029e24380a6848f4e9c74c91d9205505c62b98170831f3b348ec909e82e305c49f4846b0b02009c1098247031e0b142648b2f0916155c15b8254858b009c1629262831f009c1238095031e49dc55581d30596132412a85c9165e42ba12acb2f2299091e895912d1d9a427c11f82b7146905c69f4817103d34f3c013827d19c6107c4f48763093201e41ff842109e22ac429d4171a7d211ac2c0802702e202560f4809482e3009c1098ab902e2074c12383f3018e05bc3b1825482e32ae40b6856d02e1161e899914321ba3b4c24381388b0b))))) (q (q (q (ReplayFast.packedGroup 6 0x124832807d00da01249f480950b6600cc0708719158e01cc03340e1952631fa04ad3e9009244a203ec0491f8101ee31b832680db0124856804927d2441c9ac806d20ca44a401987db22fe1e4c03d914721be019c5d480e319ee0ef45f88d9480f7451c86f80e300fa3652036d06500ba13649ac81751f4a019a024c04927d200cc0369095214601ec8174093a62635b203dc5b318fe05cc7cb928126263c940398d6c80db01249f490a300da019c84a93dd217901b6024909500924fa4851935902ea42f41229088809301249f4806d00ce01ec58c826521f63eb482785b3056a0e9c5d28021191901ee033935921f63eb403d904f09a6017415a8559219e4e84385919b0f5a039c0748a610ff610fc65185070a3a0efc66b849f026101ee0a08c8f209e134c7d682b50ab2479c38587ad047208fc3fd843f05ae3b0a036c049006601b463f8173163209940f98e350b6a009c03b8227068a03c403d8fad029a3b0a03dcc7f03e6009c03b82271c6a043c12f8191101501b602493e926b243ec8278fad22324d5499c91d9158a4e4431b87ad1d860ab411c83431b010126019804900c307cc2da927714c501269f4803300c201b4024806720b6134c597907080934d642ac87ad04fa107c1f78481162a0122036c06127d24d64036806720b6134c5358b2f20f501b603093e926b200cc03d806c80fb0e140138ab913e21ed203dc559233641c4013917109920254024406da39246b40ba9061207627f422d844f00f63a62024c04924c501869f4935900fa00cc03080a7279e0e14036809102e20ce415f827280db4d64049806d02ea0a1c13e841f186a12040dd85611af204e46ce406da4ee2aac03681d304ca1f848dd86d504821a1c6d24093850e338c14a858480c34fa49ac806100ce4a049ad406181264fa49ac807d02ea0184070913922ba091487640e1a3b229ac26492971d9e3aec1228edc80c305d49ac855923360384030915d1b4e43b41e18ba880c305d43eb919100c2454c6d180ff21d101863eb91c1090e05d49f380610a223aea070c7e10c6e3632049d3e926b2024c03380d1856a33c2049caab04ca024c67882ad24c613245358b2f22b9024e89c8a6b235e1324156926280fb0a2c019807d0125029e5638066812707cc2da8a6280fb49e4145407383e638d480780928053138c014406f890e1fca030c23f029606ec6bc404995720d12019c06f014e00cc9f4806700e6091c27c814f009203440e5806100fa049a068cc7f02e62c6413281f30b7601740ae80d102fe40b482c82b90812135c11b8b210ea20c2c8f881e70d0a03843a6417f891a3652068d06b1b361cec8594049829e091c27c8049039601840688127a05a416415c84d712d1034627c807d857625a461e858e80c341ac56390b2809301f4024904b21ee35fc38d817f2741012603e80610092357c83380e320b101f6030807d207a40b415c91bd006241a203ed107009301246c5818f1b2d0186887906b1b36453489690b3066a0f8c15a914f00c20f0c01890e280df029c01993e900ce13e41158eed27562c641328fc71f060aec7c9814f12d22e940e587188067029c9f484f9006601cc04f807d0b7607cc58c814f00ce099412a80d1278a05fc38d89691642072c093806f209240a46ae823710260e8a037c1b900de359a068c25527d2029c03e806718fe05cc58c8265029e13e40688ced09aa07940e5896905760ae481a810b205507960f2810b086e1d540f49387206907a62d7828d060635ca0f2c1e5205607a483041e58b620aec33483471b1d03469f480a700ce44ec5c8928080fb029c9f484f90066053c03e80d102fe019c38d8969024e072c0f2904908a235720f2c1b91ace4cac6c141b988224e848484127a206415c9d081cb1b110346019807d27d24ea4053814f09f201cc0dc8067050e19a40689061048a41ea068c4d5057625a40e58669024e4a0489e80d11b1d06e601993e92752029c03383f30372091456390aa83734a0489f407d814e01f2068c1bb27e9023615b8ad680fb0a2c7c78eeb1f5e4cac7bf403380fa029c039825527d213e402e815d029e0b1401985bb03e62c640338265011a0344814902b01b21bb41c0903481a3135415c8a1323522c8428e830b03ce13fc3a6408da7d2019c26a8c7f02e62c6413281f30b76053c04f85b105762c84037808d01a20d1c6b340d18b620c0c67686691ae5023615d84d5029e35a484281bb04262c04909804480df0aec2d884d500ba05742ac91a9174a023438587ad061606e40da80e716ee079428392fc806701cc053825527d20b140a7807d27520b240338033206240a4112902a80670ae49d484f9058e0b8411d90391aba084c26a86ed00de107c4fc8481177a03443d48033273d08ee31882b909aa01740ae84370eaa206c11a82370d0a1a0c11d830904de1d843af872124f60a0c241880285c340ec8de803120bd0b1e15c84d527520b8418c9051058e415218cc2b9086e1d5411a823906320e0483d4319857213541f185cf17120fb43ca870905ad0b86824905d09ee4182164c0670592049c1709095060635bc1f183fe85c30aec6b48ad70e861eb413e87bb1779049e15d84d505c2049c84d90971ace11ec99b8ad6824f0c0c6b781271ae50c0e15d8ad7086e1d0a170d0912152169485242c98ab2) (ReplayFast.packedGroup 6 0x24c04080130002413c87d80d1014e019a068c5b301a1024e0408013209e000407180931556099493b81d32686019c0aa80fd071a16cc555826524ee074c9a18067062a2b2c86780eb0e861d540d6821503663b0c1ea87e281fb49dc5558315159607f404c8219170a4952071c0810afe413c000838d1556099401f90fb0b6633c415982af02ba433c88d8cd708b209046168a87152e06d43ff876d0526183a040c0130002413c0408093099a029ea0091068127000487d40818002413c00990fb014e020407180670b6a16cc04990cf10161564075c7ad157207ac19d81110796132421f80fd1d86113c5ec40938b66433c888911b048211641eb8a71223a1d3c3d3809281c7134c1b94081a19e04c40339119010212840d9839f077a1f8c76140a7a09e000400980e321f6029c1078ac32235038e09880a6816b0afc0f540a7833e019a009d04f0002004c6c081bb27f2312c11f823921f6433c03d844f25923b0a049c5fb0a62286a009d04f0026083c04980a71b05024e10784b92231004e82780010026019c0498d85048218446be40a7991e0202049c1bb012609049fc8c4a812706ec87f80eb0b6644848aa8c4b186a3b1c11c8ab904ee034c0f5810f0169004e1a780dd005a501a000ce371f5a413c000801301261c4c883409386a216e438785f7027e323488384e9041217140b48695055a317476140138002413c049805f00260644555927704ca029c3d58675160d029e02f910b0d1235fa009c0130afa0742009c05f2216150c6bf81bb09721a248e380a704ca0ab415a8ab31e7a403c00981ea812700048278351280e00ac02f809301c603fc88581271e7903fe3b884e9051e0822049c5ad265603fa000d04f0b720d4409485f70e1e017c0008093027e202c09e82031e8104f664682b518aa069c11c823f023e3b0c3d6801d01a607ac05d80b5089e0ba495e917a8127413c09885b901263d0209cc627098e12f433782a702d60cc41a081fc82630ad49ec83b1223104a602f904f06a2501c0158f412236049e15a8c8f238d047e0dd872d0e861d5467e81a9046e05cc11840ff9a82132c7a240eb89723612071d1211e8647446c140cf8b5a395a053c20305a23d42049c4ef265a00aca01407d88b64422039c2410c0200bc069831f23c205cc0c68149152e176c3968265089e1eb43cc877a803f034c55c801e80db13248d3406180660284006404999da00360069095001a40bc01983530396003403680490b66018463f877102e63e5c98981a680c30124019835303960034036828b00e616cc03040738b661f8439789d90bfe12b485e90bf24b62cbc0678eb080c335b485e80e321110036036806100e600cc024839906a601740e581a500ce01f48278353039601740ae85b3056a47243f09181235e46b436a8305046a06bc56b823d036a2fcc5f78d8704d200343b4407d82ba3dfc7d98c6918ce3ebc6a485b3056a46048d793f5001a07740eb8269037a1da2039c06d00c201b4024803306a6072c0d2807326760e64033828b00fa1f842ac872f0daa49d4049906f1ac603fc82089d90a1241e474f851f24b5024e15a8ad71b4501f62ff9277071a2aac0e982652686358c075904080e70e6401981a500ce0d4c14585ff0b562cbc8e4855909921bdc8d687832536112c24084b3089e48f41bc80730126165c03e809795ee025c591409393b247dc21a40738b562b1a036c049073201b406c803306a601cc7c79029213a426c1d9931302e6024c63f9096812704a40d28f1c80e701241cc806d01b200cc1a9812700e631fc0b981cb012640ba039c127014e01241cc806d01b200cc1a9807300ce072c3f085590daa49d48cd813d023e04c42e790bb211e03fc6ba411f8732047c09c413da06e173c81841398732019c09c90c50ace35ba09cc39900ce173c6ba90c7075a14242818a42826342dc6b780ff2115049e0368f96814f01240368033014e3e3c93c8399205203641a99097165618dc1d940a7a4f201241cc806d01b2029c039806709ae1f8459786d50ad640c2053c03300da01241cc80d906a643140e5838d1aea038c847406d814e01b458c826500920e64039806717224e8c8d740a7809216cc1cc8073014d03a61ef8b5c812b0d7c0ff407d9d2a038c0e58d2c80db01241cc807300ce0254036905520ae414438d844280db02540198049073201b4039806701d20d4c0e5915f0ab2466c1cc811f024e01f2074d15f0fb61e4c07481278b9e41c2074d39b20fd03861a985f90ae204fa04ac049073201cc033915f158d01f68af907d1aca038c823406d80920fc41cc8533163209940368073834a00ca036c06726da46ba024c049214601cc63f817316320994036813d00fa00cc0398b1904ca01247c093e1158e46bc03382ad09da498a039c06d009201cc851824100660d4c89a905b075a038203ec06d009201f458c826521462e4435e8fbf14ee3e0203ec06d009201cc85193a90fc21d5c89d905b056e46e2036c06d009244da039c28b1f4d01b603e809500da01cc851409580da00cc1a9809503e616d40e08a62812b01b4039935900da01cc82d80330fb645fc1a9809500ce0ad456b80e18396363204ac7e106a614bc8ec8637039634d203ec06d1f7201ce578803280db4fa485193e91722416c61e913a80931054019c049215a)) (q (ReplayFast.packedGroup 6 0x10e1a78043000904a6004904e82230af45c88129027a15ec1a78110821f43ec7a0810f212904fe005911e826f13445dc41118312044483290ad232a3d3a088c34f031215ec088851b20b504462bd8111026e428a09ed39502220b72094cb91069e452489d90772182043c0038f650312397200fc085069e13d47e8801f010a0d3c0c48eed02520d3c042818900ce31bc7e08f851f723f3415d87db143a1e144bb91810e0e115c22984e08273056c5ad84050e0603da09bd1951e9504a61a7850480a30484028871482430f340288bd0823f002c88141118af6146a087c57b17a90386065853e819f226400040cd904a0002030c0610001003600680008197066412540b582860002019c033000100d61a78034812b15e40d14085810a379a012c44f0049024e26887be810b001c0008f748103323c1bf407ba3922f3c3ea8ae9090204da039c471019a0982034ca890ee9000608880011bcd009615a80e727da08d2011d3e11f09007e1f8847f0b623efa00ec66f08bd004e01285b9078a0ee41dd83f70f4500060888e1f0222004c000801d003e50041908a250fb61f848bf872f028e05cc0b681d300460d3470540239c92381420b8d18803f019c5128ac71c15007600e80010222004c039805f0642017c4ef85b70fc2476400f872f0bf203840a381730c92021200fc20302e1007602f81110642119409f4001824200040888013003a04a400f87711496008ca0093070642113c7058c3504ca30b4517860280470444009801f00ce382c5258ac6803f017c27486550642382c6e982b5238e315472c823f03fe36e200ec013022201cc00e94010caa4c1c2278e2d1582390c705807b1a3d00760098111000200740338ac1158e053400f8e0d012a381200fcac7027900760888013019e16e42ff820909d20d4c346816902e1004e0888e1f021e04a40888001002605fc00e806908ca28948ec8aab04ca007c0118433051a33c473382ad14d61f8426486371042349a011ce051c26042c708401f9b5e36d41468dbe803b119451291d9003e0a1c512801d1b5d007e2328a2523b2024c3f093910c6e08e40118177003b30f46df4013800201cc0888129021e007c2328e4b1496004c0348aab04ca062c8ec85b51b72007406585f70fc247249c891af0c6e333c11c82ad068601bc692401d9c2227f4535939b089e1324707824f0795004e52585b50292007405a811f0bf61a3c00992b3288615f417e8640802716d40098080823f024c3f091c9272218dc66782390686008a05ac2c10169008e3ec87811a3a34640118d2481271f643c08e051c123844011c07514d5007e08781290222000400f84651c96063c049818f27ae0644143818f033e1f849eb81912392333c08f93910c6e08e4011818d048a3462011c02302aa168c1a187c70ad21ecc09c40859b7e36bc0688d0a803f043c0948111000211940428e4d1c7e16ac1f19333165e346c26491d91b6e208415f801e812747642548190810b00040888129021e1194560808523b24e440498190810b2b043f0872f06424f5c5d8814b010a06420cfcac11c1a09147024191958236d41228dba823f2b049cd8e5f048a391a087c1111c3e0444000811f021e05fe72884131c0d043e0878067021e28940c8410f80be043c6e28d0d082e376a087c05f13be4764563810f050e36ba087ce131a26384426a82b9021e121c8eb84b51b5d047e09481110002047c033817f1c7e4d44703417f80020444094811f00ce292c0bf411f9ba6017c0cf870f0642382c15a8c551ca6347c11c823f06fa047c6dc927501a6128a0cfc05f0642382c15a91c71cb106468e48ccf235a4a04724842b07f22ddc0428db4831f0f849e485a91c8906367068e6301a234820bfd2811c8504a603981111c5901ce03981218222387a07fc4e9195d01ce088807301fe04a4a008399149605fa07fc07313b201cc08880ff024104a6090811100e60d3c094818d2802080ca038d191c8e381412081bb052e47aa0c6c0730222048407f81298252390a07fc171149603fc4ef417f93b20c843eb91c102960b6453a412182fe044403989d9024105fe088807302fe500410189d91a32381472282891c8d05fe03989d90222033c0b8d39b1bae05369cd8ac71c1d033e0678e0a825315dc2fc812880e701cc088814d148a47649cd9391047205fc61e8e59041e05c46df417f9c1e36bc0b8c0d308ea02ea0a6c00100e604440a68abd239246b43eb91c10aee29cc72c414d829a0f8c72b414d957a1f6c3c98555077a0db40908475029347646dc4121957a032e9cd8e5880e701cc08882031c8501ce088807300be390a039c1111c9604440a48dd3064200040658073056a2b1c8e389df041e3962039c03100e5032e06582b502423152065cd131b5e08fc0878a871c261ebc10780cb1c1e3414708414982220522039cd1300e6383a0a4c321027f374c72b93f51c1504f68ec8dae82631b943c7412986a2049e2db813e811b16c40464121847e36e2088c0090003000484a40a7a35a029a087c4d50572048207ec35320a603b60ff846f01da2f62075c46d23ee15741b640e387a213ac280834b0dc60ed2000c001209e104c88f40d18b6245e404640a7999e0ae45de82fb046d024e11c81768003000484a4081803a202c0f540138bee188a000cfad1c6e) (q (ReplayFast.packedGroup 6 0x72c728411f8abe427c89680a3039638fa012c1050026024c5c880b9023e00942ad80130286007c036813d09a225dc1ef87c32302465c58d81d30bb2456a09ed1c9199e458c55d8f64804b041408f801301262e4405c802f0286007c8e487e10fb6206436a879300da3cc434081af074a46640d8840d03aa1d243418025211d01b60bf815300d900968e491ad0e123cc479c802523b5047e08280130126157c05c811f2282429c05181cb1c8d047e00980931722472466780b9020a053422c811f16ee3d2c94b90a3099204f20bfc5a315e612fc23b414d8abe004c00f908521ba028c0e58e2a8127053404990ac829b04140a682b70b6205b68e487e1235a1b545fa406da52e01b43f14093812604140a6816d1402127485f41778b624dba0b6d137012604140a68459214616c42ac87ad14ee0bec21e414d829a004c005910e829b041405c8093029a004c8b185b300261f6c3f0917f0eae05b40d781b302b608e411a90c082db004c86082ad0b66116400991db099220843ee414d8026047a082c093026e41940098b91020a416a09bc01320ed04162688b1b20e5036600590d68173004c06c8b91020a04dc02881a70aea02e42ac9275166245141be9106817302e4009855924ea002c1ae8459224904de89481430ab249d4951814313f649bc1be90fa820b007c00980d9020a2e4409b90df0026007c87784d10286007c8e484e7247604f615b8c7c826f050c86d4105a07e419482d8051017241da03dc3c300f5036609b800b2132002c09b8093212642446b3801301b2041209bc0930026002c0a6816d026e12748a74137802643fc09e83c302ee0adc2688137181e13143ca4177802644920b6c093001605340b6801302e31274887416d80264f14195933482d3001c719414da0a6412c00984592092053450e8d64829b004c1b784d120ad04f624e8dac8127007c00590830016007c869813d003e433400f80130a6a052415b8093003e432a0a4c01f0026435a09ec01f207102260449262812f49d48cd810e8027004c04b8af1060104560058120812f025c0058013003e03941a98007039638da072c12121f6433c02885ff01c9043e1e192a70679025e04b87710025025e375800b024a004c87e85ff06a6001c2ac9275021e385c84883b316620de43658096821f004c87e91951e820694148410d831238e2081c353031238ca070c00703c6386a03dc6e50fad004e009838680a30f0c0d340418386055a00ec1e3040600c2009c04100f617dc2bc871114aa095c110800b00a2048461d820d0832004c0e683390039014603d857904ae1c440d9800b209e46543f086d5052206bc0288f4080f7010400f807b00164474883826d219e444488d832b0485032e0f188b280a30ab4028407b80820c04005807b02420b5461d407b8016032c09291072236116403d40cb81c2010400583010bf6413c065855f0395032e3f08757232a3d04086802101e20ab406540e18602078c00f800b209e1f5c8c88301219e441c87d80e11b02157c1e1936106ba11640c48f4481c3413c8ca90cf0fae46443ed87931e8243ec6c0833d078613241ae926308b20ab48cb9120819708d411b823904ca05641a48b10808301040cd8a5480ff07d403b4051804e03c42ea84048083032c2ba801f00a216d418080410a960fec08185d90bca178c0fa83dd04be070c672404180a2002c0208121223a09b408791ba8083048406585750bf60384156807f008211842f28345022a413a097c31516a1045690486450b2a4bfa070c5fb0b6a4b7c183815a8083032c2ba831301c20a7c020815680a30c04005811500a244240ed85ad0fc21b540f190f725ba0d32028c1e3025e04f489090fd0aea4cd458d9195090213240288f42827b4b741bf412f803e43442d681db0aea066c9678b50824b007c867411580160c04825905320a204540f19048822b007c81c85ab266a2c6c24084c909a63c3c028c02700a2030a087c2390e09014693180f3058202b407040298406372a00fc01f006e00a4568857b09c900a6014800b014a007a014c00b00a200a41a784f526cd0146014800b021e01442d9902880a3014408780290af6002c1a78189212604ac78e410f8052002c8484051867e00a6180801f021e00a4028410f86020d3c0c4857b0016048408a9195021e3d3a08ac57b022904869fc904e822b0d3c8259049025603aa087c175021d03ae0c48f0e8053151401440518af6014203fc32f04a2038200fc34f003e011e0e58300806346549b4401f803e00c4236812519ba10a41ec801f006215ec66e8121092a0522018c01f022a11b4018838b246e157403f4031803e27ac08a803101d6111403f4031803e00c4097846d069e00140238bd8825f11b409e83d901d604bc1b3413d87b21e92018c13d02ba017c018414988da05243ad8447071e1a6a0a4c38b079a0d9a09ec01f08da4962088c0091c3d010e0058d88803f044400f40318086080c018404383c6080c0698324803f0af437580431722007c1a7813d228a05e498980071b2a072c725413d803e2e44021834f027a44bc1cd80071b1a072c721413d9722007c021834f027a0e6c003800b028f0edc71b413d869e455c888897707ca0014729802703963d641818d9c80e7425471b80a3223d010e02183910e021bfc039842d1645) (ReplayFast.packedGroup 6 0xd9401880890abe011a044c387006216cc0039195001602241568f411c6e024493180e90bad027e0108a1e813b0adc044c5b302d9020e2ba8195095e1794391859e80fb002c9b5407380164f2a036ccf90e062d6a028c5b1223d00f6189803b84be070c239403180260e1a013c19b148e4b6a009c00b0026413a012c8e1129a057c48e401d9ba636e48ce936280270af400981150061004e00e80070abe004c0c48a4a802700742bd8013004e009201cce531c5a2b6c9b14031a6c20e0a013c49d0af615742ac800b24ea466c87d80e51b12043c86b40258abe069c003800b000a009c05c8e28803b002c009801d004a00ec01882030b5a0d3c7a08ec322320ad400380390c821c1c88e8751255500ee08a80308073360471b91190a1a478a018c00b006246547a04031803a002c00392c31c6d009601280298b6204fa012c00b004a12748ca8f48804b001c012800b00d900960ba801d8016004c028801d1aee3ae401285ad0b66434486583510c8243540038e290b320c6c79784c9056a045c9554025803a014401291951e5d009600980071c5200a40d9803117760094160823902b22c943494031804e0afc01d4029804e2c9c0ab815b03260d145dd82ef01e100960098007255e479c71482ad0dad0076005801d004a16cc6be800703c6345a012c0131a66001c8ca8d171a8206940138d7f08b62f3c8ed9269090213241bc80c3018e020c06a82ca803b014400e83530bfe0f3c2ff8007004a00e471c8cb124ea466c01480308073069420a800726c20d4c04f8cb124ea466c04e4025800e17fc01287db0ab200c43c99275005319540878102804b069416985ff26c23d2c3ed85590f2649d4087401d800e0094044801d002602e45db82ad056a0acc157802921ee3af47a5845b06c100a61e1802904721f842ac899d23322eac8dd86d524ea144c26484fb04ce05941ac834d081e129c0db926318a2314c3b940298026056c0d9837f175601f4762402580a200a40038025024100a6003816d056a00e40f1802880730ad4156801301720364065826d0fb246ec400823900e6056c0d980391e9602ac013803b85e603c201cc7e10dce00e42ac919b24ea0f0c4ce8b31067a2eac01e803b083a144c25384fb1a0647ca06cc9e5099215648cd87ad067a43dc6518ebc819744347648249220102e6003939502d209246d940ab97763d2a044c5ad21fa078c71c405180a2002c24e80cb0b66001c9b08e3d034a3d22028c0ab25da02ac00580131afe362469982b7000e116c68b817703c635046be802700a22fac04440ab8156002c24e90d68157004c055800b093a032c1e180b88197440c0f193ca817316cc24e86d11d9502ae0058170814f27642ff80fe813f04347a14093805613ac09c874725a20ea407b40738d7e1b0c66f826d0c79014611c823523be1d5426486f9015603ec079402583c638da009c01300160492009c051004a004c1a981cb067d004e0288025002601cc005909d1ace3c740038e17082a1144848407380a200940d2833e80a300941a98013014e01440e5800b00e501460098093013e2e442ae80a7004a002c87d855900a249d48cd810f1b12028c3c28d17034a350204fc013004a024c00593c5014e145c0128013232a02e40d2871b013d02e600380131c7a046c71d40a7814e002c0128353039622ca053c093004a0d4c009800b20ae357482483c30f0a03ac459409380be0094049801f02ba14042ba855d01a6192428b8151032e3edc197827f16a1024e00580a70026078c1018092814f002c065409fa39e3d1a04ecf0f1e96043c6a04093806216c49e5407b86a617f404e406d893a38f2022c3e507ce4342021c5450a4a170a012c043004a03840128043002601140f18007093a3942022c02503c64efc021c04304ae1c440128351000a00ac02240438026007c375804300da16c406c406d803e010c036802503c62a3a036c0430dd600941a88013003e078c002802b0d0247248c081d91c62029c6e440438dd6010c2d88013027d010e01286eb0086078c1a88013000a00ac8e487e1199e1b540368459000e389c5bb8dc680db431c711848f1e51010e01281e306a2004c00280d30056010c99a84810185010e8e480071cca029c6eb402580da42b403d806d002600943888043172215e40d991950fc21b540d782ad0baa25d203dd06500db004c012871100862e440d9809f0fc21b540d782ad0baa1f0a021c04305b600940098043274a1c440d9806d096e024a036c01300864e9403680250e2206cc12b801f1abe01ec81e40938026010c9d2806d004a1c440d98257003e438c03d8d9a808701b404f80250e2206cc02184d101720224049800b1acd024e2d987110366095c04940b980860094036809f0e2206cc00f808925dd010e012806d013e004c05c80430b661c440d9825700f502e60058148813f01b4012813704ae0472049c3a3078604c2044c5b3096d01b603680250e2206cc00980930b62001c1588e190fc21b541b581af1e960ab40444093804a15e412b806d002642ac0038e49012602243678b5081273d2c5c8919480db002c8244025820a004c05c80931722009408f855f005e007c04f87e100da1b5409e90ad23922064384855f056e028c53b85c901de09ac13381d509ae039c3e98682827b42cc7ab82b50e8a)))) (q (q (ReplayFast.packedGroup 6 0xf9c80240bf87d60f94806404583f60d441008df7069e3fdc26f8045123102ee1a9835109f23c04092407d86a60d3c7fc847d135d00962b48275026e1912010c02506a603d41a780e700fa009428c802080fb0094048835301ea016406a80d700fa02561a9800300f2031c294849a80b302441a980f50a1e1e2402c8b97018a118c03ec11d04fd0166001828500f10096012810f00b2001c1a983511c32385c70d8e270216389202cc007004a2fa40118353004a4724667805901a60d4413691cf237608e457980bb00ce113c4f582b509022e9a02cc059000e38940118353069e03646d8405980fa0212012c025065e0cc413d805916a2096202cc02504f601641a980f5004a0cc4199809503420d3c2b4855f01de04a204ac025065e043c04a86ab18290256012827b00b304c41a9834f0ad2034c05d86f308ed009604a805916ea009404a80ff025101660128095025203fc02c92e504bd01661a7800306a2044c02980bf00b103fe069858904be09d409b82aa804b009409380ff025101f6011807c8253008c1c3808500fb058c03e40ff869e0d445e287e3017f026c1ea4025812a03fc087835301ea0d3c09e813f028a124c0a480d501a602fc0d0847d004a1524094838682930d4c07a834f0ca2030413a81a0828b030c1a8810f06a613e4033808501aa034c12f920d05e60b9c1f4800714e904fe0d98095027e097c17982e70c3504fe1a7856904ea035409b8647092619440b9802316e2021209ec095027e04f412f413f812a04fc027809b021e0d4c07a834f0ad2157c19c82ed05ea068431d862d2846130432b81c6824f043c4068126827f0d4c07a834f000604f412f81a11562005c1e0801a827b09d46044095821e0d4c1a785690abe0cec1a08099027e04f411080170036034c12c8095168904f604c80ff0a3205140ce813d0035051604c800300ae014c09f83410676043c1a9834f0ad2157c393801901a6096423c87390c5904fe04c834f0ad2000c1a8813f0442067402b83d50a9a10a452c80190c8a02fc321413f8676026400b834101a6096c098c34f06a611f40428131069e0d4c0058362827b0d3c0018351045a015c21783d481ff0d3c0018351027a026410c821b003603fc02b413d86a603d40fb4139869e000c04c821900361c9c02b4137869e0a9c15486630cc21942094c3510252019a099c34f06a20f543144131949e24e2094c2b5024f0d441a984f9029e28344b44125927e23940a2890282430a6c14c850e823b000c08e411f80464a0208ec31500ed04561a983510402321448c40ff88520f5207ac55f16ce00ca071c02322ed01468078050819b008c3eb40c980461562058c02302c5024e0d98cca811f004c6fb8093030e008c70b80131bee023c712801d13b2385471385f90af238748e4837d103249a42278b1d286e112405484c926e20f247104093804600740098df7011e27642fc8579012637646ed8dc91b9602c46e891c906fa2064934844f163a50dc22480a909924dc41e48dd48163004c0c38df68127008c00e85790126465470940938046004c6fb8579057247248d6823504720432047c53d16cd01b64ec8af501c6024a02dc0230e0a4b6c11c81b30ff90076087801d000237da00ec01d021e37da00ec01d16cd00561a98ad113b20014064806d07a61c54218805b038a023c06483d30e2a2d6c3e780150cbd023e972825c80b733e4593843900b501b64ec8ad1005a13b40368cf907524b4407a406d81fe1d1c0368690803b15ec0478185035615d40a180230bfe1f843ab8e0b0c92007470f408f997615e42ad85ff019a0ebc1d5808f03fa060410e86091996005c0589307041200b2066c18519a215e42bd85ff02de03348f08115022f0ca405f8aae821f004c261410d830a0562064caf709220432054ccd1201e097c138900f030205ba04ac4bb08f10126024800080df0a84152815880a315e48b58253008100e62488132805300247f440238072004c01482bd006e008a014c0290dd600e2014c0290073043c08b803927d2277c094800900a100e62d3811706a2043c08e8001012a20b405a8185030e2d9c3868cbb19a2285c0b7880b0c12099402f80cd0ce2045412f80c90a9e02fc58392310072332c17a82e70d1d00e62d3823905ca0bc434a84c9007208cc856923b026a10fc3d391e5232202a41ad8ea906fa3aba01cc7550f5a00e48838553219d00e63aa87ad0b4e00e4037843f22c211648764039a4ea3b540048038812b043c08e8001022e046c000802b023e32ec1d785f50129047e5b38000823b045c9f4810e823718245b34117821e01849ac81211a1200245254115997607c40c28d0903d6094466581c3039d043e7f185b3020a402a086c5ff04161122082d00303c603c2010c09100421f42081c0331ed903fe63092b319f103ee0098fab006e445a078c0091bed03be20c865681d712741c340e99bee0024801408b8116015a073c02101220a7403b80e58042039c0728b9b23ea2bb41ea40e584360392073c21901cb024401081f9065e072403c8b7d173503862ac927516d9036670d8e170d6e3852065c0310af2070c9b9803a81730d442bc812681570c54322409f838611cc0fc4089975614548cc4031832e0932009c0310112017c00940898062001c0f18e1e808f0bbc04f40318dd6) (ReplayFast.packedGroup 6 0xc601191ae804b008c0d84021946e3f8a00dc0230d79000e00181548033008c3f0401780461872008c0090a5637da007c1cb0007157c1a7835301ea005c0a1801300060cc4140819700de4b045938031164a143c23e8ff90546060c48e887b11c226d410384b102f64c6c39b40038abe005c009835301ea0d3c00180190022032c02081c300760094010819b02b60b3c12886cd05de19ac23e8ff900a624744b188ff136a003c17f82050b2221ea008c047007e005c009835301ea006400d8df70abe15941a7800306a20134063876301822d4434581570022126c027804b0a4a03cc23c8043007a176402280bf12f6263c1ab899e80870d4c1a78569000615941a88697008625a44d7899313020d5c340404d86a237dc19785650a7217640734047807e026c00c801b0666159400b801306a603d41a7856900060d443e28ba10802031c06189eb0a4e0c44008847900ae1a5c021898112d226bc1ea868106ae264a01fc01700260d4c07a8019003637dc2b480030aca0d4401f80c7062a0c4402382010ba6109420085270086248c463806310b5011e2b283510bb2011a01fc0190f162e8400b801306a603d46fb8569000615941a8849b0a4a00fc021803d05be011e05f891910aa018c45e40438d2e03e4780403f9346231c032885a8037024408e80c70d16025200cc0030032024400d807f0043005c2af81c30076011c0ad401b80320244001807706a2006408583df0122017400b801306a603d41a7802f03a6006c08e8313018e2d4411783370816108421291f50fca2e6c0cd80dd24c606cc2648021007e010c1be8ff7061a3f62021d001061a3f6a01fd009061a3f82010c985109e26344ad88b7042e148c3c6401b8abe005c1a980f5013d006600b801306a603d41a88df70036006410081fb017e045448c80c501b229347f281df2049006600d801706a615a42af8351003200fc0658041004a066c010804309e100fe2b4856506a209ec32585d90ba60b7c1874025802e157c0e18b130075008600c801b002e004c1a980f50abe000c1a880210196070c01d815b04a20bbc01f402184f60c5a00cc01b002e004c1a980f51bee157c2b2856900060d44366803d00760ccc055827b0c962d4424c802101f2006478085d11346231c03e80650cb6216c04d85f280430d4c1a884f0803715a42b28021007a006c34b4021804a005c2af856506a2008419685d913ca20f420082eb05be06fc01d4025802e0d4c07a8024807b157c00b835301ea1b3401e402586a2004c07f8df680370d441a980f5002e004c6fb801b0042080407340218aca0d4419685d90a4e100200dc4c906a603d42af8017002615a4366803b04f6192c24090110046299200bc35301ea0d3c2b480030aca0d4401080e5002e006c012805d0bb2174410f81f725ee02ac189864b0d1612640268cb505c612ac130809b021101361a9835109e20d441a9800301f23c044d1806b118d00fe03e80f71e01009600b802106a603d400180791bed006e00b810b00420d4c07a801701ca15942ec85d10d9a087c97b81f716a20c4c1a980f50ad2000c2b28351009a031c06b849b0a4a03e434b806702323c04045401780420d4c07a85690aca0d4400d8025002e00fc6fb8ba100aa149c063827f06221a5c780896900121c6a01fc01700b2035c3e580e4802f005c092802506a2006c033801701ca00841a980f5069e15a400185650f8a006402a85470a4e0a1406389eb0ba6190c01f827b08f2021404c800f04be0b3c038857f02023fe4059891d118224e44dd88e106161afc103930080e315a432183530abe15941a885c3010e1a34316814f1e0201c4045c969118e037c44d408586a603d43788b8b080d015600183510802030c213842100a90066001835109320bdc20084270842006402ac05515621f7a012c0d5004a016602c8ba10185006e00b80e50aca0d4400d809b0132024420082df0a4e015c06a828480af000c02b401b802e000c03b801701ca006c198833306a2000c2b285d3084a100416f852700af0b2c063401b802e0394042834106720724001856500ae006c2e94085802e03941a780030aca0d4404284010a4e0f5409680f90ba62dec1a2408580061084211810880370d3c1a882e2802f0f7c072834f06a2074c2e6808b002e017404883f503ea006c1ea817c803703942dd802100060d440178067010a006c9fb827905850216011835301ea0d447f58fdd056a12d45ce401b86a603d400d8fdf1fda0ad442586b112d9006e01184d306562e2200bc35301ea022c09781f701320d443e2808506a603d404580210ad2000c2b281f70dc2086c09c8bc500a6005c00d839302460b3405686970175022e07283510116026c04c809101de1002045c0e506a603d41a7800306a2049c045854707fa149c07c83130dc20f5402b408b80060d4406d8b930802006c210808a81b7039400183f503da07d43e8813304be036c09080c0824f03941a8800306a603d41a7839501de049c96c87d0824f1b34200842102320152077c5cd06a603d42b283fd09e64bdc06340e586a203bc1008127069e0d4c07a80e4824f0d4410081258122000c03b40ef80420d4c07a8351021603bc6fb410b800601e6048807881ff0804077c1fb01cf02fc48c800901b3100c80240c583c2403205fc0bf2002)) (q (ReplayFast.packedGroup 6 0x2a41ce4005802a00340008353000a006c012801d1a1200b2012c01b000200346688d0901a6033a00dc00d00221a9c0d5814f001a000402481c5004a006c6654025838a094408982f8802b003426e8015030a171c3c34015801a004400a855d0af6030c4f580c4803b00341a98bd300023344008818906f61c340c280cf0aba045c0b7401b801a2d9c00d800d02a205ba00dc00d002200542ae857b0aea054408b87e70ca100565b3800c802300042fc80b900510006008802b01b20002008c01101420044000818700190046827911906a600440179003000e051a008d00300260202000c011209e004400089d9212a446c00a90030026018c7d64015802242540008353014200342bd80551e8201b40c490fb002a0272000c00100224252000c011209e004400d83530002072c06490cf1b02104c88f85ff15e2025c87d401b8022400c0088013014a004c0008011003a006c03280448037004c82a801b1efd007624b81a50e3600c413280c680030044013804f209e01048bf801d021e077c01290030bfe0d4c00090cf1e8219545e990fb04463602027c0112231009e008802720a2448c71c841301464012013c011209e447c20d8e36802b029c000857b00290046013805b005602840138069009e00440308e2d03be0fac18e40618056009c3868000804f009c028802a804f00448448011009e00ac0308027056a069479a406980d2002c80e4069a17a013c03480610af60d4c02a80091cae06247af4069802243a2027c04f051601a4004857b00260d4c8388fe31c1606249f48f1520b614b4045907680d3004481f404f802241b4027814300c1013e027800b015d013e81f8fe302f2007c0558e9c804f4adc0184023816a37da008c02706a600446b081cb0dbd0046013804f00220d4c0118d6d03960442011c04f004e0d4c05080230396069c5b3402386a6002472b801d1cb6347c72e805f17a60adc3578e430046374a008c01300223562027c0610057002c03e8fee804f013c030804f004e006485a8f25217a01a4015811a80d30d5450a81072145013e00580271fdd013620a900a804f0064026804f0ce601a400980271e0901a6145804122fe02349f1404f809a00640278228809b0064030804d009e3c547b280830bfe088c7a5404f809e069402d404f8192002401e8e5d082a44ea026c0c9007a013482d8009082a382a026c2b7104e01e411c8092804f004c8118fe3009a004c7f180272032013c53b83bd07860994805802b00d1009e0098fe3056e3f8c017802700f10066035801900f6002c81185ff0106088c805406b80f602142ff806b056a020c04c406b810a020c03580850bfe01ec04cc223214501ae035807a810b01ec00c80dd0f8601ac860408395e2016a03dc01920ee002400e8af1010a416a00cc4510031009e0d9802125b63dd200cc019070e428c7f7800927d2387a00cc0990032104c009802f201601342db80bf019a01ec0418026819b004c80c804f00120ef42a58df6817f15e402a404d80264074026841b1bed006604c8061001600647ba4099a0b6026403093e28133004c7f1800927d2382a00dc043235a09b48e5809900361c6c07e8e9680cb03ac893806501f502460758d88808b3dbc7da931f1f65006615b8045203e006441386d5001208e411f808d1bee003c695846f259101f602680f080a31c34030404d80a2002c7fd800b06a601341458fe30af60624047405186a6072c00581e32016032401e8d5b017e4a2a026c1e30016050c030900b01b601048bf80df203e01f404280911fb208fc0dd8e89009a0144033407d81b6050c030800b019a050c030800b01be407c80580bf00f9037e00c872f0482052c007800b02860184010409182860184042809081b7050c030800b13b2050480f824100321cbc010814a81b3061c03040ad8032011c36a8239012600ea04ec09d223d023e02a8f0480b7002400e405186a603b2014c029030e0d4c01481c10026408c0098fe300b63fba014c01301b602dc028852b011e00a4009941b0af2004c00480ac80a302dc05d805100264ed42fc80d9009e4062028c9d901b6004c06f852b011e01447fa40df8af2004c4ec837b1ff5036e2bc81ab06f6004c0d280e881b33f6c1118d5681af003c6a840d5a7c6413a066c00f1aa9032e1568030813309b404c4073801e01ca062c329155d014e26980528183000c9da40bf801e4ed2054c44b089a11a45ab403d878649d48cd8b3106e200f2036c50100d9009e2ba802681070d0404140a381460e1a032c065070d01ce0878072809302a402440bb8026402a059c35301e9009615a8024815f026c7ec40ad80aa3bfa055c13b0199027e009900280c70904031409b93b2407a04cc23f008d02560d980e281233ff41d68fd8811703248cd8783165e2ea426483bd06d20de497a923c811311640254087a006021408f80091ff63c140ba8df68047008c22e40858046038203fc02315f901f6011808880f3008c8d5407780461ff203ac023025501c601180ae80df008c563406b80462b12032c02302cd018e011821080bb008c03a405980464f5a02bc02317610156011919480a7008c58d404f8046133a026c02319ed012e0118baa808f008c8dd4045804646f2021c0232391010601187da807f008c5fc403d80460e8201dc0230359) (q (ReplayFast.packedGroup 5 0xd4402f843a800734040038187002a32ec0e980110006005c00d80950e21006e0218ccf00362aec85f401b9e523cac0388004802f001c85090a9008245fc01d81b30e22429c50c8004802b004400180150002001c0378f4e802332ec0c280b306ee501a007c00d21120074003400d801a002c0098ffa801b002c0068007008646b4020917f002602ec00780110036005c01f401b8026080c78240178af2407c00b80048023004c7f7400d8016003c00680131d1a0164002400d8016003c009801100060304044804b203e113c00640118016003c009801b203e15e400380130021006e005801300a63c12007c00100264042005c001003600cc7ba40078002001400c800b0026001c002801f001e402c0648009007a035c6fb400f800e004c0824007830e0084007805f0192008c0038005090e1eb43c1801f00121104704805d1c0900860028007003e005c004805700b2113c01280211b5d009600f8007000a002402c80171a1241cc0c28a5523060014003801f003236bc74f81e304c64fca011c18519c641d2010c00d1cb1007e0008019003e3e0c81e857b00263f7c816810d0472001458e8185008e00241328e0702d607bc01a401fa07e000400c801f0af6006c081401f800a007c009802100a203c2010c051003e004c0f18175201601d477d401f8002001400c800b8016040a00cc0050002050c019800b0031006e005800480330064805800506a2002427a802280330064000901080330e640a18005010e0064004811f0046019c00781751aaa016403f8d2b09922d449318265019500660028019023e3bf200cc0870006354a002c01b000a00647d64005803e413c002816100410016002801b01d601ca002c0050035008600080190066355c6ae8d49006e024200cc019013d007e1c4801a803b000401991a104ca32ec0e980ac8037400c00cc001006632ec8d081d304ca413c84a8001015a00ca00ac001215900362bc80bc800f00048324005800e003c7014001800a0c04000800d200500460478fee801b00040788005800a004c272800d00020352006c00d000a003c252400d801a001401b8001002243bc88f8019034a08a2008c0d1070d003600289d9003e293c00783870026003405884da801b0e1c01b800d00ee458a006c063070d00160008fef000200441cc800f000a3dd40108fe3034a019c00682d101350046000804c800b003c00281a50019001600283530af60624000808f1fc5003600090031ab23fec00c8f04800b3fbc000c0a1001a061c0068001000a1dc42bd85ff002206140b780390cae045c3284005801a0044002870d16ce06142ae816f089a) (ReplayFast.packedGroup 2 0x64002800b0006014400980091bee05d4000800b0006014400380bb023e002c001805100263c12000c0010016004c00180512021001e00580130006014407484fd00070034005800f000602dc0038001000a007409a80572159000e003801d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36894 : (runProg 6 (evenMask 217) (s36894,get4 s36894 0) p36894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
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
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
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
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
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
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h66 h68 h73 h75 h79 h85 h89 h99 h110 h115 h118 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36894 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3852,(R Z7597 u99 99),(R u65 Z29 65)⟩,⟨(R Z1200 u85 85),(R Z4903 u127 127),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2025 u99 99),Z6114,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2946,(R Z7108 u85 85),Z2946,Z2946⟩⟩,⟨⟨Z353,(R Z4124 u79 79),(R Z7687 u85 85),Z353⟩,⟨Z1413,(R Z5198 u79 79),Z1413,Z1413⟩,⟨Z2189,Z6422,Z2189,Z2189⟩,⟨(R Z3126 u57 57),Z7207,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z678,Z4346,(R Z7774 u99 99),Z678⟩,⟨(R u32 Z1575 32),Z5459,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),(R (R Z6686 u54 54) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3436,Z7415,Z3436,Z3436⟩⟩,⟨⟨Z1016,Z4572,Z1016,Z1016⟩,⟨Z1826,(R Z5746 u127 127),Z1826,Z1826⟩,⟨Z2645,(R (R (R Z7004 u54 54) u99 99) u118 118),Z2645,Z2645⟩,⟨Z3644,(R Z7504 u85 85),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3875,(R (R Z7625 u54 54) u118 118),(R u65 Z221 65)⟩,⟨(R u96 Z1238 96),(R Z5053 u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),Z6168,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2989,(R Z7124 u89 89),Z2989,Z2989⟩⟩,⟨⟨Z471,(R Z4186 u127 127),(R Z7706 u89 89),Z471⟩,⟨(R u96 Z1451 96),(R Z5241 u79 79),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2247 48),(R Z6480 u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3182 u54 54),(R Z7235 u85 85),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z739,Z4402,(R Z7791 u99 99),Z739⟩,⟨(R u32 Z1631 32),Z5537,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2410 48),Z6897,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3465,(R Z7437 u89 89),Z3465,Z3465⟩⟩,⟨⟨Z1037,Z4626,Z1037,Z1037⟩,⟨(R (R Z1894 u5 5) u33 33),Z5786,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2678 u115 115),Z7024,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3682,(R (R Z7526 u54 54) u118 118),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z276,Z3990,(R Z7648 u85 85),Z276⟩,⟨Z1316,(R Z5071 u79 79),Z1316,Z1316⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6221,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3035,Z7146,Z3035,Z3035⟩⟩,⟨⟨(R (R u75 (R (R Z559 u67 67) u73 73) 75) u79 79),(R Z4228 u79 79),(R (R (R Z7726 u54 54) u89 89) u118 118),(R (R u75 (R (R Z559 u67 67) u73 73) 75) u79 79)⟩,⟨Z1508,(R Z5293 u79 79),Z1508,Z1508⟩,⟨(R u112 Z2285 112),Z6557,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7259 u99 99),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4454,Z7816,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1652 96),(R Z5597 u127 127),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2469 48),(R Z6937 u99 99),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3522,(R (R (R Z7456 u54 54) u99 99) u118 118),Z3522,Z3522⟩⟩,⟨⟨(R Z1121 u54 54),Z4686,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1929,(R Z5837 u127 127),Z1929,Z1929⟩,⟨Z2797,Z7068,Z2797,Z2797⟩,⟨Z3737,(R (R Z7547 u54 54) u118 118),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z4050,(R Z7665 u85 85),(R u3 Z306 3)⟩,⟨(R Z1358 u89 89),Z5145,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2159,Z6348,Z2159,Z2159⟩,⟨Z3087,Z7168,Z3087,Z3087⟩⟩,⟨⟨Z622,Z4288,Z7752,Z622⟩,⟨(R u32 Z1534 32),(R Z5414 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2334,(R Z6596 u99 99),Z2334,Z2334⟩,⟨Z3340,Z7288,Z3340,Z3340⟩⟩,⟨⟨(R u3 Z942 3),Z4526,(R (R Z7846 u54 54) u118 118),(R u3 Z942 3)⟩,⟨Z1750,Z5705,Z1750,Z1750⟩,⟨(R u113 Z2510 113),(R (R (R Z6977 u54 54) u85 85) u118 118),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3578,(R (R Z7480 u54 54) u118 118),Z3578,Z3578⟩⟩,⟨⟨Z1167,(R Z4768 u79 79),Z1167,Z1167⟩,⟨Z1978,Z5942,Z1978,Z1978⟩,⟨(R Z2866 u54 54),(R Z7084 u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3774,(R Z7572 u85 85),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3860,Z7606,(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1209 32),(R Z4921 u79 79),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2029 u99 99),(R Z6122 u85 85),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2965,(R Z7112 u85 85),Z2965,Z2965⟩⟩,⟨⟨(R Z375 u4 4),Z4138,(R (R (R Z7692 u54 54) u89 89) u118 118),(R Z375 u4 4)⟩,⟨(R u32 Z1420 32),(R Z5209 u79 79),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2210,Z6440,Z2210,Z2210⟩,⟨Z3139,Z7217,Z3139,Z3139⟩⟩,⟨⟨Z695,Z4362,(R Z7778 u99 99),Z695⟩,⟨(R u32 Z1579 32),Z5478,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),Z6710,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3446,Z7422,Z3446,Z3446⟩⟩,⟨⟨(R u68 Z1021 68),Z4582,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1856,(R Z5752 u127 127),Z1856,Z1856⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7008 u99 99),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3656,(R Z7509 u85 85),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3879,(R (R (R Z7634 u85 85) u89 89) u99 99),(R u65 Z233 65)⟩,⟨(R u96 Z1245 96),(R Z5058 u79 79),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),(R Z6186 u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2995,(R Z7128 u99 99),Z2995,Z2995⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z4198 u79 79),(R Z7710 u89 89),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1458 96),(R Z5258 u79 79),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),(R (R Z6499 u89 89) u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3206 u118 118),(R (R Z7239 u89 89) u99 99),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z747 u11 11),Z4414,(R (R Z7798 u54 54) u118 118),(R Z747 u11 11)⟩,⟨(R u32 Z1639 32),Z5543,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2432 112),Z6903,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3491,(R Z7441 u89 89),Z3491,Z3491⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4642,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1901,(R Z5801 u127 127),Z1901,Z1901⟩,⟨(R u49 Z2692 49),(R (R Z7030 u54 54) u118 118),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3701,(R Z7532 u99 99),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z283,Z4006,(R (R Z7652 u85 85) u99 99),Z283⟩,⟨Z1333,Z5091,Z1333,Z1333⟩,⟨(R Z2133 u73 73),Z6298,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R (R Z3050 u115 115) u127 127),Z7151,(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨Z565,(R Z4238 u79 79),(R Z7732 u89 89),Z565⟩,⟨(R Z1516 u85 85),(R Z5305 u79 79),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2295,(R Z6571 u99 99),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7263 u99 99),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4470,(R (R Z7826 u54 54) u118 118),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1656 96),(R Z5624 u127 127),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2475 112),(R Z6950 u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3533,(R Z7460 u99 99),Z3533,Z3533⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z4714,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1946,(R Z5859 u127 127),Z1946,Z1946⟩,⟨(R Z2813 u51 51),Z7072,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3758,(R (R Z7552 u54 54) u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4064,(R Z7670 u85 85),(R u3 Z317 3)⟩,⟨Z1364,Z5163,Z1364,Z1364⟩,⟨Z2166,(R Z6367 u99 99),Z2166,Z2166⟩,⟨Z3094,Z7188,Z3094,Z3094⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4302,(R (R Z7759 u54 54) u118 118),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1548 96),Z5432,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2338,(R (R Z6612 u54 54) u118 118),Z2338,Z2338⟩,⟨Z3392,(R Z7400 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z967,Z4536,Z967,Z967⟩,⟨(R Z1761 u66 66),Z5714,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u113 Z2518 113),(R Z6984 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3614,Z7485,Z3614,Z3614⟩⟩,⟨⟨Z1180,(R Z4773 u79 79),Z1180,Z1180⟩,⟨Z1994,Z6050,Z1994,Z1994⟩,⟨Z2885,Z7091,Z2885,Z2885⟩,⟨Z3823,(R (R Z7579 u89 89) u99 99),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3864,(R (R Z7613 u54 54) u118 118),(R u68 Z185 68)⟩,⟨(R u32 Z1216 32),(R Z4926 u79 79),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2038 48),Z6138,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7116 u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u68 Z380 68),Z4154,(R (R Z7697 u89 89) u99 99),(R u68 Z380 68)⟩,⟨(R u32 Z1430 32),(R Z5216 u79 79),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2219 75),(R (R Z6460 u85 85) u99 99),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3154 u127 127),Z7224,(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨Z705,Z4378,(R (R (R Z7782 u54 54) u99 99) u118 118),Z705⟩,⟨(R u96 Z1599 96),(R Z5487 u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),Z6888,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3454,(R Z7426 u85 85),Z3454,Z3454⟩⟩,⟨⟨(R u68 Z1025 68),Z4594,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u68 Z1860 68),(R Z5767 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2670,Z7015,Z2670,Z2670⟩,⟨Z3663,(R Z7514 u89 89),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z261,Z3883,(R (R Z7639 u85 85) u89 89),Z261⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z5063 u79 79),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2074 112),(R Z6197 u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2999,Z7136,Z2999,Z2999⟩⟩,⟨⟨Z501,(R Z4210 u79 79),(R Z7715 u89 89),Z501⟩,⟨Z1474,(R Z5262 u79 79),Z1474,Z1474⟩,⟨(R u48 Z2261 48),(R Z6520 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3228,(R (R (R Z7243 u54 54) u89 89) u118 118),Z3228,Z3228⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4430,Z7804,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),Z5564,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2458 48),Z6907,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3500,Z7445,Z3500,Z3500⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4658,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1912,(R Z5813 u127 127),Z1912,Z1912⟩,⟨(R u49 Z2699 49),(R Z7042 u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3708,(R Z7536 u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z293,Z4014,(R (R Z7656 u85 85) u99 99),Z293⟩,⟨Z1350,Z5116,Z1350,Z1350⟩,⟨Z2138,(R Z6313 u99 99),Z2138,Z2138⟩,⟨Z3073,Z7157,Z3073,Z3073⟩⟩,⟨⟨(R Z591 u4 4),Z4254,(R Z7737 u99 99),(R Z591 u4 4)⟩,⟨(R u32 Z1520 32),Z5314,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2312,(R Z6580 u99 99),Z2312,Z2312⟩,⟨Z3324,Z7270,Z3324,Z3324⟩⟩,⟨⟨Z924,Z4498,Z7832,Z924⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5662 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2483 112),(R Z6959 u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3557,Z7470,Z3557,Z3557⟩⟩,⟨⟨(R Z1147 u118 118),(R Z4726 u127 127),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1957,Z5866,Z1957,Z1957⟩,⟨(R (R Z2834 u115 115) u127 127),Z7076,(R (R Z2834 u115 115) u127 127),(R (R Z2834 u115 115) u127 127)⟩,⟨Z3762,(R (R Z7560 u54 54) u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z330,Z4078,(R (R (R Z7678 u54 54) u85 85) u118 118),Z330⟩,⟨(R u75 Z1394 75),Z5183,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2177,(R (R Z6384 u54 54) u118 118),Z2177,Z2177⟩,⟨Z3104,Z7195,Z3104,Z3104⟩⟩,⟨⟨(R (R Z665 u73 73) u79 79),Z4320,Z7763,(R (R Z665 u73 73) u79 79)⟩,⟨(R u96 Z1558 96),Z5436,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2342 u110 110),(R (R Z6636 u54 54) u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3397,Z7405,Z3397,Z3397⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4546,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u3 Z1772 3),Z5728,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u113 Z2550 113),(R Z6989 u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3618,Z7493,Z3618,Z3618⟩⟩,⟨⟨Z1192,Z4800,Z1192,Z1192⟩,⟨Z2006,(R Z6066 u99 99),Z2006,Z2006⟩,⟨Z2891,Z7099,Z2891,Z2891⟩,⟨Z3829,(R Z7584 u89 89),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3870,(R (R Z7618 u54 54) u118 118),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u96 Z1229 96),Z4959,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2045 48),Z6155,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2984,(R Z7120 u89 89),Z2984,Z2984⟩⟩,⟨⟨(R u68 Z391 68),Z4170,(R (R Z7702 u89 89) u99 99),(R u68 Z391 68)⟩,⟨(R u96 Z1444 96),(R Z5230 u79 79),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2234 75),(R Z6472 u85 85),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3158,(R Z7230 u85 85),Z3158,Z3158⟩⟩,⟨⟨(R Z720 u110 110),Z4392,(R (R (R Z7787 u54 54) u99 99) u118 118),(R Z720 u110 110)⟩,⟨(R u32 Z1627 32),(R Z5508 u127 127),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2406 48),Z6893,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3460,(R Z7433 u85 85),Z3460,Z3460⟩⟩,⟨⟨Z1030,Z4614,Z1030,Z1030⟩,⟨Z1871,Z5774,Z1871,Z1871⟩,⟨Z2674,Z7020,Z2674,Z2674⟩,⟨Z3670,(R Z7520 u89 89),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3978,(R (R Z7643 u85 85) u99 99),(R (R Z268 u2 2) u5 5)⟩,⟨Z1307,(R Z5067 u79 79),Z1307,Z1307⟩,⟨Z2084,Z6205,Z2084,Z2084⟩,⟨Z3018,(R Z7141 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R Z508 u73 73),(R Z4218 u79 79),(R Z7721 u89 89),(R Z508 u73 73)⟩,⟨Z1485,(R Z5266 u79 79),Z1485,Z1485⟩,⟨(R u112 Z2275 112),Z6541,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3235,(R Z7248 u99 99),Z3235,Z3235⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4444,(R (R Z7810 u54 54) u118 118),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1648 96),Z5582,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2464 48),(R (R Z6912 u54 54) u118 118),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3515,Z7452,Z3515,Z3515⟩⟩,⟨⟨Z1100,(R Z4670 u127 127),Z1100,Z1100⟩,⟨Z1922,Z5832,Z1922,Z1922⟩,⟨(R u113 Z2724 113),(R (R Z7048 u54 54) u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3721,(R (R Z7541 u54 54) u118 118),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4026,(R Z7660 u85 85),(R Z298 u66 66)⟩,⟨(R Z1354 u89 89),Z5139,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2144,(R (R Z6329 u54 54) u118 118),Z2144,Z2144⟩,⟨Z3078,(R (R Z7164 u54 54) u118 118),Z3078,Z3078⟩⟩,⟨⟨(R u68 Z605 68),Z4274,Z7741,(R u68 Z605 68)⟩,⟨(R u32 Z1530 32),(R Z5381 u127 127),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2318,(R (R (R Z6584 u54 54) u99 99) u118 118),Z2318,Z2318⟩,⟨Z3333,Z7276,Z3333,Z3333⟩⟩,⟨⟨(R Z933 u66 66),Z4514,Z7838,(R Z933 u66 66)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z5692 u127 127),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6966 u54 54) u118 118),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3564,(R (R Z7474 u54 54) u118 118),Z3564,Z3564⟩⟩,⟨⟨Z1160,(R Z4751 u79 79),Z1160,Z1160⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5872 u127 127),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2839 u115 115) u127 127),Z7080,(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩,⟨Z3767,(R Z7568 u85 85),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u79 79),Z4094,(R Z7682 u85 85),(R (R Z348 u67 67) u79 79)⟩,⟨Z1404,(R Z5189 u127 127),Z1404,Z1404⟩,⟨(R Z2184 u110 110),Z6410,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3109,Z7202,Z3109,Z3109⟩⟩,⟨⟨(R (R Z670 u73 73) u79 79),Z4334,(R Z7770 u99 99),(R (R Z670 u73 73) u79 79)⟩,⟨Z1570,Z5440,Z1570,Z1570⟩,⟨(R Z2346 u110 110),Z6668,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3418,Z7410,Z3418,Z3418⟩⟩,⟨⟨Z993,Z4558,Z993,Z993⟩,⟨Z1818,Z5738,Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R (R Z6996 u54 54) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3635,Z7498,Z3635,Z3635⟩⟩,⟨⟨(R Z1196 u85 85),Z4854,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2018,Z6092,Z2018,Z2018⟩,⟨(R u113 Z2927 113),Z7103,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3842,Z7590,Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R (R (R Z7600 u54 54) u99 99) u118 118),(R u65 Z30 65)⟩,⟨Z1201,(R Z4904 u79 79),Z1201,Z1201⟩,⟨(R Z2026 u99 99),Z6115,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2958,(R (R Z7109 u85 85) u99 99),Z2958,Z2958⟩⟩,⟨⟨Z356,Z4126,(R (R Z7688 u89 89) u99 99),Z356⟩,⟨(R u32 Z1414 32),(R Z5200 u79 79),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2200,(R (R Z6432 u54 54) u118 118),Z2200,Z2200⟩,⟨(R Z3130 u57 57),Z7208,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z679,Z4352,(R Z7775 u99 99),Z679⟩,⟨(R u32 Z1576 32),Z5462,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),(R (R Z6688 u54 54) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3437,Z7416,Z3437,Z3437⟩⟩,⟨⟨Z1017,Z4574,Z1017,Z1017⟩,⟨(R Z1840 u4 4),(R Z5749 u127 127),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2646,(R Z7005 u99 99),Z2646,Z2646⟩,⟨Z3649,(R Z7505 u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3876,(R (R Z7626 u54 54) u118 118),(R u65 Z225 65)⟩,⟨(R u96 Z1241 96),(R Z5055 u127 127),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),Z6174,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2991,(R Z7125 u89 89),Z2991,Z2991⟩⟩,⟨⟨Z472,(R Z4190 u79 79),(R (R (R Z7707 u54 54) u89 89) u118 118),Z472⟩,⟨(R u96 Z1452 96),(R Z5242 u79 79),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),(R Z6484 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3184 u54 54),(R Z7236 u85 85),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z740,Z4404,(R Z7793 u99 99),Z740⟩,⟨(R u32 Z1634 32),Z5538,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2411 48),Z6898,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3467,(R Z7438 u89 89),Z3467,Z3467⟩⟩,⟨⟨Z1044,Z4632,Z1044,Z1044⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z5787 u127 127),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2679 u115 115),(R (R Z7027 u54 54) u118 118),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3683,Z7527,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z277,Z3994,(R Z7649 u85 85),Z277⟩,⟨Z1317,(R (R Z5072 u79 79) u127 127),Z1317,Z1317⟩,⟨Z2110,Z6222,Z2110,Z2110⟩,⟨(R (R Z3046 u115 115) u127 127),(R (R Z7147 u54 54) u118 118),(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨(R (R u75 (R (R Z560 u67 67) u73 73) 75) u79 79),(R Z4230 u79 79),(R Z7728 u89 89),(R (R u75 (R (R Z560 u67 67) u73 73) 75) u79 79)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z5298 u79 79),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2286 112),Z6564,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7260 u54 54) u99 99) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z883,Z4458,Z7817,Z883⟩,⟨(R u96 Z1653 96),Z5603,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2471 48),Z6939,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3524,(R Z7457 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z1133,(R Z4690 u127 127),Z1133,Z1133⟩,⟨Z1931,(R Z5842 u127 127),Z1931,Z1931⟩,⟨Z2803,Z7069,Z2803,Z2803⟩,⟨Z3739,Z7548,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z308,(R Z4054 u79 79),(R Z7666 u85 85),Z308⟩,⟨Z1359,Z5146,Z1359,Z1359⟩,⟨Z2162,Z6350,Z2162,Z2162⟩,⟨Z3088,Z7169,Z3088,Z3088⟩⟩,⟨⟨Z628,Z4290,Z7753,Z628⟩,⟨(R u32 Z1535 32),(R Z5417 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2335,Z6606,Z2335,Z2335⟩,⟨Z3341,Z7289,Z3341,Z3341⟩⟩,⟨⟨(R u3 Z944 3),Z4528,(R (R Z7847 u54 54) u118 118),(R u3 Z944 3)⟩,⟨Z1752,(R Z5706 u127 127),Z1752,Z1752⟩,⟨(R u113 Z2515 113),(R Z6978 u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3589,(R (R Z7481 u54 54) u118 118),Z3589,Z3589⟩⟩,⟨⟨Z1172,(R Z4769 u79 79),Z1172,Z1172⟩,⟨Z1989,Z5946,Z1989,Z1989⟩,⟨Z2872,(R Z7086 u99 99),Z2872,Z2872⟩,⟨Z3794,(R (R (R Z7573 u54 54) u85 85) u118 118),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3861,(R (R Z7607 u54 54) u118 118),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1210 32),(R Z4922 u79 79),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2030,(R Z6127 u89 89),Z2030,Z2030⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z7113 u54 54) u85 85) u118 118),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z377,Z4146,(R Z7693 u89 89),Z377⟩,⟨(R u32 Z1424 32),(R Z5211 u79 79),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2211 u11 11),(R (R Z6452 u85 85) u89 89),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3141,Z7220,Z3141,Z3141⟩⟩,⟨⟨Z697,(R Z4366 u127 127),(R Z7779 u99 99),Z697⟩,⟨(R u32 Z1580 32),Z5479,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),Z6884,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3447,(R (R Z7423 u85 85) u89 89),Z3447,Z3447⟩⟩,⟨⟨Z1022,(R Z4586 u127 127),Z1022,Z1022⟩,⟨(R u68 Z1857 68),(R Z5760 u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2665,Z7009,Z2665,Z2665⟩,⟨Z3658,(R Z7510 u85 85),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3880,(R (R Z7635 u85 85) u89 89),(R u65 Z238 65)⟩,⟨(R u96 Z1247 96),(R Z5059 u79 79),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),(R Z6188 u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2996,Z7129,Z2996,Z2996⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z4200 u79 79),(R Z7711 u89 89),(R (R Z484 u2 2) u9 9)⟩,⟨Z1463,(R Z5259 u79 79),Z1463,Z1463⟩,⟨(R u48 Z2255 48),(R Z6512 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z7240 u89 89),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z748,(R Z4418 u127 127),Z7799,Z748⟩,⟨(R u32 Z1640 32),Z5547,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6904,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3493,(R Z7442 u89 89),Z3493,Z3493⟩⟩,⟨⟨(R Z1064 u17 17),(R Z4646 u127 127),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1905,(R Z5810 u127 127),Z1905,Z1905⟩,⟨(R u49 Z2693 49),Z7033,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3703,(R Z7533 u99 99),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z287,Z4008,(R (R Z7653 u85 85) u99 99),Z287⟩,⟨Z1347,Z5097,Z1347,Z1347⟩,⟨(R Z2134 u73 73),(R Z6304 u85 85),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R (R Z3051 u115 115) u127 127),(R (R Z7153 u54 54) u118 118),(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨(R (R Z587 u4 4) u11 11),(R Z4242 u79 79),(R Z7733 u99 99),(R (R Z587 u4 4) u11 11)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z5306 u79 79) u127 127),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2303,(R Z6572 u99 99),Z2303,Z2303⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7264 u99 99),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4482,Z7828,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1657 96),(R Z5649 u127 127),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2476 112),Z6952,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3540,(R (R Z7463 u54 54) u118 118),Z3540,Z3540⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R Z4718 u127 127),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R Z1950 u54 54),(R Z5862 u127 127),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2817,(R Z7073 u99 99),Z2817,Z2817⟩,⟨Z3759,(R (R Z7557 u54 54) u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4066,(R Z7672 u85 85),(R u3 Z318 3)⟩,⟨Z1371,(R Z5164 u127 127),Z1371,Z1371⟩,⟨Z2170,(R (R Z6381 u54 54) u118 118),Z2170,Z2170⟩,⟨Z3100,(R Z7190 u85 85),Z3100,Z3100⟩⟩,⟨⟨Z652,(R Z4310 u127 127),(R (R Z7760 u54 54) u118 118),Z652⟩,⟨(R u96 Z1549 96),Z5433,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2339,Z6614,Z2339,Z2339⟩,⟨Z3393,(R Z7402 u99 99),Z3393,Z3393⟩⟩,⟨⟨(R Z984 u115 115),Z4538,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R Z1762 u66 66),(R Z5716 u127 127),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u113 Z2519 113),(R Z6985 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3615,Z7488,Z3615,Z3615⟩⟩,⟨⟨Z1181,(R Z4776 u79 79),Z1181,Z1181⟩,⟨Z1996,Z6052,Z1996,Z1996⟩,⟨(R Z2887 u118 118),(R Z7096 u89 89),(R Z2887 u118 118),(R Z2887 u118 118)⟩,⟨Z3824,(R Z7580 u89 89),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3866,Z7614,(R u68 Z186 68)⟩,⟨(R u32 Z1218 32),(R Z4932 u79 79),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),Z6148,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2973,(R Z7117 u85 85),Z2973,Z2973⟩⟩,⟨⟨Z382,Z4158,(R (R Z7698 u89 89) u99 99),Z382⟩,⟨(R u32 Z1431 32),(R Z5217 u79 79),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2225 75),(R Z6462 u85 85),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3155 u127 127),(R (R Z7227 u85 85) u89 89),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z714,Z4382,(R Z7783 u99 99),Z714⟩,⟨(R u96 Z1600 96),Z5501,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),(R Z6889 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3455,(R Z7427 u85 85),Z3455,Z3455⟩⟩,⟨⟨(R u68 Z1027 68),Z4604,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u68 Z1863 68),Z5771,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2671,Z7016,Z2671,Z2671⟩,⟨Z3665,(R Z7515 u89 89),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z262,Z3884,(R (R Z7640 u85 85) u89 89),Z262⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z5064 u79 79),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),(R Z6199 u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3005,(R Z7137 u99 99),Z3005,Z3005⟩⟩,⟨⟨Z504,(R Z4212 u79 79),(R Z7717 u89 89),Z504⟩,⟨Z1477,(R Z5263 u79 79),Z1477,Z1477⟩,⟨(R u112 Z2269 112),(R Z6525 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3232,(R Z7244 u89 89),Z3232,Z3232⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4434,Z7807,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),(R Z5565 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2460 48),(R Z6908 u99 99),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3509,Z7446,Z3509,Z3509⟩⟩,⟨⟨Z1095,Z4662,Z1095,Z1095⟩,⟨Z1918,(R Z5815 u127 127),Z1918,Z1918⟩,⟨(R u49 Z2700 49),(R Z7044 u99 99),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3710,(R Z7537 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4018,(R (R Z7657 u85 85) u99 99),(R Z294 u66 66)⟩,⟨Z1351,Z5122,Z1351,Z1351⟩,⟨Z2139,(R Z6315 u99 99),Z2139,Z2139⟩,⟨Z3074,(R (R Z7158 u54 54) u118 118),Z3074,Z3074⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z4258,(R Z7738 u99 99),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u32 Z1521 32),(R Z5362 u127 127),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2313,(R (R (R Z6581 u54 54) u99 99) u118 118),Z2313,Z2313⟩,⟨Z3326,Z7271,Z3326,Z3326⟩⟩,⟨⟨Z927,Z4502,(R (R Z7833 u54 54) u118 118),Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5671 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2484 112),(R Z6960 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3559,Z7471,Z3559,Z3559⟩⟩,⟨⟨Z1148,(R Z4730 u127 127),Z1148,Z1148⟩,⟨Z1963,(R Z5868 u127 127),Z1963,Z1963⟩,⟨(R (R Z2835 u115 115) u127 127),(R (R Z7077 u54 54) u118 118),(R (R Z2835 u115 115) u127 127),(R (R Z2835 u115 115) u127 127)⟩,⟨Z3763,Z7563,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z336,Z4080,(R (R (R Z7679 u54 54) u85 85) u118 118),Z336⟩,⟨Z1395,Z5184,Z1395,Z1395⟩,⟨Z2178,Z6393,Z2178,Z2178⟩,⟨Z3105,(R (R Z7197 u54 54) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R (R Z666 u73 73) u79 79),Z4322,Z7765,(R (R Z666 u73 73) u79 79)⟩,⟨(R u96 Z1559 96),Z5437,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2343 u110 110),Z6641,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3399,(R (R Z7406 u54 54) u118 118),Z3399,Z3399⟩⟩,⟨⟨Z989,(R Z4550 u127 127),Z989,Z989⟩,⟨(R u3 Z1774 3),(R Z5731 u127 127),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u113 Z2551 113),(R Z6990 u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3619,Z7494,Z3619,Z3619⟩⟩,⟨⟨Z1193,(R Z4812 u127 127),Z1193,Z1193⟩,⟨Z2007,(R Z6067 u99 99),Z2007,Z2007⟩,⟨(R Z2892 u118 118),Z7100,(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3830,(R Z7586 u89 89),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3871,Z7619,(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1232 96),(R Z5001 u127 127),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2047 48),Z6156,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2985,(R Z7121 u89 89),Z2985,Z2985⟩⟩,⟨⟨(R u68 Z392 68),Z4172,(R (R Z7703 u89 89) u99 99),(R u68 Z392 68)⟩,⟨(R u96 Z1445 96),(R Z5236 u79 79),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2236 u99 99),(R (R (R Z6473 u54 54) u85 85) u118 118),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3179 u54 54),(R Z7231 u85 85),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z721 u110 110),Z4394,(R (R (R Z7788 u54 54) u99 99) u118 118),(R Z721 u110 110)⟩,⟨(R u32 Z1628 32),Z5529,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2407 48),Z6894,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3462,(R Z7434 u89 89),Z3462,Z3462⟩⟩,⟨⟨(R u68 Z1031 68),(R Z4618 u127 127),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1873,Z5777,Z1873,Z1873⟩,⟨(R Z2675 u115 115),Z7021,(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3675,(R Z7521 u89 89),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z3982 u79 79),(R Z7644 u85 85),(R (R Z270 u2 2) u5 5)⟩,⟨Z1309,(R Z5068 u79 79),Z1309,Z1309⟩,⟨(R (R Z2105 u9 9) u33 33),Z6208,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7143 u99 99),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z4222 u79 79),(R Z7722 u89 89),(R (R Z509 u66 66) u73 73)⟩,⟨Z1486,(R (R Z5267 u79 79) u127 127),Z1486,Z1486⟩,⟨(R u112 Z2279 112),Z6548,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3236,(R (R Z7252 u54 54) u118 118),Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4446,(R (R Z7811 u54 54) u118 118),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1649 96),(R Z5583 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2465 48),Z6913,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3517,(R Z7453 u99 99),Z3517,Z3517⟩⟩,⟨⟨Z1101,(R Z4672 u127 127),Z1101,Z1101⟩,⟨Z1923,Z5833,Z1923,Z1923⟩,⟨Z2787,Z7049,Z2787,Z2787⟩,⟨Z3722,Z7542,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4032,(R (R (R Z7662 u54 54) u85 85) u118 118),(R Z299 u66 66)⟩,⟨(R Z1355 u89 89),Z5141,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2145,(R (R Z6330 u54 54) u118 118),Z2145,Z2145⟩,⟨Z3080,(R (R Z7165 u54 54) u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u68 Z611 68),Z4278,(R (R Z7743 u54 54) u118 118),(R u68 Z611 68)⟩,⟨(R u32 Z1531 32),(R Z5389 u127 127),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2319,(R Z6586 u99 99),Z2319,Z2319⟩,⟨Z3335,Z7277,Z3335,Z3335⟩⟩,⟨⟨(R Z934 u66 66),Z4516,(R (R Z7843 u54 54) u118 118),(R Z934 u66 66)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5695,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2507 113),Z6967,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3566,Z7475,Z3566,Z3566⟩⟩,⟨⟨Z1161,Z4757,Z1161,Z1161⟩,⟨(R (R Z1975 u110 110) u118 118),Z5887,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2862 u54 54),Z7081,(R Z2862 u54 54),(R Z2862 u54 54)⟩,⟨Z3769,(R (R Z7569 u85 85) u99 99),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4096,(R Z7683 u85 85),(R Z349 u67 67)⟩,⟨(R u75 Z1405 75),(R Z5192 u127 127),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2185 u110 110),(R Z6414 u99 99),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3114,(R Z7204 u89 89),Z3114,Z3114⟩⟩,⟨⟨Z671,Z4338,(R (R (R Z7771 u54 54) u99 99) u118 118),Z671⟩,⟨Z1572,(R Z5442 u127 127),Z1572,Z1572⟩,⟨(R u48 Z2349 48),(R (R Z6676 u54 54) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3432,(R Z7411 u85 85),Z3432,Z3432⟩⟩,⟨⟨(R Z1010 u4 4),Z4560,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1820,Z5743,Z1820,Z1820⟩,⟨(R u113 Z2558 113),Z6997,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3639,Z7499,Z3639,Z3639⟩⟩,⟨⟨(R Z1197 u85 85),(R Z4875 u127 127),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2019,Z6102,Z2019,Z2019⟩,⟨(R u113 Z2930 113),Z7104,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3847,(R (R Z7592 u54 54) u118 118),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3856,(R Z7601 u99 99),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u32 Z1203 32),Z4910,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2027,Z6118,Z2027,Z2027⟩,⟨Z2959,(R Z7110 u85 85),Z2959,Z2959⟩⟩,⟨⟨Z357,Z4130,(R Z7689 u89 89),Z357⟩,⟨(R u32 Z1418 32),(R Z5202 u79 79),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2201,Z6434,Z2201,Z2201⟩,⟨(R Z3131 u57 57),(R (R Z7210 u54 54) u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z693,Z4354,(R Z7776 u99 99),Z693⟩,⟨(R u32 Z1577 32),(R Z5472 u127 127),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),Z6696,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3439,(R (R Z7418 u54 54) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u68 Z1018 68),Z4576,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R Z1843 u4 4),Z5750,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2647,(R Z7006 u99 99),Z2647,Z2647⟩,⟨Z3652,(R (R (R Z7507 u54 54) u85 85) u118 118),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3877,Z7629,(R u65 Z227 65)⟩,⟨(R u96 Z1242 96),(R Z5056 u127 127),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),Z6180,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2993,(R Z7126 u89 89),Z2993,Z2993⟩⟩,⟨⟨Z475,(R Z4194 u79 79),(R Z7708 u89 89),Z475⟩,⟨(R u96 Z1456 96),(R Z5247 u79 79),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2249 48),(R Z6492 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3191,(R Z7237 u85 85),Z3191,Z3191⟩⟩,⟨⟨(R Z745 u11 11),Z4406,(R Z7795 u99 99),(R Z745 u11 11)⟩,⟨(R u32 Z1636 32),Z5540,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),Z6899,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3488,(R (R (R Z7439 u54 54) u89 89) u118 118),Z3488,Z3488⟩⟩,⟨⟨Z1046,Z4634,Z1046,Z1046⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z5788 u127 127),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2680,(R (R Z7028 u54 54) u118 118),Z2680,Z2680⟩,⟨Z3684,Z7528,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z281,Z3998,(R Z7650 u85 85),Z281⟩,⟨Z1327,Z5083,Z1327,Z1327⟩,⟨Z2121,Z6224,Z2121,Z2121⟩,⟨(R (R Z3047 u115 115) u127 127),Z7148,(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z4234 u79 79),(R Z7729 u89 89),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5303 u79 79),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2287 112),(R Z6569 u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7261 u99 99),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z894,Z4462,(R (R Z7818 u54 54) u118 118),Z894⟩,⟨(R u96 Z1654 96),Z5605,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2473 112),(R (R Z6941 u54 54) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3525,(R Z7458 u99 99),Z3525,Z3525⟩⟩,⟨⟨Z1138,(R Z4706 u127 127),Z1138,Z1138⟩,⟨Z1937,(R Z5849 u127 127),Z1937,Z1937⟩,⟨Z2807,(R Z7070 u85 85),Z2807,Z2807⟩,⟨Z3741,Z7549,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z309,(R Z4056 u79 79),(R (R (R Z7668 u54 54) u85 85) u118 118),Z309⟩,⟨Z1360,(R Z5147 u127 127),Z1360,Z1360⟩,⟨Z2164,(R Z6357 u89 89),Z2164,Z2164⟩,⟨Z3092,Z7171,Z3092,Z3092⟩⟩,⟨⟨Z634,Z4296,(R (R Z7754 u54 54) u118 118),Z634⟩,⟨(R u96 Z1546 96),Z5422,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2336,Z6608,Z2336,Z2336⟩,⟨Z3372,Z7291,Z3372,Z3372⟩⟩,⟨⟨(R u3 Z953 3),Z4530,Z7851,(R u3 Z953 3)⟩,⟨Z1755,(R Z5707 u127 127),Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R Z6981 u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3595,(R (R Z7482 u54 54) u118 118),Z3595,Z3595⟩⟩,⟨⟨Z1173,(R Z4770 u79 79),Z1173,Z1173⟩,⟨Z1990,Z6029,Z1990,Z1990⟩,⟨Z2873,Z7087,Z2873,Z2873⟩,⟨Z3820,(R Z7577 u85 85),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u3 Z113 3) u4 4) u11 11),Z3862,Z7608,(R (R (R u3 Z113 3) u4 4) u11 11)⟩,⟨(R u32 Z1212 32),(R Z4923 u79 79),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2032 48),(R Z6134 u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7114 u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z378 u4 4),Z4148,(R Z7695 u89 89),(R Z378 u4 4)⟩,⟨(R u32 Z1425 32),(R Z5212 u79 79),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2212 u11 11),(R Z6456 u85 85),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z3152 u127 127),(R (R Z7222 u54 54) u118 118),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨Z702,Z4370,(R Z7780 u99 99),Z702⟩,⟨(R u32 Z1581 32),(R Z5480 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2364 48),Z6886,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3451,(R Z7424 u85 85),Z3451,Z3451⟩⟩,⟨⟨(R u68 Z1023 68),(R Z4588 u127 127),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1858,Z5764,Z1858,Z1858⟩,⟨Z2668,(R (R Z7011 u54 54) u118 118),Z2668,Z2668⟩,⟨Z3660,(R Z7511 u85 85),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3881,(R (R Z7636 u85 85) u89 89),(R Z244 u85 85)⟩,⟨Z1250,(R Z5060 u79 79),Z1250,Z1250⟩,⟨(R u112 Z2071 112),(R Z6192 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2997,(R (R Z7132 u54 54) u118 118),Z2997,Z2997⟩⟩,⟨⟨Z497,(R Z4202 u79 79),(R (R (R Z7713 u54 54) u89 89) u118 118),Z497⟩,⟨Z1466,(R Z5260 u79 79),Z1466,Z1466⟩,⟨(R u48 Z2259 48),(R (R (R Z6514 u54 54) u89 89) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7241 u89 89),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R Z749 u11 11),Z4422,Z7802,(R Z749 u11 11)⟩,⟨(R u32 Z1642 32),(R Z5550 u127 127),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2456 48),(R Z6905 u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3495,(R Z7443 u89 89),Z3495,Z3495⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4650,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1906,Z5811,Z1906,Z1906⟩,⟨(R u49 Z2694 49),Z7035,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3704,(R (R (R Z7534 u54 54) u99 99) u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z288,Z4010,(R (R Z7654 u85 85) u99 99),Z288⟩,⟨Z1348,(R Z5101 u127 127),Z1348,Z1348⟩,⟨(R Z2135 u73 73),(R Z6308 u89 89),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3052,Z7154,Z3052,Z3052⟩⟩,⟨⟨(R Z588 u11 11),(R Z4246 u79 79),(R Z7734 u99 99),(R Z588 u11 11)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z5309 u79 79) u127 127),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2304,(R Z6574 u99 99),Z2304,Z2304⟩,⟨Z3318,Z7265,Z3318,Z3318⟩⟩,⟨⟨Z920,Z4488,Z7829,Z920⟩,⟨(R u96 Z1658 96),(R Z5652 u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2481 112),(R (R Z6954 u54 54) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3542,Z7467,Z3542,Z3542⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z4720 u127 127),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1951,Z5864,Z1951,Z1951⟩,⟨Z2823,Z7074,Z2823,Z2823⟩,⟨Z3760,(R (R Z7558 u54 54) u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z320,Z4068,(R (R (R Z7673 u54 54) u85 85) u118 118),Z320⟩,⟨Z1375,Z5173,Z1375,Z1375⟩,⟨Z2171,(R (R Z6382 u54 54) u118 118),Z2171,Z2171⟩,⟨Z3101,(R Z7191 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z653,Z4314,(R (R Z7761 u54 54) u118 118),Z653⟩,⟨(R u96 Z1556 96),Z5434,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2340,Z6624,Z2340,Z2340⟩,⟨Z3394,Z7403,Z3394,Z3394⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4540,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1763 u66 66),(R Z5724 u127 127),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u113 Z2520 113),(R (R (R Z6987 u54 54) u89 89) u118 118),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3616,(R Z7489 u85 85),Z3616,Z3616⟩⟩,⟨⟨Z1184,(R Z4779 u79 79),Z1184,Z1184⟩,⟨Z2001,Z6063,Z2001,Z2001⟩,⟨(R Z2888 u118 118),Z7097,(R Z2888 u118 118),(R Z2888 u118 118)⟩,⟨Z3827,(R Z7581 u89 89),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3868,Z7615,(R u68 Z187 68)⟩,⟨(R u32 Z1219 32),(R (R Z4936 u79 79) u127 127),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2041 48),(R (R Z6152 u54 54) u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2978,(R Z7118 u89 89),Z2978,Z2978⟩⟩,⟨⟨(R u68 Z385 68),Z4162,(R (R (R (R Z7700 u54 54) u89 89) u99 99) u118 118),(R u68 Z385 68)⟩,⟨(R u32 Z1432 32),(R Z5222 u79 79),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2228 75),(R Z6463 u85 85),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3156,(R Z7228 u85 85),Z3156,Z3156⟩⟩,⟨⟨Z718,Z4386,(R Z7784 u99 99),Z718⟩,⟨(R u96 Z1603 96),(R Z5505 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2404 48),(R Z6890 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3456,(R (R (R Z7429 u54 54) u85 85) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z1028,Z4606,Z1028,Z1028⟩,⟨(R u68 Z1864 68),Z5772,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2672,(R (R Z7017 u54 54) u118 118),Z2672,Z2672⟩,⟨Z3666,(R Z7516 u89 89),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z263,Z3885,(R (R Z7641 u85 85) u89 89),Z263⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z5065 u79 79),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2079,(R Z6200 u99 99),Z2079,Z2079⟩,⟨Z3006,(R Z7139 u99 99),Z3006,Z3006⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z4214 u79 79),(R (R (R Z7718 u54 54) u89 89) u118 118),(R (R Z506 u66 66) u73 73)⟩,⟨Z1483,(R Z5264 u79 79),Z1483,Z1483⟩,⟨(R u112 Z2273 112),(R Z6528 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3233,(R Z7245 u89 89),Z3233,Z3233⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4438,(R (R Z7808 u54 54) u118 118),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z5579,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2461 48),Z6909,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3510,(R (R Z7448 u54 54) u118 118),Z3510,Z3510⟩⟩,⟨⟨Z1096,Z4664,Z1096,Z1096⟩,⟨Z1919,(R Z5816 u127 127),Z1919,Z1919⟩,⟨(R u113 Z2718 113),Z7045,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3716,(R Z7538 u99 99),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4020,(R (R Z7658 u85 85) u99 99),(R Z295 u66 66)⟩,⟨Z1352,(R Z5137 u127 127),Z1352,Z1352⟩,⟨Z2141,Z6320,Z2141,Z2141⟩,⟨Z3075,Z7159,Z3075,Z3075⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z4262,(R Z7739 u99 99),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u32 Z1522 32),Z5368,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2314,(R (R (R Z6582 u54 54) u99 99) u118 118),Z2314,Z2314⟩,⟨Z3328,(R (R Z7273 u54 54) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R Z930 u66 66),(R Z4510 u127 127),(R (R Z7834 u54 54) u118 118),(R Z930 u66 66)⟩,⟨Z1712,(R Z5679 u127 127),Z1712,Z1712⟩,⟨(R u112 Z2485 112),Z6961,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3560,Z7472,Z3560,Z3560⟩⟩,⟨⟨Z1149,(R Z4732 u127 127),Z1149,Z1149⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5870 u127 127),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2836 u115 115),Z7078,(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3764,Z7566,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z342,Z4082,(R (R (R Z7680 u54 54) u85 85) u118 118),Z342⟩,⟨(R u75 Z1396 75),Z5185,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2182,(R Z6402 u85 85),Z2182,Z2182⟩,⟨Z3107,Z7199,Z3107,Z3107⟩⟩,⟨⟨(R (R Z667 u73 73) u79 79),Z4326,Z7768,(R (R Z667 u73 73) u79 79)⟩,⟨(R u96 Z1560 96),Z5438,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2344 u110 110),(R (R Z6656 u54 54) u118 118),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3412,Z7407,Z3412,Z3412⟩⟩,⟨⟨Z990,Z4554,Z990,Z990⟩,⟨(R u3 Z1783 3),Z5733,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u113 Z2552 113),(R Z6991 u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3620,(R (R Z7496 u54 54) u118 118),Z3620,Z3620⟩⟩,⟨⟨Z1194,Z4818,Z1194,Z1194⟩,⟨Z2013,Z6080,Z2013,Z2013⟩,⟨(R u113 Z2921 113),Z7101,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3831,(R Z7588 u99 99),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3873,(R (R Z7623 u54 54) u118 118),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u96 Z1235 96),Z5007,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),Z6159,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2986,(R Z7122 u89 89),Z2986,Z2986⟩⟩,⟨⟨Z403,Z4178,(R (R Z7704 u89 89) u99 99),Z403⟩,⟨(R u96 Z1446 96),(R Z5237 u79 79),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2242,(R (R (R Z6474 u54 54) u85 85) u118 118),Z2242,Z2242⟩,⟨(R Z3180 u54 54),(R (R (R Z7233 u54 54) u85 85) u118 118),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z723 u110 110),Z4396,(R (R (R Z7789 u54 54) u99 99) u118 118),(R Z723 u110 110)⟩,⟨(R u32 Z1629 32),(R Z5531 u127 127),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),Z6895,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3463,(R (R Z7435 u89 89) u99 99),Z3463,Z3463⟩⟩,⟨⟨(R u68 Z1034 68),(R Z4620 u127 127),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1874,(R Z5778 u127 127),Z1874,Z1874⟩,⟨(R Z2676 u115 115),(R (R Z7022 u54 54) u118 118),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3677,Z7523,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z3984 u79 79),(R Z7645 u85 85),(R (R Z272 u2 2) u5 5)⟩,⟨Z1312,(R Z5069 u79 79),Z1312,Z1312⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6212,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7144 u99 99),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z4224 u79 79),(R (R (R Z7723 u54 54) u89 89) u118 118),(R (R Z510 u66 66) u73 73)⟩,⟨Z1490,(R Z5272 u79 79),Z1490,Z1490⟩,⟨(R u112 Z2280 112),(R (R Z6549 u54 54) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3264,(R Z7257 u99 99),Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4450,Z7813,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1650 96),(R Z5585 u127 127),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2466 48),Z6914,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3519,(R Z7454 u99 99),Z3519,Z3519⟩⟩,⟨⟨Z1103,Z4678,Z1103,Z1103⟩,⟨Z1924,(R Z5834 u127 127),Z1924,Z1924⟩,⟨Z2795,Z7050,Z2795,Z2795⟩,⟨Z3733,Z7544,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z300,Z4042,(R Z7663 u85 85),Z300⟩,⟨(R Z1356 u89 89),Z5143,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2146,(R (R Z6332 u54 54) u118 118),Z2146,Z2146⟩,⟨Z3081,(R (R Z7166 u54 54) u118 118),Z3081,Z3081⟩⟩,⟨⟨Z618,Z4282,Z7747,Z618⟩,⟨(R u32 Z1532 32),Z5393,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2332,(R Z6588 u99 99),Z2332,Z2332⟩,⟨Z3337,(R (R Z7283 u54 54) u118 118),Z3337,Z3337⟩⟩,⟨⟨Z936,Z4518,(R (R Z7844 u54 54) u118 118),Z936⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z5701 u127 127),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2508 113),(R (R Z6973 u85 85) u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3572,Z7478,Z3572,Z3572⟩⟩,⟨⟨Z1163,Z4763,Z1163,Z1163⟩,⟨(R (R Z1976 u110 110) u118 118),Z5930,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2864 u54 54),Z7082,(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3771,(R Z7570 u85 85),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R (R Z351 u67 67) u79 79),(R Z4118 u127 127),(R Z7684 u85 85),(R (R Z351 u67 67) u79 79)⟩,⟨(R u75 Z1406 75),(R Z5194 u79 79),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2187 u110 110),Z6418,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3115,Z7205,Z3115,Z3115⟩⟩,⟨⟨Z676,Z4342,(R Z7772 u99 99),Z676⟩,⟨(R u32 Z1573 32),(R Z5453 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),(R (R Z6680 u54 54) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3433,(R Z7412 u89 89),Z3433,Z3433⟩⟩,⟨⟨(R Z1014 u4 4),Z4562,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1821,Z5744,Z1821,Z1821⟩,⟨(R Z2574 u118 118),(R Z7001 u99 99),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3641,(R (R Z7501 u85 85) u89 89),Z3641,Z3641⟩⟩,⟨⟨(R Z1198 u85 85),(R Z4900 u127 127),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2023,Z6111,Z2023,Z2023⟩,⟨(R u113 Z2933 113),Z7106,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3848,Z7593,Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3859,Z7605,(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1206 32),Z4916,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2028 u99 99),Z6120,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2962,(R Z7111 u85 85),Z2962,Z2962⟩⟩,⟨⟨(R Z374 u4 4),Z4134,(R Z7690 u89 89),(R Z374 u4 4)⟩,⟨(R u32 Z1419 32),(R Z5203 u79 79),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2203,Z6438,Z2203,Z2203⟩,⟨Z3137,Z7212,Z3137,Z3137⟩⟩,⟨⟨Z694,Z4358,(R (R (R Z7777 u54 54) u99 99) u118 118),Z694⟩,⟨(R u32 Z1578 32),Z5477,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),Z6708,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3445,Z7419,Z3445,Z3445⟩⟩,⟨⟨Z1019,Z4578,Z1019,Z1019⟩,⟨(R Z1844 u4 4),(R Z5751 u127 127),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2648,(R Z7007 u99 99),Z2648,Z2648⟩,⟨Z3654,(R Z7508 u85 85),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3878,(R (R Z7633 u85 85) u89 89),(R u65 Z231 65)⟩,⟨(R u96 Z1244 96),(R Z5057 u79 79),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),Z6182,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2994,(R Z7127 u89 89),Z2994,Z2994⟩⟩,⟨⟨Z478,(R Z4196 u79 79),(R Z7709 u89 89),Z478⟩,⟨(R u96 Z1457 96),(R Z5253 u79 79),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2253 48),(R (R Z6497 u89 89) u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z7238 u89 89),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨(R Z746 u11 11),Z4410,(R Z7796 u99 99),(R Z746 u11 11)⟩,⟨(R u32 Z1637 32),(R Z5541 u127 127),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2429 112),Z6900,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3489,(R Z7440 u89 89),Z3489,Z3489⟩⟩,⟨⟨Z1051,Z4638,Z1051,Z1051⟩,⟨Z1899,Z5800,Z1899,Z1899⟩,⟨Z2681,(R (R Z7029 u54 54) u118 118),Z2681,Z2681⟩,⟨Z3697,(R Z7531 u99 99),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z282,Z4002,(R Z7651 u85 85),Z282⟩,⟨Z1329,Z5089,Z1329,Z1329⟩,⟨(R Z2131 u73 73),Z6293,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R Z3049 u115 115),Z7149,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R u75 (R (R Z564 u67 67) u73 73) 75) u79 79),(R Z4236 u79 79),(R Z7731 u89 89),(R (R u75 (R (R Z564 u67 67) u73 73) 75) u79 79)⟩,⟨(R Z1515 u89 89),(R Z5304 u79 79),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2292,(R Z6570 u99 99),Z2292,Z2292⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7262 u99 99),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z4466 u127 127),(R (R Z7823 u54 54) u118 118),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1655 96),(R Z5607 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2474 112),(R Z6948 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3528,(R Z7459 u99 99),Z3528,Z3528⟩⟩,⟨⟨(R Z1142 u85 85),Z4710,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1942,(R Z5852 u127 127),Z1942,Z1942⟩,⟨(R Z2810 u51 51),(R Z7071 u89 89),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3756,Z7551,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z310,Z4062,(R Z7669 u85 85),Z310⟩,⟨Z1362,Z5158,Z1362,Z1362⟩,⟨Z2165,(R Z6365 u99 99),Z2165,Z2165⟩,⟨Z3093,Z7172,Z3093,Z3093⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4298,Z7755,(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z5431,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2337,(R (R Z6610 u54 54) u118 118),Z2337,Z2337⟩,⟨Z3380,(R Z7399 u85 85),Z3380,Z3380⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4534,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1760 u66 66),Z5712,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u113 Z2517 113),(R (R Z6983 u89 89) u99 99),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3613,Z7484,Z3613,Z3613⟩⟩,⟨⟨Z1174,(R Z4771 u79 79),Z1174,Z1174⟩,⟨Z1993,Z6032,Z1993,Z1993⟩,⟨Z2876,(R (R Z7090 u54 54) u118 118),Z2876,Z2876⟩,⟨Z3821,(R Z7578 u89 89),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z3863,Z7611,(R u68 Z184 68)⟩,⟨(R u32 Z1215 32),(R Z4924 u79 79),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),(R Z6136 u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7115 u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z379 u4 4),Z4150,(R Z7696 u89 89),(R Z379 u4 4)⟩,⟨(R u32 Z1426 32),(R Z5214 u79 79),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2214 u11 11),(R (R Z6458 u85 85) u99 99),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z3153 u127 127),Z7223,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z703,Z4374,(R Z7781 u99 99),Z703⟩,⟨(R u32 Z1582 32),Z5484,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2401,Z6887,Z2401,Z2401⟩,⟨Z3452,(R (R Z7425 u85 85) u99 99),Z3452,Z3452⟩⟩,⟨⟨Z1024,Z4592,Z1024,Z1024⟩,⟨(R u68 Z1859 68),Z5765,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2669,Z7014,Z2669,Z2669⟩,⟨Z3661,(R (R Z7513 u89 89) u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z247,Z3882,(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118),Z247⟩,⟨Z1255,(R Z5062 u79 79),Z1255,Z1255⟩,⟨(R u112 Z2073 112),Z6193,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2998,Z7133,Z2998,Z2998⟩⟩,⟨⟨Z498,(R Z4206 u79 79),(R Z7714 u89 89),Z498⟩,⟨Z1471,(R Z5261 u79 79),Z1471,Z1471⟩,⟨(R u48 Z2260 48),(R (R (R Z6516 u54 54) u89 89) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3222,(R Z7242 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z777,Z4426,(R (R Z7803 u54 54) u118 118),Z777⟩,⟨(R u96 Z1643 96),Z5563,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),(R Z6906 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3496,(R Z7444 u99 99),Z3496,Z3496⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4656,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1911,Z5812,Z1911,Z1911⟩,⟨(R u49 Z2698 49),(R Z7041 u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3706,(R Z7535 u99 99),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z289,Z4012,(R (R (R (R Z7655 u54 54) u85 85) u99 99) u118 118),Z289⟩,⟨Z1349,Z5107,Z1349,Z1349⟩,⟨Z2136,Z6311,Z2136,Z2136⟩,⟨Z3054,Z7155,Z3054,Z3054⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),(R (R Z4250 u79 79) u127 127),(R (R (R Z7736 u54 54) u99 99) u118 118),(R (R Z590 u4 4) u11 11)⟩,⟨Z1519,(R (R Z5312 u79 79) u127 127),Z1519,Z1519⟩,⟨Z2309,(R Z6576 u99 99),Z2309,Z2309⟩,⟨Z3322,(R (R Z7267 u54 54) u118 118),Z3322,Z3322⟩⟩,⟨⟨Z922,Z4490,Z7831,Z922⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5658,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2482 112),Z6956,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3553,(R (R Z7469 u54 54) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z4722,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1954,(R Z5865 u127 127),Z1954,Z1954⟩,⟨Z2829,Z7075,Z2829,Z2829⟩,⟨Z3761,(R (R Z7559 u54 54) u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z329,Z4070,(R Z7674 u85 85),Z329⟩,⟨(R Z1385 u11 11),Z5176,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2172,(R (R Z6383 u54 54) u118 118),Z2172,Z2172⟩,⟨Z3103,(R Z7193 u99 99),Z3103,Z3103⟩⟩,⟨⟨Z654,Z4318,(R (R Z7762 u54 54) u118 118),Z654⟩,⟨(R u96 Z1557 96),Z5435,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2341,Z6632,Z2341,Z2341⟩,⟨Z3395,Z7404,Z3395,Z3395⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4542,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1770,Z5727,Z1770,Z1770⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z6988 u89 89),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3617,(R Z7492 u99 99),Z3617,Z3617⟩⟩,⟨⟨Z1191,(R Z4782 u79 79),Z1191,Z1191⟩,⟨Z2002,(R Z6065 u99 99),Z2002,Z2002⟩,⟨(R Z2890 u118 118),(R Z7098 u99 99),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3828,(R (R (R Z7583 u54 54) u89 89) u118 118),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3869,Z7617,(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u32 Z1221 32),Z4953,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2044 48),Z6154,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2983,(R (R Z7119 u89 89) u99 99),Z2983,Z2983⟩⟩,⟨⟨(R u68 Z386 68),Z4166,(R (R Z7701 u89 89) u99 99),(R u68 Z386 68)⟩,⟨(R u96 Z1440 96),(R Z5224 u79 79),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2231 75),(R Z6464 u85 85),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R Z3157 u127 127),(R (R Z7229 u85 85) u99 99),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R Z719 u110 110),Z4390,(R Z7786 u99 99),(R Z719 u110 110)⟩,⟨(R (R Z1624 u79 79) u127 127),(R Z5507 u127 127),(R (R Z1624 u79 79) u127 127),(R (R Z1624 u79 79) u127 127)⟩,⟨(R u48 Z2405 48),(R Z6892 u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3458,(R Z7430 u85 85),Z3458,Z3458⟩⟩,⟨⟨(R u68 Z1029 68),Z4610,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R Z1865 u99 99),(R Z5773 u127 127),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2673,Z7018,Z2673,Z2673⟩,⟨Z3668,(R (R (R Z7517 u54 54) u89 89) u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z267,Z3886,(R (R Z7642 u85 85) u89 89),Z267⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z5066 u79 79),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2083,Z6202,Z2083,Z2083⟩,⟨Z3009,(R (R (R Z7140 u54 54) u99 99) u118 118),Z3009,Z3009⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z4216 u79 79),(R Z7719 u89 89),(R (R Z507 u66 66) u73 73)⟩,⟨Z1484,(R Z5265 u79 79),Z1484,Z1484⟩,⟨(R u112 Z2274 112),(R Z6532 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3234,(R Z7247 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4442,(R (R Z7809 u54 54) u118 118),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z5581,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2462 48),Z6910,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3514,Z7451,Z3514,Z3514⟩⟩,⟨⟨Z1098,Z4666,Z1098,Z1098⟩,⟨Z1920,Z5824,Z1920,Z1920⟩,⟨(R u113 Z2719 113),Z7046,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3719,Z7539,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4022,(R (R Z7659 u85 85) u99 99),(R Z296 u66 66)⟩,⟨Z1353,Z5138,Z1353,Z1353⟩,⟨Z2142,Z6328,Z2142,Z2142⟩,⟨Z3077,(R (R Z7163 u54 54) u118 118),Z3077,Z3077⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4270,(R Z7740 u99 99),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u32 Z1523 32),Z5374,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2315,(R (R (R Z6583 u54 54) u99 99) u118 118),Z2315,Z2315⟩,⟨Z3331,Z7274,Z3331,Z3331⟩⟩,⟨⟨(R Z932 u66 66),(R Z4512 u127 127),(R (R Z7836 u54 54) u118 118),(R Z932 u66 66)⟩,⟨Z1723,(R Z5686 u127 127),Z1723,Z1723⟩,⟨(R u112 (R Z2487 u110 110) 112),(R Z6962 u99 99),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3561,Z7473,Z3561,Z3561⟩⟩,⟨⟨Z1152,(R Z4734 u79 79),Z1152,Z1152⟩,⟨(R Z1972 u110 110),(R Z5871 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2838 u115 115) u127 127),Z7079,(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩,⟨Z3765,(R (R Z7567 u85 85) u89 89),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u79 79),Z4086,(R (R (R Z7681 u54 54) u85 85) u118 118),(R (R Z347 u67 67) u79 79)⟩,⟨(R u75 Z1403 75),(R Z5186 u127 127),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2183 u110 110),(R Z6404 u85 85),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3108,Z7201,Z3108,Z3108⟩⟩,⟨⟨(R Z669 u73 73),Z4330,(R Z7769 u99 99),(R Z669 u73 73)⟩,⟨(R u96 Z1561 96),Z5439,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2345 u110 110),Z6664,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3417,Z7408,Z3417,Z3417⟩⟩,⟨⟨Z991,Z4556,Z991,Z991⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z5737 u127 127),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2556 113),(R Z6992 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3632,Z7497,Z3632,Z3632⟩⟩,⟨⟨(R Z1195 u85 85),(R Z4848 u127 127),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2017,(R (R Z6084 u54 54) u118 118),Z2017,Z2017⟩,⟨(R u113 Z2924 113),(R (R Z7102 u54 54) u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3832,Z7589,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3874,(R (R Z7624 u54 54) u118 118),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u96 Z1236 96),(R Z5028 u127 127),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),Z6160,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2988,(R (R (R Z7123 u54 54) u89 89) u118 118),Z2988,Z2988⟩⟩,⟨⟨Z459,Z4182,(R Z7705 u89 89),Z459⟩,⟨(R u96 Z1450 96),(R Z5239 u79 79),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),(R (R (R Z6476 u54 54) u85 85) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3181,(R Z7234 u85 85),Z3181,Z3181⟩⟩,⟨⟨Z738,Z4398,(R (R (R Z7790 u54 54) u99 99) u118 118),Z738⟩,⟨(R u32 Z1630 32),Z5534,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2409 48),(R (R Z6896 u54 54) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3464,(R Z7436 u89 89),Z3464,Z3464⟩⟩,⟨⟨(R u68 Z1035 68),Z4624,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1879,(R Z5785 u127 127),Z1879,Z1879⟩,⟨(R Z2677 u115 115),Z7023,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3679,Z7524,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z275,Z3986,(R (R (R Z7647 u54 54) u85 85) u118 118),Z275⟩,⟨Z1315,(R Z5070 u79 79),Z1315,Z1315⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6216 u54 54) u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7145,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z548 75),(R Z4226 u79 79),(R (R (R Z7724 u54 54) u89 89) u118 118),(R u75 Z548 75)⟩,⟨Z1502,(R Z5287 u79 79),Z1502,Z1502⟩,⟨(R u112 Z2281 112),(R (R Z6552 u54 54) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7258 u99 99),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4452,Z7814,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1651 96),(R Z5586 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2467 48),(R Z6935 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3521,(R Z7455 u99 99),Z3521,Z3521⟩⟩,⟨⟨Z1116,Z4682,Z1116,Z1116⟩,⟨Z1925,(R Z5836 u127 127),Z1925,Z1925⟩,⟨Z2796,Z7052,Z2796,Z2796⟩,⟨Z3735,Z7545,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),(R Z4046 u127 127),(R Z7664 u85 85),(R u3 Z305 3)⟩,⟨(R Z1357 u89 89),Z5144,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2156,Z6340,Z2156,Z2156⟩,⟨Z3086,Z7167,Z3086,Z3086⟩⟩,⟨⟨Z621,Z4286,(R (R Z7749 u54 54) u118 118),Z621⟩,⟨(R u32 Z1533 32),Z5394,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2333,(R Z6595 u99 99),Z2333,Z2333⟩,⟨Z3339,(R (R Z7284 u54 54) u118 118),Z3339,Z3339⟩⟩,⟨⟨Z941,Z4522,(R (R Z7845 u54 54) u118 118),Z941⟩,⟨Z1749,(R Z5704 u127 127),Z1749,Z1749⟩,⟨(R u113 Z2509 113),(R Z6975 u85 85),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3574,(R (R Z7479 u54 54) u118 118),Z3574,Z3574⟩⟩,⟨⟨Z1164,(R Z4767 u127 127),Z1164,Z1164⟩,⟨Z1977,(R (R Z5934 u54 54) u118 118),Z1977,Z1977⟩,⟨Z2865,(R Z7083 u85 85),Z2865,Z2865⟩,⟨Z3773,(R Z7571 u85 85),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u79 79),(R Z4122 u79 79),(R Z7686 u85 85),(R (R Z352 u67 67) u79 79)⟩,⟨(R Z1408 u89 89),(R Z5197 u79 79),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2188 u110 110),Z6420,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3121,(R Z7206 u99 99),Z3121,Z3121⟩⟩,⟨⟨Z677,Z4344,(R Z7773 u99 99),Z677⟩,⟨(R u32 Z1574 32),Z5455,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),(R (R Z6684 u54 54) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3434,(R Z7414 u99 99),Z3434,Z3434⟩⟩,⟨⟨(R Z1015 u4 4),Z4566,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1824,Z5745,Z1824,Z1824⟩,⟨Z2628,(R Z7002 u99 99),Z2628,Z2628⟩,⟨Z3642,(R (R Z7503 u85 85) u99 99),Z3642,Z3642⟩⟩,⟨⟨Z1199,(R Z4902 u127 127),Z1199,Z1199⟩,⟨(R Z2024 u99 99),Z6112,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u113 Z2936 113),(R (R Z7107 u85 85) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3849,Z7594,Z3849,Z3849⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36894 ok36894)
