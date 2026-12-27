import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s39818 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3227955) (lf 90167201644580) (lf 2113542)) (node (lf 97318121824421) (lf 1135023665269669972) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270277) (lf 9372026952319524274228) (lf 14564270277) (lf 14564270277)) (node (lf 2105553) (lf 7453124191697502322696) (lf 2105553) (lf 2105553))) (node (node (lf 112710479093899) (lf 3375473) (lf 1107976775717994534) (lf 112710479093899)) (node (lf 11879702701) (lf 7822131139562495524888) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 9298239994716249522262) (lf 5436448841) (lf 5436448841)) (node (lf 16846348531) (lf 639588116256112652) (lf 16846348531) (lf 16846348531))) (node (node (lf 5704491033) (lf 954852741401444376) (lf 1098993765584830546) (lf 5704491033)) (node (lf 12416622745) (lf 9371873816738053865500) (lf 12416622745) (lf 12416622745)) (node (lf 16577667287) (lf 1157562552718147598) (lf 16577667287) (lf 16577667287)) (node (lf 1702428837122097210) (lf 9224479999337111142412) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1302559) (lf 810743601377476654) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 9150395803058917769260) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029609626) (lf 141301337702450) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3482023) (lf 7231862351899992031258) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 9076707901557701165092) (lf 2617319431)) (node (lf 19998818348) (lf 6641530507245635469328) (lf 19998818348) (lf 19998818348)) (node (lf 1053962173398221003) (lf 8855364999165921312826) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 974959) (lf 9002749773083725561864) (lf 974959) (lf 974959))) (node (node (lf 1171471) (lf 3449251) (lf 1107996566926999602) (lf 1171471)) (node (lf 3825639475) (lf 6346391615862070296604) (lf 3825639475) (lf 3825639475)) (node (lf 1728595) (lf 725164211529007112) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 9076491715581447454732) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14429905055) (lf 954852741669879836) (lf 9224480056511715786868) (lf 14429905055)) (node (lf 138001528610971) (lf 8855211861385427648542) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901705) (lf 88521021702170) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084845) (lf 9002749776382260445198) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270361) (lf 918833290969448500) (lf 270361) (lf 270361)) (node (lf 1515697) (lf 9371864818334892130348) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 107762944933956) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 9224119719063502241818) (lf 3440913) (lf 3440913)))) (node (node (node (lf 84122371432581) (lf 3391821) (lf 9224480012531250675748) (lf 84122371432581)) (node (lf 846773498580074636) (lf 9371657637358869921808) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344237589254090412032012) (lf 9371864833728054919240) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250187) (lf 74774173073416) (lf 16846250187) (lf 16846250187))) (node (node (lf 113810124955787) (lf 3539325) (lf 1126035154961088562) (lf 113810124955787)) (node (lf 134152768102564) (lf 8043537106642709839900) (lf 134152768102564) (lf 134152768102564)) (node (lf 1089990970954113170) (lf 88520081686540) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 66528440148023) (lf 9002758782482003574796) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1270064574955225115) (lf 963859941058854942) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8389107757) (lf 7896044219945569435678) (lf 8389107757) (lf 8389107757)) (node (lf 67626206978123) (lf 90170758905892) (lf 67626206978123) (lf 67626206978123)) (node (lf 69827243663423) (lf 78072707956750) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 95119098552453) (lf 918836589504331834) (lf 95119098552453) (lf 95119098552453)) (node (lf 112713432342661) (lf 9371765740242601426990) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604047) (lf 141301337915474) (lf 8523604047) (lf 8523604047)) (node (lf 3293467) (lf 7748542322750639390746) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10403029131) (lf 3318163) (lf 7748542329347709157414) (lf 10403029131)) (node (lf 104465417232550) (lf 9371783738148436525072) (lf 104465417232550) (lf 104465417232550)) (node (lf 12322848423588720623630) (lf 9298276018015710412876) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 8523735119) (lf 945830695786921992) (lf 8523735119) (lf 8523735119))) (node (node (lf 82209907429036952849072136) (lf 837759150552727568) (lf 1107993268392411204) (lf 82209907429036952849072136)) (node (lf 1107989974287311014) (lf 8043600157037493141532) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9003002018649834406084) (lf 738668412871671822) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050111280234678) (lf 9076680866765797359628) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8043618172539944263818) (lf 1116985077504344104) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341883) (lf 9150566932148176764958) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139083) (lf 1157540564095877158) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105599) (lf 945833994321805326) (lf 2105599) (lf 2105599))) (node (node (lf 3691372583) (lf 927853684363739212) (lf 3691372583) (lf 3691372583)) (node (lf 1753294) (lf 9371765743541136310324) (lf 1753294) (lf 1753294)) (node (lf 761945) (lf 141304022384750) (lf 761945) (lf 761945)) (node (lf 3309861) (lf 1125984577426145306) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 1125990074983792676) (lf 1204363)) (node (lf 11879653543) (lf 1144031964036055126) (lf 11879653543) (lf 11879653543)) (node (lf 50033081294923) (lf 9371846809433940754486) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990885) (lf 9224011622776840503304) (lf 1990885) (lf 1990885))) (node (node (lf 112710479126669) (lf 3482023) (lf 9224480013630762303526) (lf 112710479126669)) (node (lf 11879686313) (lf 7527046284777389129752) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 9372026973210245202010) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 639588120148426764) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 151738242007064) (lf 1134996726496591896) (lf 1108000964973805650) (lf 151738242007064)) (node (lf 16711622809) (lf 8855419025868775440412) (lf 16711622809) (lf 16711622809)) (node (lf 16577650899) (lf 747682209196195866) (lf 16577650899) (lf 16577650899)) (node (lf 140204713140443) (lf 7748326143371455447054) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10551960966121102983182) (lf 918829992434565166) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 499761) (lf 7527109346167288709164) (lf 499761) (lf 499761)) (node (lf 6241869909) (lf 8657944626) (lf 6241869909) (lf 6241869909)) (node (lf 3424519) (lf 738675008666370074) (lf 3424519) (lf 3424519)))) (node (node (node (lf 13745036271623) (lf 3293509) (lf 9002956954059747770404) (lf 13745036271623)) (node (lf 3288703013) (lf 7600761199080276983824) (lf 3288703013) (lf 3288703013)) (node (lf 1053962173398212746) (lf 9298113878533520130106) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16711983305) (lf 7231871349203642138632) (lf 16711983305) (lf 16711983305))) (node (node (lf 43433863553039) (lf 3187075) (lf 1098993765584617522) (lf 43433863553039)) (node (lf 64325524299827) (lf 6862900449926877265948) (lf 64325524299827) (lf 64325524299827)) (node (lf 185823505580115) (lf 945844441561317384) (lf 185823505580115) (lf 185823505580115)) (node (lf 9298276040563618513108) (lf 7453223273088327909388) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117659959279768) (lf 1116982328255512604) (lf 117659959279768) (lf 117659959279768)) (node (lf 1126004373065261210) (lf 8043564129339985739806) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384969) (lf 1157559254988521498) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672121417788) (lf 7231871352502177021966) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319065) (lf 981883685752750132) (lf 1319065) (lf 1319065)) (node (lf 2105521) (lf 9150539918246993887276) (lf 2105521) (lf 2105521)) (node (lf 14832803997) (lf 1098986072023400516) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 84669643505690) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110511187370117) (lf 3457359) (lf 91266713272358) (lf 110511187370117)) (node (lf 103365704188044) (lf 7600833256674315042832) (lf 103365704188044) (lf 103365704188044)) (node (lf 114912724082829) (lf 9298086866831360507980) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722466349) (lf 7453367386077380771848) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 927828394321764490) (lf 3441023) (lf 9076707919149887209540) (lf 927828394321764490)) (node (lf 31339772796967) (lf 7822194192156302082076) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704933445) (lf 945844441829752844) (lf 5704933445) (lf 5704933445)) (node (lf 7986667575) (lf 909804095509250060) (lf 7986667575) (lf 7986667575))) (node (node (lf 102815008792731) (lf 1144003926154002462) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107357) (lf 9297996769550045495326) (lf 12685107357) (lf 12685107357)) (node (lf 52232909905947) (lf 1157560355171254308) (lf 52232909905947) (lf 52232909905947)) (node (lf 115457138711701987074490430) (lf 7748515294555805351950) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 125906229502117) (lf 981886984287633466) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 9371783754641110941742) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070927) (lf 1108000967859552338) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 9224281848650087874586) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13624369291) (lf 3473761) (lf 9076707902657212792870) (lf 13624369291)) (node (lf 104465350049934) (lf 8855419019271705673744) (lf 104465350049934) (lf 104465350049934)) (node (lf 114912858300559) (lf 9298140911126400680014) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503584177088541343790) (lf 74774173548552) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 114908697059469) (lf 954852740864573456) (lf 945866979670638666) (lf 114908697059469)) (node (lf 8120639543) (lf 7822257242551085383708) (lf 8120639543) (lf 8120639543)) (node (lf 1098999269653364932) (lf 78073983025166) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13872528070710125068344) (lf 9224281840953506480140) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1946378253) (lf 810742501865848876) (lf 1946378253) (lf 1946378253)) (node (lf 4228243487) (lf 9372026940224896368670) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356819) (lf 91268123050022) (lf 138003676356819) (lf 138003676356819)) (node (lf 3162371) (lf 9224317870850037137422) (lf 3162371) (lf 3162371))) (node (node (lf 100617059377319) (lf 1117004868713644108) (lf 100617059377319) (lf 100617059377319)) (node (lf 1477229061658451976) (lf 9297996781644673400884) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1827037) (lf 1157562559697469558) (lf 1827037) (lf 1827037)) (node (lf 3522857) (lf 747687701452734500) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 9463472261) (lf 3350935) (lf 882795694300626980) (lf 9463472261)) (node (lf 12416524453) (lf 1144046257687216240) (lf 12416524453) (lf 12416524453)) (node (lf 181425459019851) (lf 9372026953419035902006) (lf 181425459019851) (lf 181425459019851)) (node (lf 1990819) (lf 693629116787933192) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835717) (lf 3277173) (lf 107759522054194) (lf 112711552835717)) (node (lf 16174686377) (lf 8043591147639215128600) (lf 16174686377) (lf 16174686377)) (node (lf 16174948559) (lf 9372081028500401651824) (lf 16174948559) (lf 16174948559)) (node (lf 1675407239156768852) (lf 9224011624975863758860) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 12282175635) (lf 774708756574732316) (lf 134148204118124) (lf 12282175635)) (node (lf 4228341787) (lf 9372026939125384740892) (lf 4228341787) (lf 4228341787)) (node (lf 2023639) (lf 882794047985975322) (lf 2023639) (lf 2023639)) (node (lf 138004481663163) (lf 9224065669270903930894) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10671579279) (lf 981880387217866798) (lf 10671579279) (lf 10671579279)) (node (lf 1564857) (lf 9297996777246626889772) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 141303619682354) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 747682203894595610) (lf 3244301) (lf 3244301)))) (node (node (node (lf 22541666230281) (lf 3490121) (lf 1098968476817391652) (lf 22541666230281)) (node (lf 3020201997) (lf 8855139796094808195088) (lf 3020201997) (lf 3020201997)) (node (lf 59928551710789) (lf 9298140900131284402234) (lf 59928551710789) (lf 59928551710789)) (node (lf 16174882985) (lf 747672312316477448) (lf 16174882985) (lf 16174882985))) (node (node (lf 9961593105863934074886) (lf 3309947) (lf 134148204101682) (lf 9961593105863934074886)) (node (lf 4094074917) (lf 7822131141761518780444) (lf 4094074917) (lf 4094074917)) (node (lf 118211795902611) (lf 1157559253780561928) (lf 118211795902611) (lf 118211795902611)) (node (lf 9298262528114529304756) (lf 9002749775282748817420) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5973155865) (lf 774708756708950046) (lf 5973155865) (lf 5973155865)) (node (lf 4094124085) (lf 6862999530218191224862) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 1157562553523453978) (lf 16711885013) (lf 16711885013)) (node (lf 139104664395965) (lf 747675610851360782) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1351717) (lf 1144013272338382900) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 9298140892434703007788) (lf 46734412161093) (lf 46734412161093)) (node (lf 9298154428528259072156) (lf 1157562556342026308) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3375385) (lf 1125984577425653786) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110512261177481) (lf 3293523) (lf 1125991174495420454) (lf 110512261177481)) (node (lf 4228243495) (lf 9371720687753653223440) (lf 4228243495) (lf 4228243495)) (node (lf 114912724033677) (lf 8855401037858544992332) (lf 114912724033677) (lf 114912724033677)) (node (lf 1639371844329504812) (lf 9002893888271801679880) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 1187857) (lf 734170311808974864) (lf 9002956971651933814852) (lf 1187857)) (node (lf 65425170161703) (lf 6862972507520915324956) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327672045637) (lf 141296640311308) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204444672183) (lf 1098955282677383180) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 102814874558603) (lf 819747502097350696) (lf 102814874558603) (lf 102814874558603)) (node (lf 16980091061) (lf 8855355976573503766558) (lf 16980091061) (lf 16980091061)) (node (lf 50033349713947) (lf 91270270042150) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445881521099733975230) (lf 9076680867865308987406) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8412526037914533249156) (lf 1144016570873266234) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 954875284611965060) (lf 8855364992568851546158) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 17114587351) (lf 141303619682412) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 9076743924857162055706) (lf 3408159) (lf 3408159)))) (node (node (node (lf 42333143965709) (lf 3178861) (lf 9002956955159259398182) (lf 42333143965709)) (node (lf 3288719377) (lf 9372080975723843518480) (lf 3288719377) (lf 3288719377)) (node (lf 122609439694991) (lf 9372026966613175435342) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279995991998988336) (lf 1098953083654619144) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7674566190327676371080) (lf 756694357796782104) (lf 111058057265226) (lf 7674566190327676371080)) (node (lf 3825541145) (lf 9297996768450533867548) (lf 3825541145) (lf 3825541145)) (node (lf 1540282755513507922) (lf 141296774512654) (lf 1540282755513507922) (lf 1540282755513507922)) (node (lf 16711884985) (lf 9076743917160580661260) (lf 16711884985) (lf 16711884985))) (node (node (lf 103914386186381) (lf 927836092177694764) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325103) (lf 9372026945722454507560) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356763) (lf 1125991174495322145) (lf 138003676356763) (lf 138003676356763)) (node (lf 3252619) (lf 1125977980356362254) (lf 3252619) (lf 3252619))) (node (node (lf 100067236438178) (lf 981897979403911246) (lf 100067236438178) (lf 100067236438178)) (node (lf 1646789) (lf 9371864822732938641460) (lf 1646789) (lf 1646789)) (node (lf 1826977) (lf 7231754255613330292744) (lf 1826977) (lf 1826977)) (node (lf 3309867) (lf 747687705345048612) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 13221601413) (lf 3473729) (lf 7748542328248197529636) (lf 13221601413)) (node (lf 6789194545579406164104) (lf 6346364587667236257808) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 129207314784459) (lf 8043699252721969889338) (lf 129207314784459) (lf 129207314784459)) (node (lf 1876133) (lf 7453223270889304653832) (lf 1876133) (lf 1876133))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 945866977925742642) (lf 7527046280383705464964)) (node (lf 168229171789875) (lf 9371864807339775852568) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027432081) (lf 17247879201) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576213) (lf 7453178237092054122508) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429905049) (lf 837759151358033948) (lf 1126034055449444460) (lf 14429905049)) (node (lf 67623924949019) (lf 6641602572536254922782) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401625) (lf 1157540563290570778) (lf 5973401625) (lf 5973401625)) (node (lf 9372081034554964132026) (lf 7453223274187839537166) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191210140627843104910) (lf 1144009973803499566) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548473) (lf 8043699245025388494892) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 909834887673495620) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 747682207786909722) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740061028098951421958) (lf 3244363) (lf 1107975676206366756) (lf 9740061028098951421958)) (node (lf 59926403915789) (lf 7526983229984559317008) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 9372026955618059157562) (lf 44535388872717) (lf 44535388872717)) (node (lf 131956697792680) (lf 882780298319118344) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 96217938927759) (lf 3416479) (lf 135247849963570) (lf 96217938927759)) (node (lf 134702859460773) (lf 9150296715071022415900) (lf 134702859460773) (lf 134702859460773)) (node (lf 1089990970954121427) (lf 1157509776025010188) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 69827109511255) (lf 7453232280287582666764) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 32437673631771) (lf 900809546275553310) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074925) (lf 9371765731446508404766) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 1157536165915082788) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609204125884) (lf 882783596854001678) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 160531650773029) (lf 1080963977066709046) (lf 160531650773029) (lf 160531650773029)) (node (lf 178126521434181) (lf 9372062976718496792620) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523604059) (lf 141300801060938) (lf 8523604059) (lf 8523604059)) (node (lf 3490073) (lf 882790196742488090) (lf 3490073) (lf 3490073)))) (node (node (node (lf 900812294115631236) (lf 3359067) (lf 882796793812254758) (lf 900812294115631236)) (node (lf 91277957943850287122137102) (lf 7527109330774125920272) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 990906280989769868) (lf 9298140910026889052236) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7584210991) (lf 909801898767892488) (lf 7584210991) (lf 7584210991))) (node (node (lf 26939175854089) (lf 774708755769425936) (lf 1098986069003436100) (lf 26939175854089)) (node (lf 135802102669479) (lf 7822230220953321111580) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206611) (lf 1157562552583929868) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371822294) (lf 7748515293456293724172) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 120409073901723) (lf 927833893154439208) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 9298086841542593069086) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 909818389160312865) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056895) (lf 909805197436993550) (lf 1056895) (lf 1056895))) (node (node (lf 3154452519) (lf 963880282359513160) (lf 3154452519) (lf 3154452519)) (node (lf 14430101705) (lf 9298239972726016966702) (lf 14430101705) (lf 14430101705)) (node (lf 17114587295) (lf 141304022384748) (lf 17114587295) (lf 17114587295)) (node (lf 3522847) (lf 1107970178648211482) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1207006484530069517) (lf 3342701) (lf 1098969576329019430) (lf 1207006484530069517)) (node (lf 7583703085) (lf 6862891440528599253016) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 9371927890719907987540) (lf 5436465229) (lf 5436465229)) (node (lf 140753663295664) (lf 9224479997138087886856) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 1269907) (lf 819744752580083736) (lf 1098989367538335818) (lf 1269907)) (node (lf 12416639145) (lf 8043699236229295472668) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415315) (lf 1098966829294845966) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827377979451) (lf 1125976880844734476) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 990879889489084556) (lf 1080958479508570156) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819292319) (lf 8855220876281263800364) (lf 12819292319) (lf 12819292319)) (node (lf 138003407790235) (lf 141300398063666) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326211) (lf 9076897040647423164430) (lf 3326211) (lf 3326211))) (node (node (lf 22542605918217) (lf 963886879429279828) (lf 22542605918217) (lf 22542605918217)) (node (lf 1777865) (lf 9150566944242804670516) (lf 1777865) (lf 1777865)) (node (lf 1810593) (lf 630578722004631560) (lf 1810593) (lf 1810593)) (node (lf 3457325) (lf 9224119724561060380708) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 1138821) (lf 3277107) (lf 90167335862308) (lf 1138821)) (node (lf 101716168335525) (lf 1144030864524427348) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490495625) (lf 9372080995515052818484) (lf 13490495625) (lf 13490495625)) (node (lf 1712289) (lf 7748272096877392019464) (lf 1712289) (lf 1712289))) (node (node (lf 112711552835723) (lf 3408241) (lf 1125991174495911974) (lf 112711552835723)) (node (lf 11879702697) (lf 8043492068447412797464) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 9372026971011221946454) (lf 7583965261) (lf 7583965261)) (node (lf 16577880275) (lf 7231763265011608305676) (lf 16577880275) (lf 16577880275))) (node (node (lf 5704687641) (lf 981874339165716504) (lf 1108000964973789266) (lf 5704687641)) (node (lf 16711622837) (lf 8043735265026314502172) (lf 16711622837) (lf 16711622837)) (node (lf 14967038163) (lf 738678859909857306) (lf 14967038163) (lf 14967038163)) (node (lf 1702429936633724986) (lf 6051225688587089690638) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 34636696870927) (lf 819750800632234030) (lf 34636696870927) (lf 34636696870927)) (node (lf 516153) (lf 9297969755648862617644) (lf 516153) (lf 516153)) (node (lf 9224362949183415074970) (lf 10805411890) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3514795) (lf 7453223280784909303834) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 9224281854147646013476) (lf 2617368583)) (node (lf 19998916652) (lf 6715317483540607893520) (lf 19998916652) (lf 19998916652)) (node (lf 981897982156300426) (lf 9298086856935755857978) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 909351) (lf 9076536749378697986056) (lf 909351) (lf 909351))) (node (node (lf 17043571204103) (lf 3473785) (lf 1126010965704917042) (lf 17043571204103)) (node (lf 64325255864371) (lf 6420178592157042720796) (lf 64325255864371) (lf 64325255864371)) (node (lf 50033618231379) (lf 74770146402312) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664461525) (lf 9224065668171392303116) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100066162573458) (lf 963859940924637212) (lf 100066162573458) (lf 100066162573458)) (node (lf 104466222637210) (lf 9297933719155262193694) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973286937) (lf 84671053283354) (lf 5973286937) (lf 5973286937)) (node (lf 68727329366109) (lf 9076536752677232869390) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270353) (lf 927840490224205876) (lf 270353) (lf 270353)) (node (lf 1515681) (lf 8855364991469339918380) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 141300398391364) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 882790193923768346) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92918464454789) (lf 3457357) (lf 882796790993535014) (lf 92918464454789)) (node (lf 103365905588388) (lf 6641602564839673528336) (lf 103365905588388) (lf 103365905588388)) (node (lf 100344827939109294114947084) (lf 9372026963314640552008) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16779141322) (lf 1098953083654127624) (lf 16779141322) (lf 16779141322))) (node (node (lf 113811198697611) (lf 3359103) (lf 7748542345840383574084) (lf 113811198697611)) (node (lf 134153036538020) (lf 6641602571436743295004) (lf 134153036538020) (lf 134153036538020)) (node (lf 1744981) (lf 882794047046451212) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 9076545758776975998988) (lf 8523800663) (lf 8523800663))) (node (node (lf 1270064576834273307) (lf 981874339568369694) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8389107741) (lf 8043618172535514284062) (lf 8389107741) (lf 8389107741)) (node (lf 51133398212635) (lf 141298250924068) (lf 51133398212635) (lf 51133398212635)) (node (lf 69826975227999) (lf 1098956382189010958) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 125905692598437) (lf 927843788759089210) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377215173) (lf 8043618181331607306286) (lf 125908377215173) (lf 125908377215173)) (node (lf 6375989279) (lf 115459526344786) (lf 6375989279) (lf 6375989279)) (node (lf 3326235) (lf 909811794372542490) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13624254603) (lf 3375457) (lf 909818391442309158) (lf 13624254603)) (node (lf 96768768655502) (lf 8043699229632225706000) (lf 96768768655502) (lf 96768768655502)) (node (lf 100949364644900102929465358) (lf 9372062994310682837068) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735087) (lf 945830695921139720) (lf 8523735087) (lf 8523735087))) (node (node (lf 82209907429036952849055752) (lf 900809545336029200) (lf 1126007667170328644) (lf 82209907429036952849055752)) (node (lf 1515577) (lf 9371765730346996776988) (lf 1515577) (lf 1515577)) (node (lf 990910679573217476) (lf 747686058359308302) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2039929) (lf 7748542315054057996300) (lf 2039929) (lf 2039929))) (node (node (lf 8043618171440365453450) (lf 1134999476013858856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228309039) (lf 9298140884738121613342) (lf 4228309039) (lf 4228309039)) (node (lf 121510733373595) (lf 141298385125414) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105597) (lf 945833994456023054) (lf 2105597) (lf 2105597))) (node (node (lf 3154436103) (lf 954875282128011340) (lf 3154436103) (lf 3154436103)) (node (lf 1646665) (lf 7822257255745224917044) (lf 1646665) (lf 1646665)) (node (lf 1056857) (lf 1157560360539963508) (lf 1056857) (lf 1056857)) (node (lf 3326245) (lf 9076897047244492931098) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335435) (lf 3522871) (lf 7453367401470543560740) (lf 1335435)) (node (lf 12416524455) (lf 1135026963804553306) (lf 12416524455) (lf 12416524455)) (node (lf 1486237360290627659) (lf 9371864823832450269238) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1876131) (lf 6051225685288554807304) (lf 1876131) (lf 1876131))) (node (node (lf 112711552868493) (lf 3506545) (lf 909834881834975282) (lf 112711552868493)) (node (lf 11879686289) (lf 7822194189957278826520) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 9372081016405773746266) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 639588120282644492) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 151738242203672) (lf 1144003925751349272) (lf 1126015363751723090) (lf 151738242203672)) (node (lf 1531963) (lf 9150566931048665137180) (lf 1531963) (lf 1531963)) (node (lf 16577716439) (lf 88521021210650) (lf 16577716439) (lf 16577716439)) (node (lf 140204713140411) (lf 693632415188598798) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10551960982613844549658) (lf 927837191689322542) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1056825) (lf 8043618180232095678508) (lf 1056825) (lf 1056825)) (node (lf 6241869901) (lf 17247879218) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 9002749782979330211866) (lf 3178761) (lf 3178761)))) (node (node (node (lf 22541666164743) (lf 3342661) (lf 9076743930354720194596) (lf 22541666164743)) (node (lf 3288702989) (lf 7822122127965194256400) (lf 3288702989) (lf 3288702989)) (node (lf 1679437) (lf 9371900854828492554298) (lf 1679437) (lf 1679437)) (node (lf 15369576617) (lf 7453232278088559411208) (lf 15369576617) (lf 15369576617))) (node (node (lf 43433863536647) (lf 3219847) (lf 1108000964973576242) (lf 43433863536647)) (node (lf 3557187621) (lf 7379409283991684235292) (lf 3557187621) (lf 3557187621)) (node (lf 185823505596499) (lf 141296371859464) (lf 185823505596499) (lf 185823505596499)) (node (lf 9298276040563618513076) (lf 7748371178268217606156) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 117659959279762) (lf 1134996726765027356) (lf 117659959279762) (lf 117659959279762)) (node (lf 137451571470490) (lf 8855220868584682405918) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711885015) (lf 1107974029354909722) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792886373586534460) (lf 7453232281387094294542) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319057) (lf 1080962877555081268) (lf 1319057) (lf 1319057)) (node (lf 2105505) (lf 9298113870836938735660) (lf 2105505) (lf 2105505)) (node (lf 16980353229) (lf 1157559257807093828) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 84669777723418) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110512261111941) (lf 3162451) (lf 91266847490086) (lf 110512261111941)) (node (lf 846773498580074636) (lf 7822194185559232315408) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849541) (lf 8855392030659290234956) (lf 121509793849541) (lf 121509793849541)) (node (lf 68726792233005) (lf 7748515291257270468616) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927837190414786698) (lf 3473791) (lf 9224281871739832057924) (lf 927837190414786698)) (node (lf 34638307680295) (lf 8043555121041219354652) (lf 34638307680295) (lf 34638307680295)) (node (lf 7852433491) (lf 1157540562351046668) (lf 7852433491) (lf 7852433491)) (node (lf 13798732086666477617206) (lf 945832893065084940) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 120407194837147) (lf 774711505823563816) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091067) (lf 9371783745845017919518) (lf 16980091067) (lf 16980091067)) (node (lf 67626341195851) (lf 1125990077601628196) (lf 67626341195851) (lf 67626341195851)) (node (lf 140204578889951) (lf 882783599538503694) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 125905692565637) (lf 1080966176089964602) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 8043699246124900122670) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114587355) (lf 1157560358258262098) (lf 17114587355) (lf 17114587355)) (node (lf 3473693) (lf 945840591391571994) (lf 3473693) (lf 3473693)))) (node (node (node (lf 909811796654784651) (lf 3490145) (lf 9224281855247157641254) (lf 909811796654784651)) (node (lf 1450033) (lf 9371927853336512643088) (lf 1450033) (lf 1450033)) (node (lf 14027448463) (lf 9371927887421373104206) (lf 14027448463) (lf 14027448463)) (node (lf 1974385) (lf 1098953083654602760) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059465) (lf 1080953530431176720) (lf 945866979804856394) (lf 114908697059465)) (node (lf 3825639465) (lf 8043618171436002656284) (lf 3825639465) (lf 3825639465)) (node (lf 1098999269854716100) (lf 945833992576573454) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 16712130805) (lf 945832894810177548) (lf 16712130805) (lf 16712130805))) (node (node (lf 4093878299) (lf 837764099630121004) (lf 4093878299) (lf 4093878299)) (node (lf 8523341871) (lf 9372080983420424912926) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066907) (lf 141298385141798) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 78072708431886) (lf 3187075) (lf 3187075))) (node (node (lf 819750800968704162) (lf 1135019267223158860) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 12101460473106039078920) (lf 9371783757939645825076) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1827033) (lf 6051162634893771505672) (lf 1827033) (lf 1827033)) (node (lf 3162411) (lf 7231871364596804927524) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 11074084997) (lf 3375425) (lf 9002893903664964468772) (lf 11074084997)) (node (lf 11342749833) (lf 1135043456478969976) (lf 11342749833) (lf 11342749833)) (node (lf 120410416455883) (lf 9372062982216054931510) (lf 120410416455883) (lf 120410416455883)) (node (lf 133056612303010) (lf 6125057697579801018376) (lf 133056612303010) (lf 133056612303010))) (node (node (lf 112711552966797) (lf 3309941) (lf 1098986069003108402) (lf 112711552966797)) (node (lf 16174686353) (lf 9371765728147973521432) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 9372081032898448162936) (lf 14027448465) (lf 14027448465)) (node (lf 1675405039931916340) (lf 6051225687487578062860) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 14429659283) (lf 783715955829489692) (lf 135247849963628) (lf 14429659283)) (node (lf 8254906427) (lf 9372080982320913285148) (lf 8254906427) (lf 8254906427)) (node (lf 5973401685) (lf 909815645750247450) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034555501134042) (lf 6125057700878335901710) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 12819095707) (lf 1080959579020197934) (lf 12819095707) (lf 12819095707)) (node (lf 1564849) (lf 9371783753541599313964) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 141303753916466) (lf 8389369941) (lf 8389369941)) (node (lf 3293453) (lf 7231871359099246788634) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40133852274697) (lf 3539273) (lf 1107975676206350372) (lf 40133852274697)) (node (lf 7315234853) (lf 9297861653864642740240) (lf 7315234853) (lf 7315234853)) (node (lf 42336231399437) (lf 9371927876426256826426) (lf 42336231399437) (lf 42336231399437)) (node (lf 16711753897) (lf 9002758780282980319240) (lf 16711753897) (lf 16711753897))) (node (node (lf 9961593105864873598982) (lf 3342715) (lf 135247849947186) (lf 9961593105864873598982)) (node (lf 64325524299813) (lf 7895918118056491204636) (lf 64325524299813) (lf 64325524299813)) (node (lf 120410819158163) (lf 1125988426656464904) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298276040562678857908) (lf 9224110704167666089996) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10330573028833030774792) (lf 783715955963707422) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124077) (lf 7822230222052832739358) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 90170758414372) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609606975708) (lf 9002758783581515202574) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 29140078370853) (lf 837769597188259894) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463857270853) (lf 9371927868729675431980) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826911) (lf 945866983227408458) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 7453367395972985421850) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261243017) (lf 3342675) (lf 7453367402570055188518) (lf 110512261243017)) (node (lf 3154436111) (lf 9371729694952907980816) (lf 3154436111) (lf 3154436111)) (node (lf 121509793800333) (lf 9150548943038434689100) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639378441399271468) (lf 9076680864566774104072) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 9346855575561) (lf 734172510832263184) (lf 9076743947946906239044) (lf 9346855575561)) (node (lf 11437512784544570728498) (lf 9371729701549977747484) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 7852433477) (lf 1098966829160628236) (lf 7852433477) (lf 7852433477)) (node (lf 136905775308983) (lf 1107962482066341900) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120409073885339) (lf 837761900606865448) (lf 120409073885339) (lf 120409073885339)) (node (lf 12684992669) (lf 9298077834343338311710) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694811) (lf 91268122558502) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153061709118423230) (lf 9224254820455253835790) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 8412526040113556504708) (lf 918844286085726280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878649892996) (lf 9298086850338686091310) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 14967038111) (lf 135250735710316) (lf 14967038111) (lf 14967038111)) (node (lf 3440927) (lf 9224317877447106904090) (lf 3440927) (lf 3440927)))) (node (node (node (lf 42334217707533) (lf 3195245) (lf 9076743931454231822374) (lf 42334217707533)) (node (lf 7583703087) (lf 5829873772398985314328) (lf 7583703087) (lf 7583703087)) (node (lf 14966972559) (lf 9372062995410194464846) (lf 14966972559) (lf 14966972559)) (node (lf 13577380161132323012656) (lf 1107960283043577864) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7674638256168252850316) (lf 774708756306296856) (lf 1098989367538319434) (lf 7674638256168252850316)) (node (lf 8120639529) (lf 9371783744745506291740) (lf 8120639529) (lf 8120639529)) (node (lf 12618104422856315822162) (lf 78072707817486) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9445854497302812229816) (lf 76973196804108) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121506572230797) (lf 954857689941966892) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325087) (lf 9372080988917983051816) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855819) (lf 1125991174965772326) (lf 138003407855819) (lf 138003407855819)) (node (lf 3260675) (lf 1098956382189502478) (lf 3260675) (lf 3260675))) (node (node (lf 1384489) (lf 1080977171206242382) (lf 1384489) (lf 1384489)) (node (lf 13490495625) (lf 8855392017465150701620) (lf 13490495625) (lf 13490495625)) (node (lf 1810649) (lf 7453115184498247565320) (lf 1810649) (lf 1810649)) (node (lf 3326251) (lf 747687705479266340) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 13221798021) (lf 3506497) (lf 909817291930681380) (lf 13221798021)) (node (lf 3959808045) (lf 6862873421732043227152) (lf 3959808045) (lf 3959808045)) (node (lf 120410282221707) (lf 8855355991966666555450) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443547845) (lf 7748371176069194350600) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980976582794) (lf 3375481) (lf 111057922768946) (lf 7527046286980976582794)) (node (lf 168229171806259) (lf 9372026936926361485336) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948553) (lf 137449759055994) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028069) (lf 7748326142271943819276) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282224787) (lf 900809546141335580) (lf 1108019656671527022) (lf 12282224787)) (node (lf 8254873627) (lf 6862963501421172195358) (lf 8254873627) (lf 8254873627)) (node (lf 5973385289) (lf 88521021685786) (lf 5973385289) (lf 5973385289)) (node (lf 9298289549712696230074) (lf 7748371179367729233934) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1318945) (lf 819754099167117364) (lf 1318945) (lf 1318945)) (node (lf 1548465) (lf 8855355984270085161004) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 1157536168062566468) (lf 8389369885) (lf 8389369885)) (node (lf 3293455) (lf 747682207921127450) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205143287027277830) (lf 3260747) (lf 1125990074984284196) (lf 9740205143287027277830)) (node (lf 90673421238059478307602444) (lf 7600770206279531741200) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59929625468997) (lf 9298276008120105762874) (lf 59929625468997) (lf 59929625468997)) (node (lf 136354744303784) (lf 909801896485994504) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 113810124972175) (lf 3441021) (lf 137447141654578) (lf 113810124972175)) (node (lf 103366442524836) (lf 9297870667660967264284) (lf 103366442524836) (lf 103366442524836)) (node (lf 981902380739747986) (lf 738678858970333196) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69827109511223) (lf 7748380185467472363532) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50029859676187) (lf 918823944785068062) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074909) (lf 7379535385880762466334) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 1157540563961659428) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 909805195020877838) (lf 2089087) (lf 2089087))) (node (node (lf 160532187643941) (lf 1135007172595253302) (lf 160532187643941) (lf 160532187643941)) (node (lf 178126521466949) (lf 9372080991117006307372) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376087583) (lf 1157559258209747018) (lf 6376087583) (lf 6376087583)) (node (lf 3522841) (lf 9002893898167406329882) (lf 3522841) (lf 3522841)))) (node (node (node (lf 900812294652502148) (lf 3391835) (lf 9002893904764476096550) (lf 900812294652502148)) (node (lf 97318524477583) (lf 7600896307069098344464) (lf 97318524477583) (lf 97318524477583)) (node (lf 990906280989720716) (lf 9150666036628746534988) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826572574799) (lf 909801898902110216) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 26939175837705) (lf 783715955024183312) (lf 1107993268392394820) (lf 26939175837705)) (node (lf 12819292327) (lf 8043591149838238384156) (lf 12819292327) (lf 12819292327)) (node (lf 134704470319301) (lf 725164211931660302) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144050661371822262) (lf 882782500026875916) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 6862900449933387776138) (lf 954855490918711336) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341815) (lf 8043735266125826129950) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439179) (lf 909818392851595302) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056893) (lf 9002920913168100835342) (lf 1056893) (lf 1056893))) (node (node (lf 30239321546759) (lf 1080973872671359048) (lf 30239321546759) (lf 30239321546759)) (node (lf 14362984648) (lf 9372026949020989390894) (lf 14362984648) (lf 14362984648)) (node (lf 778333) (lf 141303619682414) (lf 778333) (lf 778333)) (node (lf 3178789) (lf 1125984577426128922) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1207006484530167821) (lf 3285391) (lf 1107976775717978150) (lf 1207006484530167821)) (node (lf 3288670225) (lf 8043483061248158040088) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 9298239993616737894484) (lf 5436465225) (lf 5436465225)) (node (lf 16577896691) (lf 5682236762817187397644) (lf 16577896691) (lf 16577896691))) (node (node (lf 1728659) (lf 837759151089598488) (lf 1107996566927294538) (lf 1728659)) (node (lf 12416639129) (lf 8855355975473992138780) (lf 12416639129) (lf 12416639129)) (node (lf 14564384979) (lf 1098956383061966862) (lf 14564384979) (lf 14564384979)) (node (lf 68727731871803) (lf 1098955282677874700) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 990895282853224602) (lf 1116987276527599660) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325175) (lf 9297942734051098345516) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675210) (lf 111061479538738) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 9224480000436622770190) (lf 3350935) (lf 3350935))) (node (node (lf 10920724719606218145828) (lf 981901277938794580) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14564270217) (lf 9298140896832749518900) (lf 14564270217) (lf 14564270217)) (node (lf 1777873) (lf 6051171642093026263048) (lf 1777873) (lf 1777873)) (node (lf 3506477) (lf 882795691481907236) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 1204357) (lf 3309875) (lf 1098968476816916516) (lf 1204357)) (node (lf 92919941079177) (lf 981902377450422358) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027399305) (lf 8043618185729653817398) (lf 14027399305) (lf 14027399305)) (node (lf 9445732885817342951584) (lf 639585921125171208) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 86321394720901) (lf 3441009) (lf 9076897053841562697766) (lf 86321394720901)) (node (lf 11879702673) (lf 6641602569237720039448) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 9372062999808240975958) (lf 5436448785) (lf 5436448785)) (node (lf 16846315731) (lf 7453124193896525578252) (lf 16846315731) (lf 16846315731))) (node (node (lf 5704687645) (lf 1080953530968047640) (lf 1126015363751706706) (lf 5704687645)) (node (lf 12416524441) (lf 9298113862040845713436) (lf 12416524441) (lf 12416524441)) (node (lf 16577650899) (lf 747682203089248282) (lf 16577650899) (lf 16577650899)) (node (lf 140204713140467) (lf 6125012664882062114830) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 52228882915343) (lf 837765199141748782) (lf 52228882915343) (lf 52228882915343)) (node (lf 516145) (lf 9371765739143089799212) (lf 516145) (lf 516145)) (node (lf 9224371956382669815962) (lf 17247862834) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3547567) (lf 7748371185964799000602) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1179963994031587335) (lf 3227973) (lf 945846088949710884) (lf 1179963994031587335)) (node (lf 19998916654) (lf 6862891436130552741904) (lf 19998916654) (lf 19998916654)) (node (lf 1053955576194228362) (lf 9371873833230728282170) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 974887) (lf 9224110701968642834440) (lf 974887) (lf 974887))) (node (node (lf 25840603766799) (lf 3506553) (lf 115455969345586) (lf 25840603766799)) (node (lf 33538661834789) (lf 6641539521041959993372) (lf 33538661834789) (lf 33538661834789)) (node (lf 1522266157846528083) (lf 88519813251080) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664461493) (lf 738667308058443788) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117658348617874) (lf 981874339434151964) (lf 117658348617874) (lf 117658348617874)) (node (lf 137451705696443) (lf 9371720695450234617886) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901657) (lf 141297579835418) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366077) (lf 9224110705267177717774) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319071) (lf 954862087988478004) (lf 1319071) (lf 1319071)) (node (lf 2105529) (lf 9371873825534146887724) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 107762944950340) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 909811792090644506) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110510650499205) (lf 3490125) (lf 909818389160411174) (lf 110510650499205)) (node (lf 96768634421388) (lf 6862963493724590800912) (lf 96768634421388) (lf 96768634421388)) (node (lf 100344827939109294114897932) (lf 9372081006510169096264) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 1107960283043086344) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198828687) (lf 3383707) (lf 909834884116725828) (lf 113811198828687)) (node (lf 1098981675520925860) (lf 6862963500321660567580) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327403610195) (lf 1157532865769537548) (lf 64327403610195) (lf 64327403610195)) (node (lf 8523800631) (lf 9224119711366920847372) (lf 8523800631) (lf 8523800631))) (node (node (lf 1270064576834289691) (lf 1080953531370700830) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685107381) (lf 8855274911780210950174) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905995) (lf 1098968479837356068) (lf 52232909905995) (lf 52232909905995)) (node (lf 115457138711704186634616894) (lf 1107963581577969678) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 99517145063557) (lf 954865386523361338) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111478853765) (lf 8855274920576303972398) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523603999) (lf 141301337931858) (lf 8523603999) (lf 8523603999)) (node (lf 3375389) (lf 909811794506760218) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10403045515) (lf 3408225) (lf 909818391576526886) (lf 10403045515)) (node (lf 104465417232526) (lf 9371864802941729341456) (lf 104465417232526) (lf 104465417232526)) (node (lf 12322920488879407095822) (lf 9372081008709192351820) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 7449731119) (lf 9002956938666584981512) (lf 7449731119) (lf 7449731119))) (node (node (lf 79724190736521) (lf 918823943845543952) (lf 9076897070334237114436) (lf 79724190736521)) (node (lf 3825655861) (lf 7379535384781250838556) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269854716114) (lf 1157516373229092878) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643749955258445950812216) (lf 909804097791148044) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8043618172539877081226) (lf 1144006675268616232) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228309023) (lf 9371927861033094037534) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139035) (lf 91266847391777) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105593) (lf 9002956941965119864846) (lf 2105593) (lf 2105593))) (node (node (lf 3691307015) (lf 981896879892283468) (lf 3691307015) (lf 3691307015)) (node (lf 44535120437257) (lf 7896044232040197341236) (lf 44535120437257) (lf 44535120437257)) (node (lf 729121) (lf 1157562559563251828) (lf 729121) (lf 729121)) (node (lf 3211559) (lf 9224470999834437779482) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335443) (lf 3359035) (lf 7748515306650433257508) (lf 1335443)) (node (lf 11342766217) (lf 1144034163059310682) (lf 11342766217) (lf 11342766217)) (node (lf 181424653697099) (lf 9371900852629469298742) (lf 181424653697099) (lf 181424653697099)) (node (lf 1990891) (lf 6125012661583527231496) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049477) (lf 3539313) (lf 945863679390810162) (lf 95118293049477)) (node (lf 16174686381) (lf 8043555118842196099096) (lf 16174686381) (lf 16174686381)) (node (lf 14027448525) (lf 9298276037806919712880) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 9002650696090946486284) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 151738242203676) (lf 734173611149213724) (lf 9224471030620763357266) (lf 151738242203676)) (node (lf 4094124083) (lf 9298140883638609985564) (lf 4094124083) (lf 4094124083)) (node (lf 1827031) (lf 84671052791834) (lf 1827031) (lf 1827031)) (node (lf 139105067032763) (lf 693632415322816526) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86441664369572614550798350) (lf 954858789453594670) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 96718788214909369626001440) (lf 8855274919476792344620) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 134148203626529) (lf 8389369947) (lf 8389369947)) (node (lf 3211529) (lf 9076536759274302636058) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133852209159) (lf 3424585) (lf 9224317882944665042980) (lf 40133852209159)) (node (lf 7315267629) (lf 7895909104260166680592) (lf 7315267629) (lf 7315267629)) (node (lf 44535388921925) (lf 8855419042361449857082) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081609) (lf 7748380183268449107976) (lf 16712081609) (lf 16712081609))) (node (node (lf 43433863667727) (lf 3244411) (lf 1126015363751493682) (lf 43433863667727)) (node (lf 64324987412517) (lf 7526983236581629083676) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410953392339) (lf 141296371875848) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040563618382004) (lf 738667311950757900) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1253401) (lf 1144003926019784732) (lf 1253401) (lf 1253401)) (node (lf 137451705688218) (lf 9297942726354516951070) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564384921) (lf 1157560354500165658) (lf 14564384921) (lf 14564384921)) (node (lf 139105067245789) (lf 7748380186566983991310) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1351843) (lf 1116991674574110772) (lf 1351843) (lf 1351843)) (node (lf 9445588753034933305504) (lf 9371900847131911159852) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 1107993271278157892) (lf 14832738461) (lf 14832738461)) (node (lf 3293461) (lf 1098962979258777626) (lf 3293461) (lf 3293461)))) (node (node (node (lf 92919001391241) (lf 3227987) (lf 1098969576328544294) (lf 92919001391241)) (node (lf 1433647) (lf 8043555114444149587984) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 9150539935839179931724) (lf 112713566560397) (lf 112713566560397)) (node (lf 1639378441600868428) (lf 882780301003620360) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 927837191354318991) (lf 3506559) (lf 945863681135755332) (lf 927837191354318991)) (node (lf 65425170161715) (lf 9297933718055750565916) (lf 65425170161715) (lf 65425170161715)) (node (lf 64327403610181) (lf 141296640294924) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775538391) (lf 76973062111244) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 102814874558611) (lf 783718705078321192) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685058221) (lf 8043681222930297585694) (lf 12685058221) (lf 12685058221)) (node (lf 52232909840411) (lf 1157562554194542628) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578889919) (lf 882783599672721422) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8412526040113757855906) (lf 1116994973108994106) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377182341) (lf 9298077843139431333934) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967070879) (lf 1157562557281550418) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 945840591525789722) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1155085) (lf 3514795) (lf 945847188461338662) (lf 1155085)) (node (lf 3288719405) (lf 9372026932528314974224) (lf 3288719405) (lf 3288719405)) (node (lf 14966972619) (lf 9150666037728258162766) (lf 14966972619) (lf 14966972619)) (node (lf 62129856946257) (lf 1107960283043561480) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114910844559503) (lf 1144003925214478352) (lf 9076743951245441122378) (lf 114910844559503)) (node (lf 3825639449) (lf 8855274910680699322396) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 945844441963970574) (lf 1761367) (lf 1761367)) (node (lf 16712130777) (lf 945832894944395276) (lf 16712130777) (lf 16712130777))) (node (node (lf 6241361947) (lf 900814494413422636) (lf 6241361947) (lf 6241361947)) (node (lf 8523341855) (lf 9371765736944066543656) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356811) (lf 1157559255793827878) (lf 138003676356811) (lf 138003676356811)) (node (lf 3195139) (lf 1098956382189486094) (lf 3195139) (lf 3195139))) (node (node (lf 95668787273890) (lf 1144026466477916236) (lf 95668787273890) (lf 95668787273890)) (node (lf 14027399365) (lf 7822338320538517733428) (lf 14027399365) (lf 14027399365)) (node (lf 1827025) (lf 6124949611188743929864) (lf 1827025) (lf 1827025)) (node (lf 3244331) (lf 7453232293481722200100) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 13221568645) (lf 3408193) (lf 9076680879959936892964) (lf 13221568645)) (node (lf 11879653513) (lf 1144052854756982908) (lf 11879653513) (lf 11879653513)) (node (lf 129206509478091) (lf 9372080996614564446262) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007269) (lf 738665109035188232) (lf 2007269) (lf 2007269))) (node (node (lf 6346382602072256233604) (lf 3342709) (lf 1107993268392067122) (lf 6346382602072256233604)) (node (lf 32439284441139) (lf 7822257240352062128152) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432137) (lf 88521021857818) (lf 14027432137) (lf 14027432137)) (node (lf 1675407238955171892) (lf 6125012663782550487052) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 12282224793) (lf 810737553593761820) (lf 137447141654636) (lf 12282224793)) (node (lf 3959840795) (lf 6862945487022662680606) (lf 3959840795) (lf 3959840795)) (node (lf 5973401673) (lf 1157536165243994138) (lf 5973401673) (lf 5973401673)) (node (lf 9372081034555501134010) (lf 738668407570071566) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 14966579355) (lf 1116988376039227438) (lf 14966579355) (lf 14966579355)) (node (lf 1564833) (lf 8043681230626878980140) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 137447141163041) (lf 6241820701) (lf 6241820701)) (node (lf 3326221) (lf 7453232287984164061210) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40134926016521) (lf 3162443) (lf 1125990074984267812) (lf 40134926016521)) (node (lf 7315365933) (lf 9371648630159615164432) (lf 7315365933) (lf 7315365933)) (node (lf 59929625469003) (lf 9150666026733141884986) (lf 59929625469003) (lf 59929625469003)) (node (lf 136355549839560) (lf 9076545756577952743432) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 96216999387275) (lf 3375485) (lf 137447141638194) (lf 96216999387275)) (node (lf 7852171301) (lf 8043492070646436053020) (lf 7852171301) (lf 7852171301)) (node (lf 133605361377491) (lf 1157503178955145228) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 747674507313201164) (lf 2023543) (lf 2023543))) (node (node (lf 972878685320454280) (lf 810737553727979550) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124061) (lf 8043591150937750011934) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 882795697723179044) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345000124) (lf 9076545759876487626766) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1315079681447624741) (lf 918834390481076278) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1459212463857270853) (lf 9298239971626505338924) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087639) (lf 1157540566511796298) (lf 6376087639) (lf 6376087639)) (node (lf 3424537) (lf 7748515301152875118618) (lf 3424537) (lf 3424537)))) (node (node (node (lf 756688309946753156) (lf 3359063) (lf 7748515307749944885286) (lf 756688309946753156)) (node (lf 7449468967) (lf 7822230214356251344912) (lf 7449468967) (lf 7449468967)) (node (lf 990906280989769924) (lf 9298122895628379537484) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523751535) (lf 9224254817156718952456) (lf 8523751535) (lf 8523751535))) (node (node (lf 26939175854093) (lf 734173610343907344) (lf 9224317900536851087428) (lf 26939175854093)) (node (lf 11437512784544570728486) (lf 6862999529118679597084) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 119311307530437) (lf 1157559254048997388) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310421719) (lf 1125976880844259340) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 102815008776331) (lf 900812295390167080) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091053) (lf 9371864810638310735902) (lf 16980091053) (lf 16980091053)) (node (lf 67626072629275) (lf 141298384650278) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153061708849987774) (lf 7748542316153569624078) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1368103) (lf 927851485340483656) (lf 1368103) (lf 1368103)) (node (lf 1026937276696404100) (lf 9298140893534214635566) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 17114587343) (lf 141303753916524) (lf 17114587343) (lf 17114587343)) (node (lf 3473695) (lf 84669778198554) (lf 3473695) (lf 3473695)))) (node (node (node (lf 42334217805837) (lf 3244397) (lf 9224317884044176670758) (lf 42334217805837)) (node (lf 3288703017) (lf 6346382606463792283672) (lf 3288703017) (lf 3288703017)) (node (lf 999913480378728590) (lf 9372081009808703979598) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 13577380161132188794928) (lf 1125974681821495304) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7674638256168252850312) (lf 783715955561054232) (lf 1107996566927278154) (lf 7674638256168252850312)) (node (lf 8120639513) (lf 8043681221830785957916) (lf 8120639513) (lf 8120639513)) (node (lf 1540295950055702615) (lf 88520216395790) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 2056315) (lf 1098955282677858316) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730843) (lf 963864889196724268) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325179) (lf 7527055302971760164908) (lf 17114325179) (lf 17114325179)) (node (lf 120410684874907) (lf 1157562554328760358) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 1107963581578461198) (lf 3293443) (lf 3293443))) (node (node (lf 26940786663461) (lf 1135020366734786638) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712329) (lf 9150539922645040398388) (lf 1712329) (lf 1712329)) (node (lf 1810641) (lf 7748263089678137262088) (lf 1810641) (lf 1810641)) (node (lf 3375405) (lf 9002758795676143108132) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 882795696314450053) (lf 3522881) (lf 909817292064899108) (lf 882795696314450053)) (node (lf 163831125229612) (lf 5829873768000938803216) (lf 163831125229612) (lf 163831125229612)) (node (lf 129207314800843) (lf 9298077849736501100602) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443547813) (lf 738665112927502344) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980775231620) (lf 3408249) (lf 111058056986674) (lf 7527046286980775231620)) (node (lf 1482805) (lf 9372080980121890029592) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 630578723279699976) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028053) (lf 693631315676971020) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429708435) (lf 918823944650850332) (lf 1126034055449444462) (lf 14429708435)) (node (lf 94905178124558541550665754) (lf 7527046288075924013086) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901717) (lf 141297579819034) (lf 8120901717) (lf 8120901717)) (node (lf 9372076526007534436538) (lf 738668411462385678) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 270367) (lf 837768497676632116) (lf 270367) (lf 270367)) (node (lf 1548449) (lf 9150503889449974857772) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 945863684692525124) (lf 14832853205) (lf 14832853205)) (node (lf 3375377) (lf 9002758790178584969242) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9740205152083120300038) (lf 3293515) (lf 9076897052742051069988) (lf 9740205152083120300038)) (node (lf 97318390243469) (lf 8043492064049366286352) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458639373) (lf 9372062984415078187066) (lf 51132458639373) (lf 51132458639373)) (node (lf 136355549610152) (lf 945830694041829384) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 113811198713999) (lf 3473789) (lf 1108019656671526962) (lf 113811198713999)) (node (lf 1098981675520925860) (lf 9371657643955939688476) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1089988771796639890) (lf 1157515273583230988) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8121147479) (lf 747674511205515276) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738724379) (lf 927831144039825438) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107765) (lf 7527109338470707314718) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278219) (lf 90170758889508) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827243729007) (lf 945833992576712718) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 160532187676709) (lf 1144014371850010678) (lf 160532187676709) (lf 160532187676709)) (node (lf 117111747322053) (lf 6862999539014284247086) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604055) (lf 1157560357721391178) (lf 8523604055) (lf 8523604055)) (node (lf 3244315) (lf 9076680874462378754074) (lf 3244315) (lf 3244315)))) (node (node (node (lf 900812294652559497) (lf 3440987) (lf 9076680881059448520742) (lf 900812294652559497)) (node (lf 105015105872015) (lf 8043618164838932889616) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 9298239989218691383372) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 9076707886164538376200) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82208726765350394861289480) (lf 810737552788455440) (lf 1126007667170312260) (lf 82208726765350394861289480)) (node (lf 135802505322663) (lf 9371756723147742019612) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 693632416597884942) (lf 134704738771141) (lf 134704738771141)) (node (lf 1117028513516011702) (lf 882782500161093644) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 8043492070650799079562) (lf 981877088682983464) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228341807) (lf 8043744273325080887326) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139091) (lf 1157536166049300518) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056889) (lf 9076707889463073259534) (lf 1056889) (lf 1056889))) (node (node (lf 3691323431) (lf 1135017068199903304) (lf 3691323431) (lf 3691323431)) (node (lf 1687752) (lf 9372062977818008420398) (lf 1687752) (lf 1687752)) (node (lf 778329) (lf 141303753916526) (lf 778329) (lf 778329)) (node (lf 3227941) (lf 1098962979259269146) (lf 3227941) (lf 3227941)))) (node (node (node (lf 95117487743115) (lf 3309935) (lf 1125991174495895590) (lf 95117487743115)) (node (lf 7583703081) (lf 6641539518842936737816) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 9372026969911710318676) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 6051171644292049518604) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161240211) (lf 900809545872900120) (lf 1126010965705211978) (lf 14161240211)) (node (lf 16711622839) (lf 9298077833243826683932) (lf 16711622839) (lf 16711622839)) (node (lf 16577667287) (lf 1157559254183215118) (lf 16577667287) (lf 16577667287)) (node (lf 69827243499579) (lf 1107962482066833420) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8117414157133615939724) (lf 1135001675037114412) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819226783) (lf 9371729710346070769708) (lf 12819226783) (lf 12819226783)) (node (lf 8191345281055680184474) (lf 141300800766002) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3416479) (lf 6125057707475405668378) (lf 3416479) (lf 3416479))) (node (node (lf 10920724719606218145800) (lf 1080980469741125716) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1646729) (lf 9371927873127721943092) (lf 1646729) (lf 1646729)) (node (lf 2105561) (lf 639585917232857096) (lf 2105561) (lf 2105561)) (node (lf 3359023) (lf 909817289648783396) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 1335429) (lf 3326259) (lf 1107975676205875236) (lf 1335429)) (node (lf 11342766245) (lf 1135024764781297750) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 9297996782744185028662) (lf 1663051) (lf 1663051)) (node (lf 1925349) (lf 639585921259388936) (lf 1925349) (lf 1925349))) (node (node (lf 95118293082253) (lf 3457393) (lf 9224471006431507546150) (lf 95118293082253)) (node (lf 16174686383) (lf 6862963498122637312024) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 9298239996915272777818) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 7748272099076415275020) (lf 2007157) (lf 2007157))) (node (node (lf 151736094523416) (lf 1116982327987077144) (lf 1098993765584846930) (lf 151736094523416)) (node (lf 16711622825) (lf 9371900838335818137628) (lf 16711622825) (lf 16711622825)) (node (lf 1761491) (lf 747686059164614682) (lf 1761491) (lf 1761491)) (node (lf 140204713140459) (lf 693632411296284686) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 52231030431771) (lf 900815593925050414) (lf 52231030431771) (lf 52231030431771)) (node (lf 499769) (lf 7379535393577343860780) (lf 499769) (lf 499769)) (node (lf 1810525) (lf 7382384673) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 738675008532152346) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3260741) (lf 945846089083928612) (lf 1122313)) (node (lf 1417261) (lf 7526974222785304559632) (lf 1417261) (lf 1417261)) (node (lf 1053962173263995018) (lf 8043735281518988918842) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16175112393) (lf 747672308289945608) (lf 16175112393) (lf 16175112393))) (node (node (lf 43432789811215) (lf 3539321) (lf 115456103563314) (lf 43432789811215)) (node (lf 4094074931) (lf 6715326497336932417564) (lf 4094074931) (lf 4094074931)) (node (lf 185823237144659) (lf 74775448141832) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664330421) (lf 7231862344203410636812) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117659959230610) (lf 1080953531236483100) (lf 117659959230610) (lf 117659959230610)) (node (lf 1126004373065261210) (lf 6862972508620426952734) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384981) (lf 1098966830100152346) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658288700) (lf 747675606824828942) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319069) (lf 963869287243235380) (lf 1319069) (lf 1319069)) (node (lf 1450145) (lf 8855392013067104190508) (lf 1450145) (lf 1450145)) (node (lf 16980353237) (lf 141300398407748) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 945840589646479386) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92919001325701) (lf 3359055) (lf 945847186716246054) (lf 92919001325701)) (node (lf 103365905588364) (lf 7527046280379342618640) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912724082885) (lf 8855365009061525962828) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930605) (lf 1125974681821003784) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 783713206245908618) (lf 3408255) (lf 909834884250943556) (lf 783713206245908618)) (node (lf 1499191) (lf 7527046286976412385308) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 909815644810723340) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975031351) (lf 882782497342373900) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 87421711769747) (lf 1134996726899245086) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107373) (lf 9150422816960100646942) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195859) (lf 1157559255659610148) (lf 67626341195859) (lf 67626341195859)) (node (lf 115457138711704186097745982) (lf 7453367389375915655182) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 99517413499013) (lf 963872585778118714) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 9297996778346138517550) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070935) (lf 1157559258746617938) (lf 14967070935) (lf 14967070935)) (node (lf 3391773) (lf 9076707896060143026202) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13624270987) (lf 3440993) (lf 9002920926362240368678) (lf 13624270987)) (node (lf 855780697969049742) (lf 8043708236831480463376) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448523) (lf 8855392031758801862734) (lf 14027448523) (lf 14027448523)) (node (lf 69826438094895) (lf 9224317867551502254088) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 97316511015053) (lf 927831143100301328) (lf 9224480030123436720196) (lf 97316511015053)) (node (lf 3825655833) (lf 7527109337371195686940) (lf 3825655833) (lf 3825655833)) (node (lf 1098997070630109380) (lf 88520215904270) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13872528070710259286072) (lf 909804097925365772) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1286173) (lf 783720904101576748) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 9298239963929923944478) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066955) (lf 91270270533670) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105585) (lf 9076743918260092289038) (lf 2105585) (lf 2105585))) (node (node (lf 10846928735012546469894) (lf 1080976071694614604) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 48933166948361) (lf 8043618184630142189620) (lf 48933166948361) (lf 48933166948361)) (node (lf 106390194915959185433296928) (lf 1126035157578367094) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424553) (lf 9224480007033692536858) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 89070240874628) (lf 3391803) (lf 882795694166409252) (lf 89070240874628)) (node (lf 11879653541) (lf 1135039058432458864) (lf 11879653541) (lf 11879653541)) (node (lf 181425459003467) (lf 9371909859828724056118) (lf 181425459003467) (lf 181425459003467)) (node (lf 1925283) (lf 7748326140072920563720) (lf 1925283) (lf 1925283))) (node (node (lf 112710479093893) (lf 3178869) (lf 107759387836466) (lf 112710479093893)) (node (lf 11879653521) (lf 7822230218754297856024) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 9372063014101892137072) (lf 14027448521) (lf 14027448521)) (node (lf 68727329169461) (lf 9076437672385918910476) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671562899) (lf 756694358065217564) (lf 9224480037820018114642) (lf 10671562899)) (node (lf 4228341811) (lf 9371927859933582409756) (lf 4228341811) (lf 4228341811)) (node (lf 16577716439) (lf 141297579343898) (lf 16577716439) (lf 16577716439)) (node (lf 138005018534075) (lf 9002704740385986658318) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 10551960982613844549646) (lf 963865988708352046) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1564861) (lf 9150422824656682041388) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 134151224066098) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 9224110711864247484442) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40134925950983) (lf 3457353) (lf 90167336337444) (lf 40134925950983)) (node (lf 4094009381) (lf 8043483056850111528976) (lf 4094009381) (lf 4094009381)) (node (lf 51132458688581) (lf 9150566947541339553850) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712081577) (lf 747672312182259720) (lf 16712081577) (lf 16712081577))) (node (node (lf 9961593097067841052678) (lf 3277179) (lf 7382859826) (lf 9961593097067841052678)) (node (lf 7852171315) (lf 7600770212876601507868) (lf 7852171315) (lf 7852171315)) (node (lf 133605092925651) (lf 1098966828892192776) (lf 133605092925651) (lf 133605092925651)) (node (lf 9150688575524852891828) (lf 738667312084975628) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 5972893705) (lf 756694358199435294) (lf 5972893705) (lf 5972893705)) (node (lf 1548349) (lf 9371729702649489375262) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 1125988427864424474) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245757) (lf 747675610717143054) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1368227) (lf 1135006073083625524) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 8855419034664868462636) (lf 1613893) (lf 1613893)) (node (lf 16980353181) (lf 1157560357318737988) (lf 16980353181) (lf 16980353181)) (node (lf 3326229) (lf 1107970178647736346) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110511187435657) (lf 3277139) (lf 1107976775717503014) (lf 110511187435657)) (node (lf 3288719399) (lf 9297933711458680799248) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849485) (lf 9298113888429124780108) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639378441600868396) (lf 882780301137838088) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 927837191354310794) (lf 3539327) (lf 945863681269973060) (lf 927837191354310794)) (node (lf 65424633258023) (lf 9371720694350722990108) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385285) (lf 88520082178060) (lf 5973385285) (lf 5973385285)) (node (lf 140204444672215) (lf 76973196328972) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120407060603027) (lf 810740302842593320) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685058205) (lf 8043699237328807100446) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694859) (lf 91262820859937) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153061709118619870) (lf 9002893891570336563214) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 8412490009117514285188) (lf 1135009371618508858) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276964864197) (lf 9371864819434403758126) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14967038159) (lf 17247879276) (lf 14967038159) (lf 14967038159)) (node (lf 3359007) (lf 9002956948562189631514) (lf 3359007) (lf 3359007)))) (node (node (node (lf 24740957921293) (lf 3539297) (lf 945847188595556390) (lf 24740957921293)) (node (lf 3288719401) (lf 9372062961325334003728) (lf 3288719401) (lf 3288719401)) (node (lf 13893197967) (lf 9298239990318203011150) (lf 13893197967) (lf 13893197967)) (node (lf 62129856946225) (lf 1125974681821478920) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114908697043081) (lf 734172511369134104) (lf 9224317903835385970762) (lf 114908697043081)) (node (lf 8120639541) (lf 9150422815860589019164) (lf 8120639541) (lf 8120639541)) (node (lf 65426915254355) (lf 945833995731091470) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712114393) (lf 9002956940865608237068) (lf 16712114393) (lf 16712114393))) (node (node (lf 85837127663781805736280076) (lf 918828892922937388) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325111) (lf 8043618178033072422952) (lf 12819325111) (lf 12819325111)) (node (lf 122610245001371) (lf 1157560355305472038) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 1107963581578444814) (lf 3227907) (lf 3227907))) (node (node (lf 100066833784994) (lf 963883580894396494) (lf 100066833784994) (lf 100066833784994)) (node (lf 14564270277) (lf 8855355988668131672116) (lf 14564270277) (lf 14564270277)) (node (lf 2105567) (lf 630578717978099720) (lf 2105567) (lf 2105567)) (node (lf 3260715) (lf 7748380198661611896868) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 11074117765) (lf 3440961) (lf 9224254832549881741348) (lf 11074117765)) (node (lf 12416524425) (lf 5756068777307456864272) (lf 12416524425) (lf 12416524425)) (node (lf 113813212455051) (lf 8043681238323460374586) (lf 113813212455051) (lf 113813212455051)) (node (lf 1876165) (lf 7231862342004387381256) (lf 1876165) (lf 1876165))) (node (node (lf 7526974222789667537028) (lf 3211639) (lf 1126007667169984562) (lf 7526974222789667537028)) (node (lf 168228903354419) (lf 8043618169236979400728) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948557) (lf 17247862817) (lf 16174948557) (lf 16174948557)) (node (lf 136905641320629) (lf 693631311784656908) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429708441) (lf 819744752848519196) (lf 1108019656671527020) (lf 14429708441)) (node (lf 8254873651) (lf 8043537107742221467678) (lf 8254873651) (lf 8254873651)) (node (lf 8120901719) (lf 945844442769276954) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034555501002938) (lf 7231862345302922264590) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 12819095695) (lf 1135002774548742190) (lf 12819095695) (lf 12819095695)) (node (lf 2105535) (lf 7600977387255553949740) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 141304022384690) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 7748380193164053757978) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40134926082057) (lf 3195211) (lf 1098968476817408036) (lf 40134926082057)) (node (lf 7315234829) (lf 6862900443329807499280) (lf 7315234829) (lf 7315234829)) (node (lf 59928551710733) (lf 9298239979323086733370) (lf 59928551710733) (lf 59928551710733)) (node (lf 136355549839528) (lf 9224119709167897591816) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 113809185431691) (lf 3391869) (lf 134148204118066) (lf 113809185431691)) (node (lf 134702591025317) (lf 8855148809891132719132) (lf 134702591025317) (lf 134702591025317)) (node (lf 133605361344659) (lf 725164211797442572) (lf 133605361344659) (lf 133605361344659)) (node (lf 8523817079) (lf 7231871351402665394188) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 837759151492251678) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 8043600158137004769310) (lf 8389107771) (lf 8389107771)) (node (lf 14564270233) (lf 1157532867380150308) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606779068) (lf 9224119712466432475150) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1315079681447624741) (lf 927841589735833654) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 178125984563269) (lf 9372026947921477763116) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376087631) (lf 141300801044554) (lf 6376087631) (lf 6376087631)) (node (lf 3473689) (lf 882790196608270362) (lf 3473689) (lf 3473689)))) (node (node (node (lf 900803498022609028) (lf 3424599) (lf 882796793678037030) (lf 900803498022609028)) (node (lf 7449468943) (lf 9371765723749927010320) (lf 7449468943) (lf 7449468943)) (node (lf 8117504253868195217548) (lf 8855419052257054507084) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211023) (lf 7748542312855034740744) (lf 7584211023) (lf 7584211023))) (node (node (lf 44531361898509) (lf 756694357259911184) (lf 107759522381892) (lf 44531361898509)) (node (lf 12416639143) (lf 7379508363183486566428) (lf 12416639143) (lf 12416639143)) (node (lf 121510330785989) (lf 1157560353560641548) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204310192311) (lf 7453367388276404027404) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120407194820747) (lf 918826693899681832) (lf 120407194820747) (lf 120407194820747)) (node (lf 16980091037) (lf 8855364983772758523934) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357961242) (lf 882796797234806822) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105473) (lf 909805197302775822) (lf 2105473) (lf 2105473))) (node (node (lf 30239724216359) (lf 954873083104755784) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026937276964839556) (lf 9371927869829187059758) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 14966972575) (lf 137449758998636) (lf 14966972575) (lf 14966972575)) (node (lf 3490079) (lf 1098962979259252762) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1206988891270283277) (lf 3309933) (lf 91266847965222) (lf 1206988891270283277)) (node (lf 3288702993) (lf 6641530511643681980440) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 9298140914424935563348) (lf 1712209) (lf 1712209)) (node (lf 16174948529) (lf 9076897037348888281096) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674638256168252833928) (lf 810737553325326360) (lf 1126010965705195594) (lf 7674638256168252833928)) (node (lf 12416639157) (lf 7822338307344378200092) (lf 12416639157) (lf 12416639157)) (node (lf 14564384979) (lf 141296774529038) (lf 14564384979) (lf 14564384979)) (node (lf 69827377979483) (lf 1107962482066817036) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 121508719730829) (lf 981879287706239020) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819292335) (lf 7600842279266732589100) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855771) (lf 107762944606258) (lf 138003407855771) (lf 138003407855771)) (node (lf 3318163) (lf 1125977980356378638) (lf 3318163) (lf 3318163))) (node (node (lf 31338833174565) (lf 1144027565989544014) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027399305) (lf 9298113875234985246772) (lf 14027399305) (lf 14027399305)) (node (lf 2105565) (lf 630578721870413832) (lf 2105565) (lf 2105565)) (node (lf 3391789) (lf 9076545771971115532324) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1006706695) (lf 3547567) (lf 9002920925262728740900) (lf 1006706695)) (node (lf 163831125229612) (lf 6346382602065745772560) (lf 163831125229612) (lf 163831125229612)) (node (lf 120410416439435) (lf 8043708259921224646714) (lf 120410416439435) (lf 120410416439435)) (node (lf 15369543845) (lf 738665113061720072) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980976582788) (lf 3424633) (lf 1098989367538040882) (lf 7527046286980976582788)) (node (lf 31339638579237) (lf 6198817663272125448220) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948497) (lf 1157502079175065608) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028021) (lf 693631315811188748) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429905043) (lf 927831143905607708) (lf 1126035154961088622) (lf 14429905043)) (node (lf 138001394393243) (lf 8043555122140730982430) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385241) (lf 84669777584154) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 738668411596603406) (lf 2072701) (lf 2072701))) (node (node (lf 270365) (lf 900818892459933748) (lf 270365) (lf 270365)) (node (lf 2105533) (lf 9298077842039919706156) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 1157540566109143108) (lf 14832853197) (lf 14832853197)) (node (lf 3408145) (lf 9076545766473557393434) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9740205152083657170950) (lf 3342667) (lf 9224471005331995918372) (lf 9740205152083657170950)) (node (lf 103915460010125) (lf 9297870661063897497616) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 9372080998813587701818) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664285675688) (lf 74774038855688) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 96217938911371) (lf 3506557) (lf 1126034055449444402) (lf 96217938911371)) (node (lf 134153036562613) (lf 6862945485923151052828) (lf 134153036562613) (lf 134153036562613)) (node (lf 1089990970819895442) (lf 1157516373094875148) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 8121147447) (lf 747674511339733004) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738740763) (lf 954852741804097566) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094009373) (lf 7822257243650597011486) (lf 4094009373) (lf 4094009373)) (node (lf 67626206978131) (lf 141298250907684) (lf 67626206978131) (lf 67626206978131)) (node (lf 69827243663455) (lf 78072573739022) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 99517413531813) (lf 900822190994817082) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840344261) (lf 7822230230848925761582) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054815) (lf 1157562556744679498) (lf 6376054815) (lf 6376054815)) (node (lf 3277083) (lf 9224254827052323602458) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9597722763) (lf 3539291) (lf 9224254833649393369126) (lf 9597722763)) (node (lf 855780697969049742) (lf 9297996761853464100880) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197556239) (lf 9372026965513663807564) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856700463) (lf 9224281838754483224584) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 82209907429036952849072140) (lf 819744752043212816) (lf 1098986069003452484) (lf 82209907429036952849072140)) (node (lf 16577388711) (lf 6863008536317934354460) (lf 16577388711) (lf 16577388711)) (node (lf 134705007206597) (lf 1157509776159227918) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144050661371592886) (lf 9002893890470824935436) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8043618172539944263826) (lf 1080956280485314600) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 4228341791) (lf 8855419026968287068190) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439131) (lf 945847192018108454) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056881) (lf 9224281842053018107918) (lf 1056881) (lf 1056881))) (node (node (lf 2751782919) (lf 1144024267454660680) (lf 2751782919) (lf 2751782919)) (node (lf 1753288) (lf 9372080992216517935150) (lf 1753288) (lf 1753288)) (node (lf 778321) (lf 137449758998638) (lf 778321) (lf 778321)) (node (lf 3260709) (lf 1107970178648227866) (lf 3260709) (lf 3260709)))) (node (node (node (lf 112709673787531) (lf 3342703) (lf 1098969576329035814) (lf 112709673787531)) (node (lf 7583703057) (lf 6862900447727854010392) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 9372081013107238862932) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 6124958620587021942796) (lf 16443662547) (lf 16443662547))) (node (node (lf 3557007385) (lf 918823944382414872) (lf 115456103776338) (lf 3557007385)) (node (lf 12416622761) (lf 9371864809538799108124) (lf 12416622761) (lf 12416622761)) (node (lf 1777879) (lf 1107974028549603342) (lf 1777879) (lf 1777879)) (node (lf 1702429936701104186) (lf 1125976880844750860) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 990895282853224588) (lf 1144008874291871788) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325167) (lf 7822230229749414133804) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675162) (lf 115459526115378) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3449251) (lf 738675004639838234) (lf 3449251) (lf 3449251))) (node (node (lf 10920724719606218129416) (lf 1117009266760155220) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027399365) (lf 9298239976024551850036) (lf 14027399365) (lf 14027399365)) (node (lf 1777825) (lf 7231763262812585050120) (lf 1777825) (lf 1777825)) (node (lf 3162419) (lf 945846087204618276) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p39818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c036808b0126295c57181a304fe166c1a1924d0f3e1df43e3816f24a2138c28b8525181e2a4c258919124a949763b08765182617f41d583a505ea497492fc1351525495e3b087651826303428e8763182a1a243b38c11195619146058647170a1d5c1d4839f0dd2227c3bf87a124ae48fc6588a570c2a09fc359924d2466092a92bc7610eca304c606851d0ec6305434487570dd2227c3bf87a10ece304465586451816191c5c286010bee495c926840308b54936036808b14ae068c9264cab87fa32aa92ec2f305ea2db40298a92a4b71ba492cc68709d5495e13e827f16da014452b52558bfa0eac1d28134a4a71d843b38c110ec630541de8c0b0c8a100c6555251826e1d843b28c130ece30443b18c150eae18042fe85f707560e7c275817b0d0e2b8c374924502d2227c32386450efe2e1460587a108b6022c52b924f84fe493624580e2a49709fc2458674a4930cf4395524795c6024c0bf52458686166c374872b24872274920c8b9116d48fe30083ab0752022c07b523da4720eea91dc7650ece18da91cc82b0fc606f291bc7e110532184414523581420992025c04b001d48ce0df8636a46304f437d8d30a45f379418b8d90a45b1a2c915d22b1a8d45a66f186211bb534a666682311a7d33562fb83ab073e05fa5e0cbc11a5233543b085f7073e0eac0be816915c52f063b089bd0bee0eac1d2839f02fe2b8c5e0800f22d2351c1628be124570aac6c851698ec217f41d583a522d2004c606813502022a4a5e0ccd50ec226f430083ab07520e7c5e0806501e648ac0f78a57040a01bc1208b84978335b43b083a9072e019467e825f04a62f02915ccfd0ec218041d583a9196203d40698a56a4530e7c1cb87ed064d489e18b9174a44b01940b252238956213e000884f10f61dca910c19102b9487e899884ca43b10cc11880d3148d1e2e454878aa437141c1f0521981fa01940075217856a06f290ac54f0951484e3b085d50c0905561b981550331484614481bf0431483e3ae85170b6a179a906d1e1102d482e1cb85ef033105460d3817a829b05440a6800ea41318640e7520780c202628ffc5e723fe219a901c5e724061d12902c5e72356480e8ed8862a3e3069c2d191f0a4030e3440b91ff8efe227c37348c39186231445a51fd834e0d241b783aca3df47bc2be512587420e4489251fb8c3207428fcc281048d47de030800ea3e3172430241618a5e13920afc1610012057a662c5c923ea47c2661ccc3198a0eb28fac59d0b3e0f5a8f9c815071947c624783ef0c0947be25d84bd0d0a16028eed1dd071947b60d681af043147ae33d86daa3d3018404a51e78d021b628f2c3170535478e3c2886ea3c31dfc44f486b8f0621ac2f347fb8b2e192c11d84450ff621164368844a3bf0e348d591dd9026476e46288c283e306bc0f851d9a05a154481151d7909a1ef644c87bca3ab34dc69a83aca3a7185c1ea51d185120d340df8cbb997a32ec1d651cf85120d340df82409a97352c6a683aca39b1a0430951cb837e0d3415e51c9869a0a241d651c78c3e11528e2c7cd071a1e0c40d51c384ae412a8e0c4150c2546fe43d87eea37b4084310901ca37710ac20651b9881a45668ac8222a36f103c8dac839109946ce43088b0a363188c76751af91321e623a4c7590b7a1d22406c8c5101946b63b38497051a19e28d5c7590e9146a645c87c6a34f1d7c33991a5871a221c4448818a3471d6c3af864ea34322e4441519f909a22b644c88aca33b179c42c88c510c5466e30e861290ab231442a485191022314423477790a21a543bb889290e322a4438519984421fac3b588710ca5465e3b588710c9946563b18b7b17992f3e3b387630ec22f7c5ed8645179d464e1d4839704c1464630085f7001e00548c7c01108b546361d4839f00360064125514d8d0645328afd15f0821462e8b782248edf1dbc000518984a608928bbc05f22d91dee3bd87f2a2df1fc43bac0010eee1dd28aac41122b208923cbc8ab0f2d451e283812a9073226441c47ed8ec61d848aa914722ee1c4a3b8c7ed03721dc43ee47e38ef61f8a8a3d14722dd461e00c844d07ad46163ed87eaa307453c4255141800245040de47a991521ea28c0c169028545fe345868922fb0a648b984a8a2f72184428517990f6213a8a3d14722ef1a04895515387e218d28a3d1530a7645543b287630ec21c541859177058e451a8bbd12b0eca1d8436c84ed22ea188c6e2517589560a6c8b9c85110c220128b8cde3098e36ba8a9c68522a545be3118d8aa2db0064007516b82d204328b4c5fd0bee006c27551678ffe1f6e45487daa2cb0ab414c478f91521e3a8b1c87b10054586207915f800220e48aec8990edd452602f80ca96f71d9c3b1914916f5456e8a883b6a2b31fc48abc861107945563b187610bee17bc3068641226e1c5c2be9153a29a44aa8a8c835229f22a4410514d8eca1d8428286d8a2970ef422a51498ece1d8c324864b17b12dee5bd864516f1451e36d912aa28b06ec8a1c00122831f6c4548768a27f08e421b913d82d201ea89dc2331a8544e602f800ea26f0e7c1cb8322a26b1fc4112513391321fb2898cd251b7215446e2512f8c1a44b628384c0a25718943118ddca25319243258c868fcb22ac3f2512784aa08926b0cdc504aa3582892c1af04bd448e243827d0ce5) (ReplayFast.packedGroup 6 0x1d8c632876718be0e7c1258ba10393191c69441c385562fc20c4c76113da1dfc00b81892412070c0c487650ece07220e1c76103121dfc00b89ed23f506263bf806d03621d843b2876318ca1d9c62f87570312310424387f71742070c31a4a658eca1d8c2fe85f70d561ab433f84e28fef09e43238341047619d48d087f683131dfc03681b10ec21d8c632876718be0624013805114ca068c13f848b01c61e7c3be87f715322fc40df8ba10c8e0d0411d4a998ec206240298c09153106263b0876518c61d8c63283a5073e0624343868b057e2fc23fac60107560ea404f809d00be03d20c4c77f002e1d8430085fd07560ea41d28c0b14ca03d402f818915fe02740df8bf101fe2b8a0c4c60107520eac07a80a10efe01b40d887610ec631943b38c5f0eae17dc1cf8087174209e43238341192e08ec3fa87f90f0e1e043e788bd02f61cac09b85db031206445aa4c0b8efe005c2fb83ab073e034460581bf013e0264606c06102f5302e3b085fd07560e945f88ae318131d843bf801713da17dc1d5839f01fe2bfc5f0c17b178301849234b858c020eac1d4805101ed1dfe3b086190eca1d9c2fb83ab073e05fc57f877f0c6d2b8e09a8a988eff1d845718bf10ec631943b38c5f0c020eac1d481bf038a084c5d080f70efe29925b6c6190ece1d94103863696732ce46b14ae38eca1d8463182ef0ec6319419e829d0c321d9c62f860107560ea41d2839715c61aac33d86370426081c07b82e114ca0e240d1827f09161afc6c98d6f0c460b2c8d34ae38ec21d8c632876518c61a2c5714b3985c20b3c1c44ae38c321d9c3b28637040e35b43118dda8393072431b4add876e48dc0dc48878f02221a52bc3a9073e295c0e38a938022092a52bc3a9073e003c44281bf00b201f4123488587520e7c121477f82ce089c323806f013e33323b5c7670eca18dc02986348d6703f400746ad8d661824356463f8206040456e43898ece1d943b187610eae17f42fb8c151822304c1c48c09090e14843b58b390c7e2e1413c86470cea22143bf882d14ae2b8c1f54a57978201b43b08b6d15260e24604860107560ea4013803301ee295a5e0c7610ece30441c48c09090e1d946098763182a18fc5c286470eae09e433a88830efa1fdc59c8dd10d162f841a083a5073e08ec417c1b1058918fe3b08b390eca304c1c48763182a0e941cf882f0d162f8416287670eca07240df863e95c70ebc27547e98f0a1fa2417c7610eca304c5b68a9305ea2ce43b38c110712302429084870ec630543ab86010bee374437486451146302c3c0882f17820fac57183af08b52f063b08b6d15260e246048027006648fc52b4b6d8ec21d9c6088763182a2ce46068dd10c8a302c5b6876b137a17f42fb84eb09ca463407d800f01062f02606cb390ec21d946098763182a0e941cf868b057e2f825b6cb390ed61d843b38c110eca304c3b18c15137a17f42fb83ab074a0e7c5c286471ba21a2c5f084eb058a04d430b80150426073a59cc7670eca0e246074ae380da1d843b38c110eca304c1c48c090a42121c3ab82f50dd2227c3bf8b3903421e84571808714ae09fc0714b3980da1d843b38c110eca304c1c48c090a421d8c60a8757248a2ce43228a570116302a3b5c7610eca304c1c48763182a3034344876b23a6001400c925517811dae3b18761182a1d946098c0d0d121d9c6088389181218042fb83a5073e1dac605845b00da49546e88647170a022c0498a5715c6493417982ef23222db292ac7670eca303e30a86348ed719141d88da287131d843b28c130ece30443b18c150ed6302c3228389181a1a246e888211b461854354867f09923702410c7650ec60e941cf861b0d660f5c00d82ba871320841d787610ece30443b58c0b09061d8c60a86450b2e1d946098757074a0e7c607806d088a2104421877d0f02220c45e8675071209e413e872b170a2db4343868b23232f840df82c4981f1d843b58c0b181e009c30083ab075203dc8c88a569043303c01385fd0bee0eac1d2813509c603ec28381268ed71d9c3b285fd0bee20843b583bd0c6e1854275476b8ec21d9c608882116da303c0138763182a17f41d583a50ed6191c5c2923f14ae00c492f476b8ec61d8460a876518263034344842b1ba218543b5524781f2003a410d24724aa3744215862b24ae1dae1f187650ec61acc14e8d85052e1ffc3b58821076e0fc46d15257a48e18ac92a8dd10ec226f430085fd0bee0ef422a84e30cfe184c20a921aa4ab1d843b28c130ec630542fe85f70d0e1a246069253877a13aa928c063001d491e60780270ec21d9c6088763182a18042fe85f70c8e49745c2923f14ae491c22d806d01262b8c9268c0d24a2496459c5251981e009c3b08765182617f41d583a50a4a497a59cc7630ec230541a1859b0ece3044245827f03461d94609875707562ce2926c7630ec230541a1859b0ece3044245827f03461d94609875707561a2428e8b398dd2227444f877d0efe1f1c3d0886702de037c2f38137030a02849058b38a48f1d843b38c110ec630543238b85181e009c2fe85f707560e941cf83bd181a04d45498101248d46463b0876718221d8c60a8645199a01c466a8ae2995701a40074c0f8ec21d94609876718221d8c60a89bd0c0217f42fb8cab0c8e19145c28c0b24ba495c929845508b6)) (q (ReplayFast.packedGroup 6 0x3c03f82bf0d0e1b9205fc7610eca1d9c64785170ec632442cd819f00fa1d5c05f8b690b7e179c242877f07e631c205fc7670ec217bc1d5811507120d6c1b18c3917b602fc0aa410f87560e942fe8135004e1d843b28767191e145c432879f0ec632442cd819f14221d5c0298047188612242f3920f01c216fc64480a116d2043c0ab920a81b31d843b388150ec632441a1819f0eca323c3ab811702322da41c482e906ca0e343b08767011a30043b285fd07560e9409a80d9022229b4026863c822301f43b3876104f609dc5b891cf176d03663b38761009e014c536827b16e1023640a87d10ec61d843b38c910686067c03e8765191e1d5c30083ab07520bbc07f8a9b011a177428b8c83022e04645b4838906ca0e340c780a101e629b406c87670ec20e1406a818f022e2da206cc7610ece1d94647808d0a42310c28b8c830bba03fc54d82ef102a1f443b18c910686067c03e8757022e04645b4838906ca0e340c7827b01b22dc40298c9e811b1d843b38765191e0bbc3b18c910d1622743ab86e880ff1d843b28767191e044c0888c830d820e2203ec7610ece1e0c54d807d1802498c04687610ece01fc5b487831536068450885f707560e7c0bd813700c20534620800f187222d40a7835f0f0e32243e785bb031531063b187610ece32443b28c8f00fa3004345833d011a28443ab8061029a003c61c814f1912163437d872680fb01f444dc3a5073e2db415d47b58eca1d848f5463f8eca1d8c26d867f0d5112be1c68133102e047645087b4811b1d843b3878315360e941cf80170032023430a811b85762992046c7610ece17f42fb83a5073e499a03fc8090ece1d84508876319221d9464783a5073e01fc08d800f002e006415d8c010d1648ac30a8a6480ff1d843b3878315361d9403f86db0cf61a0c3b087670bfa17dc1d2839f057e1394680407f871220243b087670f062a6c50885f707560e941cf807f001e005c15d8c01011a4992047c817071902363b387610eca323c4048a1100fe003c31f86c119060e7c1d280170576300400c878315361d8c64885fd0bee03fc0818b1118fa023404781490296138c25781891872322438b81c30df60a5485a407f8ec21d943b38c8f00fe1b0408e8c8290130eac02f8c4080ff03e403f41478bee0eac1cf814702f518fe6c987670ec20e941cf8017057635241558c0080ff01f40ea87610eca1d9c647878315360bd4292876319221d5c2fb83ab073e0e5c31f817b0d0e2c44372859b0686226c44e87870efa202445b82d50e4e0d6c92f407d8ece1d845088765191e49a403e800f01f201fc5b4811b023a0e2464186df0d8234b46b78d930fda48a46f48319187101fe3b0876724d2284403e800f0f062a6c31f86870eca323c17a85250eae01fc3be889d0dd101fe3b187610ece32441cf9269142201f400780f90bee0eac0bd8b110686166c3c18a9b0c7e1a1c07d81a100da1d5c2f787c7116e05bc393813b0dea15fc644407d8ece1d841d583a9072e017c0308ce504be482c5ed8b69014a29b403f807d0312070c92c8d628c7f1d843b385fd0bee0eac1d2839f01f603e415f84e502f618fc63e526b874a0e7c16252698ec21d9c3c18a9b0eca17f42fb83a9074a0e7c00b80110032086431b861524cf13ac1628d0198fa040c6004ce58ec61d843b38c910bee17bc1cf839700be01840318ce50fda0ca42c08d0118721bec644526582f6498e07f8b10a4bb185c31a52598ece1d841d483970142094c12f8bdaa41b48341c6524d8f6a22843d052458aaa3222606c6190c691e0e3c187670ec21d8c6488765191e1d5c08792450226044407d80f916d22c4464183890dbe145c36082e906ca34b46e58d93027604e48bf8c390dca48a4405c8a705aa1e144054783a49201b43b3876114220eac1cf8397001e017c0308063181a482c5888b69249a49741c48119190616fc92c8782a4c3095c6b547838ec61d843b38c910686166c0cf8757073e0e5c0b787c50f9a1e1c3c187cf117e062c393835f24bf1bd41948c38a4bb1d8c3b0876719220d0c2cd819f0eae17dc2f7836524ba05bc3e287cd0f0e1e0c3e788bf03161c9c2dd86f50b02322292ec7610ece0e7c1cb925982720c8c61c5257918a2022926c7610ece1d8c6488765191e0e941cf86870d160afc60052498bfa0eac1d28011026949162fb83ab073e03e40bd4c0d8bee0eac1cf8c0c98e31d9c3b086010bee0eac1d4839f08ae106c0338069082e3224079817d241631c45368b1116d2029c09d8cdea47f229443687b8a46f09cc33a520980ce003a8fdc68b2491468617786e88f47179c06f88690f031e043d151918f0a217a8c6c8c50f9d055e0ab800e912f22ac44b51738eca1d8c3b0867b0db21b6c35584ed058e0a74631c4a722e60a5a62fc7650ec2304a620c061241530563b28761074a0e5c170867b1827144436c4ba18eca1d8c30586110d55070e3b387630ec2070c5d08c909823153c9134c0f836a302e91b83b8967336146ea83a5072e2ce2604c1ad0c3a07425f8cdaf086236f25d0c6491775070e3b38761038522163b387650c79070e322864b176d06260c487610ece317c3b18c650386191c4428ba0838736140c48d3f0ec2070c5aac3a5073e0aea57fc40307a52b8e1dd8a99a46e06ea3fbc7850f4d1dfe1d481890ec2) (q (ReplayFast.packedGroup 6 0x311431e84870a42011c0218a9d14e20bd413f86e9113e22843d080e300de295c5dd44418ec61d841cf85f7075600440bf8b13033e004c01386870eca324c03e8757075201240228a9d14e20bd4292827f09161ba444f88a10f420206071806f04962eea020c615075617f41d2839f026a020453280410882005c15d44418ec21d8c54e8a15075617f42fb839f178205ec589810118fe138c07d8507001e202409240818ec61d843b28c9307560e942fe8135153a149417a86870eae1ba4452886d0f7206840999255113e2284433889d1172210430085f707520e7c1d7863f0d6602041de8c65088205fc07b8b1314e203fc018807118062dcc8e78156888301f424187630ec228543ab83ab0bee17bc1cf806d178205ec58985990bce1104203857d191615142a68d1881031d8c3b092550d660eac1d285fd026a2a7430a85f7073e31fc1eb8101162605ec0bf808101f21ab2359c3c1078a20820e1c0610d65043e33d807f8c2a184a020c783021e01fc3b086010bee0eac1d4839f02fe03e43fd818902ae121407980f703220104442800e80831d8424280150082070c45bc50702491fee35687fa82af055c0c446ad8eca1d8c1d2839f110a003c1e4801b05761ab2442c3a5073e06b415d8ba0908f005457f41c3838637043b085fd0bee138c6d184c9160e01d45d647fb8c0217dc22d463f8c3618fa3e6c67b22e6130c35447c7917e1e1e43687cc8efb19ec30944b387e6016a087d137021d072630d8612838f071c5878af3027e2af20e3c7c7169604ec619410f8bee0e7c1d5817d00fe1d943b187610c0217bc1d4810f0ff615fc05a867f13a2072430e86ab0d5212cc0078013038e1e1c07b877c8ff7043c2fb839f075605f403f87650ec61d8430085ef075219f438a86070c1e1904354857d08b2091c25684b30efa0f7c007804501ed1e1e30085f708b60f2c31f41c9873e0ea4120807d0ec61d8461f81c91725043e08787630ec219f438b410f8bee0e7c1d5817d0ec218041d483970ff602d4619878701e6482c5308b4b0276337c0528265021d1e1e3b080b5186617dc1cf83ab02fa1fec03f87871a62211c68a854f0f0a3462423c7650ec618042fb846f084610a4303860d07ba1aa440ac3bd08b51e1e05087610ec630fc1a1859b18661a1c03e87570f0a20546e687270aa2152445a8dbf0f0e11bc4238c2508fa118240ac55302d2332a3c2c0fb0cfe44b205ac0b506361e123fdc7630ec22c4c5878af30df602d43c2c3151b2d01fe1d4839f048e01fa20dc7850fb102d669883171a1d01fe20d807f00ce17dc1cf83ab02fa1d84300845903121df40e187fb016e02d4569807d0ec2373c32f8b00883717dc1cf83ab00fe05f430083a9072e03cc3c1806b0efa106c20b8265102a17dc1cf83ab02fa01f43b18761110a2c4c3238ace910b0eac9058601075203cc03e87630ec222143238a7117be31d403780a91969221603e8761174a2df45928bb30cbe04ec692481587520e5c1328601075603cc3b08ccd19e2373c12b8a5315a601bc5be477d8312070c3be47fb9a3a05a466647eda34a19d23e3c13d02722d923cfc31922e91e0e1cf83a9048d043e3b0810f15a51dfe18d8222821f1d8c3b08bdf17ae48c45e4407f8c0217dc1d583a9073e043c03280f302fe01fc0c4877d8ec20ea41cf8ccd048e12162428a3500ea2942242c07100e62b3a03fc0690bee180422c407d8ece1d842fb83ab073e01f403f817f16210e261f9805682af070c66641559a2a10dc65c40bf873e0e5c192408d8686166c39392430dc901fe046807d0ece1d841d483a5073e0e5c1258bb700fe02fc1198cba817f01fc3b0876700fa0e7c1d4808d049608dc5db407f8ec21d9c046807f0efa22dc3b18c910686166c3b28c8f0eae47ec3958c010d0e49aa046c0bf011a004c3b0876700fa284430085f707520e7c0aa845b077a187c63e81011536014c12381ce82ab06240ab818900fa0ea41cf81551999055e03e87670ec20ea41cf8075048e2eda0aac2470385044630f83d4821f18042fb83a9073e01a412384590386062206cc065248d02fe0468213110902363b38761017e31f404687610ece0eac1d285fd026a2a6c07f8c010c020ea403e80f714da310c44280d9037e01bc5db40bf8ece1d842fe83ab074a040405f40d98ec21d9c30083a9075601f407b8a6d0bfa0e9464f8033017f04d454d408d96da1d843b3860107520eac03e80f714da01fc3be88410f8e1d8c64883430b36067c2fb85ef011a0ebc1de818900e212140b78cbf088204dc3f6840719b21604922408d96da17f42fb83ab074a04d427184eb01f6141c60a812680ff1d8c3b0876719220d0c0cf807d0eca323c3ab86010bfa17dc1d583a90f6622740468c0100fe2a6c29282f50266009c08080f718fa29b4018803316e2310c05f81b1037e2edc037925b04ee0ebc1de8189090a1fea05fc757074a0e7c05f407f80fa1d843b287670c020eac1d4807f14da03dc026804f0c7901fe3b087650ece323c06c8c83011a3004088807f05e6043c5b8407f8ec21d9c0468c0101b2320c40a819f0ec61d843b38c9106861d5c44e8765191e145c088838d10ca17f41d583a5073e04d4087807f002602fe16286870dd101fe1d583a50bfa04d406887610eca1d9c647851714221d5c1cf8059017e) (ReplayFast.packedGroup 6 0x1b963ae86e481c7068c07140df8346037a33ac75f0ce904ce0d081328e4f1d6c393472b8eb61caa394c75b0e5119c63af8670902321b441847d790da1f5a3bcc8110ef1201e40888068f8720443e147af90221eba3cac8110f291f0643087c08f5b21843d6479390c21e4a424c8891091210e44488428ff322243fc40259142009242bc8a110ad20b6450882c90b722e442d480f9172203a42cc8c510b121a643d88908f7f21ec3df47ab90f61eaa433c89910e91e4644c87908f1b22ac3c648659152223a2f3c86f0bcd218e43485e69037219c2f3481990ca179a3c4c8630bcd0e3640d838c8ed320641c640258f120092000c76900011de63bc80008edb1db4000418b833a062a0c6c19d031903860d180e0831f06740c74bdf8c822f7a3e7c7630f9d21063b18840901306ac40447b980321ee2088c01b0221053619e814c8087068c0214c458ebe492a621c2ff2421310617f91ca81ef06ac07b40f1835603c207ac1ab01e903ce0d580f282f3069c0bc417d834e05f233cc7670cf130fe3af9122826b06a409a41ed835e07b239cc7630e7107be0d781ee83d706bc0f547558ec21d52379c7650de5073e0d681ce987303ec89741d1835a07420e6c1ad0399074e0d681d2833306940cc47538ec21d4a3a8c7610ea11d3e3b0874e8e6f1d8c39b47358ec61cd2399c7630e65227e0d5889e902f07f41c688170fcf22843f34c258536200c111481d871a179c8f1881c9027130c253480d871a0c7440688129843204c1c6481f871a207c40e4c1f85360894401d1bf100530360c880c8962303e40c8922484d30194588426384c60e4c1344c01980235aa3fec8c50ff92c1e163829a907b1c0c8d9883c8ee71dcc00047fb8ec61d843fd4b0196022c3c5834c0380fa1d9c3b18c02960f1d8c3b08b069807308437c8c6e9803362c1678ddc97c3034c0584bdf8ec61d842bc86810e252f6e29d8bd7861645d23cdc8610f350eae1d58601075203d400880f297a71d8c3b085730e2522be43d88ae978b15e43894bbb8ece1d8c5e8864717a52ede129926097671d9c3b1807d190e1be46164ba18e7a1c0a5cbc64503112e162aa841096f3492466a4b778e06467c2554b7381f2064409547f38fe61c0c40888b296e32f1437c8bd896271be437b9154962306440674b0f8dfa1bec0204b07960231ac37c8c6896031d8c3b08c1f184a1bdc6114aff96f2196c5bb4af38ec22e9430084070bee11643b38b9717462ddc32e8a9c95a71bdc5c84acf99a208dc6e74a9d99a210dc6e74a9b97161be45d84a6d99b210dc6ec4a578cce197c03e47bb98b2315c3238b988f3302cc000915d0f311e963d287ba8d331a643518612913f127c14980f490830d5c39b4821892a167c30246738ebe19ca404c49d01e51f6613986708f9f1a9c2d387348f4f1d8c181869f0de505fe0d3817e8f070d0c394417b802a185c57f41578a52173c2478604829f062c2ab91910fb105363ad85930d1e1caa0a3c06308450106404878302ae017c05087630ec2285403e83ab0bee0e7c020802701ca003c53887a7034609fc24580e116261e740bd814d028e053c4628137187e2dac64587cf06be16ec0c640418ec21d8c1d583a50bfa04d454e80410d5a17dc2758c7f0f0628541cf810117c22c4a3c1c6ad0022005c3c148098ec61d8466a87a716251fee34087148f4f1ab402087630ec217f42fb83a5073e13ac63f8105057e300a359c251234d055e0ab86ad8ece1d941f8925c82af01043568cfd02ae1aca356c1570d5a0ff41f8878380821d8c3b083ab0bfa17dc1d2839f058a04d42758c03153a040c63f46ad8d5a01f43b18761188a121c3b28c930a420fa4418886d114a055c02087670eae0e941cf86350c2e0b1435991a118051ab63b18761188a0eac30083a9004e03d453880d30d590bce17981fe82af1d8c3b087650ece0eac30083a902ae29c407a83fd1819055e0ab83fd02ae004c068821300b1055e0ab80170ec61d8403686ad188a0eac1d285fd026a2a7402085f70f062c4c0808c7f07e213aa356c7610ec60eac1d285fd026a2a740208765192601f401987a70d5a32c20abc7610ec60eac1d285fd026a2a740d880410bee0e7c0bf8b13020203fc63f8c0309d6187c0ab806f177606fc91d4157875e1d8c3b08765192601f41d28397193e1e9c0188c4516e60ef48e881568f73113403180968f4f1494245827f034600cc07183eb0f4e1e9640f88328f0701043b18761142a0eac2fe85f7074a0e7c09a817b153a018400780fd02c20afc63f810318051dae2fe85f709d51ab602087630ec217f42fb83af09a61ab2359c0410ec61d843b28c930bfa17dc1d2839f058a13ac601868d18fd1ab62758c7e8883222c040c86d0f49010e13f848b01bd010630a86870ec61d843b28c930ece1d5c1d585f7073e01040219255088205fc58986ad153a0bd429286e9113e22843d08081170a18da040c19f004e01f43b1876107520e7c538805504fe122c10980808d5b010430a876a8883010430a87630ec211043b58a9c888301b402080270d0e1d8c3b08765192601f43ab81a105ea1494374889f11421e84220924f14e111063b2804124aa18543b380510c6d010e02080270c2a1a1c3b187610eca324c50a807d0ece1d5c1d585f7073e001400a801114ca05fc589819f0882)))) (q (q (ReplayFast.packedGroup 6 0x33941639299046610c41dd92c3233620aa96ac37704c9321e1198c8701f61a1425e84bf09ee14ec2078411086211746d28da707ba0fd495c52d38a0e49b2968c71d0e264b3e1a58738a59b07a431e52c585fa1bca8ddd2c5012d1b2e1fa83dc83d702ac36581eb204d324e30b83f123760f720f5c23303d6433c2188c9283d74b3c88383f10c2e0f7422e8233214e4b3415681eb08194b3e30d823307e20f7422e8c87081a10ac21b83d300323bb2966c233085610dc1e9801919ca3b2c1638cba83d720d441d883f0fb6458c3bd82970532088412681eaa5971f74964d13304454b1e1f983dea58b0d4c12140ab8c4a02aa0a7c5bb029d4ac630b928f87e20f4a055c0ab1fe535a692f83ba81574ac431284310156359696087e0815710c4961823303720884137822306ba06f419882eb086235946b48c21251e1ff441a8259081a02ac00052c38fe24b064149157076e4afe67e840ca57b18e431a83070de54aee07e8f9b062a412a95cc55d0ad21812958d2b104661b2c95b868509ee4abc35a861707e20f7422e92b90c4a49da95cc617081a20d43ed88710ca6194438f866b0c7218d40f98307036e1bcc14e84db0d614ade312906ea37711748dd83d2a56b1c6c39c838f0ea94ace30d83d2a56349b4957c62520b14ab626d92ab897a4a0e00283d6a4c71a1426046cba4c64a0c45486caa553453c1db52a7894e21344258839229e103467e83b2a54b0f8c1ee52a3a36e12aa409d25f076d1b2e31086cb1026404294ec20b05ae07ba931d263250613b4365881307c20f7c22e83e3081a20d48a786c9253a22448f58ffaa53b13b41f0845d081a20d48a783df07c64a748f58f80a53b101c1ef83f907fa0f84247929ca5071884941529d81f24a7416b8135024a06440ca8474a507204c365843120211b2e31086caa4cb125c33c48c580ca03e4462819102ba1fc40b3879300f5225e2488678906f10448da84a88d97498c3658813046e06bc1f891a51f123abc00c8bc08d9749d4931881307e20f7422e9283081a46e441b8835107620fc185889710e245e43bd8221049a07c416386170ca2194c335871f0c6a1b8c365873b24ca1c5a941c3f10c2e4a0a409c6211025468610481ec9027498c4098233254a321c672840d08ba0f741f191a125454a969318813046610c467292a3858e4a62950c15d034e05cc302529f8996129a03fc67d00fd4a760f78127041604d294dc2ab22c60a6294ccd3121211e6e3cd87f0992318ac0f74813a4c6204c1198c90a52f34746984c9187e20f7422e8c909027498c93a8812a2db213c25348138856185c11983f1079e45b440952638c4a498c3109295a0b24a4e218928da51a22a2948c79510554a3e1ae87db229e21c40de81b9076e194419882eb04de121c8d3528d89da4a2e1f083df251311741f1915b0819498e3129262a50f1dec110528587da0f7238cc3f107b91c5e38c860d0e2d4a0e215843707a60064757528183f206e293fc257044149f62619179094d49ee00a91d2a4c7498c3108ff2a4f3103432f8650a4c749d411986210c2e0fc41ee845d24c61f8443b92770ca219ac8e58638a4ef10ac21b83d300323afa93ac4ed24d949ce1678c1ea4e31f5c1c6526fa3c22322936c3f107bd49ae30b801923a60f4c29385a50c0949a631c8635060e499e29586f2a4cb14ec2555263a2ae45ec206842b10260f3a930c6170c25497e8a78000a4bb0b8417d8124a4b708cc0de525984a6088292ac4ed07c21174208840d0aa210dc2188fb9111e3b72927c01f0ef1492e3f88220a4930ddc1d65247803e1dd2922c775100a0a5a91bc779107e1032918c191018d48ae8b18c6a86430c7c1905229855e0a5a455c61f1155484624c80f486430c841d6520f8b5e0d5c0bf489d913a4904393520b90ca1ffa8fdc45307ad47ae21883b6a3c7034c03c51d18862473e26483baa39707cc0dc51c9858e07c20f5c2c7052a07ac0f981b6a37f10448d9c4ed08ba0f828d2c55107ba0f7c22e84ed082246d44444c93992611741ee83e323430edc412882b2266466e3f18c7ea32315448db8888a2db213442591330fb631fa8b3c3dd109a11748aec839082144de8bd87e0a25f1e4c3f8512387ba0f8c1db4d6386aa1ce2698c2ab196134b626582af18c534761638ce583e207bc12681f319c9345665881bd058e1f740f89133049a0882687c55111120c54426917522660b1c1128d01849a07c267ec3e319e311741ee4ce58ee2088266fc67d0e5a1c6a454c4c91151335600f80d30ede1e4403c4cbf8fc21fc463f4cbb855a32c614b8c9fa2ce06f2649c23308623246643840c991f0c546124c8b904a219c3294c87906a20fc3ed8c838ef631fe0dc8c7d844231d60f9824d03d931c6030916c839319f40e44c6b862a31a614c822318cb0a7411381d298b3131c253464d8e3e19ac32648c584d22c44126830b044922e630f801b07ad223e0d6888e9157006c0e948a9894e460c1dd48a1835a19f48cd4899886e1032448c551062a104414d8807107d223e00b8bc091131544255487ba2ae104243ac67110df221c431414f833a053a046c75b01191f663af87d88967005425947838eb61e0a436c75d23f521863af923690630bfc8e446e98eba1ba2373c75d0dcd05be0cf816e8e8b1d643a247478eb21d1a06ec1a301b9) (q (ReplayFast.packedGroup 6 0x4dc61198adca6df1bdc5a5536d87520e7c30c8242879b0f3490d536b80c6113421243cd8a0e0f323b5c6490c8e30721e6c0fb0c16182426084bd083e003c1e6861501f618243b584bc97770154315805695e70ea41cf824715e62eec11b825719a12dd61d4839f048e117c5678a4701522dd29b4cddd229a37129b3c64b0441352e0d786129a530ea41d2839f072e37641198d4a997b34a4119823719794d962fb839f00be01940be535580264d529b1cdbf086236c29b0c73d1bb54d7e0c5935d8836179a9adc4ed09554d663b187610e261c5429d830b22a94d5e6ba8de0a6ab08140e75331856a06ea8bfc3b7229e1faa5fed3311b56134c2658d9e97f707a41304bf98eca1d8c3b08bf917f645fc5fe5287a50e10325efd14f07711fee1cf83970ff62f7c1915353862e462a5e9c68517a548e691c83b68fe71fcc112535188de09929a7c22704414d368ba8d78a69745ec41484c707724b9c2524bd18caa2f429a4c9990cb6264a6bac62316da35d23b8c77104454cee0dc87e126761f729a3c3171b152dc63b3876316e12f563b18bb30cba2f545e143ab8c020ea407983ab23ed4d1602280f6a68711f49a0d24110314cfe622844100852f5632e8bd490f721ec3f848b98856130c45c533d8a9e12aa99dd157226610445878222a673198c32c807ca66f18846f153358c4635ba5eac6f917a94cce3568db0a663134c2648dc6a65f0f8c31a532d8c42372a995cdcb0e7a3732994c6211bd1046e1d2839f02354c9e1568ae2a64b22048ed91aaa2ff1be48bf4ba59bba18946b54ba387b218d25bec2310fb606e252bc7670ec2295a57fc8871195295e52b8aff16f9295e52b87670ec22e8c32e8ba48a970c5c61244458b2e1d5c37b854b00fa120c222886b0a4214741dc5323800603cc078828f00b54c862f985eb0a6614b48f7531f8b3a160298ec2870cf14c6e5a9813915f94c661318265050607ba98bc37d03314c56029830502694c4e1bb931185f60b8297ec28501ed4bae12691c8a4e70c5493952bb87c60f7a6b3c795107d070e31081c2999f1c9c462d24123e5070e05581c30036005c00288c50c4a4aec21892c3199e08dc110824d25c2359a95dcda71b4a4afa93bc4310776103c261853b097d492616381ee999f333c66892be8ad345bc11144b1840e07ba0e1c1c3096202ac4628625249249dc2b482372586088412692e1209515a60d686190d0a184c203856901f606b4007805f1d9d486630c821307fa4bac0e783dd051a225a2b4d21b1872141c2b483df07ea11d2258c0ab118a101c25841c3815623140e18625243249f610392e103de48ae12682c7183d486693b84070962492490c81ad24564bf290cc237243148ae93b92bb053a1864915840d0532117493e8804a57718640e9822724334b0c11141c3862a02ac30c88c5035a189493b81c32576081c5b692e1039e07bc1bb834d05020bdc13283ad2432348295dd2bb1acf359c6b592be83870c5430c81ad03a60744113820704263e6c718921903863cc466a8ebea49318646d39059040e073c92481d0896318640d6871924da0fc42e7811107a612c426b848d08b245dc23a52778c3210ac2189277040e2db40e781d1251e492293bc43120b20fc493b530586e60c8a97ecf9b03863afa95bc6190c254abe2bb80fd24c548ee1a28322918b02ac95788c524764ada92ac34d05020eb291dc619040e4bf46e28dc3080e48ec92a90cea5fb089c11b81cf002e3bb292ac431260948ee970820703de0ddc30c801b25fa073c1408264a3a3134c7774ccb803e4a62664cccb19920eb268ccd191a2e0eb2649c8510ce5231695786250156324c91d801723a208dc46251d19dba10c48e888a9104a20e492a48c5815648ec0098017192608843f8915722f64954462929588624b0a462c8891f723b74727843719aa12ac2068f4d0a761174462523b992648ec1039294a477324c30c923b039e074411382210fe220a48e89249869a369482c92e103de0a0417b9248a61f19f4353871aa61b45bc110530b898e1a52984c2cf052d4c1e21b84311d8d4a9e21b84311d6d0ece1d988251072103422e92a707c14c169618220a60700048a792d6a6030a3433c52ffa3c21ba28ced19d0aad4bf630c801b0e3249b41f8846b08e604441e9926b0b4a116297dc49107b94be60108778a4fb20a41ee83e323d5324e00d926d19260fc4276883b24fa04428eed1dd0e8d4bde41c840ea5eb497c8e84c0984220adc60452e38a7612a2957c24d01564b84312906f25c6189495790590862103422e83e125e713b445452f1802e44e2977c4d325ad4abe41a914f23a24aba915c83f0ef648ac41d43b387660f8c1ef92a789da4a9a976c23700f14bae30c821307fa18e2974c4a725cf0f8c972c4ed07bd4b8e055801b0c3e1894356871924da324c1f884ed0b9e20ec08883d322f2130c29385a5091a129c6af8604a5c3081c0f652df891a11d2943d287107d2c1e58381f0a4f70c5460f4d4187e233c2055c621015507ae201927a815702ac0f580fb1a814b7631c92db850e225a6a0cd411a864afe283921b07be123c95f52d990520eea96bc43107754afe1ef926307f24ae294cc76f102620e495f519b8536027e8b187728137027c001809a990f1a1425f84bd09ee4ae2055c1eb015608cc9698c870986) (ReplayFast.packedGroup 6 0x18042fb86170c2a186422a8445079a0e7c1d482430eca1d8c6ed8d431b4e10c41198b9f18262e721e6c619088a18541df81f3108a10c41ee845d0cea351c1e681b9081a455c3f04675886218641cf83a90486180419485f70c2e11545ff8601065217bc23a85f70c2e11540c48619073e0ea412183bf072e32f402f86750cba191c8ca8261018a02f40f4809b01322de40028122908b18641cf83a90486111430083290bee185c22a8615074a0e5c8ea823317fe2f141d2839f07520e5c8ea82331b561d9c3b18ad30e42319c5d58db08ceb180419485f70c2e115430c8615074a0e7c1628ba6888b18641d4839f048633c46e786150c2e11140208da31ba20ca43b185fd0bee17bc5cb8dd90e7a37548a684e11b8215ec263854f18ed11161948dcf077e07cc30c86010bee185c22a86151ba2368c5f78c531a7e314403693391b9e2c4c2168c97077e07cc304860726b2376499d82290cea222c040884514de1a2c0dd87e11052455c222841094df1d943b083a9072e2f746398265014202f40218a6e96271824303865d0cb62c4c6234c539b9e01f43309339172e2c4c6ec4c518ece1d943b181890caa31746098c5a988f4d646ec4c138d161a245714bff83121d9c32a8b9a97df34fc3b28763197a33340dc84330fc22e7c5ce88290d120eea5ecc7650ec631843238b9c974f1d9c3b2876318ba316c3458bee879b08cc6e843cb8aa212a21dfcba717fe010432a8bff079618243b387650ec61d8463783bf079a1b621dfc7630ece2ffc1e58c6f17b21d9c3b183bf18ba185c3b187650ece3234020832917e218f435c83d919010efe19486010bee0efa5ffc3cb17b22e9c19486090ece1d9430085f70c2e11545ff86150c7a304c03e8c5318ce316c62383d918a21ae46f18721172e37a2633c3290c422fc2629c7670eca1d842fe85f70db245341ec84e118da311c63384310d1236aa609c601065217dc22a86450caa06225ffcbd90652304c5ff8dbf0e4218546dd4c13974e0ca43108dbc97ff1d843b186070c121c5418587130a760ca43b286d90db6453427682c71b6a45d46be4b978c0e182499c93588797185c30083290bee11545ec8ba717fe2e5c1e54bff8cc201025cbc65b172d0f2e330807c878f4a941dc43bf88aa0f2c1df83c723a52f665d39373065236dc30487670eca1d8436c86db229a13b41638dc117b237642a784ab1096453c30b86150c7a368c6e883e3098e0ee25eccdc10c12181c3b187610e261c5429d830b26f52ee68b1829697571d843b186070c121c5418587130a761d9436c86db229a13b4163934d1b3d2ea68ac840e974f185c6d387670eca18f41f183291b72373c21883b7104e45e430a8ddb0c0217dc22a8609174e13b45d486b518b24da25d4c6170ece1d9430083290bee11546dc8dcf1b4e10c40c486190ec60ea41cf8ddd0d6e318462d864704862e725d3c1890eca1d8436c8ddd0d6e1b0c62943cd87b218f2194d36d17562f645d38329079a1d942fe85f70c2e18546d384e11bb6131c5d44bab974e0ca45dc8bd9079a1d8c2fe85f70c2e185430c8da709c2376c6a184c7094e2eac425868b26e92f661948bd91b9d2ee61948dcf17722f6611986191a852ee619484ed0c121d843b286d91bba1af427683290c121d843b286d91bba1b0c5dc4bad9baa08cc6a44ba786520f346e2464fa64a19ca194c3cd18262e9c32793810082195432783cd0c2a371c1948c130ece1d8c2fe85f7046634ec30f84e11b3e134c63d464f974e0ca460986090eca1d8430b86150c9e191c390864b00fa36ac39e8de325e61b62327c5f70c2a17f41e6861709c218645d386090ece1d943b1876100821cf431193390caa19845ec8c7b18de45c436c86db0c9e365c1ec92cc8c9f1d8c3b28767191a0e941cf868d057a2ffa194cba7079a304c19480410e42193c5e286090ec21d945d686d909da185c30a88a91b551e7e2a9879e8c9f18546e34329975a2e9c60983cd06524df432a864f270318543908dc6a6fb0f3443c880717694ca612680ce976b1d943b086090db60b1c6c086150c320a5c6e382ad1a750ca65d68ba718260ca45da8b0f0dee194c43c877b2672087a6e5c8670ca1365e30a8d6c976b18243b087650db213b4255884d10ce2ed43294329974e18243b08765175a1b642768c130c0e10ac194853b095621344338bb50caa193a5dac7650ec2182436d82c70db213b439086f922ea18546c84ad38caa2ed2194c6f50ec60ea41cf8397084e01a40318329048e2a6c5878ad2975b2e9c60983cd0dea2eb45e2932b0e7a1d9c3b185fd0bee18546f187210c2e36bc27084c70caa31ea5e2c07d0c8a01025d6c6211b962eb430a8de2975b1c8432988771052185c6d784c707752e9e5e283a9073e365c30b82430ec21d8c3048607178a1c4c1e68d971a5218546d88dcd0ece1d842fe85f71bca13842638bad0caa2e9a6cbc7610ec6182430387131ae92f161e686090c0e1d8c3b085f70bde0e7c1cb8bc50afe0c8c38a4bc59b2e2f149944d978a760f3430487650ec21b6436d84ed058e4df46e68d970956214c40382971aea353430a82ad1bc94dfe03380cea6fb181c3fd4c138c121d943b08621182637525e2c6090c0e1d8c3b08bc4a6f745d46c253798aa64dde39e8b76a6eb1f6c0de53738c4237523cdc79b0165))) (q (ReplayFast.packedGroup 6 0xefe1d5815504ce07048a6854103122c4c1d4839f048e0efc5e288448757055413381c10d0a18fc2838b7484cf18042fb8459003211520e0c155038200642fe85f709c6005c2a08b1306521d9c3b18b5514ca2ff413384311b5635e41578bf30c8a2fda133c7650ec6313c626922d17d907060aa83290ece1d941d4839f04ce092c0e0863684cf0eac2a08675046e099a422c7670eca295a133c2670a820624589876717362ffa33ac155075615040c48b130ece19d45cd8cd08ceb0e5c1d483a5073e33243b387630bfa17dc65e801b1986138c264884487572c4c35683be82ab150458983a9073e30340aa81ad00161844583824318be228c04e8cbd12de10dc54e4155981a2fe42a08b13065217dc2f783a9074a0e7c1cb800f0756017c032824715f610dc0aa83bf108e2dec2be8cc90aa219d25bdc5fd074a141c90d80c1026a049257dc32917f2003c1d5806516f6184c1d4839f00be091c9b28541181a06245898767174a486c61c80c10e222bec65c8d25046e2e6a5d2cbf9001e0eac0328b7b18be0ea41cf805f048e1504606818916261d9c2fb85ef0afa19d48988b9b046e2a725cdcbd517352dee3b187610bee17bc1cf8397175d2a7658985410386335a1e6c23704410eae5fc8ba507520e5c132854116260e7c5e083ab048e0f3421b8b7b153a095c65a4ba58c0217bc23a921b072e1d8c3b085f7073e2e92606c6010bee1d025ffc1c31bb92fe63b187610bee17bc1cf839701f603e45d24bf18b8a0db49014bef86da1d1a5eecb6d04852f5632d865d250d2f3e3b387650ec630ec3238c34979b150405f8cd9047235325e5d32f076d2f1635b8bab87520e7c6ee8bc5002e091c5d58bfe978b0ea41cf8243175a2ffa5d8c0ab17e12dd600285fd0bee0f7c25e83c509d52d3e16384ed1a592be63568a6e95e72be45a78139183115de07e857702b90f361d4839f048e150430085ef072e11d41328af3196a33dc11b83cc95e718042fb84590a822c4c5ba8af295f71d9c3b18bb115f61dac60d4afb8ece1d8c98d864716a204e457d4bb197122b1c09c8b1c963f2a8458f813d16352ebe3428ba58afa0c8c38b4b53895a15f2583c7630ec2183c308871291471d8c3b0839f072e183c308871502a60c8a3e6c0a7014a4a1a3ddc60f0c221c4c0ac87148f6b1eec5f9475782de010c3c087ca8e831ab422a473f849a2c1a2a0c5411baa18846e74541817e3764133c68118bd02fe05f87b50dea17dc2f782670a8215ea133cb13017e1ed4133854f1b8215068a6937284cf02fc3da83a5073e099c5b68d3f0c4237548a68dc11b0a1f345d28dd084cf02fc3da82671baa1cf459c4267817e45346e08bef0f9a361205fc7b50c0217dc356845507521bd458985ef072e062439e88a304ce2fc48a6857b17ba153c13080bf17a9099e45187b50c0217dc356845503121cf437a85ef04ce2ebc2bd914d2669099e45187b50c0217dc356845503121d0439f83290ece1d9431a8b130ec61d5c1d483970a82155437b8c5d18c21974336865b179a312413380c507b202845a98c55033a063428b935c975f06243b383a9072e315c32e82611795228e3da86010bee1ab422a81890e7a1d9c37a8b130bde2db44518d491a6e4534218857b1a76153c32a8c5683132f140c448a396da18042fb86ad08aa0ca43b387650c6a0f8c31b81f30dea17bc1d4839f1146090c33a857b229a2fc49b88dae8ceb1d9c3b1867517322ec43228bae974b0af41568bf891471ed430085f70d5a11543b38b130ec6153c5d2914d17ba228a5d2c7b50c0217dc35684550ece1d8c5f888a383121bdc32a8c5c8ceb089c3b38763225219d23dac6010bee1ab422a83290ece1d9431a83e30c6e07cc37a8b130bde373c3da88a3174a10c46a1936915ba12842a782270af619d25d2c6ad1b4d228e3568da70eca373c30085f70d5a11545898763086206245e786010bee1ab422a8b131b9e10c40c487650ece0ca431b86350f6a0f8c0f98d4315ba191c35b8c5a8f6b2c4c35683290ece1d9431a83fd0c6e07cc1f186010bee11546e78b6d0f6a1d9c3b287631bb6369c6568d6b0e4210c401091eb18ba3184411878d007e00f431282f50a4a122c13f86e70ce6221c45147b596da30543da8ba497df2c4c6e0854f0bee1bd42f7857b0d5a368c3b187610bfa374427084c718f231dc37c80bf184d1f3619487650ec61f325eecdc10862367a5ecc41108ba4d6c1f04bd1915a44cc111864b0e012f3e35b8c60976b0c6c1124bab9baa08dc66b4ba790520ee2589cdb9162636dc3b185fd0bee0e941cf8b6d0d5a34e46cd8ba70c4236f48a686810cf636d42708d7d1b7e36ec15e8721055a131c5fb4ba78c0217dc356845506521d9c3b286350c6e36e45898db70ec2188499c8dbd0db61b640f483d9179e19845e84b9d80ca30325cbc51105c12c4e5898d5c96f330c409c8b0c9627188c6dc4ad38aaa0c6c8aa4a6fa6c6376252bcbd918b52116627864718951eee3238b7e8ceb1d9c3b187ba888b08dc94343bf87520e941cf8397088a10dc661843108890ca61df862b065111166d1843319990ca630c8328879b18042f783a9072e11d41328a5686530ca41e68db71a7208cc6dc83bf03e6185c30a8d9b1b7606e43f087df22f6458c1ef84ed0c4236f48a68c5917690f361df81f30652) (q (ReplayFast.packedGroup 6 0xeae020926a8753010495043a58082321a1cfc04125710c860208320865b010441041578082055a195c04119890ca602091f08587010441842c1808247f2133c0410c09046e02083ac817f0cac1c7832c816b0b0c1cc82c080830104310811b1b9d010605f80410c821fec89580b50cfa1d943b183a9074a0e7c6ee8de31b2635bc5b68243057a2eb46a482ad04ce2e043448b8282370ca43b38765017e010432087fb0c6a0f8c31b81f322560eac05a867d0c42362c6ed8d6b0d5a2db46d38d43098e08cc08d43ab817e01043208bd30ff618fa1cbd25f0771046e1568c0e816b02fc02086410ec61d841cf83970e261c542bc832280fb08cc6724041816a046c3b083a9073e0e5c1d5807d00820efc33d8325082a373c6ee8d8b0c8e0c5c3128601172510561cf8397016a0efc192867b0756010403e811b0ec20ea431186211baa364c6b78647062e2db41218b92877f0e7c1cb832502360eac0208415077e48bc08d83ab008210541df8721062e361220ac5ef1b9d0efe1d5804100fa1d841d4839f072e0efc6e886471726090c5b682611ada09545e443bf8eca1d841d58c3d00820efc25085fd0bee1a242728c2a875710541cf8397064a046c05f83a90a824ce433083ab26a2300a2a0c655082b0e7c1cb80b5082a0c9433d83bf0942046c19487670eca1d8c2fe85f71b9e376c6c58721062e18dc2a08c290d5a13822a0c7630eca30ec6ed80bf0652130c263868d1b4e2fa48c38c41159e2e4220ac4151bba1adc2a084151bba373c3b283a9073e0e5c1928bcf171e1894300c24316da35aa2a0c11b268e105699c811b073e0e5c39e83250caa0ea41d58261082a2db45d6441587520e5c08d8541062e19541cf8325075609843b38bdd17190efe05a811b0c020efc33f86830c9e10546e7873d1ba9193e9b08de2882b180405a83bf0d06046c2a083170e4210522a0c5411b1510561cf8397016a0efc19286830c021d9c3b183a9074a30dc20a8b6d04c20b845e38c070cba300220ac39f072e02d41df83250c021a0c08d87630752090c5c88233175a1cf46a143bf8c02046c05a839f072e37046e284150cf6371c1928d81062e0efa300c0b502360104300867b0d06371c3908dc08c03180431fd32d1b89180602080b502361d943b083a5073e0e5c33f83250c0236146e88b39062e2db461e82bd0d162faa300c0b50cfe010408d872122d117be3908dda8a831cf46c94415a6563712154cb7916c5087e09d8af0816b02d46e78d85267202d408d83170eca1d8460f82c70db64dca0c4d137095102d605a811b06521d8c3b083a9073e0e5c1928189043e184c0d6824312d625fc37c897c843f046c05a839f072e0c940c483290ece1d943b183a91b160c5c10f87211bb61aac15482a317190aa605a80bf0236087c3908ddb1b160c5c1cf8397064a06243b0864505522e4c5c486f708322e2a154c76506521d8c355876707520e7c151d2330485087e05a80bf0236362c18b839f072e0c940c487670ec60ea461b8b910486091c10f8c31083a308c23e82a2843f1d8c08d831717221d9c61b821f183a120c151c7630ece30dc0208c9906521d9431b8b6d037e464c6b586ab17d22f1c1278ddb05460aa41b591a6843f01042dc853b0ec62e443b28c3b0ece30dc05f811b085610540458b0114be11f413f865310f21dec10f86b706d6193a231caff0ce5062605f87670ec6062489d8d8b062e08b42a08c370ed6105420c8b01186216dc5b687630ece30dc23e80bf080e464c5e38bb71926118a2a0c0bf0ece191c325807d18361bdc20c8bb283130ca430981ad227502d608d83290ece1d8c1d4839f072e02d458781890c2606b4121832512d6272c32389ce8313046c05a853b017e0e7c1cb85410dee01f40c48415064a195c5804541823602d458787670ec60e7c1cb8541064a30da2a0c655008102d608d80b50e42010439e839f072e0c943b28761077e0c5c6c986d906521d9c3b286550cc22e8c60143bf8e4201043b387630caa30da05ac3290eca1d8c3b080b50db20efa05ac3290eca1d8c05a83bfa66e1aa435584c3053a099e19487670eca188c3108d6f0c6e18d43568b6d03e60f8c6d78d49175a303a0e0c807053102d6276811b0eca1d8436d82c7016a3644913914d1b8d02d63b287610db60e7c1cb832506521d8c2fb85ef07521aa426181c104c24534090811f04ce0efc2bf80b517850efe05f85fd0bee0e7c034815b02fe221463884e287572dc403e4267a29a0ca412a8d6122e635520e0c76506521d8c44d86aa82ab2a641dc411b86521d9c3b2863706521d9c3b2863507fa37846ba83a9074a07cc10c83290ece1d9431a86ad16da0f8c6d88d4d1a5206e43f088290772055408d8de482ab1ab42698db0817f18042fb874102aa02fc57c81c1017e055419487670eca0ea41d286370c6a0ff49ab82188383099c0aa80bf0d5a36c40e083290ece1d942fb839f035e18d41fe8b6d0756089c5e68bc102a21fd21d5c155017e0ca43b387650c6e2db40f98add1a9907060aa80bf26662c4c0e083290ece1d941d5845d081a20d48a78bca875702fc0aa83e1243613b44548dcc84cf0ca43b38765265d07060aa80bf162629bc00c8a6c82ab2c4c2a0815504ce07048a683ab077e005c5d8854102aa099c0e083bf002e453458980ab1755) (ReplayFast.packedGroup 6 0xa8c34f869d15b6040c58142a3834e0b4c5868a7b16160bd429281a716161d742fc839d0e721a1c0d28ab506be06ac517819b0c060e9c30a86e90cf2229c584827f103e0ccc1988acb05462b6a391c5f1072a1c1c087875485a706940d38ab506be06ac5178a7b0c060cdc1698b0b05ea14943918a930e3e1c5c29282f50eb617c40cd8395103e229c37386b50ea91c8e0d381a5055217c41ca8dd715821d440e381a5034e2ad42e2875b035628bc0cd8ae1161209fc245881f103a229c39186e895c3180c1d3867895831d6c0d381ab145e066c30186b50dce229c40f8a9384ee09fc565930116110b4e38f8a7b05a61c5c1548dd7034e06ac51781a515c22c24322864715e62b2c2018cb3006600c457a86331581100e0d586030bf206a454986330806463c02a4a9383560e741d381a900ba015c1098a9295c3069c0d58a2f035218bc3168ac100ba00c465942d38be20e543aa83370eb606940d38ab506be06ac5178a7b0336180c1d386b50da22b841738679161209fc18a8c2124ae0b4a154c5f1072a1bd43a982a89ad7206c5a3c85709e52bbe0d581a5146e09fc5a24a7f834a069c5a3813b15dd087e0d281a7043d29e60d281a7035229e409d8a7e953705a40214a838272166c5b14a7b834a069c0d48a83027229ea35bc75d05ea14948ff42a98bf20e7437a8737035606940d38603038e0aa46b58a5d1ade1adc13b827f15364c0461646b7834e2bac2fc839d0dea1cdc618859b068606945a185c506da06a454b81ab14ba1d640cd8d75103e233c8d58d79185a1adc617862d182e1224291881c9af3066c40f888d0356301c52e4d75834a2d0c2e281a9152e06ac52e875903360bc417a8b6f185e18bc616848b0c6619cc60b888b0a4621aa6b7c1a5034e35bc0e347698f021da26b7c5f9073a1bd439b82a91ad6180c1d386790caa30b26b6c2e724e2063a154c1a5034e1bf437c82a89ad706940d386f7043f087c5a44d618032025a6aecd13196e10dc68d4d5584aa49ca6a6c44d00324dac213832b07a5352618c8555170a1cf441e4d47801219042b987fb097216946a1cbf704cd34fe08283ba9a77167c66f4d3987ba0f8469bc3e309da2fb2694c4cb0992404a692d15d109933de11881b899e3067c0d1807699b30c0429981348127024c5c044dd89ba137c1334cd784662212668c3df091e0f82667c34d05753336140824099931e6c1124cc5884e12342144cc38b3e11625d4c237086e2ea265ec7730f56458c0868cb9827a0a6265ac01f08be457a656c24512dd326600280032441325e1dc8827192745e463c4c8d8bb21d42643c01923f53206226842298f719049684831891a1a142a0868524c620c425f4c79899212a263bc50507c131ce118916b037a1eac3ef4c6f802244e2380c4a9233e1c02636c3f10c2e18e2633c2070c7131860d581a7073a180c2fc83a708aa317e04d8c5b0485317613080c698b706ac0d38017012d316616384b0972f0e8c0d283950352048c5cb812498af0c2c14c48a38992228a62ac1ab034a0322629c1ab034a314623780c8989b1c8426982b50d29312e3128d5e98930aac442cc9f053115de07e85771109311e1558298916f06940d480fb116d30f637586aa987705bc97f87c8986f07cc31d4c3586861c9a615c39d072a0c92614c6150dd618ea611c10101fe055260ec101094d2eae2498baa98370bfc17b81ee805b1eb44148775021600b41dc4b538b3a171c5a94c198aa612aa60ac25d0645304e0328191162203e4607c15b0b4605fa34bc3fd07b9092631b83030d2e0afa122c24507360922606c05b00aa14a424e8266980f09fc245867298070df42ec875498030bd42928133249a03825ffc42d085e206a5fec2f50dc92fe62a984a897ef14bc29383de97e7140c1f0423f8bd217d423a423d847a08fc08d4bed894e2fa68c183b897bb0dec2e886d70ea91f3e1a887ce97a7019c2378424979f19048e64bcd85b607c25e5c7af1055081610280130c324b840e89355179307bc1bb82f700812f1e30f81d0978b0e042ec8198976f168439b4bb3892603da5d8c37b0ea507160e281ec975f081c17e81ee975b18743be4bab850a02f40794ba586fe2c4a5d1c7170e3a19f439c4b9b87ba0f84567c5c7159d2e463908694971f153c41b4b8da6821c9a5c1c01324312e062d6817e96f716941334b75839e0d340e84b718a22049a5b6d3071d912d560268134967317543a94b138baa1d52587c30502452c1e2a78a98960317242e784c095f715cc9314af9841a07b2567c52906592a7622f8410953310448da84aa94df112c1f7826694db0a241a3811a94cb081c31d4a57835606a4009820500a9228e1dd889ba30612a2442c32502b5211621580969063149c410c5cf04cd1fee2b984268feb10c4206476b80ce1d9e32084268ecb1b4c96245e58bc2178c2f286f906c2333a3b1c0fb0a121a0c25e476186b60b948f947418b3649048d48729063605ba356c59b00ea192c0b787c70e5119d6177868b0dc919862e8837b0dae1d4232bc3550e6d193e29c8309026918fe2948537024d18ae31586128c0b01fc39c4601826a05ec27384eb01f61424341859d098117f628883e08bef18640e645ef8c1618da2a0c59f0b4a12fa20ac09d012e0a2c07a43bf84160b640f74041808249521d6c041257d))))) (q (q (q (ReplayFast.packedGroup 6 0x69430183a7030628dc10f848b0cf22d1210fc603074e19e40478a79043e29fc292819b034a069c0c18aa90b1e0a8c16281c70b7221ac44581ab146e2d1432a8c06858b023c53c821f14fe06940d381831552163c2f8819b072a0b143aa86b50d6d0b1604781a5030629e42da854d0a922d040d28937034e2aa42f8839d0bf20e543aa87530daa09ec320871b0c261ce435282c484f714146d9424b821e1ce438d421f854606940c1808f034e092c13d821f0b6a16e45a08743038d0a8e0d28183126e0aa40d3839d0bf21d643ad8c9b038e2bd45a4427b834a060c0d3808f14f2147c28c8523167e2d0459d8743038e09ec3168aef034a2d1412581ab146e0e9c1ca8633162a00c417880e30f4202043f3888b03fa19cc0ea865d04c22c9a13dc1a5035628dc0d38aa90c0617e40368071102a2cf2125c1a5035628dc2458489168a18b459d421f811e06940d381831552163c0d58a3714f2066c43585e7117e1fdc10f8b450c5e18b458a8b3b04f62b0210fc08f034a069c0c18aa90b1e06ac51b8a7905520e742fc866b04fe0a8c3438739043e1e0c3228647167a2c7c1698b3f04960b1607f8b30849706940d58a3707460e74125806d01c600c416281bf1629092e1ce86030bf20e9c125845b0c3206fc1de863885a706940d3810115510a8e0d281a715520e742fc8c3516921ce434e8101167d060e0478a79034e0e742fc813b03061ce41518a7f0d3a1a7c574810315a90a8e0d3808f02762b842dd81a50546071c3ac85f9073a060c39c86870e6e2e8c3208a7905ea149430386e30356069c5128aed0916066c30185f90c6a1ba4452886b0b161624573914b15d1060e0d581a7011e04ec5128ae115da122c13f81a50546071c3ac81830b7629e4154819b043e1c5c2c68dd70c8e19145628ae705a629fc17a8525103a21ac39288a50dd10b4e0d581a7144a100c659803300622b943198abe8547069c047813b0c060e9c151867915d90a8e047813b0be2069c1ca87550ea61ad41698a7f05e61634578870705450bce0478a790356069c09d8a25091616ec0cd86b685a706940d486d10e8604a2151c1a712320e742fc858d0b122bc457486990e71060e0d581a7011e04ec5128a79034a0e141b6818306d20d940e38ad115be2b843688aed14fe122c600803116122afa047c2a30c060e9c04786791859061e2e28bee830b2274374408f83520a8c54b808f185e149417a82d3034e2bac0d58a5d034a2d0c0cd839d0bf2061c5bc87370e720bcc0b5818485e727240d28b43034e0db439181c6830b0614245827f02da20720c2c27f0309061e13f82f506860bcc0c2c187030a0e340408a9a85e70d0c2cd848b04fe149417a881d0bce060c3fb8a9a811f0b4c15181a9152e069c57581ab14ba06945a182a90bfe0e8c0cd839d0bf2178c04782f105ce0bb45b78c0517ce18bc3688c2d038e122c2e282f30e721bcc3198b790d6a305c2cd852317e10bce0d48a97034e2bac0d28b4303361a1c350869f184e2de42ca851f17190b4e15189c9034a2d0c15481a7073a17e43ac875b1936071c5bc87070c09023e15187a70bc60b4c0d48a97034e2bac0d58a5d034a2d0c154819b073a17e41d3838d23e6023c04085dd24821f9c60b85e116de00c40808c2705e61ce45bc862d0b361e0c0ff8c2d0362122c32380e3171601b412545e185461e9c2f182d30bc11e9e0d28b43034e0db41b281c70da230122f1c1a705462bac0d28b43073a17e419d834317ce1e9c5bc45e183522a5c0d38aeb035629740cd838d0bba18cc60b45dd81022b02179c6870d3a2de42cd872685a706ac52e827b04fe2dbc3178c2c85470aa40d581a50336069c53d82a302720cd451e82d30bba178c2f0851f0a32148c2928b5b16ba2d345b082f30e86071c41788a7103e09ec13f8b170c622d7a453c1a505e218cc58b482f8bfe0e8c0d288cf11821d1435a86f30d0e1a7457947438be20e541c1c6cf0ea90bce0d281a706b60d8459b86d1038d0b4e0d282a3027206ac51e833514f60e8c0cd81a7073a0e0c58b803104f60bc416981c715c22d7c3af848b0e860d6c59b86d116c205a407180ff0f422cd48f087e70dd20bcc343882e8e870bc413d8031071a020454942d394f60bc40d581a5027228f413d8031066a066c30183a70eb20d841c681690102038c24582d2870706941518139035628f453d82a90336069c1ce85f9114e2b6c1c182e705ea0bb459b8b61166a18bc5af848b0da2071c3a186b50da62d742de8745119a21ac54187a78d3e1ce23a1c1a5034e04e436881c7035628f424583350bfe066c3d392c515062d8c38b86871bce1c9c45e88bf110e21ac3a18c068da317c41ca86d10ea92b6e1518139034a2b6c1ae835b16522cdc584c1e9074e0e541304af58e461ce256dc2a3027206ac0d28a3d0c060e9c56d827f05a52b6e1518139114e06ac0d28a3d066a29ec0cd838d01022b045a68adb0c662d82579c72716c52b6e1518139034a2bcc59a8a7b035628f40cd88a7066a0e340408ac1169a18c45af881f11820e742fc8adb0e721a9c0808b5a95e70a8c07f8a7a95b70a8c19a8139055206940d38a8316c61e0c393868b0c8e1a1c59a8c41163d2b060198489152705a407148a7834a1d7c3ae8b5f0c5e2d82169c67916bd0a8e53d81a7073a17e41698b0d0e72) (ReplayFast.packedGroup 6 0x2040d281a702be033468d8c9503360e741d381a904f632dc1238ac715122e645c4858f0b760d7c19a808f1a260aa437a876b0ab2336c42f885b01aa035c40f813110310aa61ce85f90e6e34bc37d8b9e811f32540cd87cd031a1f548c68781055211fc0478789044204bc3f580e110e209fc32842a9881a4a1c41a883f04e221c43bc86510052122c070427b8356069c1ce83a70136090c62d805f00c6336c3e68d12843f17c41ca8752837f18543758634827f18543758636819b02040d281a702be06fc10f80cd0e0e17e41ce87391a3606941d387231142340c12182331261033609f827b066a087c0df80cd034a069c0af80811a3617c40d583951a421d54340871b0c82344c15482c50c8a0b4c66d82f3070b017c62a845d03064a1a179c1a5073a180c2fc83a708b2091c58e42d388be095c94342c58be206ac0d2839d0c060e9c5b18a3f1646163c123806d0eae028422f847516b10aa619a81ab034a0e9c1ca8647043608dc5b18a3f165a163c91a875685470bd4292920084f704fc0d28b430b1e24dc0d58a37043e06fc06681a702be020468d85f10c0617e41ca8d210eaa092c32087071a262d241a186450c8e2cf48dc845908be01b43ab424b8d020e742fc824a843f06fc066813f010206940d3815f073a17e45d187171a42190410f8b4b0cba09ec593421f834a069c0af8081019a34841ce813f03560e9c1ca8335043e163c1518a4105520994050875700da01bc1238b24855306941ce83a7165e095410d8d07164a4b8412142a38caa348213dcd210cb6344c0d581a5074e0e5413282a31476315402f8cb71aba09ea151c3a7072a09841328d1b1a4217e41ce87390c0e19ac0d280c305460fc46368635040e1a7c68182431a160aac1198b188547344c68d81ab034a180c2fc8d1108aa31842188a39196e09ee0378bd4843f34840d2865516c906fe04081a5034e057c2f883951a5e06fc3a9821f0df61be45b2421fa6de2d0a0dfc1a5034e057c0408d2f0bf20e7439b85f1072a2d8c5a486fd0ea62daa047c24d0356069422e808e819b02040d281a702be0e7430185f9074e033439b8d2f0cf22d145af86fb16cd03360d281a702be020468d8395037e087c39d827b049a2b845ab8b131a420334340871f0cd21c6c43e887f0c82455c3bd8d1326ce103213dc1a504f62b84595427b843e06fc0d285f103560e7430183a7072a19e43aa8b4516ae1a04066871f0e36190413d8474843f06fc04081a5034e057c2f881ab073a180c2fc83a717461c5c33c86410e3e2d145ab8475043e2cac13dc0c70436017c1238b20843f344c68d81ab034e030c10f842b086235746b08d10843f10348cb8834837f02040d281a702be0e7430185f9074e0e5422e821f019a2e8c33c8d210c822d7c5b486671a262cac2048265037e2d42066c603074e19e40d2839d0bf2251457a8b66811f0334047421f88ba02040d281a702be17c430185f9074e0e5438f87170cf234843aa8b5f0d021c6c3208d130812117c5a88cdb037f116402f8c54827f06940d38603074e04fc33c8ab6827f06940d38ab51552057c0408d1b0be2180c2fc83951a4204fc55d86fb0c8a191c6978aad15421c5c3aa86810e3619046898459010606fc22e845f18aa336a0dfc5f1035606940d38603155e4a1c23a8183849a031a09fc1a5034e057c0408d21121a0e742fc87370e721c8c32a8abc811f02a466d4081843e069c0478183027e06ac0d2813d143a2b8455b848b04fe1d7c0d48a73121a0aa42ff83a3073a180c2fc80810e722aec2c68337037e071c38b83611bae377c322865b155a2abc13d851f0a32148c2928ab115662aac55c83bd0de618a436691c108a909ee0d281a9034e29cc2ff819b0f1220748ed82e705ea1d145538ab90d6a4b120dfc1a7011e060c09f81a5027a09ec55285f9073a1ce455d83370b1a087c0d58a1d15c22adc245827f0ebe06a453982a90be2066c30183a7072a1d543a982a30d021c6c40c88630c8249043c087290c8a191c5568b1f08b2090c03681bf01c600c454f427b83060694047813f027a069c2fc839d0e722aec19b858d043e06ac50e8ae1156e122c13f875f035229cc2f8819b072a0bb413d87550d6a0a8c40d881d23c20d6c33a8aa70da22ae2151c1a7034a06a453985190a4a2acc3a18ab884f7023c0c1813f034a069c09e85f9073a1ce45708ab70552071c38b86551bbd020610f81a7011e060c09f81ab034a04f450e8ae1156e122c13f875f035229cc154819b0d0e020455d858d066e1c9c45f886b0a3e14642928ab115662ae43508743154a071c17685e481031a1c10f81a7011e060c09f81ab034a04f450e8ae1156e122c3af81a914e6066c040869f0d4e2ae455882f50a4a162497f881a810317e41ce8737043e069c0478183027e06ac0d2813d143a2b8455b827f0ebe06a453982a90336180c1d38395154a0cc4176827b038e2e8c1b08641071a207c04088cf0e8e197455182650142010c0368459048e2ab40398b1e84f7069c0d285f9073a1cdc33e81ab143a122c0d48a73121a17c40cd83950eaa1c1c35a86130d321a6c5588ab90b121ada10fc08f030604fc0d381a5027a06a4539890d0be20e742fc83950b6a16e42a685491566071c3aa87530daa09ec32086130e361ce435186a51562040c55241838356)) (q (ReplayFast.packedGroup 6 0x10a23b0c42b084d1d0e086921702ce089c04e4741909e12a2392c1a11ad9092e3af824a890b068424242a983460aa2047c1a3011d0a8e0d082a28e470cd43a046018a661802388c19d17e10ea603083a88e0b018c6a646d586621d822f0c3ed14dd163e24685e08b0b09fc2c2427384e6163a277c34709dd1b460d68cac8d5b0d0435646cd8c364ab2262c5250989033624580cc8d6f166c61a46a78a4a2ff2352c06718a11a8e07d912c8d37018c64046998c821fea33ac61914c919c62cd878281270d4c049466f80ce314a336c3811919081652b82048cd314ac3b246578b56195a32ac537262918162d788408bcb187415c81cc8bc70aac0dd45e18bea17ec24783d307a2186c27245858916037c22080cc8b0716142f485828bbb0b7c0f8458f8cbe19ca2a4c3a107360aea28fc13305aa495c3d844ef8e220c92262c2f50dcd12be28883de890b149417a84ae886b0e9c1ca82648807166c39542c58d0a184a154c27f09161fb2125c48b10de311211ac2ad0eee129a10fc1a503520014092419b80c6109a0c1c70524c1035e34185050981033613f8670811f09fc245887481034a6c3f740298c06069c06b81ab011e089c0d2815f0102346c1198d03002e0254031805f0be2060c23a81a7011e035c0d581a502be020468d823500da00a40668a6714b628a42dd835f0b1e087a0c1c1a5034e057c04080d7011e089c0d58d1b0466340c00b809500be336c0318d1308be3482047c0d700da00a406681a5034e057c0408d1b03560e741d3808f0486060c2158c5b00c6344c21a824b145e297419a835f055205bc53387c50b86066a125c081034a069c0af80d7073a0e9c0478243030610ac62d80631a26102468d843500da00a406681ab055228a41258a5a85530e741d3808f0486060c06b842b18b6018c02f85f10c0611d2125c35f0b760cd410fc16f0f8a066e8c6818a83070e741d3808f0486035c0148081034a069c0af81ab030629645318c5b144e018c1628d1283070e740148081034a069c0af81ab0bf2060c39b8d2f0336087c12586fb0dee2982125ca5f0dfa29c20cdc081034a069c0af8d2f005206ac52e83171a15060e047839d074e090c0c1819b055206b42f883950c82092c3aa42a98306023c06b8083034a069c0af80811a26103c41f877b0442348412681ab034a0b4c0638cda833700a404081a5034e057c0d5839d0c0617e41d38ba314d619e46908641055229a20c1c029034a069c0af80810306066a154cbd51a25066e0d581a7144a06a450d8d0b04461fbc8b180ff0531060e06685bb0dea035c0368029010206940d3815f035606a41af8183142e163c19a82a902dd060e06685bb0dea023c06b839d074e090c0368029010206940d3815f0bf2060c68986411746066c2c7833502de15641c2c8590f89066e1af85bb0dea06b40cd855905e7217c20d818a833706ac0d3839d0bf2163457a8a3283070e741d38029010206940d3815f074606ac30185f9072a101c22a82c50336060c2c685890a7a28cc5158d1909b61ce20cdc30d1a15060e16280cd0b7603341af8029010206940d3815f1a3632542f881ab0336180c1d383950306463433c8d2114620b4c5ea866d0cde35b451a878914461d5428c86d71459060e04081a5034e057c0c180cc858b03341af85bb01ae01b404081a5034e057c2c7833502de1f148c6818383060632047c0d700da00a404081a5034e057c06681ab013629145268a1f08560d7c2dd808f0b1e0cd40b786f505531f148c68859031a15640c1c2d31a41035e0148081034a069c0af8d1b03560e7430185f9074e32dc123823701ae11646ae8a4681af06940d3815f010200a41d3839d048e346c65b823703562914526808f143e06a450c83a30c8203fc0808a4314964c3c15f408f83560e742fc87371a5e1bec5274029810206940d3815f1a3600a4215808f1a26060c03180d7196e328421f817b1a21060e21581ab034e0e742fc83a7072a109c21186410e6e34bc59c8c5f1a3606ac0d3839d074e32dc1238071046e121456586f71599035e0318067196e034c66d408f8856346c0d581a7073a0e9c20384311aba344404d80190486187c9474029834a069c0af80811a3603340d586030bf200a41138233046e340c65b80170136025402f806319b6344c22a91c7014e073c206883b22f2081c1d1839d074e0e54683862507e249b4695811109da141426184a71a3100a604081a5034e057c06681ab0c0617e404780291a2611643e6838519b500a604081a5034e057c1d3839d0052091c0478083019a0aa46298cda8053023c0d281a702be020406686030bf20bcc22d818301ae0b1411187f1035200a454342c583522a1c00a83c1194200cc5c3418383522a34162818304421fc42018015078232840198b94880706a45468029871a32840148774871b06ac0d4838885e706ac0d2806318a20b1666d82a9814a028c98640d7819a16ec1af8407034a069c0af80811a36035c66d818d0fa2216c09891990307019c0d581a5030504c62c686fb0ab1035e04081a5034e057c65b80cd0b76101c68d80a501ae08843f887eb22f621c432986fb02621904697427b8426073a098c1a5034e057c6978c950746066c1ce83a7072a1c7c2c6871b0ab219f4342868110b2349c68c8d2b0f12131427784a6811f) (q (ReplayFast.packedGroup 6 0x2e5607c8fca96cf03e45b34b8d8c2a42c25c5c23122812e2607c8fa6970f1f6c2f14b798c2e3b625b7c6150c2e43425b5c6151fad2da630a910096cf18547e74b65887e08e403d481784de205a5b1c2b521612d86118921696bf03e47d44b5d887e35a25adc0f91f592d6630380091ad21de4215885325c6109a5abc2ad062a2216118888496a308c489e4b4d98fa33da446cc3f03fa1fa44464b4b90561d863b08c78836f1f6c0db40af8f2e02ba5a2c1450f8220125a1c315013d2d0611990a4967f1f8c58b4b3d862a2cee1578298966f1dd451e4b358eea2c62598c2ab03791d0e6b487730fc210ac3d58742965f15e421446998e3e1a62596c2ab22812cae39f8224965308cc65f4b278fe249620e0c31503812c9630a90d896473efc18a909696430c5458fc2ab19ad2c7615587fa96330aac51e4b178556496a58ac6151b512c4e0728094961f214c63c4b0d862a088a585c3151613083457ac1ef245607b2579c0f91efd2bbe096810a95db03e47d54aeb81f23e22574c0fb214d2b9e02b805507c607cc56e4ae585be07ba571c2af02152b8611a8f489167201c4594adf8ef232f442984a895b700145dd4ad5a26e4cc2568c02b02152b3626483b89597134c8804ac78aa21d02562c55122bd2b065e583ba957f372c4124abd850a046a55dc25504411d0e0028009056a1d0a55cd2f710492ade29384e2956b172498f43298d2e08340f681ef0cd20ca2559c1bd0fc22abe414917b155b4ba41dc4aab95123cd2554c0630f9a099c2338424954f13b442c4aa58c4a188c7ba4aa380424c0a550c0ef08e92a7e146829301312a6e21484250b8e167c2bf4a9388da1f32546c09524220272544c6211e61016e00283fd00b52a1e1a68242943f287c7964235816a08d2541c1a70356025253fc52709d529ee1a282bc8d3306f432988670fb908d634c8234813f027c14c4783862a08cc67282c718491a661d786090f06299c34c4a79862a335a539c37f0db529c61b7811a8f9b11243e64a6b88da2fca534c20d03dd1e0e2648782948f0dbc5234a5f8c12297a1fdc3fb07bd298e1a4815094bf13dc5fb84bc8d3303ec2838698904310a4662882085af0b5c58781ee948f0dc40f84a318bd217ac275474b8bea17ec2754699897a29a4260463d9e820ab47b9432987b2291c31e42358e9608d41d7860914621a64531882b0fc6299c52f8a6b03e629bc0de83290a0e334422a85a50b3e12e2194c22703da299c304850707c22164668832901360a1407a4329865212e42d484ea94df0ad41558f428c7b0f6444b863c94d706ec2f182b51e8529a62ce84ea94bf0ebc304860714be113c275850707c2104c25c4a5f80c610942368a5e94cf13dc532c3f907bd298e1dc83e314c3141c1ef4a5f8336119c2ad826719fe188467a4a5d9ee618847bc46998c1214141ef83e119a218a41fc86dd0db20b742ea8b3908ea018c34c844f0ae613ac25c4a5b862a089252cc1bb17721f7a527c37f0ea5291e143863c9437168439942358e9608d47b1862114363d9a51ac7e3100e28ea40ac5510d7b469425483e317d108d651a82351eb628c47a182ab1eda4b5c218882b148e2b8a11aca3514620ebc27482b5046a20ac41387e3100e45e443481bb0d2607cc0f782c7094e0a5c35e8a1b1e8908d615a83bb077220541f18a2714364a741ef86f309da2fd411a8f6f0d7e34b251aca351ee6188450d8f7894970ab451d4a359462018c15a8a4b104e453c8bc8a35094d292e031860707760ee421583e30336109429d846726961f8444981bb0d2607cc37181ed263a18f2523c8071471290e90586949483154418a917c947f15442074a3d8fc2201451dca39037508d615684a7046a212c3ed914f037a192c1dd4a3983e6492414b4a358c0e1ffc42584a90a76109c21583bb15c6209c0f9886903de1a4c16382df0d7a0a5c7a24a3390b20ff434b820d08ce07b40f7931d0cd218f2518cf1f0c423c8c50dc4af05be32423b0c76107751d2e3a584d3114f3ccc3e8c6231ee51d2e3e8874b145e188c799862114363cd23e8ca2f0fa23cc23a5c8a7145e1d2c3118f7319ea18947ba8505146221642158e0703f24c9c7a0474b9e663cc467186090c423cd42828f2f146210ac22483bb104e21a479382ad0d261a5437187210db23cdc3a58d4715f528c628280630c12181c0cd84250d32156c2b3846704ce1bb436c8bb10db928be50e8f12914f229c50e86230fa128b61568f40944f0fe4512c4ff07bd1f467b982b50fa1288e3f081ba8fa318947ba8511095e21641f187d11c0d287e3118f62943b188c78f48a7914e3c4a50dc6090a2217f42578f2707c6123c15683b908ea209c2ea88690db21b8c34948a79e62229c50cc6211e69229e79983af095e3c9c1f184e9055a0ee441588270fc621a431392170d2a3cbc452c2270f6922762ce85a5084d20be8a7882f077521fe2a8841090fb1af434948758ae61a64418842890df167413348419056210242fc7db0ffe459242cc3fd07bd213e2a8916090834aec1dc44e989d217cc273482f856a1f6c43292170c964c2a40dc8690fbd205679d84311e7d1fee18b8cd68fef0c5404f91648fdb0b1c37047d183f205523e6c44f04cd1ec62bf80288f4f0c642a9917c8f07134c7b24777850e097a3b0c53b0ec11dae21287659736) (ReplayFast.packedGroup 6 0x1ecc8554adba252177451985fd0bae4c5a448d133105f201c63547b588624a2a3d9c4310dc50b1632082c48dc71444945444380462d72083c55108622ae2015c02b020e2d7c083802b17121324250844303620ebc30a80b509d22d6c15a882f109636c468184a70fc6224c276921726160f7c11386270f6900ae22186e300562b6c6d887e30ef631fa391ce4502db1884720416b9e8a18847a0402b8dc6132407d8137088606c408383af171a1a1c15a8891016a13a46d88d031a261ebc449810d021645ac985869302da05ac178802b0a4a04cc3d992410e461ca45f186f5017d2b6e37184c90886041c30380091af22b6c6c28b5915c20ad4417889117de212c5138c7903be14ec6a88d191d692b866c880230c2a413256dc4c90886041c8228615213e20bc44881df00012a3e8578621216528ce2fe9129018a1772371c0fb088606c408383af1736429434384d3056a289c05a84e917de3b2c3718a33208e376c94e8d6d005a04d43f08a8f00564cc2519c0fb004600845708adb1c792246221933110871f8c6d8474380462c9a371c4d30e85110e30c81072002041c07c84430c323dfa221c619020e1b8c34384431af213247fe8d8520063c546898623003e3fa45198e148dc7186430a90048887041c30c8cbc820f110c37182ab108613246d88d030f5e1f8c4038893020e043408585e3037a0a6414b833505ce09d41ad80f919fe2dac349869516c21d7439191f29087110c5ca86e30362210c34380b509a60aac221860700120ebc07c80fb144e345c2748b1704661fec3f08b7f1fa620a412292d71aea30ba421c44301f62d9a371cd0f1086340c44984c911220abc34986e31b62201c91482c7088603e461a8c3e9a1f210c68188930992224415786931b62201c35f9228987f18647c64c358c12144436e4bb186fe2ce2448c44301f230fa421c4430c3232323dbc0f901f63f323d2c3150aa2343c27683e108ba224497591548887110c18a87b709a60abc14c88050ffe1eb4414802d10ca042c1dd83b90f4a1a4a3dbc8430f6e0aac53c8c349087110c40ac4c910291e96216852505ea0fa43d281328f6f2fd42218d791761148e18a877b224e44d2221d131062a110c3db8db1100e0a641558bf48887134c1578299100a1ffc3d68829005a21948b5810b021a0ee41dd869302da148c24084428f6f44c461a444385ea04cc22188430f6d44d63bd8807044a0a6c1268257058e07c47895131a26a44dc59f861922612cfe59f8db0a26336c4403877b22960c5411282990536093415782c703e244c28a5cd8503aa448c517513796420c545d884d3055e44da895d12b0bb945068b79188a27707943ba51358c3244d289bc299100a1ffc400882910ca44cc1dd86950c962c3289ad1351b621f8c3bd8807226e44ec89ec315165544ee58b8feca26f36c4403877b099244dc157922903ca2b7a89bccbf177544d65908c40a2530b7c2889129095d44c630a8ff4a2570b7c28884af08da4c5c894c1ef0caa04a2891c0230ef12b6e072885902262b6a7e7c6231fb93f0631190269edf188c8014f5b8eea095c89a4de989860ee26f3c45d224537962198eea9bc737545944ac1856a134c56047438eea1d0a6f0c23304412b062198ac09bbf1fd48a892d69bbb08c421992c10fc21fc45a64ddba08e35b471e4a4b8fc6201c5254af583e62bd26ecc62121d932ee1198cba9baf0c541558b8785322bd43ff81f3170d375621892c09ba3306c15d4dcf84ae08926e6c623214d372e239846b04cd371e2858dc588e60f826e0c7e10bc536fe5a2829a9633340c58c4dbd8726090a55ccab9077536e62a88db89b7715443bc8db990a620fc8df88889b6f1544692cd2518f136d63118fd49b6313246834daf8af2109a194c8590c2a0ca26d5c6151ed9369e2638d1298ff08cc63f4da38c463fb26cfc6231f89366e11c8b9e9b2f414431190ba973f10fc0b48b9f0775364e2648d12964f1dd459348a5a42e229434a4d918c2a3d0a6c5cabf077536163038d8180121d926bec431076535e62188d2e9aeb34642b68561155135be12b930c9adb0ca442c4d618c463fa26aed0451a9b188c84e405180a20f726a3c3fd234934be51f91a5106a34861f192a89a370c548934d1988522a4c213425f86ee097a3b2c66f0ec9344e3bc8d0790a620ac5564d0389922aba67fc7e1162d33d63118f8899c718847c64cbf84662c321bdc6dd06f62ce25e9c3f909fa0f7a1fdc4fd07f51d965e9846f0ec932f607d8ffe996f03ec8464cb381f64292656c4cb095132862698d6897e310c45f84c9b81f6426264ac0f91f49324607c8fa2971303ec5c44c8d81f603e47c24c8181f6403263ec2af013d317e1578a4098b703e47c04c5581f23e0a629c233252d2c9630b8b2498a345ec58c4c458466200e18a8b0d10064592620c0fb20312ec607d8bb0977718645dd4c3f8c3218547c54c3581f62da2617c0fb01f23f02083c19f0342041a262c4c5247e04ca60bc3150ad12e5607d8b94980b03ec8124bf58c322fd2600c61520f128f68bd8a3c97eb18548184bf38c2a43ca5f8c551236e0f2e26383ca8bcf1fa42f34bef887e2b06560916a97ab1e4c3f04bbb8c2a407a03dc23700f52ee611b82229763185430c9028974703e47cb4b9fa52201ea5cdc61521512e6611883151891)))) (q (q (ReplayFast.packedGroup 6 0x11748cc87b11b3d46663118fe0992f153c64b51418bfa117407c8523005600345e78db50a4636dc706c62321e1343e0f0829a9787008c18b91409747148c68791b7174641b425785110bfa03e4291802b001a38342378bc30c2619ec26491990f4e0abc83c51999e6e421c15783fd15be325600f8e36978711bc20e907d192a3cbc05f8263062a095c2a98bc29c1b1174015800d1c1a184c33d91989c1b117430691990dd60dea5d1c5fd095e117407c91b71a1e2e8c7d083fd1c1a1ec47ca846f1e0a349600f8d928f63153c69243cb898e2fa41e54327872a17e41ce83270f6146de07c8adaa33f153c65a506b8aa241aa8ccc4c91b6e41ac833912b855e1e9a5efc3e317bd35e626488379a72153c22e88369a1f148c015800d179e343c09b8adb20da418c8aa8db69a1f148c07c8adb1f31325656d907695c314c42714a8785162a1a50fc46f0bf91b9690686e48a4703ec291476784aa3782291c5230ece287c6e69046943f148c57087671a7236c42378a1f0c461884793904f0a221de400f8c94943f412c8918f408ecf1d9c09b8adb15c2148c0158005193634e46d8846f1a1e18847a28a1f249e3912687c523005600147a08779143e007c7204c9ba33e429a570c0fb19362b842918d5c95c31d9c6bc8523208e18945704c9b8a46343c25091991935343e2918767026e2b6c6878ddba13a18848504d0f8a461d9c6bc8ae10c42429a65ec5d10ea530be61786230c4a43ea617ccbd20c92e6e312862322112e26895906e96bf20ac41f8b9a96b7188c87e4b3f8c4643aa291c7671642148a3b3c0fb0ecd1ece6878ddb1fbd1d9e3b38c2f0ece1ecc3dbc7b70c422d7a3d9c7b317112bb6310904e8ecf2e242918d39167e36c43f1802b001a2bb431082330ece485c5e78bd116b546d63119046a33f1884855514d8dd6453435585a709c546666f18522992b216471386231c812f465e8810e985f1edc3118ba2971332546178b890a46465e58b8dd50fc145c607c8f9a992b132459f8d7d19292cfe59f8522a27718848604d2188de0f82647c233191d345e311911c98d708cc65f83150fe244ec6124bd18c1a2dd437583d906f70dec36c4699853a1a625bac6eb037e18ec1488896964f1aa41a882ba8f6703e4593476781f23eba291c7b30992345c3b3852318d62dd47f9802b001a2f447fc8bcf23052f4618d855322e22fe4276884d10960f7c5e88d20a30718847fb4d178ece148c63580f91ef92bce3108f228a47345c3d98db10ef62dd469c846f15e631ac015800d0a4618848c18bcf200d345e5ba87b31a7211bc635802b000a3c7c6c9801f143e387a579cc6b16ea1ecc8b08db115d600ac0068621232a2f3c3bd80051a2e2bcc12b8779143e089400f83171c49465607c8f8ca30740248c98f14a2e3154c60c8b77109a44cc331822498d72dd43b387b3230645c469c846f18d5464e12b8bb4a31f16a420a4c6b9b62201c3bd802b000a463c3bc801f243231ac713518f98d63c9a8c4c01f1eb5460e6d88d3908de45c4002921901f23c149278e0ca2eb2f248b9c43525c145c60158c55800a2f249708395074e19bc1324b758f661d9c62a92930056001400483af16ea00ac00280f91f2a41146d8882f8ef620ba62acc550f6613246be901c98ab1d9c3d984c91afa31547f68ffd1b62148c3108a332041456633d914ca297188481047678f661d9c8a5862322e245848b49158a2e3188c8b091730c8245c28b9c62322c200ac006861322e645c6264802b000a18948b884af07c60ee4412882b104e44cc403917917f231ac85d51738d0218948b8cf7522d3008c6c9516188de34e28aed1ab031e106e20d88ce9a73132469c515981f23c328a6c6eb0d5d452e3d9914b2299455622e85fca29b4a4c31180f91f89452e3b3914b0f6522465fc884d1122214a8a5c62322961324083909ca29736c4403877b0056001463551358c4a40e2898c67b1b671bac36c47678ece188c5754d1781f23c0a3b3c7b31a2e188c26480091a7211bc78f8023224635a4429842b18f22fe429d87672075345e3d984c9020e32a6311901c943f0ff410681ed0c72016424f931c8f6703ec0158005143e1ecc620411f823e07ba620d0271b862f2483747b3943e03ec3d990270f6e001485392191cc6008418a87750c4a1fc488491890bfa11bc7b147b3943e03ec31287b2987f1fc48c447b3a1d61ecc8844a1f8c46310407d802b000a36cc68b802b000a04dc90c91351952188489885fd164e11bc50f801f187d379e3f8880518d536ce6468fef026e2c9c6f34c418c4603ec01580051882452c6d94d1781f2345a8a5c00500561ecc89bc621226144d66bf8bc9208d44c68398dc91791310607d8c410f66379a895c62120e5345e68b8bc91f2d44a61fa8678995332a45e48e2c9b6736cc5e49060a24f1f3413390698ac6108a6f3c62120552cae18b8b2a9bb718947cd4d918c4a41126c2c3171f4134ae6958bc91f3d35d631090069aa311bc34b4bc9a5c2081c0e88bc9039d2e461578b909a1f188c3108f9e8083306c0204cbd8c4241a261fc7730eea458c3f88c6a96eb081c5ba4bef96721b625f1c3750ea92dd60e881cf16ea07bc0f68c1b0502091c1bb8c6104792e6e3fa84311bcd2d9e22f840c96bf03e47e84b2794662c9a5acc6411ae92c9e89585fc95c3) (q (ReplayFast.packedGroup 6 0x1d1a9c9c5d707c14e469c7800f11e6086c47a538f91f6003a55ec37715794e3629b83dea717187c0e75389926e003a921c34906451ba692186e8a70f16bc0bf53858ea61b629b2c49f26c94e0e1a782baa703008c3ba52358c3248d29b1c4d926c51f6644382550fb14df61b4818c94e30bdc538512b899644aa65cccb909514dee7848f550aaa3da28ecd1d926f34de42a8855321954de686a8555218547667df8fb50a9e3eca7c1d1d91f1e3e142a78f82a3b347642aa855320312f1e00d8bc6a6eb420c7cd855520c941ae83590751f2e1554830506ba0d6154c2a78f94a0d741ac7d0535b913a4d6a9b9c59f082616029b8c5f30af54dbe7c6873d1f114db69b490550996416a9b4c4d3099241c29b3c52907b94d9614980f2a6c719fc25f536186ee0a1c08d535d89fe04d4091535b8a4e20829acc59d0a4e171c133532fa65e0f529abc4970c694d562488634a6a327ac368864713cd4d362648972a69710cc207534786e60c929a0c63b267718d414891eca6730de41705337817e0c941b9815ca66b0d1415d53338ba21c72997c3d7159e12fa996c4c717d94cae2e78474a64f182c17f83030c752dee1ea83d30a4e2dea95ec60b25794c960d680b4a6370fd497d8634a62f11341e9531584a6095c837530f9326259c3238996a5ff06bc0074be1a35e2f820f3c2c703cd4bde11887429697131c5a552f388de2cba893c061224d1c961b287248adf01842b74b758c2a2dd268cc0631a31092e0d1824a811f1d7c04742a98ebe0aa2124c60904911c463ac87108efb06bc3be48758c8221d261ec6151879480e30a920284e711f41394389802a0e22366c67f0d9936be0348dae965f01a45974aa9978640ea2b7caa90ade3462974c2ab14b14b8e3118e06a5ab0c0415e52cd816614ec962c30b257f06040b252b98a760592554cd190ac62aa2956c6231d154aa63078764a54b13245a552a184a6307a5d6c1ad17594a6e1a38322a5230ff431d528b89364c0293dc315053220048998b0c979318645e452738d2e08340f68a6908de4b52935c1af0c8201fa92fc6231ce5496e311911ea4b3450c940525583da07bc12682c724f5493637592e1040e19d409f83f5263948fe129927aa46b084c00981d096eb1a5c1fe8b74a467188c757522f8c463fe2916c3e317d9489e23783dc8ecb019c3b24c3d8cf630f26d7c6411b5d2cbe3208b2ea4431dd45944c69a266458c6345219833e0684084489b8a9e226a37fc7590eb61bfa908c63b241b0a4433c489b91364b5a905c6c90d861edc14d52038cf61bac35443cb87960a6a900c4a1216547fe6718f88a3fb3b3c3108ed2906f131c41b51fb851e03d28f8c5d10e9d44de576904a9a0334045da47f38e7a1fca859c05b0a4642bc3118621209246dc85948b38c4642ba3dbc8b30e050f2e362870280b71edc02d83cb173531060108e608f6f016c1e58b891882016c1e58dd70f6d2bae575902a9883016c1e5802b000a3104310902b000a44da8bac2531ec52bae3109026838318948ba405b8382016c1e587b10c4a2baa8ebc2f905c146561c08754a2eb188c81c51718c42420a570c6b10d5622745704d2b9a5640ca7cfc621208134ae310902e95d7148c81941c180b60f2c57581c115d634ac58c90f30992148c004882922f631e45fc84a70a7613b41ef83e3076a10ac2138641206934ae5758d2b038307046e9c5231fe134ae58c85230f4a406a575cd2b16322bac31091949497131c5258d069b6f1c4c38d8375064536068eb918098ab189477b4c1588da0f8202dc05b0c4a016c1e585230c46444a02dcc151b6e3154291805b01f238bc7cc9077062a36048c48f2e9b0341dc6c0846f0c820f8483e84ed26f12d2e4298b4a98ab00ac62a8c149b6f0f2c291802b000a41ec6e98bc89a7310cc75e4d2ba2e23e7a60acc15079634e46d88c2f08ba36dc69586250c46016c97c8e729a5700ac69591718c4245c2695c00501f234aa7cfc0f91f3d044e6a491b326ed016e42c82130226016a87ad0f50c4243c260ac0f9005600145e492e122ea17e41ce85f1182a47562be8028a3a7081c0e751c78a4643a28e0c2ab170d453633d914c970f0c5c5c351bf85560a5c4038db0a33745ec63c5199855e40c28a0c6231cfd44f67e08feea233188c7315115900e36e2879c8050fe244f2787c12101913c2e18b8dce992f131c6834c2788660eca5f4c54f17a31de4911883f237d2e8e0688227240d2ab62638aac96b70c5c8cd48698cce1c0a41cd0ff0c4641b20e0c2ab0381209e42a84f48f630aac6d887e3100e178c14b81db0ef11e9e6db906287970f2c5d1852309cf188c87f43cb895e0f8c2fe845d1746148c015800d09ce184c340867b079636043d384c90f622fa45fc47b1a2d23dc23d3cd8101f21e9c3d884c9055e36c41dc8807104e0a648bc886918f21bec98547b197863c3a3d3c0f922d23c421e5c0f90a460f2a0e0c1c11b610f2e26487b107962fe43d3884d10722e1415790f2879743dc1e591188f633f0c64b8fda89cf144425785fd01f22e8c291802b075e003430691410f6211bc20e80bf06f614d45ad84c91e160c642a98c2717a2139a785c62322292d6e7ed8bc31e151ec65d191410c1a12bc2fe845d0a2203e41d785830f6202fc1bd8535099236dc5ad83190aa6309c37584e68f63) (ReplayFast.packedGroup 6 0x88c52687f10f26478c204847514510e361c683a6879306a40518d7a871b00541c643a78bf2180c0d4806d08ae0e8c0e593ab010600a405181ab034a069c1ce8395064635ec6bb8d3319ce057490e84330462000c25243a38352072c9d58083005206940d3839d072a0e8c191815d000610621d1c1a91abd087e3aa8c7a8353020c01481a5034e0e741ca832307924eb2041c8b70146020c07c83a7043e35dc6bd81cb0356069c1d181ad003603648f48cc10aee360c11b81a88747020c07c83a70146087c6bb8d7b039614ec25b801914720e8c66044b7814634cc0d581a723d2330411884b70aef10dc6c144b78a76028c0d581a5081e20fc3bd8221049a47540d4c53b081e20d43c781ab0352339c8f1838919490e9e2ba857922e5087e051808301f2087c660853b034a06a46bd8433081e20ec8bc812509da22dc1d344a595ce32921d3cd7f099212921d1c30b1752360a10fc53b035606940d3839d072a01840ad8577064a35fc2bc81cb1af6132404d842b1571020e29d80a30356069c45b8d7f096e0e8c03187b91aee020c10f801109da329426484a50cde214c9278ce6810706ac0d38a830106025a1d1c0a3074635dc45b8d7f240212dc29d81a5074e06a43378b97024a339c27684ab10a61de400f927319490e8e0518cc1116e0e8c11b8d828747028c3878d33073a0e9c123801b0c3e0e8c1ce81d3057e06b4510470f814633041ce83a7036209040d880a31a160e8c0d3839d057605a45618911056a28846c745ff958629d40818ac888b30aac8b540a3916e028a20cc61923a50f261ce839500d20c8a1e3c3c9097d0c9e0fc91448147312c1e380f9014600345109201064e355c3118da4864f0c9c00686871b3a2c54193867d19da352a1e3c0a3189606940d48b97024604940d7870f058e13b42ff8459083245cc1e38da1142e36b46cc4a17800632ac3208d111142323c69a43c781462e5c62581a50352048c09284ed058e17fc22c8419035e13248df8a17094e0a744258853229e201c14d830b005228ac20f83c69457000c2f885f90afa2f046308a2b1a7a18740e94a2b89924b5c454843f198d106616381af001e28ac193841924d628e2515c1a5034e28aa22cc1af034a069c5108c7108b228ae0ad8bdb02b911660d78a210c36180c2fc800300d211641eb45ff8352069409284ed02460b1c5cb81af0146312c2ff85f1034e0e7430185f90986138c2538853100e0a6c1858a2118e2056c609806908ea1c62510cd9d064d285e0d281a90246049416384ed18c5028e62581a5073a06a405180f914420aac1578d45111e2e5c6698123024a295c16384ed195e285c2538853100e0a6c1858029182614ec67c801f2445285e0d681ab034e06a42648103020a36a450b801b01a6036467c4a2181f2312c0d581a5034e06a45108123024a0b1c2768297100a45ec25384ab099214ec6d4815d07124e9c657924719f1288607c81a50352048c5a7812481470e741d182bf0bf217fc2728c4b035606945108d27055e132c52a8b33073a0e5425b83230cde00a466d853b01461d02510c5f90bfe139462581a5073a0e540d48a21145603fc0828a8102720c8c54a4a2b855e0aac6a285f90bfe13941ce839514ee28ac29d93a49457069c0d28ab1035628ac2f885f9160612a42be88530cde1de40518cf894ef17e42ff84e5099236a4088c3f1022128861ce83a3057e17e42ff84e50356069c0d48ad90992132c6d48389195e29f453b8a2100660fc456b4a7d8be206ac0d281a70bf206a4080816914fa334c09d87b90afa2a4256cc1a5034e2b64599813b027245f2625cc4b0e1e37243108dc2a74f19bc03284b6a2e70c9c0d281a7073a0e549d4832500d2056a6cec1c919db190425b43278be20c9a625cced18963722676cb9700b63674524c3f1095d28e600280030be206940d385f90052056c2be4445886e094c2224a298356069c524807514511c3e0d281a9236e144409241cb916e45cc25b8065039513be032815c8397357c51c93a7035a06940d3839519da12dc007815b02ba072c277870ea2e74e9c8b98d5ea75f1e343b64a39947215dc9d453ad81f205729d5c0fb19d936b66d681c31b4131861ce83a7048e018463053a98be20e742fc8395064a15ec01451d580ca031a25bc5f1073a17e41ca84b68aef06940d3839d072a15da6afc8b7172e33b62f8839d0bf20e5407c84b690f721ec1104c2b843218e251cc5f10bf2160461544b7864647520daca39036910d6010925888330e741ca8322812305741914083a74e10d404183af18c210640488227096e33b2615cc2b005112de0d684b699db06b49d4800f2402357c3a18ceca75306ac0d283a7072a317221ac083075e31843378435275112de007802b096e184a20cc39d072a1064320832500514ea697093a7873a0e9c12143a98bfe17c40d2839d0c060e5401483a9064512de1ce839501fa12dc9d2c32300512b9e0d581a915cd1c3e3878d4a97b345ec8ab8bd89017202c37353a38b4a13929d0c6170c754e7e5d5805ca73b07bc14181f0a73714b429984bca7330a3c07b539786360c5c7bf427b8c3209ea9cac5270b4e099a959c38f0575477e1bc812695ff17043ac827f0cb6477a461c5bd0df21d14461872690b7138c95984e48ab310242c5881910b61562339c67315fe))) (q (ReplayFast.packedGroup 6 0x3296006800b02b60d040d7864b17da1cac45a91db231a3294496890d123217141b086f9030e1d1483e8d55216932960d7807517fa3b3475e8ef913a224dc2e2836d1786063a4bdc345113606140d686110c1625ec9924c7b97da3b347728eeb222a0a62630c6111136061430593250d520c0c0d69382989708cc18b8ea4987706b41198eb2981b437418b908e97fb3be418b8ecc97db06b45e48f8697c304f45ea84c715612f6e0d68fdb04663e3a5eac13d1fca0c5c7d6489b835a02d42d085ab030a16bc1a88559035a1a7c396889b05752f2611882331d39226e005860f084e184400684bf07220bfc18082f7064a058c44d890313f60404492489b800e002c04e81af035a3e0c835889b122224a448788ef122e24643ae827503f20d6c19984849137182c00383d723b2226c5e48bd5020223fa5eac075020223ca5e4c97300ea278a44dcbc9138a04f474e8e991d36226c7514bc9801a001c005810109924e3c09e8e9a950f01bc038896e8ab306b49928a870b5616bc2ac4a87869a0614308860b035a25ee3548303057522ee30586388d4306b41224185835a22ec0c2806d048a1a820c2c1850b5216940d68bc90ab325ec12242cd8b6e11e42ac41858b5216940d6897b048a0b340c2891092f7001c00581ad012e2a1c04e42cd8b3a25ec2d485a70c1e002c44e84c30b0e06b4122818512fa0d0c166497b801a06b49b180b4917717d42f481ad09ba02d2350c1850b5224442d2896f00e223645e4859d12ee001c005809d001a06bc35084330812415c4b88bab12ce094c7a580bb1262057409d8fb68d4306b4307800b113a16945e4818512de0b44261829d218a06f43f087df0f5a20a48b183b9016a183c2d3800b113a2f2484d81af20c616a40c2891112fa0d0c261829d0b0e1a1c350872b12f622ec0858521261247845fe4bc9830a169c4be85a512de17d45acc64512f227a62a486789377188c76e4185835a061405a46a7835a08c4168d00f0866406a166c29d001a002c7728eeb1d9a2dec52087871d3a22fc0ae819302c619c41a286f50649061630785a70b4a001c00585a9013a167444e84c3053a161c006868709b22d640c2832f068a337c0b182cd05a227ac50589cf00ea04f474e42d1835a1cac45f878716f601d44f282311f050b36005800d02c606b4492892b12323e0c37d8ef918e63f6a0c2cb590d421a1c2d385a90b0e06bc0d682bb05c60bfc18082f7030a24ac494890f11de245c3ad83410e5609d40d088bb1182207c8f086a705a20b348244185835a0aec17b82ff16b2136435086870c1e169c2d28007001616a404e859d113a130c14e8587067e26ec39588bf0f0e2dec03a89e5030a27a24ddc1af13d6258c4dd807503ba3af25acc6a116b21a1c2d385a5000e002c2d4809d0b0e06b45cb833f179227ac509807517aa0d1415d839105c60c041918909026e149461d4bd58b3a169c50585a513d613642d4860f001622740068cdf02c6273c8ec813d08623a625e4c5a50b4e16a45cb833f09b21a84343860f000e002c04e859d113a161c00681ad0c9627944f48185068a337c0b189c11f061bec09e82391d4506160d682bb07220b8c18088ff0a4a061437a86fb064a27022a4c1ad0a912e5e495864b12392dee7728eeb1d9a29040b74b598bea17a430880070c1613741eb85ab0d512d3e1b9923a969b09fc07042bf87360e8415f4b3390561f8c412913304622d3258ac5c907c12c0e1f08cd10b92099a2fcc125025614cc2fc4ae78322049236fd21b0d46141c1d68a270b922ad4668855f04cd069e16f851107c20f7c0f881ef0c66069c5d886de95b3072439c4ad78b5e0d5c0a84acf959e38541578e20959f0aac15a8e4287870f0c53e83de959312341ffc3ff07a52b0e2e783d3091a2a0255ac4bd156a13021d5c61707a611441d54abd87fa0162558cfd3062e3e9a54ac02304a63322549c9b7001d2a463208764805300a425e461393a6184a437c6090d46141c437402980524cba020c02900812a0e0148abc950300a45bd4a7d80524e5253bc02926c129d6014935a904300a44104a7180524d62536c02914e1295e0148d428adf00a42b74a5580522f22526c029224d1dae014876a947300a46e54a2b80522d62514c0291a3121d601488748f9b00a43e64a2180522a4a26ec02909b91c160148704847b00a411e4a178052303245bc029159d20c60148830915700a453645e1805217821d6c02907590eae01483aa874b00a41d2439f80520e7a190c02906410cb6014832c82af00a40ab432b80520caa451c02924250b0e01482c284cf00a4133411b8052046a437c02907c2172466884bd14be21ba3dcc54f25451c3e00891f68cdf06445b98603824a17e617d81348be32f548f1403983e600e22bbc015241113be14e88aa878f00141e344b78a0a49b2252c54f11450f261188cd487534b9c1dc43a78616462a13dc01304f50e8e11892cb19ed0e7622e915e872b2f843b7438d84a6259a0e5c7f110ee0f340d5c6590ca106a61188220834f1a0436e41098066042201ed3af0079028e2648bec8107117c43f40298146020c0d493ab00520ea466041a5899235a2014c1a92756020c014839d072a06ac19181a5034e13ba0d5c0a319ce0e341e481a90746072c04180290616028c2f881ab0c0634cc652823101a6) (q (ReplayFast.packedGroup 6 0xd644ba82ab059626944cd810111ee046417d8115134e0b8449a85bf0a261ad427a49758c22182c35890b0913706bc44d414d83ee07d405c86110c161ac40d78915125624840d9833d05561d6c0a689111b1a230440f835904a2244c44dc28104c115661fe84ae89e304144ad41858172061415a89af122a226c261859d0ab226a409b8c73027a13c44ce489b8d0e02e42f981af134a1a2408089ad11ee193c18486f303d61d8c9b64559817226bc308800d035e002c30785a50b3a26a444d85590b3a169405c8915001a002c1a386a100da13c40ae873b268d226e00381af001602744b487c584623af239dc0b9134226bc1a185870dea1ab43388969117e1a843c3806d02dd06160d781850e760aac824473b8172161c4d7891506861cac45f878702de01b411886a112d1156638d899d02c61bec7d045478172184430586b1000e06bc1eb85b10abe4db20c2c0b90c22182c0d78137030a0aac18a8915133a05a427886b120f113c605f8611000e06bc005860f0b4a1674389837506460d1c04e8ebc830b06bc82440b998c2003400580b90b3e183c99284f11a760d1444d86110e260dd4191815d030a17a4901919489e31cec05c859f18c217a44ba84f10a8e27a43e2897b140a1bec4928bdb027215644a14bdb8172167c63084f1001600344ba81630e762c4e0368b12940b318405c859f0e7625d4278854713d21f14036800b001a058c2f48919140a2c4e11b8bec940b27240068007001604ec2ac93888f8b002c0068163125a28344e8813d0df61f124f4c54718c202e42cf897512f61be437b89c892f71cec278800b001a318405c859f12ea058c3e2897b02d224624bdc1ad04620c5480447c5835a1f122a3c4f10016003463080b90b3e25d40b1873b113606b449589cf141604f42a38a150dfa1f161188f8e8a8f226c0c28a010172167c505800b001a31844ba81630c2215044e7892b027a2ac42518a070c164c9435483030bd206b436792b30ea113c6005800d18c202e42cf897502c61cec30885411136061430593250d5217a42c384f1125628044e78a0b067e04f40b78ab112f61f142a384a30dfa46345038a150d9e1d4433683590316251a278cc610172167c4ba818513d213c44e289fb027a1bec4bd49e98016003463080b90b3e25d40b1873b0c2215040d68919124a1bec4bd89e9089e3e0c18a8233216925ee005800d18c202e42cf897502c62f6c39d44f18e760d0405c859f0c22226c0c2860b264a1aa418185e90b0e06b4278897b05760e3c58986fb0df2250c506835f02721d440b786cf0f8a28148c685bf03152c4e0d686111136061430593250d520c0c278897b05760e3c39d834118c202e42cf89750bd2161c4e489370dee16ec09d89d102de1d443e286b50d9e21544e384a30a2613ca4bdc4f10172167c2f4897b0df61be42ac8a0c92f7318405c859f12ea17a44e486f713a215661c0875289e31cec1a0800b001a318405c859f12ea058c308889b030a182c99286a906061a1c2ac85f30bd2161c0d686b7116a22fc42a878702de040415d838f09e227244818139026a250c0cc89e9000e002c58944f1801a001c005813d02764e3c9c48117138e16d4251851309e11cee05c859f0c2200342a08c61264a1a1c44d8559030a25f44b9897b0e7530360b78b598f8e1ada4bac00d001625d24bdc89b017218440c2860b264a1aa4181860f035a4cd469d473b801a002c39d896b12eb0d1499b473b92ee2444006800b061604f437d81630d6e3ec47e988b5061e128c8c68975020223cc08b89310b76062a05ccc61113615640c285f5000e182c1eb85b112f602e44b7897d122225ac39d807111b22d6432287b712f12d665ac8c0d086630ec85a909b0636158c7d44c3b862e0c547ed856321ed2d662b0856516b22db418a8fb708663f0a5b6d08f0866426a5acc43f086e422c18a8fb28e77156444d80b912fa3184488834312f625ac0c2896f0c16001c005809d0b620f5c99286870bea161c5b686f50d6e22fc3c3816f16b21cea5b6c3430b0e2ff44f481370ac605bc3c388bf0e4e0c5c5b649e98d4e3b5418a8ea28d4f0c6c18b8e96817325ec30585591136001c0058c61013a06142d883d7017224ac4f589cf00ea1a9c5e485630ac227a418d8c3a979306b41198b459d4e10c475449e9835a2f2474946a797fa1cec2b28bec817325ec2ac80070016318404e81ad0d4e270405c89e917fa32bc18b8231200127a605c897b0d4e3184003800b0ab2027411b89c1035a312c61d40b992f61a9c4e08c61123a161c14e818511364c9434380070016156404e85b10a762d142fa85650172191c4f489e68f6f0a4c33c40b997da04e449d8bc50e762a1c47280b90436262239dc3151d991a9e30585591136001c0058c61013a06142d883d7053a192c39d855d0ac215943538e9d1d9a0c5463d473b8b0e4c94343864b053a061444d8c61000e002c2ac809d0c1616c429d897b168a1cec1eb8cc7194a246403a8ecd0f6e0a62652cbfd0d4e158c18d8bec968b0d04308860f0e2a32940c08cc10c961cac45f8787198e2d1449689d100ea2ff25a2c64b06821be448c807502de3b345a28298998f32bc77c8075123133064e089ed0df232bc11b8c3a995f06b45fe823120693296006800b02b6329448e89c113da24ec37c813917b5) (ReplayFast.packedGroup 6 0x1c305800b0c1e427c7688233113a1b441eb843f212521b62f985e90016183c3e68561084d2186119843125ae27ac4f288250df64b223ecc311012d1ace82184f18c464242241c2ab1f5905363f887c1028501c603886110b52182c05c85af0d620c4c03885ad0b4618442d4800d097e182c00383d7017216bc35889a501bb03742648aca81bb433426590d880e302e40d68071029a037424184f1134a2184144824504860d1c3ec859f0d65218605c848309e2269400686110c16053406e86b1135e01c44b4823110be150443091011dea132464390d890c32694003860b0d1226b431983d509a6132c866485f800e182c00583d7013a3b6c2698ef489e3053406e80b9090626bc03881f3000e002c2d2859d0fb20c2c2788969013a08c4430889b1dea217c99848618c1e002c44e84c30686161c34384d90e5622fc3c38b7a8fb326a44d78611001a002c307899d0e36058c09e86fb1fb513c6308860f068e2574389837509e11ace359873b820223da374c9a90c220034005860f133a1c6c0b18be123b1120e00380b9029a037403885f50bd2184430581af0016183c39d8313113a169435584dd060e120c04e8097044e0a248f680e5055641243a18f3e89070aac24146b3860a001c005809d012e0a2402691ec89073b341188b6d0da105ee1558ed0829b01c405c8587122a05ec0a6892b0c5e18c4494891b0a420bbc436868b0dd105ee05c8915029a24ac19e892700e2161c005860f0e7622742d2859d123a1acc4928483071e0e6c1cc91ed02f61f6444192410e521cac37d82ad12322db41a3889a8fb306bc430826112251cee308860b0d620c4a359c927123a120c05c8915029a24ac19e80710b0e1844003860b035e002c30783130d0e1ac4355872b0b3a0c1c45e86b30e361c4c1ba88ab0236027448882830462244c3ec8ebc8d6716744ae8974829b02e448a8611001a001c305800b0c1e16842d385ab097e109c492892107ae1acc189873112ba058c8ec82ab09924292038c0b9001a002c0d680710b42037448a890f0d6606cc175891106aa25740b18919066205340fb89270552234c188c28b048507de1aa8185835a0a34121414d861e0c4206ec5a70172003430885a1097e002c0fb89a5135203741c9839b030a0534191870b02ba26c408088f7022a045c4cd89a70dc21b1c2519102829b168405c89a90b4e269430580070b560f5c006800b02c6267409e814c830b168405c89a90b4e269430580070b560f5c006860f0016109c30884bf12ba058c4ce91d9027a06120fbc5a10d6607dc1a5895c83ef003435985a10016058c0fb46b38e5a0c4e1558b6283ef169c1558105216a3ea40fac31b1389037630580070b4e16ac1eb80b9001a183c00585a1084e184425f89a5135203740b1899d027a05348ec818589922ac20a6c72d1fae134c7db40dd8172169c4d28007001a18442d084bf0b56002c0d6834b12ba1cb4121809d12d208c477a84cb1dd501c605c8587001a001c005860f030a053444e85a50b3a0c4c1858071135e24544a789a113520d0c0cf81f503ee07e4359873b017e257409b815d068e060404e896904623b940b784090f962a544d1878101ba3a2405d88dc8e7702e44d7875b0b0e18440d7860f0dea1c4c39483751182207c128826113011ace05c891507260e6c4ae84f1864604dc39d4071862605342ce85a5030a161c27881f503ee06cc4b1897d122225bc3ad833d033e25ec1ba86b30736257419186f5026e1ca445f88c10f0e207c0b7825100e2259c14288d892f725dc4be86110c1e25fc38986f7055642d2359c33d0bea0dd40d7867904c225e44b3848304aa1aca4b1c611000e002c30783470d42257403680970dea1c4c1458375064604dc1558587035e258c495875b067a1ca49208261122609541288d8723e5258e0cf833b02de1e1c8d488bf0ce206bc130899704aa09446c491f289e318443078963121e0cf415584f111360d1c4ae86f50e261ca41ba88bf06461e1c09b816e92bb003400593369137001c005809d1d9913c603682310d42252a189c14d0b3a061405c8611001a002c307871b02c60c4c4a78963121e254c44d895c8627002c006859d02c6183c308871b0b4a02e40038313013a13c40d9897d122225ac4bb889b827a1bec1558fb089e326744b4823117f90c4e2ce81f503ee13c4005800d02c6183c308871b113a02e418989af1256273c50582ab056a04f47d28fb117aa153c26c8fa6862707dc0fa800b001a16740b180b90b0e1d6c4ba819f06860c4c4ce89a9027a1bec3388fb111820c3c40f43138eb607dc0fa82ab056a1cac460881f04a20c4444d898486230c441898fb092eb002c006859d02c6183c44e80b9122a246449282ab056a1bec8518fb1217e154426c90ac89e3183c308871b0172161c1ac86a100da13c43ad8975122a2464492833d05560ad437d8d95118a1caa4bac75b0172161c0cf834323e649048d4872b0ce205bc15a831b133913c6005800d02c602e42c389af1256273c505833b0556067c09e8d0d238a05ba0a6c14d0172184430586b10be60ad44d78915134a1a2408084cb09a626b447b864f061207ac3798763219905360c280b9029a253c278890e829b02e40fa81f7029a25d44d78105140125d60cf80b90b0e06bc3ad83430e5622d44608855103e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bd418f8729125627f40c2809505264992495c06d035a191c4b9808b048623a4140875704a6263245ec0711106114c04685610a3a1f642d8844f03ea02e444d81ad0c22182c3588c870dd228042fa81af0c1e3e0c389837506460e6c1a389730cf209844fe898d0c8e09548174561817206b403888830c22182c35887d9190e1ba4046859f13c622f44e289630a8e15844954963835a01c444180b90c22182c35887d9190e1ba42cf89e3011a158c495c2af035a3ff480084311ff522f6003800b0fb2114c2cf828b0139226e0468071035e06b41578fe8910702340388611001a12fc2af855d017e151c4e7868f1389151e0d685468fb3114c44187d9011a01c40d6824512e608dc157900091070234347810512551476505868f13f5114e30880b90c161ac40468071000e06b42d683d708a63fec157901288a7184400685a3097e182c00385ad07ae02e43588071035a147437489e313f610cc229882d8fb23ac2229c60f0016168c2d6842700e218440d6817702e6114a3ecc08d00e206b41578ea48a3b183c00585a30b5a109c30880b90c161ac4241c08d00e206b41f5cffd055e407a046c08d00e202e4308800d000e182c005860f035a16ac2d085a70b5e0f5c21389a9097e2694374872d0e623e0c4ae8162811b01c405c8611001a001c30581ad07d61ac44d2808d0b5a168c1eb84bf0dd1114e6db8f82811b02e41f589a50c22182c3588071000e06b424187d9011a47d42ae86e8811b0fac24187d90dea02e4003800d122a2694308860b0d6226bc038800b035a26a425f85b10dd2114c1ea824512d2040447b808d02ba24d409d8b131d25023603880b9035e06b408a882d13360b8c18489ad0d1214740468ff5059e4012416c071017217cc0d68135022e013c4d388dd094601bc75547d9817200344d286110c161ac403881ad017e1f6425f895d0dd20e6405c8915134a1cec2f981eb02691f6603880070c1606b48fa855f0dd1120e05c800707d62694308860b0d6201c40d6899d090647d4374855d0abe151e9cb85468dd334a480684d32051151e0d69009062a3e3a241c0b9133a24544d780710c220034005860f035a26a40b1871b027a1bec7c743eb80e202e4308800d0016183c0d6859d0b520fac4ce888302c61c6c18a83171f1d0fae05c89af017216a448a85a5134201c4003800b035a0a2c4b4809d0c9601d4756428b800e002c0d68245068e1f620fac611001a002c30781ad02c61c6c7c140718172184400680070c16002c30781ad00e207d4241889b046625a412283eb0b3a16942d4889d1342025c1458243068e26740b1871b062a0c5c7e48431251e3efa1f5c1ad00e2120c05c889b046625a4122806d135e161c308800d0c1606bc35889a5190e0fac4d0859f0a8216b4045844f26da245446e83430dd20d1c121839305020a341918981135604dc129875687d7182c0d68071090602e444d823312d2091464389a500da26bc0fa8587035e10ac32289ab051a090c1978353068e24544ce8315062e05bc3e48787105a22fc35b8689135a18bc316894f133e0ec428d848107d607e42a38f929137120c03880b9000e182c005860f035a16ac2d085a70622268421383d7048a25a411c8bc889070aac0fac071035a120c44d81f50b56169c2d78311048a08cc3e6489b890601c405c86110c1606b444d85ab0b4a1ac44d2823312d2091422784532116134c84f489b80e202e40d6889b062209141198968913702e44d08071000e182c00581ad135e191432589ab12d20a34122824307320d4c1a38915012e220c2ce91f5134a06b405c8969048a17cc0d7810111ee04d4072804f133e0ec482187431e71120e241807101721844006860b035e06b41198969048a226c215859f0a8216ac2d685a50116114c44186b1134a0c2c1a3936d044646e412187f10fd61174140915710e245244c0927904a63d0244dc1ad048a02e430880070c1626841888431135e19144d5828d04860d4c1a388830b3a47d435889a52126132c390908d0aba425a441c99d122a26bc308800d0016183c4d481630e3604f437d8fb0890701c4003860b1106120c43082330da24c1c1eb84df056a3b42430c239086e1b42241c88300e2184400680070016183c0d6831111360ad4261859d0b52027404b828b04860d1c0b1871b0906137c26c86110c1e1c6c45e8fa310c23ec245ec86d212e041c8564483890642fc436c55510d90c46003800b035a16bc04e809706aa0c4244dc8830c16001c1eb80710172184400686b1056a424c21889e309920414854891d0b4612fa441c0710172161c308800d0c1606bc0d6842b0a8216ac2d685a50d620ac415a90a9209a08cc3a187cd048a01b40458453212613240838d8b11d21d5c49047cd92e6041448841f5856a01c405c85f30bd21844006860b035a07d42d285410d6242a484f823308961f348498245269907d615a80b90bea17a4308800d000e182c005860f035a220c44d8097013a0a2c121834703ea1ac426e84d915c2167484c871b02c6428c7d2855310db0c6c4e441f5856a182c005860f213e22748c3886d084e424c85f855b0ac642a424184c903e9226e05c86110c16183c2d485a30d62066c84f4883856a01c405c85f50bd21844305800b0c1e220c35884dd09b22b848458ec9046610fc368488380e2) (ReplayFast.packedGroup 6 0x2a2a4d4c4a30b6a35aa4bdc39b01ed25d664c80d892c71b3c933495f89162d324aec42b0c960ec41e88eda92b74c5479648bf803607b40f78bc7271601061bb8040917b181c934469ba30e29c434d486989264e62378ccc50a0e11b425d889d14ad0c262a78317171e12a44269133115a21a411242fd85fa0c2449086f0913714d424782668ff322f413346f1913601c430583070de222fc13347cd8f9a1fe4468495984fa09d44bc492b931627cc32e89f6924b0034003800b2721248600681230ba6049a44dc6cb113523fe31683dc9183064409148bf891e22f624886388c7b257c46b8959035e002c0d689650cb609844a680cb015218f478f489b87c21bc418482fd00e2099c00685d30245220e249848f11ae00cc4aa484592ae257c46b8007001602644a580730c9237da416c9d5093a239a3fcc03511f91f9e2158007001606b411381b300e6192c04c8eac8fb306b43ec82cf0556388a3ecc1af035a0aac70947cd806200dc47147cb8ba21c4a39dc9150e7626923e4c94d0366259a3c3c10301fe24823abc39104c11cb618785c50e591cc60d791d68e5b0c5418b841b8316106c3a246d18ebe09f461046a78b7e17145044541835a0aea17dc0710bd61a3451c868d0b9217b403885eb1146175c2e786a7001a1b440958611001a06bc005860f024a150417d82e106de26140b2871d062a0c5c7f346a7801a06bc353812b024a1cae1b793108da3094c12a8f748d4f1844006800b0c1e1c740b290c110da3eba346c50d07c116be0d782628b430dc413045618c2200342b0458787ea099a2c2c07107be13fc51c45618a5e14a425e4541801a06bc092931302551476308800d097a171c25f44df8c22003428183e10b92130226cc2312619120e12982550b09114e60581bc8767041408188ee8623124c04b43018f9a25a2168ca1314021a344d742a18c22182c0d680b506022c9a0ffc00d000e002c4e4813b27110616305849526ad039614491ec8173477c0cc408d86960c92038c0070016183c0d68071017216942d385a9113a03940c2809d011a0a844f5897d00ea3ab40ff8b44811b183c05c85a70b4a03940c28007001616a404e889d011a01c40d6891d12222e5c8008ead05a2137c8cc42a185420c440468071035a0ecc1f5d19920010ece07281850c1e002c05c889d0b4a023403881ad046e25bc21b83ea85430c4405c8071035a137c15083b320010a8605c81ad0622137c343808d067a183c2d280e5030a001c00585a9013a2274038858707660b4439586d1118208ac0d781ad017216940388ff10622067c046833d0eb616a42ce800d00160a8407f81691f0e23fc0ae881f0172169408a82cb13690ece07281850c1e002c05c889d0b4a01c40d6823712de10fc21b900a8623183c05c85a501ca0614003800b0b52027444e84c300e206b47548ead03fe3a9c5a283111d6213641d98eaa862301c40d68007001602e42d285a901ca061404e8ea5055e02320ffc007001602e42d285a901ca061404e8071035a137c41640e58172167407281ff062221b400680b90b3a4d8c307800b113a120a188c00d0172167407293630c22183c2d3871b011a01c40d69009055e40fa11dc9d10cce26120ffc00d017216740729363001616a40b1808d00e206b47bf82af1f1507d6284866c830b02e42d485a505150396307800b017222742d485a70b3a01c4308800d02c61c6c0fa8547139102e60388611001a001c30581ad017216ac2d083d7097e0394374818512e60c441224185817216ac0d680710c16001c1eb800d0b5e18442d084bf01ca1ba44f189210016089c03a809d10590396308800d0172168425f860f001616ac213860b000e0f5c2d78071035a1cb4398831112ba09140b18f83124a27944bb89c900ea2f243538cc68173023403880b90c22182c0d686b108a603940c287cd03fe1ba4643824483ff023400684530c2201c40728105097e157c2ae80bf0a8e24620c2c1ff0172184430586b100e206b4818808d035a02e400684530c22182c358807103fe03940828237172e3ac42a08c870dd103960468071035a184405c860b0d6207fc802800d08a60a9c2c38a011242039481882370c963ac44f1859f0a82113c4fd9029203e153c2a88c0c81cb06b405c86110c161ac403881ff206225cc11d866b011a06b405c800708a6184430586b100e207fc49080ff120206bc7fa85f3001609140c28743190e0e647909013026a362c0728844847702340d680b9001a114c308860b0d6201c40ff89211402401415381af1fea161c4fe823b12e6147432282450e86278c0368c870a82113c04590132052407c47481070ead147603886110172182c35881ff035a40c211dc1ad0c8e40c20ffc0b908a6184430586b1011a01c42c381ad11061f640368c870dd22804490833d0ac216c428e844f03ea22f409b816f0f961fe43c3895d068e25cc0ff89fd0c8e09e411d41ff8be6184405c860b0d6206b4038888308a61f6464386e9011a280434589ff0ac214742d8844f03ea1e1c4ae8399068e25cc19e8587124201b445e813702de1f243f3862f0c5a256c4eb82eb04ea07fc0138037026a24023c3c08d035a01c444180b9000e114c308860b0d621f6464386e914020cf42c3892100da22f409b816f0f0e22fc2b0851d0b62113c0fa889b0016)) (q (ReplayFast.packedGroup 6 0x41450183bd1b66138220dc51508f6106a21dc75b00e215c40a9832d04ce24b44ef84770b36145420dc8270f11023e30886e10c1e1c541b787130d6a1bd42cc808f07360c8c09b81530682121c0ff897f125a1ab450a4341927627b40ffc6a706da106a047c08f0c16183c8f382fd0c221c5438986e106de166400681250a721ad40388007035e002c37a82c114da098404e83410d6e10142e48267113611dc1e986eb09c2165c21d848103fe184a240c00709020c4c4d289af122a267c2ca896889034c3c1f5865d12f10fae324864b141d0c4e0d6831307d510ee501892d020a26c21a0c34123cd101649593490cce197c50840cd93de24f406689f686831d8c006812505fa1bac30040cd8a2a1c42047d1e705fa0034092808f0ec6033430042159ed63a2c21f8f4c836706b453d408f8c16479c00681250a7201c4003808f07ae1394066c6111b65023e3088db30dea479c30786110e2a1b841b782fd0e26166406683410c16003409285390d6a01c40d7800b09c2221c10a839b065e0d141a4831f04c2193c047863919da013c2be85b30b9206cc6868931128e24bc3f388d4811f14e417e863316aa023a0d9c19d0c9e14e403884e10d6a182c005860f0dea18e40d98ced009e0db42be85c91a1a18f417589591a15085629c82fd00e2182c191811b0ae208541338639080a193a1a0c2fd0c22182c30781ad0c2624ec4b789eb0d4e0d0424086870c6629ec21d40cd8c2236cc06644879262251c356890c819b0f8c003860b07a6479c00681250a7201c427591e7001a184437082fd0c1e1c541b781250a72001c30583e307a61c4c2cc82c70d6a002c37a84bd110e18e45fd8215058247b404e8597009a232c06689e7090e07fa465c1ad2122404486f8b631db903361d880cd14060dac4c64215842a193a443c0710d6e0e6c33b83230ae2099a35bc0710016183c1908679112e17b4212857c836706b44b28a0312fe06cc4d84599a536054c145448193da27ac1b68187118e233492087d70d6e062c48e8137248510ee49d89ed12ae26844b7819d0d4e0db417582751a1507fe4f1893b1aae27b209cc1ff027a04e44a140cd89020ec44fc88e9127e27f45018515034616fc67c8599119610ec44380cc8b2b01d44ae408f93a625b44eb88e31272246c4ec89db0b2a16fc2898649011d35ee1bf83710e292f8e2e88be29aef075c32f8f309ad70dbc1704d5f9e8e48047aa4d578a361c42593c59f0b8e099a3a4c6c7164e1d226a2c23723c51936901864d037d290e5218298993f327c8b2456b999215ac13342dd8aa232d216cc2dd05b2046a6a1ce7d046e3c7269ec2af02f5060e38381829a7700145ed83de9a6b226c1ef4d33905245ec5564d278d061302688c5531b022fe20c4c189242d31ee44c843701a620d43c792ec989f06bc02d800e97f70a0c1bb8bfa960b17841eb4afd87e231ea57bc239086e478a464c8c910ae13d23a4c6c70e9116662de8d108b2f165c2cc85930b2a2bf22ccc59715ee166c62745978b22165c2cc8b0490d7068c4354d198b561152688c75924090c0e1a883029a1b26c44d18935130211961b484649a171d648ee4cfd857e07323a4c3670e912c9e59384f2836706cc374417b82f63ac25dbcee504663aa234fc70d176d0c0e181869f057933e61b6874496b32d645054ced884a15b444d4451916e171c00c84511501111e223826699cf1bac30381bf0c760a4410c4cdf88ce4a1266dc43f0472322c1dd4cd38742499c30388bd052218ea664c4c1097e331e28184d704cd3306247849d019132c61ea81bf092e1372657c67b0dd61b74652c5010a1e099a205c3b719fa102a643c469084931ee30b83df15860f721d5c01907550f1e30d84db0cfe0f3c1e383d498e725d4588834902fd047e08f83de98c301c41ef8cd10c7e099a625c46f0e3130ee0d692b6981b13dc133404183de07440f68041039d2f3612e8bcc94af171c2c0480f8246140409a469b87c24a1434d40af803e034c057876c87a3000c1e8841707b91b5628284c10b3b12f41f08cd10b92167452b431d86620a5436a880f063928ae0318a2a94db0d145364c0b8b9212341334bed8a6a1bca5f0c63b225218da5edc5cf15012f5630b8ac9802a21640f588470d2e149c2d285cf1592099a5e3c6eb0cf645642d386aa972f018c43a4a3b855628ea0e4c64103912e06291913889f31a0c25f84bd0ab613e41334b7f82ca05741a48b8096f7003c3058bf707a92d8e156823119612d3622f843308192d1617b82e1071e0af2593c85711912c4e320867d1a952b860638869019d0b6e5e682db06fa048a565c39b07420af2545c43f047248e253aca75097d2a161f08cd1114521462b984be88cb1714056866722b909ce23e865f04e621442324a138b720d9c35d874524de1b9a505c59b068605ba502c52b07bd28061c7839b04c927ee8fc8281071e09924f9c3f307b9257e1f8871924da289c2e7846709ba099c22583ce90c7172423a475186fe1d4225cc4d70f420f6425c47a187a20f3c0028609097d12e625c84bb0c124a0a211c4210846181c00183d68883185c8a98c6d060e499c936438b8a52099a099cc070882257a08ec7a10f020474431838b026527a6183811a88070d0c20149e58c2e0f3a4eac69d0de526d64da8a8502022dfa4dac10501fe) (q (ReplayFast.packedGroup 6 0x99c23b82fd000e015c3b480ff133e266c48a88dd006e0b9c0378c9d01c503fe003805705ea03fc48d806f11c503fe2e980710a56099c1138591091a125c19c82ed0ed2232c07f803300de13142c487d9123e249c16582cf0d9e2bfc49642f5800e015c17a831d006603fe07f88d2863b06b426282ab1bd50bd607f891a82b32174003805710ae232417a87e705fe056447e891b01fe267a0acc85710ba232417a800700ae1f9c17f8159120e24a407f89ac82b3215c42e800700ae1bd409b88c711920bd43f382e305fe0a441cc82470c96232c3b4875d0a420cfc46a88d10f0e23dc13b831d11f605644818a131216193c435868b1211235601988d301fe2372465c8f9122e03fc4cd433f8b121314290875d0ed20cfc46888ef0912038a2c4c1af035a384c1188dec898b06b470a82311bdd0cfe16784c485eb001c02b8769035a25844a8895511e2235c487875d05ea00cc24480e3048a252a071c1af067e09dc03780e31bda16246f748c990ba182c61b48c790ba13d2455c38107050e360d68245035e3a2c2ef838d1d7d221e0d78ef31107188c75e461380e62f24309486b92122d64477485d811e174c03885290b0d215e090808e908b01c439c482788d60f723f3c60b267500de01380370066253c46e828f23d9199e4db89830cce26f2047ccd100e2023c3c4ca6504cd1e1e47788f300de23423b4c1a3034223423b1c3570b291cee0d79338811f4e4c04743b387661cea3afc2ab206d191e48288f30c8e24223a5c60b0c750ece1d9878712011cae297863a82f734f40bd82b51d491c460d692d48e1b18e4308860f11560a2438a835502351c2e0d6838f1b79177e0d68eaf04663bca2c8c5910bbe25ba384c0e50c710526308860f0296052438e46b9835e1ae2356c48f000e124c02c86ad11e11ae606282628d6f0de43984557835e0df42ab46ad891a220c42246a780e205fa327c00d00161c2438581628c9724444b480ff11e5177e2c885df122119167ab8f4b08663a2231ec49d0c6918ce1198eaa8b2318cc03785908c67234c039891c8b2b1844307814b0b2916462ef88e487d70fac2c84613835e06b475e8ead03f237da300c40912ed177e543807511b1176e24a86388b830a2445d459b91b200cc479404d835e06b4147804d0431166617e860b073647b431c4597835e0a1c130459582921c6a2c8c9790c8a25f218ec35b0639162616587688ae307e4099455785060982053c0a7126602a446a40a7815a029c46d4513800e127c24d805889eb182c31a44e18016031c24980ce811f023c03883df07f22a12243c1af00160984131828501911206305863b093617ba232c481035e11947934481835e094c8e1446584aa3d0221dc9990d72265220dc9d10d7227321cfc9b10d7226b20ffc3df0a6a07fa1b0c07114c5023e047800d019a0d821b4c3df0a6e07fa1b0c6110c1e1c741ef83f903fd0d7e1cf926286830a7c1528d0a83ff01c4581418b835e35aa066c1af019a1cac09540cd801a0492047c611001a001c00586f50d6a1b848f3808f07c203344a089490b7a1d640c5893f0a2607fc386938906c21d1446686ed0b9201c46058267127611dc249859110d623520ffc513129216f4308860f0dea1c744a1834b06de0c8c2c484a3026e155c5a3885c83170f8404791e700e2003434e85310316349c272418b8a621a7403880070c161724605889b04ce0f4c3a540cd87c2023c8f382fd0c221b8435a8071001a1bd40c581250a720d7c1a080cd0b92302c13381eb06d2280c8f7813703fd0da6006812505fa1a7430040cd8d6a184437091e705fa023c1f0818b001a0ddc092853906be0d04038860f0dea1c74693834b064604dc0ff80cc86bf0ddc03886110c1e1bd423b82670b921c741a58323150629dc09b81ff1422122c47643418c221b848f382fd03160ddc0ce808f0d6a183c37a83410e3a0d2c1918a77026e07fc5048a0d1422144c2c4875f13510d060068611098612f48f3818b024a14e4353819d07c2023c35a80710dea1c342e48c0b04ce12440f5857d026e07fc1a08a0913a228442c8851306be1d7c9af41eb835e11a4131418b87c2479c047861100e2183c0c5834b0e3a172469a419f83e622ea0c5c6a707c2023c8f386110dc21ad4038860f0dea0f7c29a889b09be172438e836f064604dc0ff8a0913320da40c587d310ae13d428980cd94061a74272408fa3ce184437086b500e2003430786f50e2a1c4c1b781250a72023c605843b04be07ac0668465033e2774503841b128d11964868923019a246c20dccf90a2a232212fc153248503362ed80cc833f10ec038860f0c221c4c8f3800d0dc21c541b781250a72023c60586b50dea059c2cd81eb033e03362ef85bd0b8203344ec419fa3ce183c30887150e261b841b7800d05fa049429c808f00e2302c0b381eb0b360d0c0cf843b0eb21ad437a841b03fe0db467c88c7119a49043eb8729031e04dc191929b0736028430581af035a097c932930f0c7211940528219009a239a20dc941127a106c49c41eb80e2302c19685710ada0c8c94d839b092a01c400381af001609846618455019e0ef40f58a8c887701c430786110e26479c00686e10e2a0dbc0928539011e302c35a8a09129228544fb85bf033a1d6c21d8323068a0d244d8892d0b36106c4ef8495073e) (ReplayFast.packedGroup 6 0x298c00580cf000e02749b280a70b2203fa045c07101164b3c148408b809e023c038808b04ce149c29680e506460e440d982a881cb0d141a483b28117125c202837507060612027c3dd010e00dc027839b06960d24076808a809f023c01b808706460e441c981b30a52002c06784ed00e2183c0a8808b0856125445b925304ce208428e80e5014e03d402783b281cb3c347ac91911ec5022e00580cf000e027440480a70b223a2a043c08f00e2184430786a1063a022c04380e50a5212740ac40e58d420c7407280ef0116182c043808f00e2184430780e90c6a14ac0acc2670b8e1744145871c81d31a8418e80e501de021c047807103ee0a4413385270a5614b40ac40e5898a03a407283730722165a074c6a1063a13142d780e9011e01c430586390c7607dc295829104cd131618e84c50d420c740438037011e01c4305800b09c2033c2e782670a5618ec2968527035e310c1d94101820223d2262c60b113e05221b9c60b06e6039218ec6a1011e001c305800b063a17ac295852d0a52015c31d863501ca07dc8d68391012e097c5e9875488a30954789435584aa3cca18ec08f063a07dc305807108a2055c0d683550c720a241214451863a0d540fb803700e206bc00581ad0192098c0538451080a3c7c7988f410e16090c6b183a1051204fc1708f75059e237c4dc857112a1114618e81f7011e182c2e884510c6a1c2c1c1445180e2023c2e88586863b1a840388007001606b41488267063a125c54f91ba863b01c41488267011e182c385831d01da061417e83830e190c7635082910e16023c003800b035a025c1a982430512097c1c185ee84bf1844307871304be1c52076c08f0a5203b2161c48d09fa099a148c08f0c22183c2e387ca82930a4427a40ed811e01c4308860f092a22dc3e58266814f029c49e88e7014a262a04ac93711c202944c24037806e03b40478149012a001c03885d30296038a04ac0370292023c2e98071012a099c0a5c49d07b9025604a80ed011e174c0388007001617ec293852d063a052c0c982c3063a023c29380070c1614a41ea8149165e01c42fd8454867702d41d9431d811e14a429585fb01da174c305819907260a3633c8634829300dc04785d300e2052204ac071011e174c01b80950293124c079c4ff04cd038e133852d01e5025618e8037011e174c038860b01c61eec1c0809504ce127424f828c812b0c7407187bb0702023c2e9809481c703b40a480370702023c08b831d0ba601c4003833b113e0a4c50b821701c5105626584d321190cee0a480370702023c2e980710c1646541c185010c7a099a0a4c60f063a023c2e980710c221c740a48267006e127c24e860b06760c841b9c2fd0c690cee305849f093a0a3c31c4149806e03b404781170ba601c400385fb029203ce07980f1051e285a0a4c31d0292001c076808f0c1e184438e8373022e149c29485d30c1617ec540800b085201c419d82c3882a027450b82c307650cee2fd8d18863b03b404785d30c22183c0cc8bc506e61c72076c08f006e02ec9b380ec855305441d9415982b20eca076c037011e174c0388267093a127c07680eb06750a361c1863481c70034005811b06421d8c0b14037811e045c04785d30c22183c0d68037051a038c1818b4f05510a3642e800700ae00dc3059327268103fe0d78e7f1d020b3c74740958a021d5201bc037011e01c4308860b012a0d5c1468149063a03fc3578738863b00dc04a835700e21ce404780370ba6025453e835710ba01c434e817f000e002c18e818501310c7630581f70c690a3601b8ad7012b00dc42e808f0ba61844305860f0b2a025414686ab06c20aa64558714851b1654047852700e21844003860b0c1e05e453184eb0e3611441e94095800e015c04780710c22182c0d7860f035a1ac40a88a6307360e6438a8219055100de42e800700ae023c2e980710c16002c0d68037012e025418e828d092e090c13383990a56039431d431d8b820c72148c2fd0e110566308860b035a1aa405a4037835a0a4405a829110ba001c02b81590c1606b401b83030c7500de04785d3006e0a445a7885d000e015c0ac86110c16002c30787150e360e0445d83830d5229c45a9833f8922125c212431d800e0cfa148c31d0522001c42e833f80ae0cee30581af035a13d417e8c2a863b001c01b885d011e174c03886110c16002c30783b30a4e099c2488497084a0f4c42d8b5309d60c74355872f260a1c745e285091806032a18ec08f0c1e002c2e980710a4e099c24b8491084a2d4c308869d0e361c4c1b98382852300dc42e808f0ba601c4305800b0726066418e8291050e032c24882670a5618ea18ec03707364c1404785d30726217403886110c1e13d41c187150e720bd634e83b285db001c02b860b26810aa64b1874a82b306bc0d682ff0a92086201bc85d000e015c42b81af035a056417e80e3006e23e446888ef11ee0b9419d82ed044e01bc18e87cd11e218bc10c8283120a0e6c47a836305520ecc323869d10890bb601b81ad048a23ca01bc85d02b2038c0478857006e0bb43dd82f50dd60bf400380570c160cfc0fb8708867f001c02b81ad12da25a42cd8ace85eb023c29582fd035a27541228911020225ca176c08f01ff174c45540e3811e0bf42e981ad06060aec3dd838f070500de2e980710a56)))) (q (q (ReplayFast.packedGroup 6 0x3b612681f7042a03b4118896f0c8a10dc21f8f4684f3029401b8277049a01c413384e1010e023c003800b07ba0f8c04e8495014e02640fb821501da197c4b8882d00e6278210acf6b1eb221841c640a5806e09dc0388267010e023c052821504f218c497d427980e2001c305800b12f2279c365815709260f4c04c88eb050601cc2ef4215849a138415140a5810e01c41338277006e023c005860f10420294605828c814b09342708071000e182c005860f084a055c249849107a602644a2897911d6279c052807301da085213bc087011e01c4005860f04ee09e4410856d04ce0aa419f8992855301c4133800b0c1e20844b380070552262c60584931312236c04c864900e6221a154c07104ce002c307845d05170a342124279806e09dc499808712ce023c37a828b0bda16cc2e785d1131626641b6920d1326101413c847d0ce50a2e0438277006e01c4133828b093a124c1ee428b89c20a2c151d2df051b12541ee428b91b6259c003860b001602644c480730bbe0ffc141c073035e2f244414277806e01c40d7800b04c60a0c13083710116099c660882684eb0c548c5426d92d223cc08189728433086416886891359097e17e9266843f038c02b42198d1e0b42048c037011e003400585c701210396148834b011501be24884f4809f023c038860b009e19a403782f901ca086414882670a5218ea10cc06f07322112048c09101150396037804f05f2023c334848080df023c0278bdd00de01c40d780e507260e6c17081190a02142439c825f09ca0eca072c0e500e2183c308804f02360dbc39c8714831f0abc3af417d8b8a063a072c04f011e19a401b80710c2200340d7800b0c1e0e3c170850f02321404284826702fa0d2c1ab871d02b615f410c80e482fb06bc027838f05c2023c28780710a02099c28481190cd2184430787130e2a0c7c2be817d0433126424a82ec82fb06bc02782e1011e143c038850104ce0464334800b0c1e0396212815709260bb2037c08f0c2206bc30781ad15960bdc5a28a6d057a1b5c1a88714809f013c0038087001601bc0728099006e023c2e780710926099c29681b282f71d7415140e9835e02f413140e5811e021c027806f01d203945d58591000e01c40ab860b07a6173c0d680b514fe0ecc296826702f607ac4d2885f13422f24180417b835a05ea072c0e900e2023c027806f0b9e021c01b81ad01ca099c293852d067503960d68493092213842c8838d01da259c4c989890c920c4c07240ed835e095c12a8e7e81d301bc038808f009e055c01b800b01d203b44348159018e05f43f391ed12c60e4c1cd873904bd05f604785cf00e2055c305839905fa05f431a8daf042f124423a4159835e06b41418757043103b604780e9000e01c402781570c1603b424885fb257a1444047415184a63fca077c931014a2362076c5cf02ae099c295852d00ae0a3c14640e9811e013c2e7807102ae182c074852b0ff103a6038808f009e055c3a5406f811e013c0388157006e0034003860b001612345ed80e900de05e422b841316fd01be074808f009e173c038848d04ce14b42958157000e182c0448057268200dc0d7800b07220e8462e806e81d3023c02785cf00e21234133852d0a4e06b419d406f811e173c038861125be0b0c209821e809f00dc03886110c1e013c243838f0e7235ea027c087006e002c0d680cf009e04dc07780e902a2259c499898b1306236c0ce83650b8611fc13b818d0faa46343c080df00de244c0d980ed13020ce41728c2119f633a41568ce082a303a4077804f026e002c01b80cf010e07dc0ac8151063e06cc38889a3126a25a446e85c304da11fc9be87d50f0208c406f41b3801a048a0a8c00b019e07dc0ac800d02b60544076812282a3267410d896881db0d3c38840e9811e01c4074808b01d903fe12a8f4c81d300dc02780ef026e003418f80ff05c60bf407481510e22048a074c00b006e033c07781af035a28bc07f82fd01de013c0058037019e021c0ac89671266262c4c180e9132a1f2419c85c30eba0c1439288f482b31194156815882a3002c01b80cf010e26044d18935133625a44d681f7033a0d942e1826d0eba4df48c6822f184103fe077804f026e002c01b80cf010e06bc0d98321051e0a4c07f815102b207dc15689ab1346266c6bb894e83ef06bc0d684511e3d05660d783551ee505464b389331316260c4c0894d132606741b285c305ca0ce4368918d031903fe0d68f1508ca1f244c040ef806e023c03880a707ba027414892cf011503a6043896704d609d413c8321129a264c10b889e809f00dc0478071009e022c07480a701db02741ee40e9801600dc0678087035a03a4027800b006e033c04380ed01de03fc4b389331316260c2e18365033a0ccc0d781ad062a3c147818cdd031a0b24114927081ff06bc18a82551e0903be4c28665138503b60d78f0d1e620c544c281e1136503a678a846512ce08cc79f40e5816a260204ec529093a099a045c08f0c22183c2e39332809f002c01b80cf010e023c003860b009e022c07280e9080a0dd41c1832307360d2404e80ed101218d2076c0070016027406781ad014e16447408e8d1cfa3a246228e7a81d3002c0678007035e0d8404e9365014e16448a040e58116013c01b8087011e174420288ff080a199c03886110db6) (q (ReplayFast.packedGroup 6 0x61c5b4451380224942287c23124b1126e24d8b2509fb061c6d88b6889eb13245b4449b8c0e126c40387e317ea1de40118c0109d728ec5c644c58c2a39aa259c6151de9126e3b28daa892f20ac93b44958a5a2c9a07bc045093a03da240c4d918ea33da03dc43702d201ea0a3c02b000a0024226918704a212040a3884717ee0fb4237846d231e099a240c02b0e0a107434d447188e2099a015c617005511fe21b823719a911f61f784f707bd118e2a78bd90fe2201459544578f4a407222ac01f15bd114696384ed09960ad494f8413109607cc3d48aef0965104e1b29330880b0dd4856855521310dd62a8855321450d0600f8b3681db0b3c974405981da016203ec01f166900ae30c8375005601f41a0402b81f200ac03e8fb886eb01f4015901086ab188c7f5434b967a0c541aa880080fb0d2c01580fb00fa0d863119054869701f41a5802b06c2188c30a905a86c30abc20292290ffe2194311880522f634b427683df09421a1c274802b0c32189c7f580b520ae0dd407c8360880b00ac16386230c42417461a8629095d0ffe871862121cd0fde31190ce877b2b54656438d886e213a1a5c02b00fa1aca0c4d0d30c42433a03ec02b0c3201f4808818900fa0d0630a802b21ae437c6229090831301f401580f91f7101f603e80f9005646dc3108fbc80fb1864015834100fa1854015834b05be0e340158dd7211e132c15a8233242e06243f087dd0f5a44cc086813d04450d2e0158cb707ee03ec62290cc80fb00ac0f781f3077a01f465b85e30fbe458c1fb831506950fde0c38b6e80fb1824006860703de18ac1de81f3005601f499884cb0fc245ec97284a6877b18640158341a36e0d0203ec07d16490eb63108f50871b18848724383a39247921bac4cb114a1f7c8b187e10f5a132c1b9ccb902190d963f0917b253d0d8665d8fba86ab44cc6e7434b967632da1a0c62120290cfe9008b9481ff0cfc07f8f28867f094c12b90588677156c133433988624b5c1db84c307c6193219bc5d701710cce9ae812a86473a1c1188f1a863f12b442d431d85be04aa182c3170e42290a180c015258e0fcc1808bdb07b90c062c79284823b068408e42ed8c0e2b62172c0fb0de10b8e173851e85870cdc46142bd8c2a4532159c4910d590aa62de8748854714d4502429387de2dea148c9b50bfd0a3e07c866e8433130c10c418989960622146c61712bd0a0e07d86de82fb0db40be42798c2a2f1a13bc68510a109be29889d484d703e4573425180324c5a10ac5c926e506fe30a9158836f03ec1d6418d86961a7a0c3c0fb10dd05462ec9194829b1bac33d86150d520d448ac40f58dba174436d40ef81f20492076c245051246ea074d209001e015c031932281cb08cc3f087f1037206f4111822105d609bc15682b306ba203206fc43104662ae496b853d104a20ac89988670fc6088c1108653037206f41ae826f066e1c9c17588c4813b001457e409187a632c40df86eb0bda48349d0408f85563c7a045c2392501021e0748056806f023c01b852b0c1614a42fd8051a42218d2027c315029a089201bc037035e027405080f5009e014424f8263014d014602780f5013a028401b807104ce022c02887b7014d01460d780ec809f03d404e80a1009e01440438037011e01c40d786f50122099c2e88263129a24cc4c58993080a26644ac847d08c6061a048c0f50bda024204ec051011e01c4077804f010e00dc047800b01be02442e8808b013a033c1b88486813b06bc0d6826312ce101478f82331ed502460278051010e00dc04780710c16099c2ed860b0016024466086388123183c005842500e206bc131928507ba0fdc04e809081bf013c0288087006e01c4003860b035e002c30780df04ce127c289849b092e03241e9842504c6024206fc04f010e00dc047800b035a17b42d985d10116039498e867912ce24cc067898b13320e4c135829306da0c8c46d813708fe06343ea878101be01b405240ed86e21dda052cd43046208cc7444091800e002c04c894d12ce262430988da809f002c01b824d01ea033c0528051010e023c038860f03ee03b413385b30b8e1744148808b01ca20840278091080a3d647b5823312e218044b7409181ca0a44003800b0cf20e4c54f93870121013e185804f001600dc12680cf010e01c4308860b035a1bd422a8151077a06dc2029265074218b415d86ae836f06bc79881d9036d0546003860b07aa1a7431d40ed801600dc12680f5019e029402880870c1603b424b85da81db001c005860f084a03b40a5809881db001c30583ff01d903d6028808f00e203be30581570b9e1fe2052c08f014a173c34640a584a6054412b8087006e01c40d7826720ee08cc49880ef015a124c4b84051810e00dc047800b0dea07cc13b824d014a17b42d985cf0ba2022c067830b241a10140db80a7051e014407a41b788ca06bc0fb8f6b1e6233cc1198251049e088c4bf87eb068206da052c277049a00dc04784ed00e20034005860f04ce138423280a5042a21d4410853b0af20a0c0fb86591ed63d8c13c8f0c85070034005887508ca023c27681af04ae054412993151f3641dc13cc4ab243e32fa0a8c257035e06b40a84215806e09dc126807104ce1384043808f000e182c00581ad04f2055c249848d01320f4c07680ef04ae177c1188237205d) (ReplayFast.packedGroup 6 0x1c30585c70afe12b401485c301c608540ab866703d6099c9cd852b010f001c305863b010e0562071c527014f0bec005860f084a22dc1ee40898a4e0bec303803700e2184400680070c16002c30785cb0afe193c25680290b8619bc21280890ea213e436781848113181c308852700e200dc2e5857f001a182c003864f095a00a42e1866f00160bec307842503ea4dfc4c6831b1e0e029c24c80e30112125408089128cdf01c401b85cb0afe12b410a8bb102ae199e4c4898d0762261a327c52700e200dc2e5864e8ccb002c307848f0989193e2bf800d0c221672293c037017e181c17d85270c9d194e01b82330c05193e307800b085200dc0388611035e1d9423683df08ca098c44d8991130a0dec37e874f1331149e17d800b0c1e33143038037017e01c40d78765194a193a26fc611001a002c3078a7509810bee3038037017e184400682fb0b0e137c55a8611001a12fc293803700e206bc06b8a390c9f47c423282631332264437e898489bf0bec2c384df0c0e01c40d7864f0cce055c33288270ca5199603886670cca03ca333c66500e217fa332c2fb0b0e137c3038611001a06bc2e784c10c9e11cc329c46504c626422c3c03700e217242c044df806e01c432984df0b02199a17dc0370b0e160c17d8653806e160c05f8fa50cca10144e442fb80e219bc1ee83e10a520fd41338ca50c4a0bea2c3c653001a184426084bf0a4e01c426f858707b919be3038037017e06bc4368f908ccf184435146658c0e0c6c7d24653806e01c426f85808c9f153c2aa8fa68c0f00dc0d78d96817302e409246038c060c5c18a8fda8c0742d418d8fa8850349b438c84ed08ba2c1a121c28104c20e3c12145a58a0e03ec2c640e9802a211c4f983f3258e182c0158467023203a227cc68309f2159c25f459f8c36136c3668157079d135e18c829888e311a423843ed84ae095479543d587aa0fb225cc25512b5108607d914687df0abc18243dba62a3d8a1afc4d7198e0d7c2b58ab507b50f5626a83ef07aa297c1e743ed87da337c210833b08da12e21f6c64d0c0e183495584d509ae0f7c1f68c1504cd1636301812a870b03ec2fc434d8b3e169425d42bf857e0d341234343898212ec33f8a308527005497f416f802a0a4a09ec3430b1a04f4098838502dd1936326850309ee111c23383d9198e0cec3d0464da50a140c27b8447198e0cec211442199be0cec210464b80c6051c00c864b001d18ce3198eeb04624092319c2370c65192e22680630c1e182c038842502ae0942324cf6301a6398a2fac147003249422f4c01724a116ae2f485ed0bd6171c2e78a290b550eae1f883aa89cb17d42fd84e50c8f0fb41e7848d250918f69688be3256918be00a80e88c5b0fc430b805087ab001401583d48c570fc41e3407f806e01fa223c44b088d18a684b873d2121189e2828be28c27019c64344b98972099a142c0d900ca09a406482852689180638c8a271471125e41f84968bdf0c6c2f745ff99a21e222f7c55316ed176e11b85da8b3710fc2cd45db887e176a2efc6251ecd176e55f83b68bb308dc586413b96922bc409d8c308677159c19d45c59646170e18d83171f45170600f84d88b57099c22d85c70841166e8bf83cc8b2b2df43f5458f85562e2a2c4c7f10fd61e4c4388079026619422bec2b9023512068a184808ae308c43f18c828adb06fc34c92028ab710c432945498a9e0c5c90583170a9e30443628b76806b1fc43f5879310521f6c03c83b7006a06e229ec6710f8e282a28ed3430e4d13f633e872f0d5513d61ea93a307a50a2614489e8898b2274297826688a713242294387870e18943118efc870f0e1c761442d8c4a3bc21c3c6211d7d0bb6119877082ab143458a402d9d9a05540168387055a2cdc27a8df7098a0c2c016801f1d12061c18a82ed1dd63a747728b110a7613f4263842c89eb00b40aa86871ad9055675e815509f9131627e84c502aa3af2262c4f50ffe1f6c1c384c515ea06ea27ec6171db513d60169165070d0bb6015860b0c12181c1858315062e3a7477c80691b5e15e4662871b02c60d5c2d582ed08b513161c382ad0059055627a815510b237da0aac4c51dea061c77584c7070e07e41ef83e302aa0ab476644f58a223152275c2cf247d1316343802c89674b5c2188c8a885b12a44258bdf22cd102e15687fa870f1864756433d8d260d6c174880a85df102c2168bff10324784920833d0dce0e1c17787290d290cf63498691067a1ca2205c75b0eba1a42016c40b096600b46d5849b17e600ac30584eb003e008c2628c010e1e061c5b58b8d0f4a2da2275cb250ef213f2205c49b17e62c94219802d1b56102c60080232531102e592849b17e613ac2198b8d17ea102c6e044eb83e607b412684ea8817126c5f98b250056182441491570776130c205853b097e13d2275c49b17e62c942198bf5258606a2016c02d100a1f8429e8c0109d62fd2016c549098a2fd45928b8d055600b4264851c8a9314f4600849b17e62fd4592802b0c1631bc6ee84b28a7b126c5f98b250056182c29e8021098a31bc25984332582152229ec49b17e62c94015860b0c1214f42628c6f096610cc3bc8d69107e130c2648b69097e14ec9a545498fe21f845fa8cf703b206a229ecbf503f22c940c38b69171a148642185e28a3f10cc6b28cf68a3b))) (q (ReplayFast.packedGroup 6 0x254050800d000e002c2498491091a1ae447089cb2712032c021879d019f46340be40cb938206bc0d68073048625aa056c09500e2002c12680ad0242033c0ab8584815b093404a8037017e02b447d852d022e01c400580cf09c2173c13340ad806e02fc4d98363049a025401480710c2200340d6812d03420b9c0918921032e32f44e8875909fe099c05680cb0b020b3c0eb89c912a616e409c85090db63e0c12a824f2356233c40f832f045e0a244b54139806e04e412a911f0aaa3f7a09cc25521f504c63319080819700dc05f89d1049a025403881af015a16044e49375047619744e18491139502b6005860f0c2611a424c80ca8153184437686dc812b0254054800d027202b405480710b9e119c07940ad835e098c04a80a900e20034056813102730cdc09241318b9e03ca056c0a90b0e184435180ac81c7188c19640ad83ea02b4054848f0c16001c24683d30922124c2c38037017e038c13682a881c702a42c38029006e02fc18a89cb139207fc4e040ad812a02a42498007091e015c24885ed0c1606bc0d6819907220e4c61540958152003404a85d703d502562d78095027202a4014803700e21844006814f03ee05e4125893301c64e6c056846704cd038e014830f006e151c203800b0c1e038c0c284270ca626444b385bb0cae265c179813083ef00dc05f81af130a094c12b8f9a829f04e40148037017e06bc7888f05062e07dc4c24095827200dc05f81af0b5e053c4c280951e0a07de12a8f0c812b16bc01b80bf029e2614054809504a6124c0fa80ad0515053e0548037027216bc0fb828b091e123413684a102f2161c0148317061e092c4c889331312162c0a7426d806e182c00383d30b8a05e40148ab1062e092c78889871312008c3bc83b11a0d07de01b80a902f200a42ea824b0c4a07da125c31704a63c420fbc02912661cb44cc4179805200dc0d78d84827300dc05f8029062a05e40548587139204e414584930922272c247860b000e12341e989c103ee07fe4708037035e098c4c2809501fe0fb421984310aaa120c79b41f7827200340f5c115022e31820bcc13900520c540548037017e01c4308800d000e182c0d781ff09424e6c26f8267042a124424781eb07a627044e589bf130a03fc1d889c5095a271c28a81f7178a05e432e89d083ef00a418a8037017e02a403881390c2200340ff939b04ce123c4df84df042a27040d7860b000e0f4c0f5898501fe0ec44e284ad138e145424889cb092623840059389012a16fc0fb863903e60bb499f843d049507fe09c807101c607fa0bcc029062a00dc05f8bc5022a09b44e8413980520c540548037017e01c40d7800b0c1e17ac2e785c90bae02b44e389c90272246417d842704c626141b484a3138a138c226817886d306bc25c83da85f700dc05f8029062a02a42e489c9015a17542e7861103ea0bec43685531eaa13ac95087ed21d90bee05480ad03ea003401b80bf00520c542eb85c91392173c09582c725423d7c2a8937a851701c40ffc2670a5a4e320c2c5c90309038e01b80710016183c2f6857f198902b6308800d160102a634680a900520c540718037015a02a401483171e223f2422f832c81c700dc05680a9005206bc07181ff03ea0c5c1458f1083ff01c401b80ad0b02038c4f880a90052184400681af097e13040ff8f111f420a2e1298263131507fe01b800d000e002c37e86fb13ee27d433087cf15260a544d140e381520c5401440ad8c1e002c214842501c602b424a83e0815b183c005828a815300dc05f80e3138602b4005860f084a10a42d7898501520f820c2c03700e21844006857f2736099a054c1ad092a112424c824511c225ac05480a4815b02b407181ff06d102b6006800b006e02fc00384652712270c0718071139213e429682fb0ba2099c2d78985015a1d3c36783ed081206144e043ed835e0fb47ac42fb806e02fc006800b000e11949c481af04c60bea137c037017e27240148611001a06bc3a391ab0dee1ad416786bb139e41ac4e6826f097d13e60d78263006e02fc0068611098207d4154c98504aa0aa2232c0e3022e0f82071c037017e003400381af0016038c27c85270b5e11944e19389130a08ec2b089c926ea0aa601b80bf04a60aa22b0c03700e217342c0446581c61192293c037001a2f140928661024513e60718037001a0604092812303fe19842d782fb08cb0cb40148037035e0c5418b8fc91f423c4412a845f13150cb60148037062a0c5c7f042fb806e02fc4e18985047602b4154cf0d1eb221b47bb426d855226ca0ffc03700e2295a0fac0370b0600a405f81af20d6272418a8d8481c700dc005860f01c62a6c1f0410199261dca071c60f001610a4212856701c60cb41ee40e38ac20f72014c02908ca4aa417d40a784da093410d8925010f2714081899c805300a429380a7010d00a601b80bf0052149c04380710b8e15fc4c282fb03d63032044c23304623b32043c52703fe00dc05f8029130a149c17d80710c2200341f085c903d615fc13385612736021a014c02907c200a404485270c0e00dc0388611001a17242bf84bd01c6266437c899702021a7450d41018052263c04486070c221b6421d831b1f5d038e01b852705f61724006861100e215fc25e866503d6099c9cd8531010d00a629382fb0c0e00dc0388611001a) (q (ReplayFast.packedGroup 6 0x2e00383e100e2002c296850d04cd002e018800b00e214d413380070d19002e01b800b001a0de401481950c2204849c280710052002c0ca8267001a04840c882c700ae00dc305866d0d6e1cec2d7803305ee1cac043400d801600a4038800d032a03cc093400b805200dc006800b00b205740b28349064a0dbc091405980ae001c014803700e21844305800b0c1e06b402c85c714e201bc13386a9016a06cc1d981530a0213ec2bd84250126025c1bb87310e95025e0d680b5014d01be2e3838a80af001c038805700b2174c9b3826680af00dc005800d0052015c037860502b501be01b808c80b3001c1f0405780e200dc1c7873680630f74003c06f00b2025c01881ad000e0c0c01b807105ea1cca003c057012e038c037803100e206b41228007140a099a003c097000e002c246831080af015c04b80e300de016401882fd005201c400682670a5603bc09386ed0e75015e04b806f00b200c417e845d005200dc0068007035e12442468493240e015c2c880ad033e2ff475e82b3019a47b4077812307261b4c3984097812e0262065cdf71c9a10cc72c409780de01640038071012e173c018852b04ce124c02b84910b3102660378059000e01c404b85cf006214ac133849300ae1234248860b001605fc0a48098812f0f7c037c03100e2055c037889a80b3002c1ef81170052003402c815d02b600c429c818d000e01c42e78267091a182c0188611063e025c35884af04bd016603880310a720f7c2e782670926123424881170052184400680070c16002c065816500b205c41a98357069e02b418f86b1022a0c4c08e405980e200c429c83df0b9e099c249848d05fa001c00581ad0d4e026402c8134819701c401883df0c16001c56182fd006e18441a48541095e141c9338ab70e6e1ac2037c0cb00de0d24071411d91ba25a403989a0822b00dc0d68ead1d9a2ff4155899c812f001c005848d0926025c248803105fa11740148037001a06bc0d683030576333c1a28591015a056c5fe80cd1d79038e014800d001606542e4815c819b06040c88a951d1101be0148037001a0654065812b06de0c92018c03109fe03341ef40318c160334038802900de0654018406f819a01c40718033019601bc13340e3819a01c430580e3019600c2071c0cd00e2182c07185cf006103ae1c9839b0649038e01b8611001a04ac1bd818a819b00a40388611001a055c24780e31146099c36c8195019a032a071c02900e2055c29b80ef0326003431f80370c2206bc07182f706f60b82071c07102ae003431f80290a6e09ac077819301d600dc30880e300662fbc0c540eb806e18440d78bb1224a1b6417040e38c1614bc30886af005201c40ab853701de064c006863f058e09ac01b8b390db21cec1cc8735010f038c043821905a21a2c4ff40878c221b6430586af010e03ac08a843b131d021e04388fa822b06bc10d8115209a094c7a14115806e06b418b8d31207d03ae01b90bd062e4482071c9a7133a26944c0839f136226bc10c835d0b260b0a070c2310ad1032e014800d001617242eb8164815b0fac9a840a9981e0592053c0a7124a26340818980812b303c912404d89ee28e2021c2310a9500ce01b839107320c92018d35504cd00a601480e3006100a60188029062a05e2018c04307c2010c04a803700e2184401880330dc22ec42ea8b39070213840548266806700c4021800d0066175c0954033806e02fc02189c7006226cc02a89d10d8e16f43ac804d006602540508071113626fc28a80ad08e2099c2c380e108ee124c248848d1392261447089cb1382032c0d1827f0b161e8a056c043001a14e409340558baa1d3a026c03706b20d9c59c89d0806700dc05f8031139a00cc47d8043138e26cc36082e90a2e02540148071001a04ac06280bb130a23840d1805501c209c40268471015a2672070c043006e02fc308800d0b0e2ad40fa8139139102b629982a080ab06bc0d68ff704aa40e2026c75d055a0a943724033808600340968126806300dc05f8043138e0254014800d000e06bc00581ad009a031405d8379130a238459c811504e227449c7875906d600cc170873105fa0bdc4a98055139a106c4ce8031090a0a947114033806e02fc02189c7000e002c006804d022a4e3c28c8095018a26141bc8b3913a20dac2de80bb11c209c42eb80a100e2184435a837b113626fc244803301c21e7408e91db10aa1d1427984a10a7e15fc4e4404d806e02fc02189c7012a02840388611001a001c00593890b7e013459c89d106da05f43eb88cd015a1ad41bd91ab024a14e42388ab50c4607d2056c00d035e4972026c043001a002c04a860b07220ddc0638125009a02b429b85390c7502b604a80711471010e01b80bf008617444e880950142003400580070ba64e240be87d51092173c0568985090e0e4c4e180eb0cb6272c2e389c90b6649944e0847908121182075c037017e02b44c280430b9e174c243837713660e442e889d1001a002c003938906da171c2f5860f00e220842d98095014209bc46687d702f9010e01b80bf015a261404a80710c1613fc1338043093e127407581590c71010e01b80bf0086270c0568985149e274404a80a1001a001c00580c911c2065c2ab81170b2e254c9c789cb0062196c099404380e213fc1338037017e02b44c28a4f13a2) (ReplayFast.packedGroup 6 0xc9c197432d811e0cb49194337a402316a196c1d504c6023c17f8b2f0af236bc19b845d05ea01a425080b51a5213a419f802304a6448c196876f10a606048d784a716fe02c4276805b01a6216470b433f9e423c7c1578255177d0cde22e80691e2a3fec900832f84a6008c8c592c506590bfe17f808f19e90bd6320807e811f2a4404782ff05ea0c4a18fc0f903290c4e18f92f706250c9e6d78b2f08da17842468311805634ea17acdaf165e11b422385e11449023e04789bb25ee0bb2047c2f505fe023c0348327063d023e17a8311165e36bc2bc845d085648045bf8181065a4ab419682310c46023c264923c865b008c129879886572a9c454431185fe0c42193c6231e1a008c2c742f585ea4bdc8d8431f8c463a7a188c31100460c4e3118f0c862319043bc92a485ff2a4417f80ff0c463c7c181d381062a30fa17fc0ff1edd0bf6743843f1ec10bee19184351c050be673187671cc10bd63118f4085e700840118dfe85d3188c31290e0850b08cc21a40ff81fe09de5138a2a81ff2a4407f82770042008c971427795221dd407f864100fe188c13b8f730fee3d0213bc2e90fee3b3c2878e4081ff2a4413b864117aa03fc011807f050a0bb63118f4c850b008c1428d330fc2188c7458231145a06f2142c0230fa103fe13b8a910eea1de4415885303aa190403f828501fe0bb43fb84f085db136476f42858c8201fc3f88a91155a0ba47b982851d190ba6320807f0fe2094c6f0849b035e188c88d84eb216d0b9e1298de085c30ab413742cf803211349b5819b0c2e0cac1e9428584622aea13fd0d31aaa433a13bc62304e62a447b1809721fd09ce320807f0ae61a140d981a100562bec13b85ab01ae18f42d3871b0c4e1c4a0cac015001d029e18b827e80af0b3c0198057032a029c7f3827325a60652139c2811fa1029e1398057014e00cc0ca828505023ec46298fda850b015c13984a10b0602fc0198f8f1f064e5c1424273832a4b4c1394057814e015c7c68faf18a63f6202bc05700650b6611881bc85a3334c44b42cf834e029a056c681015a1bac30a820909fa0332162c4c906110b0e41f934a857b1de441588790671065605381a703290ace12d91a0832b06548ff42a1803e2f42145c2a11f7909fe00f827e85130ab41a0424f841a2be46b683fd0d2e185496e4195832a029c1278faf23823f9a127c195049e00cc3108fab0a923f82142cf8f26de05fc619845d23e20f82127c24f1f6a029c7c280331bc63f2a13fcb5b25d6462a127c27f049e029c7d18fb718a63e02127c037049e0cfa13fc27f014e0a148ff828b1fce0a247f18faf055a2e1a154c20d25210a863108fb8851747fc0538285051218841458fab1fc23f7418b82ad183e31d452c428b94ce0b1c0f781f104161bcc36486c50d7e141c90d8ba519090a2633f8282850b47fc0cac0a7032a00ca13fcfd104e718847e64195832a015e3108056832b3ef46f18fd882ff20f420840a780661ecc053817f04e606547d081791f3a0fc42a79167195909ce0538f93006605fc3d981951f42097c41b8f9c832b029c7cb81950f6505fe3d980a702fe29247c9417f814e1ecc7be817f0dea3424682803304e63e7426380e51f3109ce139803282ff029c7be86f51a1234143d9803304e63e640bf8f9c84e706347cc4183847210d2053c183014d09be010832684db08c421a41838c463e247ea8bd5046610d4708417997aa0fc404c414d84aa4d4a053c14d030605e43d98cf504be188c28888591fba38447d581f9014d097e33d86eb0bfa14441bd41838f66060c0ca8fb4849f148c01b41838f6605e40c18115032b1a0c141418383061a0c2828ab518ed05e60a68179032a33d2003c0070c5d092e00385e8848b001c2fa4243800e0a120e4c007039108ee0039250845f001c639421b800e2e0210cc00712e90856003870e83ff001c2bb41f7800e32aa0fac00725e107ae003913883bb001c90441bf800e47320d9c007058906be0038bce835b001c63741a1800e49820cfc00718e1012e003804a81b3001c06c4199800e2f02087c007021d065e0039176801f001c00741958f6600cc31186f5032a06347ea41959f9e131c7ea8d1f1a46039696b882901c9063611981568317077c0f28a58830b45140ee924482f305e40c1c6231f9905fe21880e51052455c96b83b70fea103c26684d108f616dc8ce417982f21eca0a7c23304a6053c6f041798d0236d40a685050a46167406b4159904621cc19c4157886215b426184b302a748f438f829d1879053e8c29280829b188c7dc414980062bf209cc3f10c2e136c3158719042a0f3a099c02117a104ae32383a4823b19442db8272822b016c7d340718a0e01c207ac0211025013602683de81e7141c35180fb0b39015e0558fd4806700cc0d3805681df1bac33d861724da038c98d83bf0a16082406684dd0299038e38c81ed25b631b2066c2d9023629cc0f840ad83da04fc3758615050e2f82053c4c7055a2abc5114099800e19ec375810f19ce4e841c882f905fe03d436d8c3d03061d4a04bc2330e85024e5e982bc810f053415d81be80e319fc07d859d0f09013602683dc80b3006c57e403380663f1a02bcd9f1f2900de34186d4806718847e2403183da4c7409f4029800e144a005c50701f612ea003c00b000e1b2a006c317013d))))) (q (q (q (ReplayFast.packedGroup 6 0x49b407d827e843b12dc10e42ed8c42422213fc47510c60d0a10ed26d0e32140c11f92df08ea12442cf8440832b11ac942418b9cc606b4776418380ca0652026c04d011e060c07c80568307013407d804d03060bb404e832f0316016c868821d004209fc5ba8e4a843b1dd43f88d1b04390bb602682ed06810cfe19f8cb686830cfc04e8cb6867f148c659431385a24242176c04d013a48042784183809a027404782ed009a04040c142ed809a0274047804d2402025a142cc29251604fa121c415099242a20dfc4c9214d037e0cb80de809b06dc02640df843216a4117404d809a037c19f81d90c4605bc142418d833e0fc403281910c0215945bf82190b522792026c0df031a065c0c6804d00ca06540df826d086a08cc76641bf83b237ba076c1910485037e07f80df05da38f45a0843481bf0bb406f81bf01da0134189833f855609ba189c18d144e0a3c2888e53015639320dfc0df09e103b6026818d011e392484581f901da4ba486482c70a222dca06fc2ed037e03fc02681370992037c01092f51165037e37a8ca7194638fc07280de837f1ec40df42f98d2e11741a042ed83b203fc026821507fa12bc3128ed285a3188484a41d985da1dd43f081d8809b0134168808f02550b460478057062601345ea862305a2008473142d18eea1fc410ed0a7197e43fa026c1b7009a023c02b833f062608747258021211a09d412a90ce843b0c4c0478057043a00843ba87790fe22d7c87f8d1b21490876730929505f10136189818d043a1a5c1fe885907ee11ac342804d0a0a0e942ae93630b4e0d3c16888bc869f1c4c5f1871a843b06340478057067e0c4c10e869707fa21640d6845d08d60d3c0268505074a15749b184c30316377c3129116869f0c5431991b90862379210ec33f011e063434b81ad08ba11ac1a783a50986377c10e8b6d1d990d3e34b845d031a06b41898341a14e3b2c12a843304624a1a19fc08f0626075431190eb0d0a1b54617432d862a1dd413a88051a1d0c4e1968313011e0cbc02b418b8fee0ab40c5432f98d6188c6a38db925f239a2196c08f00ae0c4c6358e0c864f0ab464f4313811e015c1898d4d17aa15443118e410e3200841ce43139a9a13c431184c9020e42ba17dc0211b75060e0c190c2831b023c041805701f2063407fc0ff05df07940ef92e883b313640ec8cf685db078c0ef82e78b2a06a2161c0211c050ac60c092b8850b2f546fc418d837e06347a08f3f04aa08cc6f087f10fd61f6c9408dfd17aa375479c418d837e023c0418057031a0a140958dcc850b22cc17382330fd61dec3ed9281050a38f471c8685092d0a1617387f10d2e085422e8dd5088a3b1a0c6c0830dea076c0c682b117aa188c85782851c810ac63118d871b1242bc84890b7098e03920c6c1d502f2188c857818d21210a0e21782ee843b10348a883ba83b7189431190b8837f023c6a64185873a1a5a0c1d201238d04ae3428617096e0fc409584db09aa11041af8677112e1c62041c083011e04063428282812f188c8634083812e040404780831ec208cc79e8315086a1dc470181f30021025e080802304a609d404b401180221a5c42c8abd0b9e2a82080c101011e060c0dd82ed030a00848d2862307fa381a0c2c84f0c4610c47b541839eae08cc21a8e0110b214440c2410183b604020b7c01915f9040604780230eea1fc41738e0c81172b1c26183d70856213a041c083011604047b0816f17aa380a0b7c1831d0d04060458083011e2f54273816f167e10dc18991188117020c045808f17aa0fc40808021234a3802080c77322f206fc0808e84837f1dcc8bc81bf071a188c7ac41bf82023d5a045c083011e008c3b991790eea1f84311808b02023b9a045cbd5020243c40458e5a83770fc48d24101a4ea2222041c08f0202020c76c90c31e92433401181bb0001020e0df808283b7008c6dd41bfa5ee3d1c7a58437147e20d40ddc78f227d020e76b8e8300461de441f80831db906163128f5c8203023c0808023030a3a1c7aa81bb1b363d820ddc1bb1ec244fc6b3934a8377150c2a68ac1086633ac67786f5099e3d8489f82390f221e4c3c787dd10ee20d40de86510ab62264158851c830b008c04781851d023a14155855118f2212c42987db100e06ea0c2c18500463cec15584c922d61eac3d687df100a06ee0dd81db052d04060478779020206fc7718b5f1dd506fe04781bf086600043c78b50837f163c84c41b38ef20b0a080c101011e1dcc8bc80010f521dd4402855103663b2426482ab06e506ce000914f0f5213241dd8b5d08b22db20c2c4331a5d03fe1558184811f09cc04780ff1f8105be3118eec81ff2a4407f411583662e5a07fc27701fd025e04b90a481ff03fc2bc8b2f1b5e08740df808f022a3d24225848d00d20c9c236826702de0bea0dfc08f022a03fc2bc8b2f1b5e087432092f70c4a2de40df8ef0862708e42f8808a81ff03fc189421d81fa20c20d9c02b036504561d7808f022a2cbc6d7857900d203e422e848d10620cb4319845b0b5a058c0ae830b0302087458f8f60843b008c129879b04390cb607c8579165e36bc4188dcc822b03fc0478115065e0cb4784432f811e03fc08a832d25ee3a6a08ac0fb02290cb62b986852259023e13b808e85ff1904167408f9522023c50e832d05fe2cbc22e80690af2) (q (ReplayFast.packedGroup 6 0x104441a883b229e1efc8b183b90177050c04dc10509ad020e011818480d7002c7b4830320e9014e005805300d6177c796406b86321554005869708ba10448af883b0046458c45783cb20e5014e00590750c4a443a008c85907fa1a5c534820d15f20464008939e8097002c01b93790096351c0058f4920aa008c31290d3073a17f2025c0371a8e04dc0058f49211a2b6c00590d521a6433c22f8d48806f15646a3803700162baa01bc0830016093c5c4400b8a0e01ac69080370096002c01940378722141c035826b07be14dc147400b81f6002c1c8804b006e0d04617400b81f600dc1c8804b1bb6141c07d8a2700d6486c1b98137009606dc01b8c2f253a002c09a80c5024e07b416381f300a61884974902080a7407487e90f9081643c2025c04b01f600dc0ed839100a6012c0ea806b01f600dc04d81f50c4618941c38a611ce610cc07a409b81f600dc203839106e6012c31186250382446c1708e72801703ec28381250b4a0e14990800a80a7141c936804b01f600dc174404b81fa012c07d80370136014c89b409b81f601ac0fa80fd009603ec01b838724362984219928880a703f402581b700d603ec01b840707220dcc2838a27051e015c90d82e5017e0c542d280b5065e03145f58be5177a1b0c098404b81f600dc28387b5151e0ebc025834100d6141c51383e108e617fc14787b501f60d3494e81b700a6007409a85a5024e0b6c06280bb058e07b4104811b02ee026c11386031849014e025850700d6289c1f080fb0716003a025c50707be0f8407d806b00a6003c025804903da031409240538a0e0f7c1f080fb00d60304061812500a607b207ec39101f603f41c0801b001e141c03583e108fa0e2e06085a4870303f41c880fb006e0d041af4373836e03ec283806b0cfe1e1425e8155263e06442fc43418a0e01ac1f08a2725c203142d240fd8722101c0db806b01f600dc2838a2701fa486c22e828f00ae0c4c1a0905f20b2352482e434181f600dc20380fd144e0c4c94e840700d6141c90d828f00ae11741b981b701f600dc1a090e686e706dc0358507080e03ec14785a5026a015c2e28181024e0b1c6df855507150dae9538d38867707e42f143278aaa0c6c5d4412b82ea058a05ec20d15f2046405e40fd825603f209cc2ab1fd903f60358a67032a0fc49368327027203f425a83c6827304e4193c06b14ce0c9a197c2ab07250c9e0ca836d0e310b968f8805507c10536010814c85530ca41544287862e49f206bc0d71c4502f605e805c83a309d4402873e830f4d2c219915a81af378c736406b865e0a1c0c380fb0a0e01ac5c18a2701ae33445308a6b067602e40058cd90caa0742143c57500d230e4172421d802607da035c06b050e087403542878c9a0f541ef83e108da178213fc4670d9503ce40d8c4c80e31204764406b80d601c406bc0050006141c0798cd114c2486c306846d05ca15d41c0833a80e301ac002827e80d71284143806b00e2412c574803703b501c603582870c4603ec01b8aec80d70a1c03580711fe603ec01b913480e3188c1aa8dd3006e460a035c287076601ac03880fb01ae3cc401b8aa481af035c5e1832703ee3e6a193c23b17323afa06bd083064e3f842ba80d70c4a447a193c03709d6447a038c0fb050e0ecc0fb823b006e188c1c386210f662d5c038908485a302046e74287876601ac19382871ff6400c168852320010b4601b8d74850f0b4484882870a4642ba143d0bb006e07dc11d8fab1d9e0c6c11883a319ca07cc0f6837704ca0e84143818714c201c419fcbed0c6d0b4616884a1067d0b4601b823b001e0b44530921b07c6107c310800b1da6130c59983b8864f0c9c1b58f1f01f60fb21b5c32707660dac07d807103ee08ec7b98f0d16ae3a2a1b5c327076601ac07d803704760fac1b5432787660c9c1b9901101f6298490d807103ee003c1f1841f206e3e2400584c3077220ac4038b3c86e70c9c25083731902148c6024373864e0ecc035803703ee3e7c2108ce2864f0ecc035837301f607dc11d832707b6141c03888591df60a246fc43279fc23bfc038831504620c9c88e4373876601ac07d803703ee08ec0078409083618842108ea114c2486c59983e3083e0dca210c31904ae307c16381f126320df4210441b8c423ef4770807116ae4392204c6211fce3c040388231100644821f6c03715e50fae3108e8f07b708c467282c70a950f5e18a8f5a87a70c6462343cf862e3d6a1d9c0fb04fd09ce86381018c424322035c27301f6040428392af00d50ec6795804d1e310456863852321e1040608a8100875b3d643108f5c80d701ac00743a58c42388a1c6c38d1ca50e7e3118e1287270abc7fa43918a0e21621c6c6211c9d0e2e31090e281eb0f8c07a4383a07a1c8481943818a6e02e21bdc0ab1e390de640287f1062e088c14c822709dd0dce6f4800a84870ebc121400787e6001a13ec27d11190b96172921a825702740954337866e32320bcc0ef02f10d0e30c8c66809b06c402640918c2a024207ec0fd06850dbe71886211c69085e10b871886db1104316889707421bca1b5c6211ef50da689d90ba84ff141c13f83e086cf188482e4363875a3d321afd05d06af188482c434fa0f6188483b43438ad6157c6644341970a2b4c41d824d22c60e0a13fccd104fd0cbe2838cd12436) (ReplayFast.packedGroup 6 0xb5c098922b066508662f585cf0bae16320bfc5f30bd615ea06cc57b045d021e1df808680bf036402f801c82471cf42aa817e810b4afc059405f8322017c5888219069202141928371018d011e16f85dd15ca048c9ce804705b60644132412385be2b94023812287d73fec80b83cf1e2d039e06c819100d24dfc5ce808501ce16840ad417f863605fa17cc06105f10f5621b9236879708dc2b443c789962e421d9d16f07990e8e18d8d10873b2b347f542e1a5fa2e720bac01901a2481a082c17501be0b8402581050727008410ac779072504160268407020a0a0473c41758c4a037e06f817505c2012c9368719042a13b422e8b072111085606f8407020a05d471a82e102920274025871915fa06ec22e801900ae0aac7618215031a3cd210ad247042a07420bac2e115fa006406f804b02ea0a041588f0082eb012c17084070376015c57e801907e20f7422e926d09da2a6429d815081bf0e8c170804b071249b438c84ed08ba05d458380de82eb101c02582e10376015c1d1926d09da0e240ba8c51267905d602582e10e3211741f8926d09da0e443108afd00320aac51a883f02ea226477f40df809649b4276871908ba2bf400c8149013a0fc420381bb07222a6402b8f370a76064406f839c82eb0b8457e926d0e321174276804b1ee22a6429d8c990c022c440ba8a4706490e765bf89e4871318841ce83888723007c3bc916d107e0e421d1c621080e0414718839d85c2012c1558a350727214c41f83f124da1c64276845d094e0e4620684c3085627921c5c4cb10fa4a7a0a8c149013a038c10582090642058c0b2920f02a21c5a170c0ff05c10dbe2648d3686bf131c61342e1870a0d7c1b782e100950e26055907686df101c082836e86bf0e141af41138632044a150c54f05410e160258b1906d50e067418373846206121b5d2970466435c31090da86c32c440c8815504450d3618b8302865b095c2e043038a9e1cf49bb91b302fd0b86155826d899214846d887af15a21de2135cb191c9d088e2bd85a302b504c657081ec8097002c025913d0016012c0d38aea80970c0c0258131080e0414005832d044609ac170826d1dde05e4216426b801609ac6fa8341862e08c4624422380163aec1188407020a38b42c7801f1e5a01940c882ab037a1f7489981a9044609341858269018e304c235897a865b0c0c098832b80320662181c04b0606002c155826f20aa465c8364303880e041400580ff1c59012e025800b15fa0064319929685f32a7422f8257259a373a025cc53001643340258621034e440a158c231252d08564028c5683a3007c05782b122bd04c6203800b00ae074410a8fef0016101c0828e1b004204c413a426b9c5a01347334215880e015c0e8800b04d631ac10a426b862a2c7c8364215801620e20e8c1d1001609aa0e8c215080e015c04e925503e60c54203810500160be43c181d11ec2065c319877085f3002c6298e60842b002c10a826ba04e087e005862115b640aa0e8c315003e1dd40e84215842a378c0058adb220618840254215880e015c00587832199077e14e8092836f18847b341ad8ae210fc41591ce82ef06b401b80111ab900de5ea8b83035a00dc0bb81b7240232420dbc1ad036e002c6e64177806e06b402b81b7042a077c42c869709da117410f81771d4a01345838ed4843f1a5c22e8ffb1d8e013411890970a9e21ec12a909083bf0854005908d05f23ffa0dbcbd5170606dc0d681df2402004482141df806e015c10a81b7035a004482181251d6906de0d6800b0022411a0d6cb8302732f5408281391952041409c81ad0f6204140db8559219106de3128138835b002c312855921d904e60d68037020a00cc005801120a63fb402d82151d7208c409c84c9156506b601b81050066002c8619061203243ac005805b042a06b40418f54835b002c771823124fe1fac3ed8b30830b34745b1410597aa0412098c255204d04165c181ad030a0414098800b00b6085407f8125246506b6098800b0c4618942ac9108830b15640c2418b89da2f5a0c2c2e90263002c008813100b6041410a818506d64a320c2c00b00b6085475d843320de41b411b82d31e5a019400780131fde4b0467f417788660caa082c037020904c6008800b20aa04c442c8b8320ae2dd42768feb20b60d9458b413180220d7a093c23104450496219928c820b2e0c02b40c38016409a05bc52d0be6087a035c01507e6002c18083df07ba00ac00780c3016e07c408c8388806f2f5401b806b1aba041409b8ada820b00dc03590a10022364207ac4c901830c64688406b806e03d406080f5006e004403540f581ea0c5419680fd83ca078c60f40f581ea03f4005805b036200dc0088f2b035a3ae4118813924f50046041801081fb00dc2ac80a1002230ba07ac037049e414a060c62317064072035cb831fd900de5ea8d4700d600dc00590a7010646d2035cd47170601aa05ed2d90fe101ae01b806b0106002c02d80c108664a6405e862303be147c81340bd801602f47f740c1835a009c005818b0c463aea05ec43304624b043f88b0c810721641fe8697017a29a2035c00b219e2c2c1b0405380160fdc82a404b8016409c6f190fe806f2e0c0058037009610140088d470016411c0418f3c8097012c01b80111a8e014c0358555063217f4257845d07c6))) (q (ReplayFast.packedGroup 6 0x85205dc09b00ce001c025840707e2185c9368719037613b42e783ab08ba015c10b8475153218d4272853b0dd6054204dc0bb00ce001c0608da3011e026c320808f1b5e01fc7898e131fd610ac7fa801f1941030605d8067000e045c93580c10dd2063409d8e0b1bf60d2c710418d9f0a3c6c1a59028827704ec00f8621060504ee3ba87791a0e43cc7c041179e32087c70c8d25201503060348b2f0af236bc22e80c1022711b4935827f0c8228ac22782a317a60fe42ff863d0c120142060c01d0542313c12b8f168177019c046409b9e26384c04d8f7c811b0fc41ee8afd08ba006416d8f191c323aa400f82570729019e0468d61000e023408b80670182044c20380571b721dec68d80ba822f087c0478fee82272a446d140c1811a019c0038a9100ae087c18a81bb06a9023603380071522015c0468fff1ffa15440608ffb09921af2060cfff1522015c0dd8ffc811b001c548821f00ce015c3d28adb2295019e0468d61000e02340338a91043e2a446d1862301773fac1118d7d1fe102360038a91011a3ff480080ab034e401a046c00700ce023205bce17099235f470e408d952202340d38a91043e02dc3109032816f02ac80a818b1af9023631081a72041019e0338006810702740cb4067813a063202ac19105be0c7416b880e809f132c57140078016013c6b0804f201202347bf8fff0aa6019c0bb80bf272e020c78a800723263fec8cd87f0809f019c0bb811301760a340ff8bd5009e3c6c5e18fee809f015402d8029099203040278e7c80ab013c78b4007802a0fcc1808cdf048a4b1c1ee802b0c36173c05b814d000e099c1e8841f022e169c56d85a9027601540e3873d07050a3691781ff82262c2c03340bb8176019a0b9cac9005607fa089c067011a3e3c05d8112829b0fcc188829282273c0c9cb8b0917863df205dcd5102ed019e046806701763ffc8048e1502e63c547bf801f1ffa154c3bc885318f232b47fd828d200902ee033808d029a3e0c02b821f066e015c0898a2f0176384c70c9123107e2a72089c05706da02ec70c811305890db602b8f1902260c0a19bce251e4a0b74811414d80ce02340a68e1b1e36026c7c240bb8632154c00f924f0eea1dcc42988050f7e02ec5fc430395b63c8a162cadb1c450536033808d029a0c0c2a98319066e0b6c1b6834d06da007c78b8c7915b621341628f2286db1de44298c7907d50d3600f80211e250cde0278dfa86073c0c7059397231105367128f8f1e4a026e00f83d680cf023404d80671ffe38540a68ffd272e0cdc7f4830315b6401a0a6cfff1efe154c237939707c213b49bb85fd200d019e033814d043f012c80c414d81360234033805706320d3410f814d06a9087e7c18583017e0db2033c08d00ce188c10f8fee80cf0d3404d808d06de0c642a9846f00ce34842768c19109a1ef48998145044a0604994436f88de3e041ee836f1a410d361a6804b189640621a6c08d0136312c7c1834c86db015c18c8adb05ca30cc39e87a520410d3602b831922560d321aace19066e3fb21a6d26d037613b480f937702f2408204dce25201240b40468f8f062a0cdc7fc87a5204611bc38c8370809f154c8c982570fe21fbc027917b22c6026c254433784aa00848c542c5915a2e82150c01d189e3c5c70b8ea70263007c1ca408d811a04c401bc407006d05ce7ff90091c2a467c78a4131826202340b982a11ffe402470a8fe91ff6153c97c8b0e8543012c917814d8612088c0a684c91c2d088e2648fea82e704c40468d61245e0a040254131811a04c4111804b02e60a84162835485433c9480b8e25003e117c12b924700b61de43b683950fe220fc3cb82f91d65088e7ff90091c2a0a8478a417380960a047928e25003e117c12b92470eda0e5491b87f10f2e3acc215927f016200645d14131811a04c40b98fff20123fec2648b8f08ba17f46ba417382620234025840702e60d3418484c30dd2021c0c5c4c9202905ce80b805b02ab01940c8805f253a289c29d81550af6168c199828f02b60b1c0c54131811a04c47ff8281201104c6046840701cf065403280f9032e064409882e105ae09342398333058e307c18582231621023607383a5066e02340b9836d1ffe3fa47fd8f150992448c4298aa7094d0db61b683fd095e2bcc5e1918286db3fe43128559208105ce034831e811b0cdc6b082db066e48bc1aa805b00d2003c00e8a270ade0db412f85fd0a2213a42368a21083a17fc2c681730326058c04685b0874b3ff478c902302ee0f3c00f8e18866f093c16d83371ffe38547fd8d251e290cde16d8337034e0db657983cf003e0e921aacf1707d6007c70b4337a05a3c9480b8d251c490b6e38c8cdf051a2924513836c826f01a407c800f19be0f841ee84ff0a1a0f04834826681cf0b6c09b8da308de1a5c23780e707ba34841f184ed0809039e073805b06a9039e2378065001e039c00e413785b604dc80c8ffd20161324811901b0c862abc4498621078e408480f8bbb0ef904de127813707da0cda202cfff01463fea1f6c46f07c213b41ee83e30a521014051862107da40aa202c46f07c20f742948621202a0fb66e3827f149901be032819100be33042b1806e866f007419b81dc86e340b48b0901685b70b6c6258da285c30b8413442db98963ff48118177013a0c5c03281970322) (q (ReplayFast.packedGroup 6 0x3a1c191818481af019c06b8f1f0c42069c79140d780ce0b6c935864101ae044c515806314de28d49528bd306c5044e0898a4b0c42069c7bc411387023d3a06bcf4d14963dca033c00b00ce044c09c80d70096025472b801f244243a206bc067022604e40a280d7003e364c07340d79c2e386470e80ab034e035a0a2c067022604e403e8b1918a6393209bc3bf053a02b2089c1370226002c0374113826e02c4005926b028a49ac0a68151022605520aec231006a49fa0aac00b05120dcc6fa41139b5e2cbc2bc811282a349ac0a6800b05120d2c707414d8016399400f800b244244020a2ce630512441a09bc137016249ac0039011206e387c0a1c4c7003e344a09bc0b10c8204dc00f8289028628ac03185f30bd61dac2ff84ed244614ec089819a828749ac00f813b2442444209dd2470fe2095c196802d1bc206bc3108ef6805b491c3f88257065a37840164137826a28ac5e98b19071904d6935813514960dcc6f841359ce218840d38e7680cf002c046806700960b6c04a8e5721d6007c025800b07ae015c0cf832d1dc5019e005808d05b6019c09a800708ae40748178057033e11fc7574135800e387a033c067003e491c8798057033e085409a84811dcd04d692387f124fe0cb45db406783aa04ac0338e5b01de037a033c179020a019a095c00b0c2e49b438c84e52655048e01580050012190466f876b08da0c442628b04810b007c3b791af196a117c29d8084822b132c22a408d811a05da080c1a706c501ae0058010808b430c025908c802328cc008401da402039a008c045152207540088123003a440c874838921490076091801100d60114548814d1bc6070c8694011803a048c0358011070a2a3a00ec12300d600441c280450156378c84a4011808a2a4487a8045152200440228a9100d600749008101022900760228a911bb6048c0228a9100d61e0c02b8065003a003a091cd2b008a2a448de80ab017f001c81c406b813a01ac05f40d98aca0c8409540bf832e065415983f10e3218b430b88970c720c1c05f81e9018a0cca060c007200502fe0ca81ed273207c493681490242031a02fc2ab03690076159806503224a745e683210236056c0b8801c808b011402f80d9017e42cc06040bf9ffe016c806406f800e409a02fc0d9008a048c037920123b2015c2c185c5017e46dc90082e51866017c1b581098c524252037c045236e011406c81231a4213b490083ff021201bc145412381f20112079d0cb070a425a073c0072021036604e8044819f001c81d40b3a1de012c85640a3862e049a02fc0a305ca30cc05987a5200e017c80140b3a0421cf480e40a3a0121e9481140a19bba3b2a04ac21f1ffd02268048ed51bba428a02fc55506361cf409187f308ba197c12683dd01e63222023c621221d011602f8089008a2b6c003804500be011c31090ab163a440a023c13b1fa50116032800f008e011402f804b1935022606c9026808b0194007805f008a011c0a640678c42397202fc05f15b6017c09b8583019e02fc02b806706ea0b9404491a51b720f8c3e1877b03760da418d8bb51866050c12681ed03e619543188a97185a308c32e90908113427485090a30e7a0c6c6194067817e015c58c8105055649ec11880672196065c7744067862a154c050405f80ca003c023813702ee033c0738067011202546e2805f26e20a3a04ac3e309da028c189408987be0f74276845d06d22c1c6ed406787e20f7c0ca819700ca05dc0c88bcd06c2019c04a82d7068a0d241a3813507360ccc0598a7101120a42073c137019e2c640828273026e05dc0734137808a2b6c02280cf1a4213b423783dd07c6028c0ee8137189604260849094826f13b41ee83e301460aac09b85c519ae3edc03790dc826f13b41ee83c50782108c29d8a3d0955033e0039003019e05dc80e87a500ae039c0aa40cfa00640ec69084ed00de01147c4406f98321e7c42682c722663402022c46f07ba07745ce804508de0f74690813700dd028605082ab163a43cc89583d317ce1f044008c1b05760d440a18145115a30c42018703019e22d20a6cdd921d504ee8828b212159045e2a9831b0fe504267d190970c5217ba079c63103d903a611980f3242d015619f8638808f011c02a40d9a14e43fc58e910a8183433486a8b1d211902de2fd86ed08020142059c1650582057204ac3250129026e1bd8f2280cf17cc2f580d8809314dc0248134800f002c0338177000e1904047809b0eca101c05b80b31fd2098c7f7822304ae01fc05dc0b509d20cbc5df40b782ee02c6154885924d619a4534409b97aa019a046ccdf02e60fcc320830107be0f7430485cf029a105c1e880e9078607c46bd931880cf001c033809b1ffe385478a808d1ff6480400f87790eda1dbc429883f10561e5c89980b11ffa0b745a68f7f05f23a92058c64100fe2ab4802408d80ce026c78a8e15003e3ffc12b87790eda1dbc41f8797226649fc113808d05ba117c5b38f7f072a02c421581751d4902ce1d8808f1e25026e033809b017602dc1cf804b080e0d343bc87730eda20ac3d58797145e0b7422f8257196a3d6c0598057016214ec185818102be059c311839d0446042205bc0bb0136019c02580c1016e012c00f87790c42069c0c58d072029030678b84c91afa3c7205dc09b00ce02ec1cf804b069a) (ReplayFast.packedGroup 6 0x84702408984aa45d2043c02300423802040c6231ce901f618b8bb880e3455c8bd840f11724852035c00b0129019e0d8810480bf002c859400980d6002202dc00b00b500460088008808f08dc0e54045810e01140058009227901160048045000f001c7f94045808e011402f808f000e407401180e725ea40ba02fc1790381017630d8ac8808f011c005800904c6001c37484e9016a40dc80182af04a62efa023c047008a023c654404780460852022cf6f0c462aa2021c24d076500d61578114805b0aac2294025887e00d2004c025018200b40048025010e001c0538e1e8013009400480ce805b00b40bb4039847210fc03c4025804a02940128039034e02c201cc009004a017401c816f00863494012805d02ee069c391404382ee002c84b8e39211a007c023403980ba009400580090072010c050909880870ebc021801f01122fa4038404382ee036471d4039804a01740bb8009001600e484c90ad1c7a3b2c022809d02921c6422e801f01c20c2c18d81d1156100e6021805f0086007c5f4876d00021de4764908b0f1a1e3c429823101a613649368077049a13b460e803903d9017e00f90a31daa425c04e81490e3211748af8ac501c202bc29d92c500ad010e0bb8e47008638e202ec025001600b402e8e3d0016007c91090a480bb0024012802d00ba34942648d070fc61dec63f8e3e80bb00b402e816f1c7205bc92387f101350176016827f01e2017416d8ec7212208c40698257034e0b940848a5314a22804666405d85b638e2023cbe92115010e0bb82811c750096005804700ba009458e8f60804b011c02e8025008605bc58c81d500ce3d1a021c1d507b6019c7424025808e01740128b19048a0402012c02d04fe03c40128b1d1d11009618b81d50462010c05180e1110a0b1c3f887ef053e0a940f8939d26321e4c4578a0104820d64523837f06fa33c437f8b1b172629140be87d3231a009406d8c2080bb011c00481d500ba019c7af405d80163da402e8b191ea5017612282b11d21011e0058009008e04e402e805f00fa012c0538e5680fb0024023805d00be029c004804700ba017c09c8b1908c60c5c7248afd00320aac4428df280bf002c0598b19001602cc03e801f248e1de43f0880510a6438c1f8926d0e322bf4276845d0032129c26189e5085648dc774823100bd01f609c81d51cbe019e0d380de80bb017418b82d080bb0024023800b01662c640048047027201740d380f280bb04ac57e817900320414774832d1cbd011e0058009008e00b402e83af0102019c03e8e6280cf0c5c03382c703e209348c5801f04d502060058b19221501760468317005a017416381f1049a0204112408d85b6438a033c31705362014923826a80bb0c5c14d8c25100a08cc9238e68808f09fc016805d008e0c5c6e787ef115e1bfc8b1862103aa0a6414d829f054a0b1c0f881ef263233948fd8359148e0df411482d524ae30840ce81a3146d011e58c81a70016011a02ec05d062e373c3f791630fe200b414c829b248e459416381f103de4e74500820b00ce023472886eb0cf60332046c0ef159d019e16d838c80bb069c16d83fe803b007c00e402d90b20ca41068a6907fa047c08c805d0c7200a49b2400980120304004802d00ce3cfc0468f391bc649ac79d408d9e7e072479d80ab01de3d12033c02d00160024033926b011a42948468de321310236127808d015a423c71f90af2402377400f825705ba3b3402b80611eb60c2c04240ad849e2ca46f192471c71023684d8e3b003e4882033c02d0016002404681c9015a05e457e8719003211740338e3d214a31ec76540ada1364274119927f0fd61f6c8e580e2805b002401680d7015a3ce46f18f3e81af00b4203800b0012035c05680451bc6429206bc1a7005a002406b840702ee044c85e909502863912089c00b0226007c92387791126214c415812304860ea48b64123a1260ad41c54113880e05dc0b640d9880e05dc71c8ddd1bdd035e01680ad880e04aa033c40702ee2bf493683f10e320064276845d00ce0e4471f4067880e05dc0558b291c8a3b4c3c98af6805b002c00480671e7a426405881af005a002c84690a7214a35b45e98e3d145602b4765402d8016429c79e808d048a00b471e40b18016326a033c00900ce02960d3816a80cf00240528177213a38ec033909a814b069c05240ad887e0572052c00901620b6c18980a516522a3a052cd33248e390a04dd091211e08cc93f4031803e0e9a00ec0d300790026018801d0012021e0038f1e801300240ea809b001602746af401d806200240058087012a007404e8030810f002409c800b00b6075404e8087013746dc06f40879c92431c8628067a48e095c119924a8013002c02d802b024606bc1b1800b005606bc091805b01ce0624015864100121dac233806714560a8c51583f900a1019e005802b1626048c02d8067016204d2033c2890276437a018c00b00ce035c018804b1ea900c60188f19034e026a018c00b03aa044c0a280a50c2a04dc06f87a5077e1bac5e98057015a4c6c03080311ba2021c10480d909c504de58c8f46814b0754052814d01be04dc68a414d9e8e3a140d68f56828b29bc68a82331eda292c7a54113825605e408283ac81af019c00580d705b63d24935800b1ec63d940898235035e06da089c00b1e36)))) (q (q (ReplayFast.packedGroup 6 0x1e9a016ca49046612bc1f1800b019e035c077802d003e2cb2016cf29005a3cb2067c233095e0f8c07880e7019e3e6c798801f182d039e2888cd10bfa06c42378057191e29e4163829d065e09e465740cf8466002c073801f1e5200b406740f1801603be716802d1c51039e60b8d6f1e09038e0bb83fb00520914515805f20ae417c2058b7520b5033e8368b211f2d03063109084817f325479b40b78016188c85380b703b23b3c05f909d048a424490080291c8203047a0814f215d03060059161214d02fe02690bb0016429c01b854f0266390205bc0231edd028e01180be8143008c06740898992474201ec0570047028c01e80890142008a01ec03d0046022400b800f01360ba2051c023007a076c04dc61d0135028602d824a801f018c0a3800e81130284011808903aa18943118387222608dc5c1874301462a9401083cb15220c5c88f40b1943e3d32050c03d0c3a008c04dc1af04bd022605b81db0036024401e402380460754617803d0112026c05080b1007902863218bac811305dc3118023020a002c02c90f11dce43ac08090c6810f187415b82110399008e01e811d0136005c311862502ee048c04380890142038c08a84c9007a008c01092f92606214c88984a709da0302011ce0700460422071c03d05d202c628880c0814305dc08e8123010e188c01e8089002e02c401080a10992187407193030332180a050c017007a18740718315014102c607e8115016203bc70440898016390484890af037e2a8a043c03d0136005c31186250016021c078867d219e2e6c73190ff022a1bac0ac80e70e9a008404487e503e6079c36d40f18c4a002c043803d01e64be44158879025603c40588339221d04ae05890d4810f002c01e908d010e429485580210579048e091811c824b002c867411d82ee0164311800b02560494010811d0992309c9818ef2823b188c76e811d21ad049672781251bf104ae3118eed1cc6047487f40fd81623952079c0b11ccd02de311800b212206fc05b40f18016097c88140e78c3a0a140e740c18e9a44c204dc0171812187411e809b03a6083c2be40ad806e38e2043c0371c7901d65e190e2807b1864060800b015a021c02d824b0c4618940ea803d035e2a445cd8387222603f4552403d8c462e0c03a8efb223a441c01e8e7080eb188c0738eff1cea008403a40e782323bcc87f803d1cd1030630c8087001602b431180c1170603cc17490cf21be435c0d784cb055e0c1487140c1815a021c005862301820b6c17440c1970606bc0738edd1c9e030487140e78036029204fc021013d02b604380e7015a017c12540e7801602b412180b78c46076c76790af01ce2d740108e40815b002c31190910036186431181db2122029605b83f109e9028618b8134811b017c0f54087810e188c0508059011a02b487c8017014a0abc5a1819900650296005909f21163cec0789098811b01640508087001604ac09b80370c46189430c80a50272132404684c90dea4bd40d280010ee61d043d4914f10ca45e42a292190772129c28a8283222104e637a86230c4a005c03682f321be0abc2658a4100021dd407192450f5221943f8830f061a0784571810d0d2a1a4c0bd853d045a0882052c6f5002e01b486780a500021dd43d4914f10ca379c88382af09a64bbc34a853d021902366be808c826f00dc37a86230c4a42441218e4100424be40008d69260620ac44a87a9077248641f390a50e82151414190b08257002c311812b01623ddc8719169221504d60cc8fbe8257188c84890a7216e20dc85d40a18c46021c00b812b0142002c0f58135022a431a09ad08b24024262050c12b0c46021c00b8135001607ac08a90cf0142045431181991f7104d6311801703d6017c848412b810e048e00b8afc823f00ac0fa411580b607aa082c0211cb501d600087a90eea20143f882af09a63284914810d03c201d411040a78d0230ea043c6230016041402c8ee721e208dc312862321f205dc05382af24f600cc08a8021010e035c72e41158766078492240a7814e4244010824316b904160058059006e188c08f8115020a037486b84331ad2309c62041058c4610dc11b811d0e8616241e681e303c2491415781051cc9045601b81152122090c613411f9de63bb49498edc823b008497c883f10f200043c78437046e0ecc1ea8d45023a103a08cc2af09a60c1208ad0a9214a38f484684151545044e32088a08137005c04d41099cd24bd472741059cd64bd47284103845e17cc147410189922d7207ec4c9088503ce03180170c3e461c66f864b089a09440b08d21231d03c68918c9681df008c97a8e6e81cf09ec91a82bf04260a1413d40e3813e31942b440df81f207da048c3f10121036e22f813081af144406b84ae81b310cc252403d80421de44298c790992129c2da80010f52486441587751162201418b91e5007a14fc14c85690dfe0b2c16483e507ce0a9c115881c81af0fe41474073844e0a740e6403f90560ed201ec317013e1dd4402876d0f1a0c5c8f2918b0ad2075c01f803d020601cc1da40cd8046008470440c180420c5c1e590d681671dcc3b7831718d102c618b80fd062e2d6c0f0918a815b05dc04340a782ee38ea052c023058500a601481768147189492f40a1805615445ec8de6813708f40e740958c6e4a2c31d408d8046) (q (ReplayFast.packedGroup 6 0x369a00cc6b5149212bc82f905107c6131c156932d155e201444980310a2e1a4a007c01f0032003c7624019865a420a00ac00b0002018c5ea8e370c2e0fc49588035085600741e482511d89000603180030032005400d8ec51c6e02fc7fc800500021e3c069871908ba08c407080af00ee0c2c0c0816702d2056c7d04035a0ea00d405f8d41158900d683a80831d8a154401a883f1a8221fa01ac16904621e543e1877b00ee05040d480d1030209340a480c68057001400b8b83001e07ac05f4021984e3b12007c00f0042417a007c005003207ac03180291c6e4144005907506563e8401a80130c36003c04540218016364c83a400581f6001404e802100be0fda010c0d901f6001404e80bb00b64152002c00515fa480401584f100ea008c0bb80f92402015c010900b05f6385a010c0f92402008c02b80fb009a47640104075a40200ac047862305d201d4058402182ee0134900809f17b22f44402802107a6395204fc04d1c92432c1558319013d00ae06c920101da3fac07d80bb01f23e4c900802b019d03b606c80fb0176480407c8f9305560c5414c8807019d036600280fb01b100ae0158005105d036652a8010819f03cc043c0d91d6e033c7f5905906ae4174821823101da2a4417a8063002649fc8c2808681db415c82f840b01b7097c00940d9819e3fac1ab905d005a410a067d04317060d5c82e8619035e417c7149059062e462450f8062814f029c82f83ef20ad029e06790590c821884053905c819f007462f888f1f25030620381771c26030402c8e288183101c0bb92931c5d00960338025046603043f08877037206f432881f3055a19ac09f80128183019c8ab91550819022e045801c8177411c9009042816b080467e4091973a0f7424e80ec810b00240034069975e18da028c61907e2006c08892b119be0144225853104ce11b438c4031855a0a6419e8296804b01949534013a0fe01a471980310026018c12b801f04ea4132009c00b20e2021400e80131d82091482d846f1a420f74276936d2459004e042801d00d238cc01880131fea08c4196806308de2a4438c908720f2416c012877e810b004c7fa80691c6600c400590710aa2021476080910376416a048c1870a3e00bc0d940858062002c838816f20b64db4083907880d318842ac908480cb00b403340318062413484380131fea2c7483c403180ca018c1318031209a002c009825726da02ea030c0b5177d00c60328f9d00c6095c030831f010a00c4719406180263fd40348061003a3b0411882d3086e41e2042c0f9063e38cc0098ff500c6095c19680851d820bfc00e40659f3a03e40098ff500ca024482d8183032e4134760832f110a0c2c609838f0736098406740919f3a004c7fa92f3003a0244033904c81234bcc00e80d90dc5004e0098091003a190405380c08123024482d801301b641e40e186e32109036e048905b01b310c483c40918c3e006c005862101224212038c25701b5004e08080fd00c6421c009801d00e2416c90080d903ea3b02038c013003a421c038904c8027030407e8063210e1284082905b26da48040fa81dd1d82004c06b83a31f39041630f801b01be41347ce83171bce154c44887c12302130c8c38ec08203002c83840fda10e03f45c18e3281fb007c1e7904c81e736e400e40a584661f1200ec01d20a6292461740a3803e018a043c2ad05b100ee2648396803b41140bb800b20c200ec1d78fed003a418a01dc1771c564114005906101e609b200ed053099206c49008e2b003a07d475c8237173e00cc06b8c2e803b1324031801d003e1de4833800116ba1d044298895253e0abc63e930b0f5216d4051401d80c6007c00e8d6f20c9007600f877910a63fb402c905318f2132425385b509da20ac000878b1ab635641138087002e3ae4069822b257600741da803b05e207ec21e8439025e179a043c0870ee61eac3ba861d1bce074c0e78033053a0ae410792450216046c163812d032604a2048c0910149026e04d906081e70aac822409b886241b204cc5fb0de619d2031cf2f01323ca40318f2b00164a4c7964099813203cc03181011e55018e79781051e52002c79680fd01e6131c0318f3701363c142a987210e020c6479340fd951203f479a409b820a3ca4034809a820b3cbc082801b008a018c79b8b1d1e4d041630b810500162a240528f34820b2a240488f3480c7018c30c8a89035e3cd2031caab00c639fc79380450c821a040d08f290136043c03480f316ae3c12031c64100c6026c1678f2881333cc45ea83f100b2026450c41019e4e1a1c0808f291492019c02c8044820303cc0058f2d098e35f479740fd85ea097a04dc00b1e5a4804793809b155603f4402810f01e6131c5a587af15c648a409682c716e103f6555809b00163cb407e810f01e503f68bd8829098e1d8204dcf3114323cbc3208f371e4e2c7408c8045013603ce45381a714b903c6011804d008903be1018c1b0399039e236868c81c703e446040cf84d22ecc91840a3827a0432047c023011d028631280a281031894011808102f2496a040c0a117aa0202050cd17014207e406792750825033e0058bd50142443473382b504dd01c61bc854f00e100b6071802d20ee2924717800b20da17f482b80cf1f32035c6d8924f1e5d033e005906d08ba0c548c48f2f08de) (ReplayFast.packedGroup 6 0x13e11981b105ea00740558157209d011e0058039800e411a007c0e9001d00be21f82370072011c3ee8825037a00bc43b87931a7e2d92017c7dd037a06e4175843f104a0edc328827d005e1dba023c43f0f2244cc43392ed19e22d9411081270ca2468c2458271066a0d740238a8b15ba0bac8d34047887e4bb4138848b180e220444587fd102209646a280b907d220a428d83ba807301b421f80a5009e00740238793105200e41db80b107760f8c244851b244e0fa4031883304ae49fc06a87e905ce1fac0fe87db05d606f2027c43f1baa4b0c43b81ab035101360f682c7049a0112025d2271a6e3482022d2450eea0a743f8934f0bed00de005801100aa12c2012c00b001a00441028207096207b452a8003002e289c01b803d07ea4bf400283e1024203240124005800a0f6423a80c500b500f60058011040e07b41ee92db068500960058037001a00442588025040e07b430c801514aa005c001824d058e22fc1028a0113f6020c53b81cd02420d0c14e83e3052e49144028801226600f41c6801f06c500f600588291a060edc17e8c1f14b6007c18580691c1d00de005800d002212c4012820703da186402a8a55002e0b1c102827f02264bf498e834307c600b44fd81cd053a0a5c9228805100220a489980371a060edc17e801f1cc63c2c73340378016003400882070962009402a8113117e0a1c1ff402d9a42048435240298772027c4124025834e0032010c77b100e08840398296801b001c00680250046008402583af0992340c6d8880500520a7401186230142015c0c740298f5e008c022840700960a5c08582c703ca04b456380e30079009607f8006804300840128177005a210c014402d8042009431180232039009601187b1008a287c05040218016188c0118021011e442c0378b1d21fd00860058b3e801b002c00386250c46008c006804b018604940108a4921d9008602686230102091458e83411de500360038623004600840128097011e404487182ef05560032014c6230676396a012c0070c4a188c52482db21f50086003802100ce013401b8623004a438c727854f03f20ef412f90de804b013414080808043008c3119011004600dc31183931c3d001e00580bf0042003c0038053010e00742a4905d20b20c2412f936c800f0084007802500520c5c5c180a9000d00960058021001e0094836906f02321884009825f20e500960128021001e00b475e83870232036a016c4c90042003c18b80f5005a38bc83b834f1f324624063402d80fa10fc05e40258042003c012802d069e2c7401d8006805b002c0128021001e00740338d7900d638b48368619002e086c05180b2804b0084007800b005a001c30c8017011a018c059801f00a238b4060801c8043013c00e806101360094613817700ca35f47178ebd002e0084031801f158e223c7cc4065804a0184027801d0136309c6be8ff100ca3af2012c0bf009e00740388feb004a415a038c00b017e02d482e80710026077c00580bf016a4174340804f02ee018404d8c3b003a01c4009807f14823e4c06b8a270bfa08fc2714071817e013c0bb8061013602d482e9059003a38a40538eb700f601c4063c0d700c502d605f83568137002c03080bf009e0074261936d0992415c0128feb114241641b3807fa4061c1c288913080c3002c05f804f003a415404d906f0c421b8c839404f801602fc3208a9104c6013c837895b0c4201fc839801326da13a434082af18760182027c00b017e021c02782f526d1013e5488063017e021c05a82af1b4e007c6818db1100a224c3d7922905321a4c02786bf06b6149417140bf85b6007402c80071492019a04ec00b013a004205dc00b249a004205cc7f10fc233dc16c812703520bac198835d102d02d617a801281630edc8f183e3244e018a048c091211501d61038619083202d42fb82650389015600482070c3201dc05a85f705ee015405880750cf102c602a91290c7502be0119049040a38fa054c0a51891027e8998220813b31649224099802e2952049c25b04ba046a03dd0431d6e415c7c9807b225e1762048cfa3212e423c1938ec681171dcc8b1873f2315020e1f08cd1000a11d200ac01501dd01de00a8619040e01549458099260101d62fd86f2802b186400a8baf251619d2002c005043101a600280a880530014014405f800a087202ec0050171016e002858c80a3001411d402b800a07d2010c00503d5006e002815a803300140b14015840601a2007c00b0003005400080591ff1000600a90750002018c0078e3708a201740094001800200540159074802b417c83a84c90002007400c80208003002c83a800120be132400d4001800201447fc40019896000400a80df1f4100ee002824a806b2e740a582e08057020c762926d09da00ac009836516c100ae0d8801d02f2019c828401b800a0064762800b20ea35cc6b8908300363fe40158fa1043a38dc02d8063006a095c6b4803b0e8204c41f382cc8037006c00980191d8a45c4844907d087e08e40a98cda8037002c00c801a80b711bc005907500563e8400c8090805741445c18e37062a205400e90832312018c23785fd05d90066005907522e2422412f8013005600647fc40578016024a01ac0bf01e20332018c0230039006e83a8ec522e242241af801d0bfa14442378859017e))) (q (ReplayFast.packedGroup 5 0x8140018015003210c466580991be900660058f3d1d0e00ec4478f551e1247ac41490f2802f000c00580991dc50056005859b0bb608dc21f83b70cb220943c8864900f1000e0018015007600f497083e3049a0ddc4fd807505ea005c79f82871ee1005e2cd80251d01005600182c7040e295401e92e1002e0f8c12684c90c32005479f8645004200fa00ac59b004d000e04c8023058e081430c820714aa00f4970827f002a000c1f1824d06ee27ec1328a01263a01240e6807505be039c14e824905ea352c07584c9003613b41f0805d083a00640b3801d0219008e16392e1049a00f41f182050992008c2cd80291c7e2db4927803e80534b8412682070c3208140098021003e20ac06583b48047009c6fb80231d99009e6be80251d91008e00f80128037129c631885323fa1de42cd801f1c7d003600884b1000100160008011000e12c4002800d040e4b8404982b90035001610385f70c324b8404a802b049a295400182b3040a009c03b86ef007a03dc1fa8023005a0012013c00b044e0a140138089005e00a2013c027005f0f8c01e4027801608842cd87f101ba2e9a006c203001a005c08f804080473c3c1f0400d87420e641238203183617da003c00b001a004400380008027081c02684b0800f009400980ad211e004c20380270046007c79c81a70056425401781c3212e024400387b88047008c847402fa60e423a009c2070026006e57280368027081c1278013003600bc9358e49218e007c12b92490089006e009820714aa4a740f680030062006c7a3926b050e3d4a00dc093032217941a98347003500c610381ef058e07b41268c1f062a171493580328027002c10380bb049e423471c908b211e4254848926b14aa07b400990970076093400f81171e7200d47d1402f840e093c1438e5503da007c04e824d008a0a54045402394aa004e00b92e100863b1a006c0252119001e276802e8003000400686b28003002c0088023008e000401c80070062008c08980131522008c64b8b8300a5001e00880392526008c0034047802200e400884c9008e00c4027800d0046012c1d18eb48097008c0258b8300a2129c276884100a7018c006924f1c4d014601180631096214c8a7924f0776014c21f805080a7008c74a805f1bd9014600680ae809f011c01d8030808f35e401cc00b004600e2008c0850016004405b403588de00d2008c0110019003e0078007800e4122017c00b051e05fc081400f805e003c00386b2805f29240069136803b2f2c566400f800e003c009801d2096097c576400f801e00760178eb51aa6353c02386f5009e004c0288277003901462638bf101c9) (q (ReplayFast.packedGroup 1 0x140088007001600540018205002e3d8400f800b0026429200bc00b1cc10056017800b0006081400a80190036005c01d8df5003e004c765401b8016) (ReplayFast.packedGroup 0 0x1280b70006003c0004003801206c4000c00100b20042000c001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39818 : (runProg 6 (evenMask 217) (s39818,get4 s39818 0) p39818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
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
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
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
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h10 h21 h50 h51 h57 h67 h74 h75 h85 h89 h99 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s39818 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3557,(R (R Z7517 u89 89) u118 118),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1016,Z4666,Z1016,Z1016⟩,⟨(R u116 Z1858 116),Z5649,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2484 112),Z6740,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z282,Z3826,(R Z7628 u119 119),Z282⟩,⟨(R u96 Z1229 96),Z4930,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z5858,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2930 113),(R Z6890 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u10 Z472 10),Z4094,(R Z7824 u118 118),(R u10 Z472 10)⟩,⟨(R u96 Z1451 96),Z5171,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2225 75),Z6168,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7036,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z724,Z4370,Z724,Z724⟩,⟨(R u96 Z1608 96),Z5440,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2345,(R Z6508 u89 89),Z2345,Z2345⟩,⟨Z3335,Z7401,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,Z7544,(R u1 Z91 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4755,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1918 u97 97),Z5728,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6803,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z300,Z3861,(R Z7710 u89 89),Z300⟩,⟨(R u10 Z1310 10),Z5058,(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨Z2083,Z5970,Z2083,Z2083⟩,⟨Z2988,Z6944,Z2988,Z2988⟩⟩,⟨⟨(R u75 Z557 75),Z4162,Z7852,(R u75 Z557 75)⟩,⟨Z1508,Z5218,Z1508,Z1508⟩,⟨(R u48 Z2259 48),(R Z6334 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3163,Z7092,Z3163,Z3163⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4434,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1652 96),Z5480,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),(R Z6550 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3394,Z7422,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z178,Z3672,Z7566,Z178⟩,⟨(R Z1142 u85 85),Z4783,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1946,Z5760,Z1946,Z1946⟩,⟨(R u113 Z2724 113),(R (R Z6835 u89 89) u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z341,Z3879,(R Z7732 u89 89),Z341⟩,⟨(R (R Z1357 u74 74) u89 89),Z5083,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2135 u97 97),(R Z6058 u89 89),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3009,Z6968,Z3009,Z3009⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4230,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z5262,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2303,(R Z6386 u119 119),Z2303,Z2303⟩,⟨Z3226,(R (R Z7124 u89 89) u119 119),Z3226,Z3226⟩⟩,⟨⟨Z921,Z4518,Z921,Z921⟩,⟨Z1751,Z5531,Z1751,Z1751⟩,⟨(R u48 Z2409 48),(R Z6636 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3447,Z7461,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3756,Z7605,(R u65 Z225 65)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4858,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z1999 u35 35),Z5814,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u51 Z2804 51),(R Z6864 u118 118),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z378,Z4006,(R Z7764 u119 119),Z378⟩,⟨(R Z1408 u89 89),Z5133,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2183,Z6115,Z2183,Z2183⟩,⟨(R Z3051 u115 115),Z6999,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z668,Z4302,Z668,Z668⟩,⟨(R u32 Z1576 32),Z5304,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2329,Z6424,Z2329,Z2329⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7153 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u51 Z954 51),Z4590,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z5597,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u48 Z2461 48),(R Z6700 u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3495,(R Z7485 u119 119),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,(R Z7521 u89 89),(R u65 Z28 65)⟩,⟨(R u116 Z1022 116),Z4690,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1873,Z5671,Z1873,Z1873⟩,⟨(R u113 Z2508 113),Z6747,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z288,Z3830,Z7632,Z288⟩,⟨(R u96 Z1238 96),Z4957,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),Z5865,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,(R Z6896 u118 118),Z2958,Z2958⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4114,(R Z7828 u119 119),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u96 Z1458 96),Z5183,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2231 75),Z6299,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3134,Z7075,Z3134,Z3134⟩⟩,⟨⟨(R Z746 u11 11),Z4386,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1633 32),Z5455,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2349 48),(R (R Z6519 u89 89) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3343,(R Z7407 u119 119),Z3343,Z3343⟩⟩⟩,⟨⟨⟨Z146,Z3639,Z7549,Z146⟩,⟨(R u21 Z1096 21),Z4760,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1923 u97 97),Z5736,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u116 Z2668 116),Z6808,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z310,Z3866,(R Z7715 u89 89),Z310⟩,⟨Z1314,Z5062,Z1314,Z1314⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6002,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2993,Z6951,Z2993,Z2993⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4178,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R Z1516 u85 85),Z5230,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2273 112),Z6340,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3182,Z7097,Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4450,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1656 96),Z5491,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2387 112),Z6558,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3412,(R (R Z7439 u89 89) u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z182,Z3684,(R (R Z7583 u89 89) u118 118),Z182⟩,⟨(R (R Z1146 u85 85) u118 118),Z4805,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1954,Z5794,Z1954,Z1954⟩,⟨Z2750,Z6840,Z2750,Z2750⟩⟩,⟨⟨(R Z348 u67 67),Z3883,Z7746,(R Z348 u67 67)⟩,⟨Z1362,Z5095,Z1362,Z1362⟩,⟨(R u10 Z2145 10),Z6074,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R u51 Z3019 51),(R Z6984 u89 89),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z647,Z4250,Z647,Z647⟩,⟨(R u96 Z1548 96),Z5266,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2308,Z6396,Z2308,Z2308⟩,⟨Z3236,Z7130,Z3236,Z3236⟩⟩,⟨⟨Z927,Z4534,Z927,Z927⟩,⟨Z1756,Z5541,Z1756,Z1756⟩,⟨(R u112 Z2429 112),Z6646,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3454,Z7467,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3761,Z7610,(R u65 Z238 65)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4894,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2007,Z5830,Z2007,Z2007⟩,⟨(R Z2811 u53 53),(R (R Z6874 u118 118) u119 119),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z383,Z4022,(R Z7798 u118 118),Z383⟩,⟨(R u32 Z1420 32),Z5141,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2187 u74 74),(R Z6127 u89 89),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3078 u52 52),Z7015,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u10 Z676 10),Z4318,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u32 Z1580 32),Z5309,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2333,(R Z6435 u119 119),Z2333,Z2333⟩,⟨Z3317,Z7157,Z3317,Z3317⟩⟩,⟨⟨Z967,Z4610,Z967,Z967⟩,⟨(R (R Z1843 u35 35) u52 52),Z5606,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u112 Z2472 112),Z6712,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3515,(R Z7490 u89 89),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3613,(R Z7527 u119 119),(R u65 Z62 65)⟩,⟨(R u116 Z1030 116),Z4718,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5704,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2519 113),(R Z6789 u119 119),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z292,Z3847,(R (R Z7693 u89 89) u119 119),Z292⟩,⟨(R u96 Z1245 96),Z4986,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),Z5871,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6900,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u75 Z541 75),Z4130,(R (R Z7843 u118 118) u119 119),(R u75 Z541 75)⟩,⟨(R u21 Z1480 21),Z5189,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u99 (R u75 Z2235 75) 99),Z6310,(R u99 (R u75 Z2235 75) 99),(R u99 (R u75 Z2235 75) 99)⟩,⟨Z3151,Z7081,Z3151,Z3151⟩⟩,⟨⟨(R u75 Z761 75),Z4402,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1644 96),Z5462,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),(R Z6524 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3375,(R Z7412 u89 89),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z158,Z3658,(R Z7558 u118 118),Z158⟩,⟨(R u21 Z1101 21),Z4764,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1930,Z5745,Z1930,Z1930⟩,⟨(R u116 Z2673 116),(R Z6814 u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R Z323 u5 5),Z3871,(R (R Z7724 u89 89) u118 118),(R Z323 u5 5)⟩,⟨(R u10 Z1324 10),Z5066,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2113,Z6020,Z2113,Z2113⟩,⟨Z2997,Z6956,Z2997,Z2997⟩⟩,⟨⟨(R u10 Z581 10),Z4194,(R u10 Z581 10),(R u10 Z581 10)⟩,⟨(R u32 Z1520 32),Z5236,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2280 112),Z6348,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3203,(R Z7103 u119 119),Z3203,Z3203⟩⟩,⟨⟨Z883,Z4466,Z883,Z883⟩,⟨Z1723,Z5501,Z1723,Z1723⟩,⟨Z2399,Z6568,Z2399,Z2399⟩,⟨Z3432,(R Z7443 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z186,Z3704,(R Z7587 u89 89),Z186⟩,⟨(R u21 Z1159 21),Z4812,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1963,Z5803,Z1963,Z1963⟩,⟨(R (R Z2757 u50 50) u53 53),Z6845,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z353,Z3974,Z7751,Z353⟩,⟨Z1378,Z5104,Z1378,Z1378⟩,⟨Z2153,(R Z6088 u119 119),Z2153,Z2153⟩,⟨Z3032,(R Z6989 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z652,Z4266,Z652,Z652⟩,⟨(R u96 Z1558 96),Z5281,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2313,(R Z6406 u89 89),Z2313,Z2313⟩,⟨Z3260,Z7135,Z3260,Z3260⟩⟩,⟨⟨Z933,Z4550,Z933,Z933⟩,⟨(R Z1760 u97 97),Z5562,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2433 112),(R Z6680 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3462,Z7472,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z262,Z3810,Z7615,Z262⟩,⟨(R u32 Z1209 32),Z4903,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2018,Z5834,Z2018,Z2018⟩,⟨Z2864,(R Z6878 u119 119),Z2864,Z2864⟩⟩,⟨⟨Z401,Z4058,(R (R Z7808 u118 118) u119 119),Z401⟩,⟨(R u32 Z1430 32),Z5146,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2211 u11 11) u35 35),(R Z6152 u118 118),(R (R Z2211 u11 11) u35 35),(R (R Z2211 u11 11) u35 35)⟩,⟨(R u116 Z3098 116),Z7020,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z705,Z4338,Z705,Z705⟩,⟨(R u96 Z1600 96),Z5414,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2337,Z6445,Z2337,Z2337⟩,⟨Z3322,(R Z7166 u118 118),Z3322,Z3322⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4630,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z5624,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u112 Z2476 112),Z6721,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3524,(R Z7496 u118 118),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3617,Z7539,(R u65 Z68 65)⟩,⟨Z1036,Z4736,Z1036,Z1036⟩,⟨Z1905,Z5720,Z1905,Z1905⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6798,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z296,Z3854,(R Z7705 u89 89),Z296⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5028,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),(R Z5938 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2978,Z6938,Z2978,Z2978⟩⟩,⟨⟨(R u75 Z548 75),Z4146,(R Z7847 u118 118),(R u75 Z548 75)⟩,⟨Z1485,Z5209,Z1485,Z1485⟩,⟨(R u48 Z2249 48),Z6324,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3155,Z7087,Z3155,Z3155⟩⟩,⟨⟨Z774,Z4418,Z774,Z774⟩,⟨(R u96 Z1648 96),Z5476,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),Z6538,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3385,(R Z7418 u118 118),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3665,(R Z7562 u119 119),(R Z162 u2 2)⟩,⟨Z1114,Z4775,Z1114,Z1114⟩,⟨Z1937,Z5749,Z1937,Z1937⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z6829 u89 89),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z334,Z3875,(R (R Z7728 u89 89) u119 119),Z334⟩,⟨Z1351,Z5070,Z1351,Z1351⟩,⟨(R Z2130 u97 97),Z6044,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3005,Z6963,Z3005,Z3005⟩⟩,⟨⟨Z621,Z4214,Z621,Z621⟩,⟨(R u32 Z1530 32),Z5257,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2287 112),Z6372,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3210 u118 118),(R Z7118 u89 89),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4498,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5507,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2404 48),(R Z6616 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3437,(R Z7449 u119 119),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3733,(R Z7593 u119 119),(R Z190 u67 67)⟩,⟨Z1173,Z4850,Z1173,Z1173⟩,⟨(R Z1974 u118 118),Z5809,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u51 Z2794 51),(R Z6858 u118 118),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z359,Z3990,(R Z7760 u118 118),Z359⟩,⟨Z1395,Z5120,Z1395,Z1395⟩,⟨Z2168,Z6100,Z2168,Z2168⟩,⟨(R Z3046 u115 115),Z6994,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z660,Z4282,Z660,Z660⟩,⟨Z1572,Z5290,Z1572,Z1572⟩,⟨Z2319,Z6417,Z2319,Z2319⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7148 u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u51 Z943 51),Z4566,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u99 Z1796 99),Z5582,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2437 112),(R Z6688 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3467,(R Z7481 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3817,(R Z7624 u118 118),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1216 32),Z4910,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),Z5846,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2890 u118 118) u119 119),Z6883,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4074,(R Z7812 u119 119),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u96 Z1444 96),Z5160,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2218,Z6158,Z2218,Z2218⟩,⟨Z3109,(R Z7030 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R Z719 u74 74),Z4354,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1604 96),Z5427,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2341,(R Z6496 u89 89),Z2341,Z2341⟩,⟨Z3327,Z7170,Z3327,Z3327⟩⟩,⟨⟨Z992,Z4650,Z992,Z992⟩,⟨(R u116 (R u99 Z1852 99) 116),Z5644,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u112 Z2480 112),(R Z6727 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3531,Z7500,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3559,(R (R Z7518 u89 89) u119 119),(R u65 Z20 65)⟩,⟨Z1017,Z4670,Z1017,Z1017⟩,⟨(R u116 Z1860 116),Z5652,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2485 112),Z6741,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z283,Z3827,(R Z7629 u119 119),Z283⟩,⟨(R u96 Z1232 96),Z4932,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),Z5859,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2933 113),Z6891,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u10 Z475 10),Z4102,(R Z7825 u118 118),(R u10 Z475 10)⟩,⟨(R u96 Z1452 96),Z5173,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u99 Z2226 99),Z6294,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7068,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z738,Z4374,Z738,Z738⟩,⟨(R u32 Z1628 32),Z5441,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2346,(R (R Z6514 u89 89) u118 118),Z2346,Z2346⟩,⟨Z3337,Z7403,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,Z7545,(R u1 Z100 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4756,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1919 u97 97),Z5730,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6804,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z305,Z3862,(R Z7711 u89 89),Z305⟩,⟨Z1311,Z5059,Z1311,Z1311⟩,⟨Z2084,(R Z5985 u89 89),Z2084,Z2084⟩,⟨Z2989,Z6945,Z2989,Z2989⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z4166,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5220,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),(R Z6335 u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3175,Z7093,Z3175,Z3175⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4438,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1653 96),Z5484,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),(R Z6552 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3395,(R Z7434 u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z179,Z3675,(R Z7578 u89 89),Z179⟩,⟨(R (R Z1143 u85 85) u118 118),Z4800,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1948,Z5785,Z1948,Z1948⟩,⟨(R (R (R Z2731 u85 85) u118 118) u119 119),(R Z6836 u89 89),(R (R (R Z2731 u85 85) u118 118) u119 119),(R (R (R Z2731 u85 85) u118 118) u119 119)⟩⟩,⟨⟨Z342,Z3880,Z7741,Z342⟩,⟨(R (R Z1358 u74 74) u89 89),Z5089,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2136,Z6062,Z2136,Z2136⟩,⟨(R u51 Z3016 51),Z6969,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4234,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z5263,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2304,(R Z6388 u119 119),Z2304,Z2304⟩,⟨Z3228,(R Z7125 u89 89),Z3228,Z3228⟩⟩,⟨⟨Z922,Z4522,Z922,Z922⟩,⟨Z1752,Z5537,Z1752,Z1752⟩,⟨(R u48 Z2410 48),(R Z6638 u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3449,(R Z7463 u118 118),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3758,(R Z7607 u118 118),(R u65 Z227 65)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4871,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2001,Z5815,Z2001,Z2001⟩,⟨(R u51 Z2805 51),(R Z6865 u119 119),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z379,Z4010,(R Z7765 u119 119),Z379⟩,⟨Z1413,Z5137,Z1413,Z1413⟩,⟨(R Z2184 u74 74),Z6118,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3052,Z7009,Z3052,Z3052⟩⟩,⟨⟨Z669,Z4306,Z669,Z669⟩,⟨(R u32 Z1577 32),Z5305,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2330,(R Z6432 u118 118),Z2330,Z2330⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7154 u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u51 Z955 51),Z4594,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1818,Z5601,Z1818,Z1818⟩,⟨(R u48 Z2466 48),Z6704,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3496,Z7486,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3579,Z7523,(R u65 Z29 65)⟩,⟨(R u116 Z1024 116),Z4702,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5679,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2510 113),Z6779,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z289,Z3831,(R Z7689 u89 89),Z289⟩,⟨(R u96 Z1241 96),Z4959,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),Z5868,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,(R Z6897 u119 119),Z2959,Z2959⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4118,(R Z7829 u119 119),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨Z1466,Z5184,Z1466,Z1466⟩,⟨(R u99 Z2232 99),(R Z6306 u89 89),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3135,(R Z7077 u118 118),Z3135,Z3135⟩⟩,⟨⟨(R Z747 u11 11),Z4390,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1638 32),Z5459,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2350 48),(R (R Z6520 u89 89) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3351,Z7408,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z149,Z3641,Z7550,Z149⟩,⟨(R u21 Z1098 21),Z4761,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1924,Z5737,Z1924,Z1924⟩,⟨(R u116 Z2670 116),Z6810,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z319,Z3868,(R Z7716 u89 89),Z319⟩,⟨(R u10 Z1315 10),Z5063,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6012 u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2994,Z6952,Z2994,Z2994⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z4182,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5231,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),Z6342,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3184,Z7099,Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4454,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1657 96),Z5492,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2388 112),Z6560,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3417,(R (R Z7440 u89 89) u119 119),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z183,Z3697,(R (R Z7584 u89 89) u119 119),Z183⟩,⟨(R Z1147 u118 118),Z4806,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1955,Z5798,Z1955,Z1955⟩,⟨Z2754,Z6841,Z2754,Z2754⟩⟩,⟨⟨(R Z349 u67 67),Z3884,Z7747,(R Z349 u67 67)⟩,⟨Z1371,Z5097,Z1371,Z1371⟩,⟨(R u10 Z2146 10),Z6076,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R Z3022 u57 57),(R Z6985 u89 89),(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z648,Z4254,Z648,Z648⟩,⟨(R u96 Z1549 96),Z5267,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2309,Z6398,Z2309,Z2309⟩,⟨Z3249,(R Z7132 u118 118),Z3249,Z3249⟩⟩,⟨⟨Z928,Z4538,Z928,Z928⟩,⟨Z1757,Z5554,Z1757,Z1757⟩,⟨(R u112 Z2430 112),Z6648,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3455,(R Z7469 u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3762,Z7611,(R Z244 u85 85)⟩,⟨Z1201,Z4897,Z1201,Z1201⟩,⟨(R u99 Z2010 99),Z5831,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2840,(R Z6875 u118 118),Z2840,Z2840⟩⟩,⟨⟨Z386,Z4034,(R Z7799 u119 119),Z386⟩,⟨(R u32 Z1424 32),Z5143,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2188 u74 74),Z6141,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u116 Z3080 116),(R Z7017 u118 118),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u10 Z677 10),Z4326,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u32 Z1581 32),Z5312,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2334,(R Z6436 u119 119),Z2334,Z2334⟩,⟨Z3318,(R (R Z7163 u118 118) u119 119),Z3318,Z3318⟩⟩,⟨⟨(R Z984 u115 115),Z4614,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R Z1844 u52 52),Z5607,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2473 112),Z6717,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3517,Z7491,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3614,Z7528,(R u65 Z64 65)⟩,⟨(R u116 Z1031 116),Z4722,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1899,Z5706,Z1899,Z1899⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u115 115),Z6793,(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R u113 (R Z2521 u97 97) 113) u115 115)⟩⟩,⟨⟨Z293,Z3848,(R Z7694 u89 89),Z293⟩,⟨(R u96 Z1247 96),Z5001,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),Z5872,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6932,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u75 Z542 75),Z4134,(R (R Z7844 u118 118) u119 119),(R u75 Z542 75)⟩,⟨(R u21 Z1481 21),Z5192,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2243 48),Z6318,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3152,Z7082,Z3152,Z3152⟩⟩,⟨⟨(R u75 Z762 75),Z4406,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1645 96),Z5463,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),(R Z6528 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3378,Z7413,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z159,Z3660,(R Z7559 u118 118),Z159⟩,⟨(R u21 Z1102 21),Z4766,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1931,Z5746,Z1931,Z1931⟩,⟨(R u116 Z2674 116),Z6815,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3872,(R (R Z7725 u89 89) u118 118),(R Z326 u5 5)⟩,⟨Z1325,Z5067,Z1325,Z1325⟩,⟨Z2116,Z6026,Z2116,Z2116⟩,⟨Z2998,Z6958,Z2998,Z2998⟩⟩,⟨⟨(R Z590 u11 11),Z4198,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1521 32),Z5240,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),(R Z6358 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3205 u118 118),Z7104,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z894,Z4470,Z894,Z894⟩,⟨(R (R Z1733 u33 33) u50 50),Z5502,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2401,Z6602,Z2401,Z2401⟩,⟨Z3433,Z7445,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z187,Z3706,Z7589,Z187⟩,⟨(R u21 Z1160 21),Z4825,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1968,Z5804,Z1968,Z1968⟩,⟨(R (R Z2759 u50 50) u53 53),Z6846,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z354,Z3978,Z7752,Z354⟩,⟨(R Z1383 u11 11),Z5114,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u10 Z2156 10),Z6090,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3035,(R Z6990 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z654,Z4270,Z654,Z654⟩,⟨(R u96 Z1559 96),Z5283,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2314,(R Z6407 u89 89),Z2314,Z2314⟩,⟨(R Z3261 u119 119),Z7136,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z934,Z4554,Z934,Z934⟩,⟨(R Z1761 u97 97),Z5564,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2434 112),(R Z6682 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3463,Z7473,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z263,Z3811,Z7616,Z263⟩,⟨(R u32 Z1210 32),Z4904,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u99 Z2021 99),Z5836,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R Z2865 u52 52),(R Z6879 u119 119),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z403,Z4062,(R Z7809 u118 118),Z403⟩,⟨(R u32 Z1431 32),Z5147,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2212 u11 11),(R Z6153 u119 119),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3101,(R (R Z7027 u118 118) u119 119),Z3101,Z3101⟩⟩,⟨⟨Z706,Z4342,Z706,Z706⟩,⟨(R u96 Z1601 96),Z5417,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2338,Z6447,Z2338,Z2338⟩,⟨Z3323,(R Z7167 u119 119),Z3323,Z3323⟩⟩,⟨⟨Z989,Z4634,Z989,Z989⟩,⟨(R u99 Z1848 99),Z5634,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u112 Z2477 112),Z6723,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3525,(R Z7497 u119 119),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3618,(R Z7541 u118 118),(R u65 Z71 65)⟩,⟨(R u21 Z1044 21),Z4740,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1906,Z5721,Z1906,Z1906⟩,⟨(R u113 Z2556 113),Z6799,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z297,Z3858,(R (R Z7707 u89 89) u118 118),Z297⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5053,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2073 112),Z5951,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2983,Z6939,Z2983,Z2983⟩⟩,⟨⟨(R u75 Z550 75),Z4150,(R Z7849 u119 119),(R u75 Z550 75)⟩,⟨(R u21 Z1486 21),Z5211,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2253 48),(R Z6330 u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3156,Z7088,Z3156,Z3156⟩⟩,⟨⟨Z777,Z4422,Z777,Z777⟩,⟨(R u96 Z1649 96),Z5477,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),Z6540,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3388,(R Z7419 u119 119),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3666,(R Z7563 u119 119),(R Z163 u2 2)⟩,⟨Z1121,Z4776,Z1121,Z1121⟩,⟨Z1941,Z5750,Z1941,Z1941⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z6831 u89 89),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z335,Z3876,(R (R Z7729 u89 89) u119 119),Z335⟩,⟨(R (R Z1354 u74 74) u89 89),Z5071,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2131 u97 97),Z6046,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3006,Z6964,Z3006,Z3006⟩⟩,⟨⟨Z622,Z4218,Z622,Z622⟩,⟨(R u32 Z1531 32),Z5258,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,Z6376,Z2295,Z2295⟩,⟨Z3211,(R Z7120 u89 89),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4506,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5508,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6620,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3439,Z7450,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3735,Z7594,(R Z191 u67 67)⟩,⟨Z1180,Z4851,Z1180,Z1180⟩,⟨(R Z1976 u118 118),Z5811,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2795,(R Z6859 u119 119),Z2795,Z2795⟩⟩,⟨⟨Z365,Z3994,(R Z7761 u118 118),Z365⟩,⟨(R u75 Z1403 75),Z5122,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2170,Z6110,Z2170,Z2170⟩,⟨(R Z3047 u115 115),(R Z6996 u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z665,Z4286,Z665,Z665⟩,⟨(R u32 Z1573 32),Z5293,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2326,Z6419,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7149,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z944,Z4574,Z944,Z944⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5583,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u48 Z2456 48),(R Z6692 u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3488,(R Z7482 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3823,(R Z7625 u118 118),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1218 32),Z4916,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),Z5848,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2921 113),Z6886,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4078,(R Z7813 u119 119),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1445 96),Z5161,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2219 75),Z6159,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3115,(R Z7031 u119 119),Z3115,Z3115⟩⟩,⟨⟨(R Z720 u74 74),Z4358,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1605 96),Z5429,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2342,(R Z6502 u89 89),Z2342,Z2342⟩,⟨Z3328,Z7172,Z3328,Z3328⟩⟩,⟨⟨(R Z1011 u52 52),Z4654,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u99 Z1853 99),Z5645,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u112 Z2481 112),Z6734,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3533,(R Z7512 u89 89),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3560,(R Z7519 u89 89),(R u65 Z21 65)⟩,⟨Z1018,Z4674,Z1018,Z1018⟩,⟨(R u116 Z1863 116),Z5658,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2487 112),(R Z6743 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z284,Z3828,Z7630,Z284⟩,⟨(R u96 Z1235 96),Z4953,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),Z5861,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2936 113),Z6893,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u10 Z478 10),Z4106,(R Z7826 u118 118),(R u10 Z478 10)⟩,⟨(R u96 Z1456 96),Z5176,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u99 Z2229 99),Z6297,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3132,Z7069,Z3132,Z3132⟩⟩,⟨⟨Z739,Z4378,Z739,Z739⟩,⟨(R u32 Z1629 32),Z5453,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2347,(R (R Z6516 u89 89) u118 118),Z2347,Z2347⟩,⟨Z3339,Z7404,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z113 u11 11) u35 35),Z3635,(R Z7547 u118 118),(R (R Z113 u11 11) u35 35)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4757,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1920 u97 97),Z5731,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6805,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z308,Z3863,(R (R Z7713 u89 89) u118 118),Z308⟩,⟨Z1312,Z5060,Z1312,Z1312⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z5986 u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2990,(R Z6948 u89 89),Z2990,Z2990⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z4170,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5221,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),(R Z6336 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3176,Z7094,Z3176,Z3176⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4442,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1654 96),Z5487,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),(R Z6554 u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3397,(R Z7436 u89 89),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z180,Z3677,(R Z7580 u89 89),Z180⟩,⟨(R (R Z1144 u85 85) u118 118),Z4802,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1950,Z5788,Z1950,Z1950⟩,⟨Z2748,(R Z6837 u89 89),Z2748,Z2748⟩⟩,⟨⟨Z346,Z3881,(R Z7743 u118 118),Z346⟩,⟨(R Z1359 u74 74),Z5091,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2139,Z6064,Z2139,Z2139⟩,⟨(R u51 Z3017 51),Z6970,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4238,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z5264,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2306,Z6390,Z2306,Z2306⟩,⟨Z3234,(R Z7126 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z923,Z4526,Z923,Z923⟩,⟨Z1753,Z5538,Z1753,Z1753⟩,⟨(R u48 Z2411 48),(R Z6640 u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3451,(R Z7464 u119 119),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3759,(R Z7608 u119 119),(R u65 Z231 65)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4875,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z2002 u35 35),Z5816,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u51 Z2806 51),Z6866,(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨Z380,Z4014,Z7766,Z380⟩,⟨(R u32 Z1414 32),Z5138,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2185 u74 74),Z6120,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3075,(R Z7011 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z670,Z4310,Z670,Z670⟩,⟨(R u32 Z1578 32),Z5306,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2331,(R Z6433 u119 119),Z2331,Z2331⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7155,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u51 Z956 51),Z4602,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1831,Z5602,Z1831,Z1831⟩,⟨(R u48 Z2467 48),Z6708,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3500,Z7487,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3589,Z7524,(R u65 Z31 65)⟩,⟨(R u116 Z1025 116),Z4706,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5692,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2515 113),Z6780,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z290,Z3832,(R Z7690 u89 89),Z290⟩,⟨(R u96 Z1242 96),Z4961,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2058 112),Z5869,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,Z6898,Z2962,Z2962⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4122,Z7831,(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u21 Z1471 21),Z5185,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u99 (R u75 Z2233 75) 99),(R Z6307 u89 89),(R u99 (R u75 Z2233 75) 99),(R u99 (R u75 Z2233 75) 99)⟩,⟨Z3141,(R Z7078 u119 119),Z3141,Z3141⟩⟩,⟨⟨Z748,Z4394,Z748,Z748⟩,⟨(R u32 Z1642 32),Z5460,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),(R Z6521 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3352,Z7409,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z150,Z3654,Z7551,Z150⟩,⟨(R u21 Z1099 21),Z4762,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1925,Z5743,Z1925,Z1925⟩,⟨(R u116 Z2671 116),Z6811,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z320,Z3869,(R Z7717 u89 89),Z320⟩,⟨Z1316,Z5064,Z1316,Z1316⟩,⟨Z2110,(R Z6016 u119 119),Z2110,Z2110⟩,⟨Z2995,(R Z6954 u118 118),Z2995,Z2995⟩⟩,⟨⟨Z565,Z4186,Z565,Z565⟩,⟨(R (R Z1518 u85 85) u89 89),Z5233,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),Z6344,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3190,Z7100,Z3190,Z3190⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4458,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1658 96),Z5493,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),Z6562,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3418,(R Z7441 u89 89),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z184,Z3701,(R Z7585 u89 89),Z184⟩,⟨Z1148,Z4808,Z1148,Z1148⟩,⟨Z1957,Z5799,Z1957,Z1957⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6843 u118 118),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z351 u67 67),Z3885,(R Z7749 u118 118),(R Z351 u67 67)⟩,⟨Z1373,Z5100,Z1373,Z1373⟩,⟨Z2150,(R Z6084 u118 118),Z2150,Z2150⟩,⟨Z3028,(R (R Z6987 u89 89) u118 118),Z3028,Z3028⟩⟩,⟨⟨Z650,Z4258,Z650,Z650⟩,⟨(R u96 Z1556 96),Z5272,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2310,Z6400,Z2310,Z2310⟩,⟨Z3250,(R Z7133 u119 119),Z3250,Z3250⟩⟩,⟨⟨Z931,Z4542,Z931,Z931⟩,⟨Z1758,Z5557,Z1758,Z1758⟩,⟨(R u112 Z2431 112),Z6652,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3456,(R Z7470 u119 119),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z247,Z3763,(R Z7613 u118 118),Z247⟩,⟨(R u32 Z1203 32),Z4900,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u99 Z2014 99),Z5832,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2843,(R Z6876 u118 118),Z2843,Z2843⟩⟩,⟨⟨Z389,Z4046,Z7801,Z389⟩,⟨(R u32 Z1425 32),Z5144,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2189,Z6142,Z2189,Z2189⟩,⟨(R u116 Z3086 116),(R Z7018 u119 119),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u10 Z678 10),Z4330,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u32 Z1582 32),Z5362,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2335,Z6440,Z2335,Z2335⟩,⟨Z3319,(R Z7164 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4618,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u99 Z1845 99),Z5618,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u112 Z2474 112),Z6718,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3521,Z7493,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3615,Z7529,(R u65 Z65 65)⟩,⟨(R u116 Z1034 116),Z4730,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1900,Z5707,Z1900,Z1900⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z6795 u89 89),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z294,Z3849,(R Z7695 u89 89),Z294⟩,⟨Z1255,Z5005,Z1255,Z1255⟩,⟨(R u112 Z2067 112),Z5895,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6933,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u75 Z544 75),Z4138,(R (R Z7845 u118 118) u119 119),(R u75 Z544 75)⟩,⟨(R u21 Z1483 21),Z5197,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2247 48),Z6320,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3153,(R Z7084 u89 89),Z3153,Z3153⟩⟩,⟨⟨(R u75 Z763 75),Z4410,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1646 96),Z5468,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),(R Z6529 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3380,Z7415,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z160,Z3661,(R Z7560 u118 118),Z160⟩,⟨(R u21 Z1104 21),Z4767,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1932,Z5747,Z1932,Z1932⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6816,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z329,Z3873,(R (R Z7726 u89 89) u118 118),Z329⟩,⟨(R u10 Z1327 10),Z5068,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2121,Z6032,Z2121,Z2121⟩,⟨Z2999,(R Z6960 u89 89),Z2999,Z2999⟩⟩,⟨⟨(R Z617 u74 74),Z4202,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1522 32),Z5242,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),Z6362,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3207,Z7105,Z3207,Z3207⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4478,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5504,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2402 48),Z6604,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3434,Z7446,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3716,Z7590,(R Z188 u67 67)⟩,⟨(R u21 Z1161 21),Z4831,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z1971 u118 118),Z5805,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u51 Z2792 51),Z6847,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z356,Z3982,Z7753,Z356⟩,⟨(R Z1385 u11 11),Z5116,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2164,Z6092,Z2164,Z2164⟩,⟨Z3037,(R Z6991 u89 89),Z3037,Z3037⟩⟩,⟨⟨Z658,Z4274,Z658,Z658⟩,⟨(R u96 Z1560 96),Z5284,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2315,(R Z6408 u89 89),Z2315,Z2315⟩,⟨(R Z3262 u119 119),Z7145,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z936,Z4558,Z936,Z936⟩,⟨(R Z1762 u97 97),Z5579,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2435 112),(R Z6684 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3464,(R (R Z7479 u118 118) u119 119),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z267,Z3813,Z7617,Z267⟩,⟨(R u32 Z1212 32),Z4906,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2027 u119 119),Z5837,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2866 u52 52),(R Z6880 u119 119),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z404,Z4066,(R Z7810 u118 118),Z404⟩,⟨(R u32 Z1432 32),Z5152,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2214 u11 11) u35 35),(R Z6154 u119 119),(R (R Z2214 u11 11) u35 35),(R (R Z2214 u11 11) u35 35)⟩,⟨Z3105,(R Z7028 u118 118),Z3105,Z3105⟩⟩,⟨⟨Z707,Z4346,Z707,Z707⟩,⟨(R u96 Z1602 96),Z5422,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2339,Z6448,Z2339,Z2339⟩,⟨Z3325,(R Z7168 u119 119),Z3325,Z3325⟩⟩,⟨⟨Z990,Z4642,Z990,Z990⟩,⟨(R u116 (R u99 Z1850 99) 116),Z5635,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u112 Z2478 112),Z6724,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3527,Z7498,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3619,(R Z7542 u119 119),(R Z87 u74 74)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4751,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1911,Z5723,Z1911,Z1911⟩,⟨(R u113 Z2557 113),(R Z6801 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z298,Z3859,(R (R Z7708 u89 89) u119 119),Z298⟩,⟨Z1307,Z5056,Z1307,Z1307⟩,⟨(R u112 Z2074 112),Z5955,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2984,(R Z6941 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R u75 Z551 75),Z4154,(R Z7850 u119 119),(R u75 Z551 75)⟩,⟨Z1489,Z5213,Z1489,Z1489⟩,⟨(R u48 Z2254 48),(R Z6332 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3157,(R Z7090 u118 118),Z3157,Z3157⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4426,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1650 96),Z5478,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),Z6542,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3392,Z7420,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3668,Z7564,(R Z164 u2 2)⟩,⟨Z1133,Z4779,Z1133,Z1133⟩,⟨Z1942,Z5751,Z1942,Z1942⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z6832 u89 89),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z336,Z3877,(R Z7730 u89 89),Z336⟩,⟨(R Z1355 u89 89),Z5072,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2133 u97 97),Z6048,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u51 Z3007 51),(R Z6966 u118 118),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z628,Z4222,Z628,Z628⟩,⟨(R u32 Z1532 32),Z5259,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2300,(R Z6382 u118 118),Z2300,Z2300⟩,⟨Z3222,(R Z7121 u89 89),Z3222,Z3222⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4510,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1749,Z5510,Z1749,Z1749⟩,⟨(R u48 Z2407 48),Z6624,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3445,Z7451,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3737,Z7595,(R Z192 u67 67)⟩,⟨Z1191,Z4854,Z1191,Z1191⟩,⟨Z1977,Z5812,Z1977,Z1977⟩,⟨Z2796,Z6861,Z2796,Z2796⟩⟩,⟨⟨Z374,Z3998,(R Z7762 u118 118),Z374⟩,⟨Z1404,Z5126,Z1404,Z1404⟩,⟨Z2176,Z6111,Z2176,Z2176⟩,⟨(R Z3049 u115 115),(R Z6997 u119 119),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z666,Z4294,Z666,Z666⟩,⟨(R u32 Z1574 32),Z5298,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2327,Z6420,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7150,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u51 Z945 51),Z4582,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5585,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u48 Z2457 48),(R Z6696 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3491,(R Z7483 u119 119),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z276,Z3824,(R Z7626 u118 118),Z276⟩,⟨(R u32 Z1219 32),Z4924,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),Z5849,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2924 113),Z6887,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4082,(R Z7814 u119 119),(R u65 Z450 65)⟩,⟨(R u96 Z1446 96),Z5163,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u99 Z2223 99),Z6160,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3121,(R Z7032 u119 119),Z3121,Z3121⟩⟩,⟨⟨Z721,Z4362,Z721,Z721⟩,⟨(R u96 Z1606 96),Z5430,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2343,(R Z6504 u89 89),Z2343,Z2343⟩,⟨Z3331,Z7398,Z3331,Z3331⟩⟩,⟨⟨(R Z1014 u52 52),Z4658,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5646,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u112 Z2482 112),(R Z6737 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3536,(R Z7514 u89 89),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3561,(R Z7520 u89 89),(R u65 Z22 65)⟩,⟨(R u116 Z1019 116),Z4686,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1871,Z5661,Z1871,Z1871⟩,⟨(R u113 Z2507 113),(R Z6744 u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z287,Z3829,Z7631,Z287⟩,⟨(R u96 Z1236 96),Z4955,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),Z5864,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,Z6894,Z2946,Z2946⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4110,(R Z7827 u119 119),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u96 Z1457 96),Z5177,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u99 (R u75 Z2230 75) 99),Z6298,(R u99 (R u75 Z2230 75) 99),(R u99 (R u75 Z2230 75) 99)⟩,⟨Z3133,(R Z7071 u89 89),Z3133,Z3133⟩⟩,⟨⟨Z740,Z4382,Z740,Z740⟩,⟨(R u32 Z1632 32),Z5454,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2348,(R (R Z6517 u89 89) u119 119),Z2348,Z2348⟩,⟨Z3341,(R Z7406 u118 118),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3637,(R Z7548 u119 119),Z141⟩,⟨Z1095,Z4759,Z1095,Z1095⟩,⟨(R Z1922 u97 97),Z5733,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u116 Z2666 116),(R Z6807 u89 89),(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨Z309,Z3864,(R (R Z7714 u89 89) u119 119),Z309⟩,⟨(R u10 Z1313 10),Z5061,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z5987 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2991,Z6949,Z2991,Z2991⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4174,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R Z1515 u89 89),Z5224,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2269 112),Z6338,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3181,(R Z7096 u89 89),Z3181,Z3181⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4446,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1655 96),Z5490,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2386 112),(R Z6556 u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3399,(R Z7437 u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z181,Z3680,(R Z7581 u89 89),Z181⟩,⟨(R (R Z1145 u85 85) u118 118),Z4804,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1951,Z5792,Z1951,Z1951⟩,⟨Z2749,(R Z6838 u89 89),Z2749,Z2749⟩⟩,⟨⟨(R Z347 u67 67),Z3882,(R Z7744 u119 119),(R Z347 u67 67)⟩,⟨Z1360,Z5093,Z1360,Z1360⟩,⟨Z2144,Z6070,Z2144,Z2144⟩,⟨Z3018,(R Z6982 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z645,Z4246,Z645,Z645⟩,⟨(R u96 Z1547 96),Z5265,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2307,Z6392,Z2307,Z2307⟩,⟨Z3235,Z7129,Z3235,Z3235⟩⟩,⟨⟨Z926,Z4530,Z926,Z926⟩,⟨Z1755,Z5540,Z1755,Z1755⟩,⟨(R u112 Z2428 112),Z6644,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3452,Z7466,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3760,Z7609,(R u65 Z233 65)⟩,⟨(R Z1199 u119 119),Z4878,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u99 Z2004 99),Z5819,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2807,Z6868,Z2807,Z2807⟩⟩,⟨⟨Z382,Z4018,Z7768,Z382⟩,⟨(R u32 Z1419 32),Z5139,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2186 u74 74),(R Z6126 u89 89),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3077 u52 52),(R Z7012 u119 119),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z671,Z4314,Z671,Z671⟩,⟨(R u32 Z1579 32),Z5308,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2332,(R Z6434 u119 119),Z2332,Z2332⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7156,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z957 u17 17),Z4606,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1833,Z5603,Z1833,Z1833⟩,⟨(R u48 Z2471 48),Z6710,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3510,Z7488,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z3591,(R Z7526 u118 118),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R u116 Z1028 116),Z4714,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5697,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2517 113),Z6786,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z291,Z3842,(R (R Z7692 u89 89) u118 118),Z291⟩,⟨(R u96 Z1244 96),Z4984,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2061 112),Z5870,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2965,Z6899,Z2965,Z2965⟩⟩,⟨⟨(R u75 Z539 75),Z4126,Z7832,(R u75 Z539 75)⟩,⟨(R u21 Z1477 21),Z5186,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u75 Z2234 75),(R Z6308 u89 89),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3150,Z7079,Z3150,Z3150⟩⟩,⟨⟨(R Z749 u11 11),Z4398,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1643 96),Z5461,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),(R Z6522 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3372,Z7410,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z151,Z3656,(R (R Z7557 u118 118) u119 119),Z151⟩,⟨(R u21 Z1100 21),Z4763,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1929,Z5744,Z1929,Z1929⟩,⟨(R u116 Z2672 116),(R Z6813 u118 118),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R Z322 u5 5),Z3870,(R (R (R Z7723 u89 89) u118 118) u119 119),(R Z322 u5 5)⟩,⟨(R u10 Z1317 10),Z5065,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨Z2112,Z6018,Z2112,Z2112⟩,⟨Z2996,(R Z6955 u119 119),Z2996,Z2996⟩⟩,⟨⟨(R u10 Z580 10),Z4190,(R u10 Z580 10),(R u10 Z580 10)⟩,⟨Z1519,Z5234,Z1519,Z1519⟩,⟨(R u112 Z2279 112),Z6346,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3191,(R Z7102 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4462,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,Z5499,Z1712,Z1712⟩,⟨(R u112 Z2390 112),Z6564,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3420,(R Z7442 u89 89),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z185,Z3703,(R Z7586 u89 89),Z185⟩,⟨(R u21 Z1149 21),Z4811,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1959,Z5800,Z1959,Z1959⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6844 u119 119),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z352 u67 67),Z3886,(R Z7750 u119 119),(R Z352 u67 67)⟩,⟨Z1375,Z5101,Z1375,Z1375⟩,⟨(R u10 Z2151 10),(R Z6086 u119 119),(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨Z3031,(R (R Z6988 u89 89) u119 119),Z3031,Z3031⟩⟩,⟨⟨Z651,Z4262,Z651,Z651⟩,⟨(R u96 Z1557 96),Z5280,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2312,(R Z6405 u89 89),Z2312,Z2312⟩,⟨(R Z3258 u119 119),Z7134,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z932,Z4546,Z932,Z932⟩,⟨(R Z1759 u97 97),Z5558,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2432 112),(R (R Z6676 u118 118) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3460,Z7471,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z261,Z3764,(R Z7614 u119 119),Z261⟩,⟨(R u32 Z1206 32),Z4902,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u99 Z2016 99),Z5833,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2844,(R Z6877 u118 118),Z2844,Z2844⟩⟩,⟨⟨Z392,Z4050,Z7802,Z392⟩,⟨(R u32 Z1426 32),Z5145,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2192,Z6143,Z2192,Z2192⟩,⟨(R u116 Z3092 116),Z7019,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z695,Z4334,Z695,Z695⟩,⟨(R u96 Z1599 96),Z5368,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2336,Z6444,Z2336,Z2336⟩,⟨Z3321,(R Z7165 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4626,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u99 Z1846 99),Z5621,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u112 Z2475 112),(R Z6720 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3522,Z7494,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3616,Z7530,(R u65 Z67 65)⟩,⟨(R u116 Z1035 116),Z4733,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1901,Z5712,Z1901,Z1901⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6796,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z295,Z3852,(R Z7696 u89 89),Z295⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5007,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),(R Z5934 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2976,(R Z6935 u89 89),Z2976,Z2976⟩⟩,⟨⟨(R u75 Z545 75),Z4142,(R Z7846 u118 118),(R u75 Z545 75)⟩,⟨(R u21 Z1484 21),Z5203,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2248 48),Z6322,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3154,Z7085,Z3154,Z3154⟩⟩,⟨⟨(R u75 Z767 75),Z4414,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1647 96),Z5473,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),(R Z6532 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3384,Z7416,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z161,Z3663,(R Z7561 u119 119),Z161⟩,⟨(R u21 Z1105 21),Z4773,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1934,Z5748,Z1934,Z1934⟩,⟨(R u116 (R Z2676 u115 115) 116),Z6817,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z330,Z3874,(R (R Z7727 u89 89) u119 119),Z330⟩,⟨Z1348,Z5069,Z1348,Z1348⟩,⟨Z2128,Z6042,Z2128,Z2128⟩,⟨(R u51 Z3004 51),Z6961,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z618,Z4210,Z618,Z618⟩,⟨(R u32 Z1523 32),Z5253,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2286 112),Z6364,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3208 u118 118),Z7106,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4482,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5505,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2403 48),(R Z6612 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3436,(R Z7448 u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3719,(R Z7592 u118 118),(R Z189 u67 67)⟩,⟨(R u21 Z1164 21),Z4848,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1972,Z5807,Z1972,Z1972⟩,⟨(R u51 Z2793 51),Z6856,(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨Z357,Z3986,(R (R Z7759 u118 118) u119 119),Z357⟩,⟨(R u75 Z1394 75),Z5117,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2167,Z6096,Z2167,Z2167⟩,⟨Z3044,Z6993,Z3044,Z3044⟩⟩,⟨⟨Z659,Z4278,Z659,Z659⟩,⟨(R u96 Z1561 96),Z5288,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2318,Z6410,Z2318,Z2318⟩,⟨Z3264,(R Z7147 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z941,Z4562,Z941,Z941⟩,⟨(R Z1763 u97 97),Z5580,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2436 112),(R Z6686 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3465,(R Z7480 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3816,(R (R Z7623 u118 118) u119 119),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1215 32),Z4908,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2030,Z5845,Z2030,Z2030⟩,⟨(R u116 Z2885 116),Z6881,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z405,Z4070,(R Z7811 u118 118),Z405⟩,⟨(R u96 Z1440 96),Z5158,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u99 Z2217 99),(R Z6156 u119 119),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3108,(R Z7029 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z717,Z4350,Z717,Z717⟩,⟨(R u96 Z1603 96),Z5423,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2340,(R Z6494 u89 89),Z2340,Z2340⟩,⟨Z3326,(R Z7169 u119 119),Z3326,Z3326⟩⟩,⟨⟨Z991,Z4646,Z991,Z991⟩,⟨(R u99 Z1851 99),Z5636,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u112 Z2479 112),(R Z6726 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3528,Z7499,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3620,Z7543,(R u1 Z89 1)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4753,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1912,Z5727,Z1912,Z1912⟩,⟨(R u113 Z2558 113),(R Z6802 u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z299,Z3860,(R Z7709 u89 89),Z299⟩,⟨Z1309,Z5057,Z1309,Z1309⟩,⟨(R u112 Z2076 112),Z5956,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2985,(R Z6942 u119 119),Z2985,Z2985⟩⟩,⟨⟨(R u75 Z554 75),Z4158,(R Z7851 u119 119),(R u75 Z554 75)⟩,⟨Z1502,Z5217,Z1502,Z1502⟩,⟨(R u48 Z2255 48),(R Z6333 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,(R Z7091 u119 119),Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4430,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1651 96),Z5479,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),Z6544,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3393,Z7421,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3670,Z7565,(R Z165 u2 2)⟩,⟨Z1138,Z4782,Z1138,Z1138⟩,⟨Z1943,Z5752,Z1943,Z1943⟩,⟨(R u116 Z2680 116),(R (R Z6834 u89 89) u118 118),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z340,Z3878,(R Z7731 u89 89),Z340⟩,⟨(R (R Z1356 u74 74) u89 89),Z5077,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2134 u97 97),Z6052,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u51 Z3008 51),(R Z6967 u119 119),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z634,Z4226,Z634,Z634⟩,⟨(R u32 Z1533 32),Z5261,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2301,(R Z6384 u118 118),Z2301,Z2301⟩,⟨Z3225,(R (R Z7123 u89 89) u118 118),Z3225,Z3225⟩⟩,⟨⟨Z920,Z4514,Z920,Z920⟩,⟨Z1750,Z5514,Z1750,Z1750⟩,⟨(R u48 Z2408 48),Z6628,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3446,Z7452,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3741,Z7596,(R u65 Z221 65)⟩,⟨(R Z1195 u85 85),Z4857,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1993,Z5813,Z1993,Z1993⟩,⟨Z2797,Z6862,Z2797,Z2797⟩⟩,⟨⟨Z377,Z4002,(R Z7763 u119 119),Z377⟩,⟨(R u75 Z1406 75),Z5127,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2179,Z6112,Z2179,Z2179⟩,⟨(R Z3050 u115 115),Z6998,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z667,Z4298,Z667,Z667⟩,⟨(R u32 Z1575 32),Z5303,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2328,Z6422,Z2328,Z2328⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7151,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u51 Z946 51),Z4586,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5586,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u48 Z2458 48),(R Z6698 u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3493,(R Z7484 u119 119),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z277,Z3825,(R Z7627 u119 119),Z277⟩,⟨(R u32 Z1221 32),Z4926,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z5852,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2927 113),Z6888,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u10 Z471 10),Z4086,(R (R Z7823 u118 118) u119 119),(R u10 Z471 10)⟩,⟨(R u96 Z1450 96),Z5164,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u99 (R u75 Z2224 75) 99),Z6162,(R u99 (R u75 Z2224 75) 99),(R u99 (R u75 Z2224 75) 99)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7033 u119 119),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4366,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1607 96),Z5436,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2344,(R Z6506 u89 89),Z2344,Z2344⟩,⟨Z3333,(R Z7400 u89 89),Z3333,Z3333⟩⟩,⟨⟨(R Z1015 u52 52),Z4662,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1856 116),Z5648,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2483 112),Z6738,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3553,(R Z7515 u89 89),Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39818 ok39818)
