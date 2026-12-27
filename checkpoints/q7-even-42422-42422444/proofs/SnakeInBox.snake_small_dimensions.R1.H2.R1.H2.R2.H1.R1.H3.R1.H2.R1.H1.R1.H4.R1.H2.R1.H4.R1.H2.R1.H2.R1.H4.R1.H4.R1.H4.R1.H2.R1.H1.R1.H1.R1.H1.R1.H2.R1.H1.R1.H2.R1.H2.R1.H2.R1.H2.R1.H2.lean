import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s35435 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3309933) (lf 1098969576329019430) (lf 286731)) (node (lf 12483674284) (lf 7822320292945868685340) (lf 12483674284) (lf 12483674284)) (node (lf 13758980237) (lf 9372026965513663807564) (lf 13758980237) (lf 13758980237)) (node (lf 68727597867061) (lf 1107960283042856968) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112711552868493) (lf 756691601501478942) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 8043744273325080887326) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 1157533965012746248) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727732002907) (lf 7305658327697637818380) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 47832447049751) (lf 1117010363385823267) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 9372080991117006307372) (lf 8389107757) (lf 8389107757)) (node (lf 6376087631) (lf 141300532297748) (lf 6376087631) (lf 6376087631)) (node (lf 3416479) (lf 909805197302775822) (lf 3416479) (lf 3416479))) (node (node (lf 319523) (lf 7527046284777389129752) (lf 319523) (lf 319523)) (node (lf 125358554284164) (lf 8043744286519220420662) (lf 125358554284164) (lf 125358554284164)) (node (lf 1621357445551554600) (lf 1157536168196784198) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3440943) (lf 91266713174038) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 1107994367904022598) (lf 13355835527)) (node (lf 846773498580074636) (lf 9372026939125384740892) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912858300559) (lf 9372062995410194464846) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298276040563618513076) (lf 891787500258377736) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 25840603750411) (lf 1116985074618007587) (lf 25840603750411) (lf 25840603750411)) (node (lf 11437512784544570728486) (lf 9150368779262130241576) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5973286937) (lf 141296639574028) (lf 5973286937) (lf 5973286937)) (node (lf 1144052310303523002) (lf 9076707888363561631756) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 3959676957) (lf 5829873768000938803216) (lf 3959676957) (lf 3959676957)) (node (lf 4228309039) (lf 9298086850338686091310) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 91270269943830) (lf 17114587295) (lf 17114587295)) (node (lf 3408145) (lf 111055640641556) (lf 3408145) (lf 3408145))) (node (node (lf 1026919682631049348) (lf 7896161310237346398232) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1035945575865450695) (lf 8043708259921224646714) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9150666052578913616040) (lf 127554154233960) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3506497) (lf 1108013059601661974) (lf 3506497) (lf 3506497)))) (node (node (node (lf 92918464454789) (lf 3383707) (lf 9076897090125446414440) (lf 92918464454789)) (node (lf 3288719377) (lf 7822230222052832739358) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 9372062999808240975958) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672183) (lf 6051171644292049518604) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 113811198697607) (lf 1135006070465789987) (lf 113811198697607) (lf 113811198697607)) (node (lf 3825541145) (lf 9371846801737359360040) (lf 3825541145) (lf 3825541145)) (node (lf 8255135819) (lf 1125988426924900364) (lf 8255135819) (lf 8255135819)) (node (lf 2089087) (lf 1125977980355641358) (lf 2089087) (lf 2089087))) (node (node (lf 51129237020685) (lf 9371765723749927010320) (lf 51129237020685) (lf 51129237020685)) (node (lf 516153) (lf 9371765743541136310324) (lf 516153) (lf 516153)) (node (lf 1777873) (lf 747687700647411745) (lf 1777873) (lf 1777873)) (node (lf 3473689) (lf 91266713174036) (lf 3473689) (lf 3473689))) (node (node (lf 1035927981531652230) (lf 7822131141761518780444) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15638012103) (lf 9298077857433082495048) (lf 15638012103) (lf 15638012103)) (node (lf 13429734148749316948012) (lf 1157562559697469558) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3342667) (lf 9076689887159191650340) (lf 3342667) (lf 3342667)))) (node (node (node (lf 122891) (lf 1116971880478433296) (lf 122891) (lf 122891)) (node (lf 16174686377) (lf 8043618172535514284062) (lf 16174686377) (lf 16174686377)) (node (lf 22683533396) (lf 17247862817) (lf 22683533396) (lf 22683533396)) (node (lf 113643749955258445145505848) (lf 738667307118805004) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6493974569610265067656) (lf 981896874993221667) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1414197357364871227) (lf 9371927866530652176424) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 8389369941) (lf 1157536164438687758) (lf 8389369941) (lf 8389369941)) (node (lf 2105599) (lf 9076536752677232869390) (lf 2105599) (lf 2105599))) (node (node (lf 122608365592719) (lf 7895909108658213191704) (lf 122608365592719) (lf 122608365592719)) (node (lf 2105529) (lf 9298239976024551850036) (lf 2105529) (lf 2105529)) (node (lf 16443547813) (lf 1157533967026012198) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 1126027458379579412) (lf 3326245) (lf 3326245))) (node (node (lf 101716168335497) (lf 6862999529118679597084) (lf 101716168335497) (lf 101716168335497)) (node (lf 12175328519691929477130) (lf 9298239987019668127816) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 7584194641) (lf 639585921125171208) (lf 7584194641) (lf 7584194641)) (node (lf 3473761) (lf 9224480012531250675748) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 9224471006431507546150) (lf 1204359)) (node (lf 1417261) (lf 7822347314543632957468) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 8043744299713359953998) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1675405039931916340) (lf 738665112927502344) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 918820095555379332) (lf 837756396002107422) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 93091568025198314593222676) (lf 9150566932148176764958) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122060287959238) (lf 1157536164036034568) (lf 122060287959238) (lf 122060287959238)) (node (lf 69827243630651) (lf 9002758782482003574796) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1253401) (lf 1117012562409111587) (lf 1253401) (lf 1253401)) (node (lf 12685107357) (lf 8043618181331607306286) (lf 12685107357) (lf 12685107357)) (node (lf 6376054815) (lf 127554154201108) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 1044913186124136462) (lf 3547567) (lf 3547567))) (node (node (lf 1315079681447600162) (lf 7896017195049270280216) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 179226167279687) (lf 8855419040162426601526) (lf 179226167279687) (lf 179226167279687)) (node (lf 128108608430249) (lf 141300532609094) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424565) (lf 909835981346619414) (lf 3424565) (lf 3424565)))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 1044946171472969802) (lf 22541666230281)) (node (lf 3154436111) (lf 6862945487022662680606) (lf 3154436111) (lf 3154436111)) (node (lf 122609439694991) (lf 9298140914424935563348) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298276040562678857908) (lf 8560199052099731406856) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 9961448981879765196810) (lf 981879282806915107) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12819292327) (lf 7896026211044618059816) (lf 12819292327) (lf 12819292327)) (node (lf 16711885015) (lf 1157515273583230988) (lf 16711885015) (lf 16711885015)) (node (lf 68727732019261) (lf 9224416948942327840780) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6107160587) (lf 8043483056850111528976) (lf 6107160587) (lf 6107160587)) (node (lf 8523341871) (lf 9150548926545760272430) (lf 8523341871) (lf 8523341871)) (node (lf 1056857) (lf 111061479538710) (lf 1056857) (lf 1056857)) (node (lf 3522833) (lf 137447140933652) (lf 3522833) (lf 3522833))) (node (node (lf 1324087980348203042) (lf 9371909843336049639448) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1035945575865442438) (lf 8043735281518988918842) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1007723) (lf 1108013062487457896) (lf 1007723) (lf 1007723)) (node (lf 3211591) (lf 137447141638166) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110511187435657) (lf 702640709056036880) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703085) (lf 6863008537417445982238) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 9372026973210245202010) (lf 14027448525) (lf 14027448525)) (node (lf 140204310323415) (lf 8559928838321111941132) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 927837190414786694) (lf 1080963973643681827) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12416639145) (lf 7896134297435675148328) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139083) (lf 88520215674894) (lf 138003542139083) (lf 138003542139083)) (node (lf 8523800671) (lf 909805195020648462) (lf 8523800671) (lf 8523800671))) (node (node (lf 990895282853224588) (lf 9150485859658302554128) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 96718788214909369626001440) (lf 9371864822732938641460) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1712289) (lf 891802896977936420) (lf 1712289) (lf 1712289)) (node (lf 3244315) (lf 909835981346619412) (lf 3244315) (lf 3244315))) (node (node (lf 57727649128487) (lf 9150296715071022415900) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502125705) (lf 9371873840927309676616) (lf 119310502125705) (lf 119310502125705)) (node (lf 8523751503) (lf 7305541231908302716936) (lf 8523751503) (lf 8523751503)) (node (lf 3293521) (lf 9002920925262728740900) (lf 3293521) (lf 3293521)))) (node (node (node (lf 15944059559947) (lf 711652306357305368) (lf 15944059559947) (lf 15944059559947)) (node (lf 12550840467) (lf 9371783745845017919518) (lf 12550840467) (lf 12550840467)) (node (lf 7852433429) (lf 725156514947497992) (lf 7852433429) (lf 7852433429)) (node (lf 136905775554745) (lf 1044912086343401484) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7674638256168252833928) (lf 954876376337989667) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564859) (lf 9298275998224501112872) (lf 1564859) (lf 1564859)) (node (lf 8389369885) (lf 1098966829294845966) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 8560036925811680657422) (lf 3162371) (lf 3162371))) (node (node (lf 999903581619609742) (lf 6641539518842936737816) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 9445588753034933305504) (lf 9297996782744185028662) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15638257831) (lf 1157552658723962918) (lf 15638257831) (lf 15638257831)) (node (lf 3260711) (lf 1126035154961088532) (lf 3260711) (lf 3260711))) (node (node (lf 128104984289445) (lf 7896026204447548293148) (lf 128104984289445) (lf 128104984289445)) (node (lf 13826097355) (lf 9372081006510169096264) (lf 13826097355) (lf 13826097355)) (node (lf 140753663492304) (lf 738665108095533064) (lf 140753663492304) (lf 140753663492304)) (node (lf 3162467) (lf 9002902911963730853926) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1122437) (lf 3178869) (lf 9002920943954426413126) (lf 1122437)) (node (lf 11068316686594672459788) (lf 8043744272225569259548) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5302214727) (lf 9371909873022863589454) (lf 5302214727) (lf 5302214727)) (node (lf 139104933028069) (lf 7453232278088559411208) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7527046286980976582788) (lf 963857187447529502) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16443220149) (lf 9298239963929923944478) (lf 16443220149) (lf 16443220149)) (node (lf 135254830145734) (lf 141296371859464) (lf 135254830145734) (lf 135254830145734)) (node (lf 13946297033705294348346) (lf 8560181039900245147660) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 84628054252200188107210760) (lf 1135039055815114787) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 8855337970971087274030) (lf 16980091061) (lf 16980091061)) (node (lf 14967070927) (lf 141303619682324) (lf 14967070927) (lf 14967070927)) (node (lf 3293449) (lf 1098956382189486094) (lf 3293449) (lf 3293449))) (node (node (lf 99517145063557) (lf 9150404799263056248856) (lf 99517145063557) (lf 99517145063557)) (node (lf 113812943986823) (lf 9372026953419035902006) (lf 113812943986823) (lf 113812943986823)) (node (lf 136905372803241) (lf 1126008769299300422) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473719) (lf 1107994367903711254) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1188972293469110281) (lf 3244411) (lf 1098989367538319434) (lf 1188972293469110281)) (node (lf 11879702671) (lf 6862963501421172195358) (lf 11879702671) (lf 11879702671)) (node (lf 999913480378728590) (lf 8855419057754612645974) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 66528440148023) (lf 9224281838754483224584) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 87420906365063) (lf 963865983540641827) (lf 87420906365063) (lf 87420906365063)) (node (lf 1515577) (lf 9371765736944066543656) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 1044923633632083980) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672121417788) (lf 78066802130958) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1270064576834273290) (lf 8043492064049366286352) (lf 1270064576834273290) (lf 1270064576834273290)) (node (lf 12819325087) (lf 9150666020136072118318) (lf 12819325087) (lf 12819325087)) (node (lf 1827033) (lf 10805411862) (lf 1827033) (lf 1827033)) (node (lf 3326229) (lf 1044925280483049492) (lf 3326229) (lf 3326229))) (node (node (lf 127005875314855) (lf 9298275989428408090648) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259986953) (lf 9371909862027747311674) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722712109) (lf 134151224066156) (lf 62129722712109) (lf 62129722712109)) (node (lf 3342663) (lf 747687705345048612) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7379382255801213173892) (lf 819734300642795536) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702701) (lf 8855256897381701435422) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 9298276037806919712880) (lf 14027432137) (lf 14027432137)) (node (lf 9372063017957968232630) (lf 9224011624975863758860) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 9346855575561) (lf 927843783054671907) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622745) (lf 8043744278822639026216) (lf 12416622745) (lf 12416622745)) (node (lf 137453853442267) (lf 738668412871671822) (lf 137453853442267) (lf 137453853442267)) (node (lf 9445881521099733975230) (lf 1107963581577740302) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4228112407) (lf 8043744265628499492880) (lf 4228112407) (lf 4228112407)) (node (lf 1564833) (lf 9150539922645040398388) (lf 1564833) (lf 1564833)) (node (lf 1892581) (lf 1157552658589745188) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 1044946171204288532) (lf 3440925) (lf 3440925))) (node (node (lf 89464347826477860678582308) (lf 7379454319987958022172) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14564270217) (lf 8855401035659521736776) (lf 14564270217) (lf 14564270217)) (node (lf 8523472943) (lf 9224002615577585745928) (lf 8523472943) (lf 8523472943)) (node (lf 3277139) (lf 9003056033251550101540) (lf 3277139) (lf 3277139)))) (node (node (node (lf 42334217805837) (lf 1143997876691820568) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308986039) (lf 8043699237328807100446) (lf 16308986039) (lf 16308986039)) (node (lf 134155184308437) (lf 88519813005320) (lf 134155184308437) (lf 134155184308437)) (node (lf 9445854497302812360888) (lf 6125057699778824273932) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46732801187861) (lf 1144027563506122787) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124085) (lf 8043618180232095678508) (lf 4094124085) (lf 4094124085)) (node (lf 14832853149) (lf 1125988427059118094) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 9224119712466432475150) (lf 3227907) (lf 3227907))) (node (node (lf 270365) (lf 8043492068447412797464) (lf 270365) (lf 270365)) (node (lf 15369674953) (lf 9371846809433940754486) (lf 15369674953) (lf 15369674953)) (node (lf 1108013067185733798) (lf 1157559255793827878) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3408169) (lf 1044925280483049494) (lf 3408169) (lf 3408169))) (node (node (lf 6789194545579406164104) (lf 7822257242551085383708) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928820162635) (lf 9371900864724097204300) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577896691) (lf 1107960283042840584) (lf 16577896691) (lf 16577896691)) (node (lf 3309923) (lf 909818391442309158) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 9597689991) (lf 3252619) (lf 9003056051943247773766) (lf 9597689991)) (node (lf 11879686309) (lf 8855419025868775440412) (lf 11879686309) (lf 11879686309)) (node (lf 6375989319) (lf 9150666037728258162766) (lf 6375989319) (lf 6375989319)) (node (lf 139104664461525) (lf 9076545756577952743432) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 43431850270731) (lf 1134993975837745182) (lf 43431850270731) (lf 43431850270731)) (node (lf 1499191) (lf 7379481348182792060968) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 1125988426656464904) (lf 5973385289) (lf 5973385289)) (node (lf 1144052860663513306) (lf 9224263826554996965388) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 118759605141657) (lf 1144052852273938467) (lf 118759605141657) (lf 118759605141657)) (node (lf 4228341815) (lf 7896134300734210031662) (lf 4228341815) (lf 4228341815)) (node (lf 17114587351) (lf 141304022384660) (lf 17114587351) (lf 17114587351)) (node (lf 3326221) (lf 9224480000436622770190) (lf 3326221) (lf 3326221))) (node (node (lf 810742502202318980) (lf 7896107267041817853976) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127008023109831) (lf 8855337977568157040698) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579048063144) (lf 1157559258209747018) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375425) (lf 1098989367538040854) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92918464454791) (lf 3473789) (lf 9224471026222716846154) (lf 92918464454791)) (node (lf 855780697969049742) (lf 7895990176750040891422) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465169) (lf 9150666042126304673878) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537855774774) (lf 1125974681821478920) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 113810124972175) (lf 1144009971319816227) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639543) (lf 9150422822457658785832) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 1098966829160628236) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975676) (lf 909805195020632078) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 4093878293) (lf 7895990169053459496976) (lf 4093878293) (lf 4093878293)) (node (lf 17114325175) (lf 9372062977818008420398) (lf 17114325175) (lf 17114325175)) (node (lf 1810649) (lf 135250735710230) (lf 1810649) (lf 1810649)) (node (lf 3326231) (lf 1125990074983677972) (lf 3326231) (lf 3326231))) (node (node (lf 819750800968704134) (lf 6641539521041959993372) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 99135754527527676485877768) (lf 9371927876426256826426) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129722466349) (lf 141304022384748) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195211) (lf 7453376408669798318116) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7379454317793767399556) (lf 954842291477176336) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879686313) (lf 7527109338470707314718) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 141296371245064) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 891789696731086860) (lf 2039929) (lf 2039929))) (node (node (lf 82209907429036952849072136) (lf 1080966172666970147) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622809) (lf 9371909852132142661672) (lf 16711622809) (lf 16711622809)) (node (lf 6241869909) (lf 1157516373229092878) (lf 6241869909) (lf 6241869909)) (node (lf 1056895) (lf 7453223274187839537166) (lf 1056895) (lf 1056895))) (node (node (lf 6375858207) (lf 9372080975723843518480) (lf 6375858207) (lf 6375858207)) (node (lf 1548449) (lf 8855419039062914973748) (lf 1548449) (lf 1548449)) (node (lf 16443580645) (lf 1157560355171254308) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 1126010965704917012) (lf 3195173) (lf 3195173))) (node (node (lf 97318121824421) (lf 6862963500321660567580) (lf 97318121824421) (lf 97318121824421)) (node (lf 50033081294923) (lf 8855419050058031251528) (lf 50033081294923) (lf 50033081294923)) (node (lf 1648386740366983214) (lf 6124958618387998687240) (lf 1648386740366983214) (lf 1648386740366983214)) (node (lf 3318163) (lf 1107975676206350372) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9887797121271134789642) (lf 963856087935901724) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 133053390700724) (lf 9371873817837565493278) (lf 133053390700724) (lf 133053390700724)) (node (lf 7986667591) (lf 738678858701897736) (lf 7986667591) (lf 7986667591)) (node (lf 2056315) (lf 738667311950757900) (lf 2056315) (lf 2056315))) (node (node (lf 1243039680132513813) (lf 1135023662652096547) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4094074925) (lf 9371864818334892130348) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 90170758299668) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 9002902898769591320590) (lf 3293443) (lf 3293443))) (node (node (lf 1319069) (lf 6715371531134182948888) (lf 1319069) (lf 1319069)) (node (lf 15369609349) (lf 9150512902146787754038) (lf 15369609349) (lf 15369609349)) (node (lf 62129453998121) (lf 1125991177113255974) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391789) (lf 1125990074983677974) (lf 3391789) (lf 3391789))) (node (node (lf 8560118009301034123400) (lf 9150422815860589019164) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12249124504285802504204) (lf 9150566957436944203852) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 2023667) (lf 909801896485765128) (lf 2023667) (lf 2023667)) (node (lf 3309929) (lf 1044926380263669798) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 17314365450) (lf 3211631) (lf 1107976775717978150) (lf 17314365450)) (node (lf 1425580) (lf 8043681221830785957916) (lf 1425580) (lf 1425580)) (node (lf 121509793849485) (lf 9298276018015710412876) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528305913909) (lf 6125057697579801018376) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 112711552835717) (lf 774706000279396382) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 8855401012569777553438) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415303) (lf 909801896485855240) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732002875) (lf 7453232280287582666764) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1252047977422454807) (lf 1135024762163740707) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8389107741) (lf 7600869301964008489006) (lf 8389107741) (lf 8389107741)) (node (lf 8523604059) (lf 111055640731668) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 9002920913168100835342) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 7895990173451506008088) (lf 1351717) (lf 1351717)) (node (lf 125358554316932) (lf 8855401025763917086774) (lf 125358554316932) (lf 125358554316932)) (node (lf 1621361843598065704) (lf 1044943976006484038) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3457327) (lf 1098969576328445974) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 1126008766681940038) (lf 13356032135)) (node (lf 1433647) (lf 9372062967922403770396) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 9372081009808703979598) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298276040563618382004) (lf 9002902895471056437256) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 43432789794827) (lf 1144006672784883747) (lf 43432789794827) (lf 43432789794827)) (node (lf 93696104730989123407757334) (lf 9371756729744811786280) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 88520081457164) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 1044912086612508684) (lf 2072701) (lf 2072701))) (node (node (lf 6107160605) (lf 6862891436130552741904) (lf 6107160605) (lf 6107160605)) (node (lf 4228309023) (lf 9371873826633658515502) (lf 4228309023) (lf 4228309023)) (node (lf 778329) (lf 141298384551958) (lf 778329) (lf 778329)) (node (lf 3440913) (lf 127550328324116) (lf 3440913) (lf 3440913))) (node (node (lf 1368103) (lf 8855392002071987912728) (lf 1368103) (lf 1368103)) (node (lf 963883583378350214) (lf 9298086856935755857978) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 893035) (lf 141302814310504) (lf 893035) (lf 893035)) (node (lf 3522881) (lf 1126027458379579414) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110510650499205) (lf 3506559) (lf 9224480049914646020200) (lf 110510650499205)) (node (lf 7583703087) (lf 7896017198347805163550) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 9372081014206750490710) (lf 5436416017) (lf 5436416017)) (node (lf 136905775440055) (lf 6124958620587021942796) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 113811198828687) (lf 1144013269854748707) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639529) (lf 8855355982071061905448) (lf 8120639529) (lf 8120639529)) (node (lf 745547) (lf 1157562552583929868) (lf 745547) (lf 745547)) (node (lf 8523833463) (lf 738668406630432782) (lf 8523833463) (lf 8523833463))) (node (node (lf 85837127663781805736230924) (lf 8043618164838932889616) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516145) (lf 8043618184630142189620) (lf 516145) (lf 516145)) (node (lf 2105561) (lf 747687708901818404) (lf 2105561) (lf 2105561)) (node (lf 3490073) (lf 1098969576328445972) (lf 3490073) (lf 3490073))) (node (node (lf 1384489) (lf 7895918118056491204636) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 9371864833728054919240) (lf 13490512009) (lf 13490512009)) (node (lf 13429788191944845393964) (lf 5239505895649074839560) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3391821) (lf 9224263839749136498724) (lf 3391821) (lf 3391821)))) (node (node (node (lf 5033287691) (lf 1134986279256350736) (lf 5033287691) (lf 5033287691)) (node (lf 16174686353) (lf 8855274911780210950174) (lf 16174686353) (lf 16174686353)) (node (lf 22683533398) (lf 141303619682337) (lf 22683533398) (lf 22683533398)) (node (lf 113643749955257345633878072) (lf 747674506507763724) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7674566190327676371080) (lf 1080976068271767587) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1548475) (lf 9150666016837537234984) (lf 1548475) (lf 1548475)) (node (lf 6241820701) (lf 1157552657113350158) (lf 6241820701) (lf 6241820701)) (node (lf 2105597) (lf 9224110705267177717774) (lf 2105597) (lf 2105597))) (node (node (lf 104464343359630) (lf 8043483061248158040088) (lf 104464343359630) (lf 104464343359630)) (node (lf 1450145) (lf 9372026952319524274228) (lf 1450145) (lf 1450145)) (node (lf 1876133) (lf 909818394999078950) (lf 1876133) (lf 1876133)) (node (lf 3162407) (lf 135247849947156) (lf 3162407) (lf 3162407))) (node (node (lf 128105521160359) (lf 7822230220953321111580) (lf 128105521160359) (lf 128105521160359)) (node (lf 12175328519692063694858) (lf 9372026963314640552008) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7584194609) (lf 9076437670186895654920) (lf 7584194609) (lf 7584194609)) (node (lf 3490145) (lf 7453376409769309945894) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 9798992004) (lf 3342703) (lf 9224480013630762303526) (lf 9798992004)) (node (lf 59926672416805) (lf 9371873816738053865500) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 8855401038958056620110) (lf 1695823) (lf 1695823)) (node (lf 1675407238955171892) (lf 9002749773083725561864) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 918828891648401540) (lf 900806791724818462) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416622757) (lf 9298140884738121613342) (lf 12416622757) (lf 12416622757)) (node (lf 135254830153943) (lf 1044923633363648520) (lf 135254830153943) (lf 135254830153943)) (node (lf 69827243499579) (lf 9076545758776975998988) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 13745439023113) (lf 1135026961187029027) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091067) (lf 9297996778346138517550) (lf 16980091067) (lf 16980091067)) (node (lf 6375989279) (lf 141302814277652) (lf 6375989279) (lf 6375989279)) (node (lf 3383707) (lf 9003056021156922195982) (lf 3383707) (lf 3383707))) (node (node (lf 99517413531813) (lf 7379517368183718068248) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167328839) (lf 9150566945342316298294) (lf 179226167328839) (lf 179226167328839)) (node (lf 136904835899593) (lf 1157559257941311558) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359031) (lf 1044943972181000214) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 9003056054142271029322) (lf 40133852274697)) (node (lf 4228243471) (lf 7379454321087469649950) (lf 4228243471) (lf 4228243471)) (node (lf 122609439662223) (lf 9298239993616737894484) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023543) (lf 909801898767892488) (lf 2023543) (lf 2023543))) (node (node (lf 9961593097067841052682) (lf 1080958476085461027) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16577454263) (lf 8043600163634562908200) (lf 16577454263) (lf 16577454263)) (node (lf 14564384921) (lf 747686058225090572) (lf 14564384921) (lf 14564384921)) (node (lf 68727329366109) (lf 1125976880844734476) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389983) (lf 6862900443329807499280) (lf 6107389983) (lf 6107389983)) (node (lf 8523341855) (lf 9371909855430677545006) (lf 8523341855) (lf 8523341855)) (node (lf 729121) (lf 141300800765974) (lf 729121) (lf 729121)) (node (lf 3178773) (lf 747687700647411732) (lf 3178773) (lf 3178773))) (node (node (lf 100617059377319) (lf 9298140881439586730008) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 8043744288718243676218) (lf 1646665) (lf 1646665)) (node (lf 876619) (lf 1157560359734657128) (lf 876619) (lf 876619)) (node (lf 3227975) (lf 7305658340891777351716) (lf 3227975) (lf 3227975)))) (node (node (node (lf 110512261177481) (lf 711647908310794256) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288670225) (lf 7379517371482252951582) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 9298276025712291807322) (lf 14027448521) (lf 14027448521)) (node (lf 140204310323383) (lf 639588120148426764) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 927837191354318991) (lf 1116992771199516707) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639129) (lf 8855364989270316662824) (lf 12416639129) (lf 12416639129)) (node (lf 138003676356811) (lf 141296773808142) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186634616894) (lf 1044913185855029262) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 990895282853224588) (lf 9371864802941729341456) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564861) (lf 7822347327737772490804) (lf 1564861) (lf 1564861)) (node (lf 9445732885817342951584) (lf 1157536165915082788) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3277083) (lf 1044943972181000212) (lf 3277083) (lf 3277083))) (node (node (lf 57727112241161) (lf 9297870667660967264284) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 8043735289215570313288) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523751471) (lf 7453115184498247565320) (lf 8523751471) (lf 8523751471)) (node (lf 3162451) (lf 9076707901557701165092) (lf 3162451) (lf 3162451)))) (node (node (node (lf 24740957921293) (lf 963853888912646168) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308986037) (lf 7896107270340352737310) (lf 16308986037) (lf 16308986037)) (node (lf 12544308438262711230484) (lf 1157502079175065608) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 136905775456473) (lf 76973061881868) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 29139004497941) (lf 963883575726948387) (lf 29139004497941) (lf 29139004497941)) (node (lf 16845889723) (lf 9372062974519473537064) (lf 16845889723) (lf 16845889723)) (node (lf 14832853205) (lf 1157559254183215118) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 747675610717143054) (lf 3187075) (lf 3187075))) (node (node (lf 999903581619609742) (lf 6862900447727854010392) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14295867593) (lf 7896107283534492270646) (lf 14295867593) (lf 14295867593)) (node (lf 16577781959) (lf 91270270517286) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 747687700647411734) (lf 3309863) (lf 3309863))) (node (node (lf 101716168319113) (lf 8043600157037493141532) (lf 101716168319113) (lf 101716168319113)) (node (lf 14631403723) (lf 9298086866831360507980) (lf 14631403723) (lf 14631403723)) (node (lf 140753663492272) (lf 891787497707831304) (lf 140753663492272) (lf 140753663492272)) (node (lf 3195235) (lf 9076689888258703278118) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 11074117765) (lf 3277173) (lf 9076707920249398837318) (lf 11074117765)) (node (lf 11068532865974057410572) (lf 8855401011470265925660) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 43435743043599) (lf 8855419053356566134862) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028053) (lf 8560036922513145774088) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1171471) (lf 981871586225446942) (lf 1171471) (lf 1171471)) (node (lf 16443154597) (lf 9372026940224896368670) (lf 16443154597) (lf 16443154597)) (node (lf 5973401685) (lf 1157559253780561928) (lf 5973401685) (lf 5973401685)) (node (lf 13946306040904549089338) (lf 891789699281633292) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 84628054252200188107194376) (lf 1144046255204073507) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12684992669) (lf 9150485876150976970798) (lf 12684992669) (lf 12684992669)) (node (lf 17114587355) (lf 135250735710228) (lf 17114587355) (lf 17114587355)) (node (lf 3326217) (lf 1107963581578444814) (lf 3326217) (lf 3326217))) (node (node (lf 125906229469349) (lf 9371765728147973521432) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023060679) (lf 9372062982216054931510) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789159081) (lf 1157562556476244038) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359035) (lf 1126008766681628694) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188989885655154697) (lf 3309947) (lf 1107996566927278154) (lf 1188989885655154697)) (node (lf 12819226791) (lf 8043555122140730982430) (lf 12819226791) (lf 12819226791)) (node (lf 999913480378695822) (lf 9150566962934502342742) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69826975031351) (lf 9003056017858387312648) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 96216999387271) (lf 981880382318559267) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825655861) (lf 7379535391378320605224) (lf 3825655861) (lf 3825655861)) (node (lf 16711885001) (lf 1157552656979132428) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792886373586534460) (lf 738668406630416398) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1270064576834289674) (lf 7895963147455695224848) (lf 1270064576834289674) (lf 1270064576834289674)) (node (lf 17114325179) (lf 9298239972726016966702) (lf 17114325179) (lf 17114325179)) (node (lf 1827025) (lf 17247862806) (lf 1827025) (lf 1827025)) (node (lf 3211543) (lf 90167201529876) (lf 3211543) (lf 3211543))) (node (node (lf 100617059360903) (lf 9372062965723380514840) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 8855419042361449857082) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792478765) (lf 141303619682412) (lf 68726792478765) (lf 68726792478765)) (node (lf 3424585) (lf 9002758795676143108132) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7379454313395251101828) (lf 837748699420712976) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879702697) (lf 9150404802561591132190) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 9372063014101892137072) (lf 16174948557) (lf 16174948557)) (node (lf 9150697582724241866934) (lf 76967290503180) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 82208726765350394861289480) (lf 954865381221548067) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622837) (lf 8855401018067335692328) (lf 16711622837) (lf 16711622837)) (node (lf 1126021967399051466) (lf 1157515273717448718) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1153061709118423230) (lf 1125977980355657742) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 6375596055) (lf 9150666003643397701648) (lf 6375596055) (lf 6375596055)) (node (lf 2105535) (lf 9371900851529957670964) (lf 2105535) (lf 2105535)) (node (lf 1990885) (lf 90170758889508) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 111057922768916) (lf 3359007) (lf 3359007))) (node (node (lf 89464347790445215167578120) (lf 8043537106642709839900) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 15638012041) (lf 9150548940839411433544) (lf 15638012041) (lf 15638012041)) (node (lf 1648386740367212622) (lf 639585915219591176) (lf 1648386740367212622) (lf 1648386740367212622)) (node (lf 3293523) (lf 9076843009546522525732) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9887652997286160605194) (lf 711654505380560924) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16308953235) (lf 9298077834343338311710) (lf 16308953235) (lf 16308953235)) (node (lf 1761367) (lf 141296371138568) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812229816) (lf 7305649320498383061004) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1243022086335823893) (lf 963886874261880867) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 4094124077) (lf 7527172396562072010796) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 1157562552718147598) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 7453376396575170412558) (lf 3252619) (lf 3252619))) (node (node (lf 270361) (lf 8855148807692109463576) (lf 270361) (lf 270361)) (node (lf 14295834757) (lf 9371864823832450269238) (lf 14295834757) (lf 14295834757)) (node (lf 1908841) (lf 1107976778603741222) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 90167201529878) (lf 3424553) (lf 3424553))) (node (node (lf 8560118009301034123428) (lf 7896044218846057807900) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59929625469003) (lf 9298122895628379537484) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846332147) (lf 1125974681820758024) (lf 16846332147) (lf 16846332147)) (node (lf 3342691) (lf 9002920926362240368678) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 11208302727) (lf 3277175) (lf 9076843028238220197958) (lf 11208302727)) (node (lf 12684992677) (lf 9150566931048665137180) (lf 12684992677) (lf 12684992677)) (node (lf 52232104501263) (lf 9298239990318203011150) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104664461493) (lf 9224119709167897591816) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 25840603766799) (lf 1144001175226703902) (lf 25840603766799) (lf 25840603766799)) (node (lf 65425170161687) (lf 7600842277067709333544) (lf 65425170161687) (lf 65425170161687)) (node (lf 8120901717) (lf 1157562552315494408) (lf 8120901717) (lf 8120901717)) (node (lf 1144052860663513274) (lf 8560199054298754662412) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 972878685320454280) (lf 7379382255796850196496) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228341807) (lf 8043708253324154880046) (lf 4228341807) (lf 4228341807)) (node (lf 14967038111) (lf 90170758299670) (lf 14967038111) (lf 14967038111)) (node (lf 3211535) (lf 90162369576980) (lf 3211535) (lf 3211535))) (node (node (lf 1026919682631073957) (lf 9371864807339775852568) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 118211393151111) (lf 9150485882748046737466) (lf 118211393151111) (lf 118211393151111)) (node (lf 8855486620552901755048) (lf 1157560357721391178) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408193) (lf 1107996566926999574) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110510650499207) (lf 3506557) (lf 9224480033421971603530) (lf 110510650499207)) (node (lf 1450033) (lf 8043564129339985739806) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 9298239994716249522262) (lf 5436448841) (lf 5436448841)) (node (lf 140204444672243) (lf 9224470989938833129480) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 113811198713999) (lf 963869282075574307) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639465) (lf 7600959370658021179432) (lf 3825639465) (lf 3825639465)) (node (lf 761947) (lf 1157559254048997388) (lf 761947) (lf 761947)) (node (lf 9445872513900345000124) (lf 1044913185855012878) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6241361941) (lf 7822230214356251344912) (lf 6241361941) (lf 6241361941)) (node (lf 12819226783) (lf 9372080992216517935150) (lf 12819226783) (lf 12819226783)) (node (lf 1810641) (lf 141303753916438) (lf 1810641) (lf 1810641)) (node (lf 3375385) (lf 891803990382395412) (lf 3375385) (lf 3375385))) (node (node (lf 1035927981531660455) (lf 6715326497336932417564) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12101532535098593320968) (lf 9150666026733141884986) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 68726792233005) (lf 1157560360539963508) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244363) (lf 8560181053094384680996) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1006739467) (lf 963849490866135056) (lf 1006739467) (lf 1006739467)) (node (lf 11879686289) (lf 7600896314765679738910) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 10805583892) (lf 16174948497) (lf 16174948497)) (node (lf 66528440393833) (lf 909804095509004300) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 82209907429036952849055752) (lf 1135009369000722467) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9150418326558640242840) (lf 8855419032465845207080) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8389369947) (lf 891801246435426318) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 8560027918612425900046) (lf 1056893) (lf 1056893))) (node (node (lf 52228882882575) (lf 5829873772398985314328) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105533) (lf 9150566944242804670516) (lf 2105533) (lf 2105533)) (node (lf 1908965) (lf 1125990077601628196) (lf 1908965) (lf 1908965)) (node (lf 3227941) (lf 127550597431316) (lf 3227941) (lf 3227941))) (node (node (lf 101716168335525) (lf 7379472334386467536924) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081278475) (lf 9150566955237920948296) (lf 50033081278475) (lf 50033081278475)) (node (lf 1648386739964330030) (lf 7305550239107557474312) (lf 1648386739964330030) (lf 1648386739964330030)) (node (lf 3375457) (lf 1125990074984267812) (lf 3375457) (lf 3375457)))) (node (node (node (lf 95117487743109) (lf 981870486713819164) (lf 95117487743109) (lf 95117487743109)) (node (lf 133053122248850) (lf 7896161313535881281566) (lf 133053122248850) (lf 133053122248850)) (node (lf 5839052823) (lf 747686057956655112) (lf 5839052823) (lf 5839052823)) (node (lf 69827377979499) (lf 9002749775282748817420) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 30238650343447) (lf 1144030862041055267) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074909) (lf 7896134299634698403884) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 91270269943828) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 9076689875064563744782) (lf 3318163) (lf 3318163))) (node (node (lf 1319065) (lf 7379454317788934766616) (lf 1319065) (lf 1319065)) (node (lf 125358554317000) (lf 9371873831031705026614) (lf 125358554317000) (lf 125358554317000)) (node (lf 66527500509225) (lf 1125991174965772326) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457325) (lf 891803990382395414) (lf 3457325) (lf 3457325))) (node (node (lf 8560118009301034107016) (lf 9297996768450533867548) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027432139) (lf 9298140910026889052236) (lf 14027432139) (lf 14027432139)) (node (lf 2056435) (lf 1044909887320145928) (lf 2056435) (lf 2056435)) (node (lf 3342697) (lf 9003056034351061729318) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 1106053) (lf 3244399) (lf 1125991174495895590) (lf 1106053)) (node (lf 1523884) (lf 8043699236229295472668) (lf 1523884) (lf 1523884)) (node (lf 14027432077) (lf 9372062994310682837068) (lf 14027432077) (lf 14027432077)) (node (lf 68727329169461) (lf 7305649318299359805448) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112711552966797) (lf 783713199668355102) (lf 112711552966797) (lf 112711552966797)) (node (lf 11363464596172608667668) (lf 9371909846634584522782) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 135804653068487) (lf 909815644542287880) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727731871803) (lf 8560036924712169029644) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1252047979033067543) (lf 1144031961552699427) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685107381) (lf 7896026214343152943150) (lf 12685107381) (lf 12685107381)) (node (lf 6376087583) (lf 111059332055060) (lf 6376087583) (lf 6376087583)) (node (lf 3482023) (lf 9076707889463073259534) (lf 3482023) (lf 3482023))) (node (node (lf 1315075283132653602) (lf 6715425574329711493144) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1630279) (lf 9150548930943806783542) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 1157552660871446598) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506479) (lf 1107976775717404694) (lf 3506479) (lf 3506479)))) (node (node (node (lf 891803995215036551) (lf 3449251) (lf 9076897071433748742214) (lf 891803995215036551)) (node (lf 3288719399) (lf 9372080982320913285148) (lf 3288719399) (lf 3288719399)) (node (lf 122609439695047) (lf 9371909876321398472788) (lf 122609439695047) (lf 122609439695047)) (node (lf 9150688575524852891828) (lf 9076689871766028861448) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 43433863536651) (lf 918828887084204067) (lf 43433863536651) (lf 43433863536651)) (node (lf 12416639143) (lf 7379517376979811090472) (lf 12416639143) (lf 12416639143)) (node (lf 14564384981) (lf 141296639590412) (lf 14564384981) (lf 14564384981)) (node (lf 68727732084845) (lf 9003056020057410568204) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107144203) (lf 7379400270195359711248) (lf 6107144203) (lf 6107144203)) (node (lf 8523341879) (lf 8043744282121173909550) (lf 8523341879) (lf 8523341879)) (node (lf 778321) (lf 108862456250390) (lf 778321) (lf 778321)) (node (lf 3457297) (lf 7247937556) (lf 3457297) (lf 3457297))) (node (node (lf 1324083581899038754) (lf 8043744270026546003992) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1035941177416278150) (lf 9371873833230728282170) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8255283307) (lf 1099005863232700520) (lf 8255283307) (lf 8255283307)) (node (lf 3547567) (lf 134148204101654) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261111941) (lf 3539327) (lf 1126035154961088620) (lf 110512261111941)) (node (lf 3288703017) (lf 8043591150937750011934) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 9150666044325327929434) (lf 7583965201) (lf 7583965201)) (node (lf 136905775308983) (lf 7305550241306580729868) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 783713206245908614) (lf 963870381587218467) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8120639513) (lf 9298077839840896450600) (lf 8120639513) (lf 8120639513)) (node (lf 1007707) (lf 88520215658510) (lf 1007707) (lf 1007707)) (node (lf 8523833439) (lf 747675606019391502) (lf 8523833439) (lf 8523833439))) (node (node (lf 103364831715468) (lf 7527172381168909221904) (lf 103364831715468) (lf 103364831715468)) (node (lf 499761) (lf 7822320306140008218676) (lf 499761) (lf 499761)) (node (lf 1777825) (lf 747687706754334756) (lf 1777825) (lf 1777825)) (node (lf 3522841) (lf 1107976775717404692) (lf 3522841) (lf 3522841))) (node (node (lf 22542605918217) (lf 8043492070646436053020) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 8855365006862502707272) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523751531) (lf 6051162634893771505672) (lf 8523751531) (lf 8523751531)) (node (lf 3457357) (lf 8560199067492894195748) (lf 3457357) (lf 3457357)))) (node (node (node (lf 614411) (lf 1143993478645309456) (lf 614411) (lf 614411)) (node (lf 12550856885) (lf 9150422816960100646942) (lf 12550856885) (lf 12550856885)) (node (lf 1744981) (lf 141303753916449) (lf 1744981) (lf 1744981)) (node (lf 136905775554793) (lf 891789696731103244) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7674638256168252850316) (lf 1135019264605519907) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16845873339) (lf 9298239969427482083368) (lf 16845873339) (lf 16845873339)) (node (lf 8389369933) (lf 88520216379406) (lf 8389369933) (lf 8389369933)) (node (lf 2105593) (lf 7305658328797149446158) (lf 2105593) (lf 2105593))) (node (node (lf 122056529404046) (lf 6198817661073102192664) (lf 122056529404046) (lf 122056529404046)) (node (lf 2105521) (lf 9372080995515052818484) (lf 2105521) (lf 2105521)) (node (lf 16577798375) (lf 1157536166049300518) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 137447141638164) (lf 3211559) (lf 3211559))) (node (node (lf 128104447402121) (lf 8043591149838238384156) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410416455883) (lf 9298276015816687157320) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584161841) (lf 9224011622776840503304) (lf 7584161841) (lf 7584161841)) (node (lf 3514795) (lf 8560181054193896308774) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 9463472261) (lf 3408241) (lf 8560199086184591867974) (lf 9463472261)) (node (lf 59927477723173) (lf 7896161312436369653788) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465227) (lf 9150548944137946316878) (lf 5436465227) (lf 5436465227)) (node (lf 136905641320629) (lf 9076536749378697986056) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 918828892453732493) (lf 927828389891694622) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16443187381) (lf 9371927861033094037534) (lf 16443187381) (lf 16443187381)) (node (lf 135254427492550) (lf 1157552656710696968) (lf 135254427492550) (lf 135254427492550)) (node (lf 67627146502203) (lf 9224119711366920847372) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 31337759301641) (lf 1144034160575987747) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058221) (lf 9371783754641110941742) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 10805411860) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 9076842997451894620174) (lf 3178761) (lf 3178761))) (node (node (lf 95119098552453) (lf 7896026202248525037592) (lf 95119098552453) (lf 95119098552453)) (node (lf 118211393167559) (lf 9298140897932261146678) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108474212521) (lf 1107994370789785670) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408183) (lf 108858899480598) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 9076843030437243453514) (lf 40134926016521)) (node (lf 11142112670088899641358) (lf 7895963155152276619294) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 999913480378728646) (lf 9372026969911710318676) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 69827109511255) (lf 9002920909869565952008) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9961593105863934074890) (lf 1135001672419213347) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16577388711) (lf 8855256902879259574312) (lf 16577388711) (lf 16577388711)) (node (lf 14564368585) (lf 891801246301208588) (lf 14564368585) (lf 14564368585)) (node (lf 68727329366077) (lf 9076897039547911536652) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1270046982769180682) (lf 7600770206279531741200) (lf 1270046982769180682) (lf 1270046982769180682)) (node (lf 12819325111) (lf 8855419035764380090414) (lf 12819325111) (lf 12819325111)) (node (lf 106390194915959185433296928) (lf 127554154201110) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3277077) (lf 891802890870751252) (lf 3277077) (lf 3277077))) (node (node (lf 96218610196615) (lf 9150666008041444212760) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874311) (lf 8855401027962940342330) (lf 57729796874311) (lf 57729796874311)) (node (lf 8255266891) (lf 1126027460996972648) (lf 8255266891) (lf 8255266891)) (node (lf 3260743) (lf 7453232293481722200100) (lf 3260743) (lf 3260743)))) (node (node (node (lf 110512261243017) (lf 756683904920084496) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703081) (lf 7896026205547059920926) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 9372063002007264231514) (lf 16174948559) (lf 16174948559)) (node (lf 9372063017957968363734) (lf 9002650696090946486284) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 927837191354310790) (lf 1135007169977434147) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16711622839) (lf 9150512894450206359592) (lf 16711622839) (lf 16711622839)) (node (lf 1126021967399051466) (lf 738668406630522894) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 140204578889919) (lf 78072573509646) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1302559) (lf 7896134284241535614992) (lf 1302559) (lf 1302559)) (node (lf 1564857) (lf 7896161325630509187124) (lf 1564857) (lf 1564857)) (node (lf 876579) (lf 1044925284308811812) (lf 876579) (lf 876579)) (node (lf 3293467) (lf 108858899480596) (lf 3293467) (lf 3293467))) (node (node (lf 57727112224777) (lf 9371657643955939688476) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638077641) (lf 9298113886230101524552) (lf 15638077641) (lf 15638077641)) (node (lf 7583948847) (lf 8559919828922833928200) (lf 7583948847) (lf 7583948847)) (node (lf 3195219) (lf 9224281854147646013476) (lf 3195219) (lf 3195219)))) (node (node (node (lf 42333143965709) (lf 981868287690563608) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308936851) (lf 8043681222930297585694) (lf 16308936851) (lf 16308936851)) (node (lf 16443449557) (lf 725157614459142152) (lf 16443449557) (lf 16443449557)) (node (lf 136905641238745) (lf 1098955282677153804) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 46731190542357) (lf 981897974504865827) (lf 46731190542357) (lf 46731190542357)) (node (lf 2056379) (lf 9372080988917983051816) (lf 2056379) (lf 2056379)) (node (lf 14832853197) (lf 1107974028549603342) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 9002758783581515202574) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 7379409281792660979736) (lf 1318945) (lf 1318945)) (node (lf 15369609417) (lf 8855337975369133785142) (lf 15369609417) (lf 15369609417)) (node (lf 16577781927) (lf 141298385125414) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 891802890870751254) (lf 3326247) (lf 3326247))) (node (node (lf 128105521160357) (lf 9371765730346996776988) (lf 128105521160357) (lf 128105521160357)) (node (lf 14631420107) (lf 9371873843126332932172) (lf 14631420107) (lf 14631420107)) (node (lf 140753663295664) (lf 909801896485748744) (lf 140753663295664) (lf 140753663295664)) (node (lf 3228003) (lf 9224263840848648126502) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1155205) (lf 3309941) (lf 9224281872839343685702) (lf 1155205)) (node (lf 11068532865973856010252) (lf 9298122869240100470812) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 6375989323) (lf 9298140911126400680014) (lf 6375989323) (lf 6375989323)) (node (lf 139104933028021) (lf 747672312182259720) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 17043571204107) (lf 1080950779503992862) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702591025317) (lf 9372080983420424912926) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901719) (lf 1107974028146950152) (lf 8120901719) (lf 8120901719)) (node (lf 139105067229371) (lf 9002902897670079692812) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 101165808427144) (lf 1135043453861691427) (lf 101165808427144) (lf 101165808427144)) (node (lf 16980091053) (lf 9298077843139431333934) (lf 16980091053) (lf 16980091053)) (node (lf 14967070879) (lf 141303753916436) (lf 14967070879) (lf 14967070879)) (node (lf 3178765) (lf 1125977980356362254) (lf 3178765) (lf 3178765))) (node (node (lf 99517413499013) (lf 8043618169236979400728) (lf 99517413499013) (lf 99517413499013)) (node (lf 118210990497927) (lf 9372080996614564446262) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835670185) (lf 1157552661139882058) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391803) (lf 1044946171204288534) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188989886728896521) (lf 3391869) (lf 1126010965705195594) (lf 1188989886728896521)) (node (lf 11745419407) (lf 6715398556030482104350) (lf 11745419407) (lf 11745419407)) (node (lf 5436465229) (lf 9298140915524447191126) (lf 5436465229) (lf 5436465229)) (node (lf 1684415537923154006) (lf 9224416946743304585224) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 113809185431687) (lf 1080959575597105187) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825655849) (lf 8043618178033072422952) (lf 3825655849) (lf 3825655849)) (node (lf 14564270233) (lf 88520082161676) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245757) (lf 747675606019375118) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1286173) (lf 7379472327789397770256) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 9372026949020989390894) (lf 12819292335) (lf 12819292335)) (node (lf 2105567) (lf 134151224066070) (lf 2105567) (lf 2105567)) (node (lf 3277079) (lf 1098968476816801812) (lf 3277079) (lf 3277079))) (node (node (lf 127005875364007) (lf 9372080980121890029592) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 9150566947541339553850) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930637) (lf 141303753916524) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457353) (lf 9076545771971115532324) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7379454317793297612932) (lf 900799095143424016) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879702673) (lf 9371765731446508404766) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 9372081028500401651824) (lf 14027432081) (lf 14027432081)) (node (lf 9372063017957162926262) (lf 738667307118788620) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 82209907356971112272592904) (lf 963872580610506787) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416524441) (lf 9150548923247225389096) (lf 12416524441) (lf 12416524441)) (node (lf 137453719216330) (lf 747686058359308302) (lf 137453719216330) (lf 137453719216330)) (node (lf 1153061708849987774) (lf 6125057700878335901710) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 4228112399) (lf 9372026932528314974224) (lf 4228112399) (lf 4228112399)) (node (lf 1548473) (lf 8043744285419708792884) (lf 1548473) (lf 1548473)) (node (lf 1990887) (lf 141298250907684) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 1098989367538040852) (lf 3490079) (lf 3490079))) (node (node (lf 89464347826477860678582280) (lf 9297915703657241051164) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443769480) (lf 9298122893429356281928) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1648386740367212590) (lf 639585915353808904) (lf 1648386740367212590) (lf 1648386740367212590)) (node (lf 3342675) (lf 9224416962136467374116) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9887797112474236461066) (lf 837755296490479644) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16308986003) (lf 9371864810638310735902) (lf 16308986003) (lf 16308986003)) (node (lf 5973401623) (lf 88519813021704) (lf 5973401623) (lf 5973401623)) (node (lf 9445854497302006923448) (lf 7453223273088327909388) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1243039678521868309) (lf 981901273039798307) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4094124061) (lf 8043699245025388494892) (lf 4094124061) (lf 4094124061)) (node (lf 16980353237) (lf 10804707348) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 8560181040999756775438) (lf 3260675) (lf 3260675))) (node (node (lf 270353) (lf 9371657641756916432920) (lf 270353) (lf 270353)) (node (lf 15369674957) (lf 7896134305132256542774) (lf 15369674957) (lf 15369674957)) (node (lf 66528037642313) (lf 1157560355305472038) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457321) (lf 1098968476816801814) (lf 3457321) (lf 3457321))) (node (node (lf 8560081976655523119240) (lf 8043618171436002656284) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551710733) (lf 9371909871923351961676) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007283) (lf 738665108095549448) (lf 2007283) (lf 2007283)) (node (lf 3178857) (lf 9076707902657212792870) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 13355786375) (lf 3309943) (lf 9224416980828165046342) (lf 13355786375)) (node (lf 11611185293) (lf 9298140883638609985564) (lf 11611185293) (lf 11611185293)) (node (lf 5302181903) (lf 9372026966613175435342) (lf 5302181903) (lf 5302181903)) (node (lf 139104664330421) (lf 7453376393276635529224) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 43432789811215) (lf 963862685005709347) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633159703) (lf 7895990182247599030312) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385241) (lf 725157614727577612) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663316666) (lf 909804097791148044) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 972878685320454280) (lf 7822104113566684741648) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228341791) (lf 8855364992568851546158) (lf 4228341791) (lf 4228341791)) (node (lf 17114587343) (lf 90168610816022) (lf 17114587343) (lf 17114587343)) (node (lf 3244303) (lf 91262015422484) (lf 3244303) (lf 3244303))) (node (node (lf 1026915284316102788) (lf 7822347312344609701912) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127007486173319) (lf 8043699252721969889338) (lf 127007486173319) (lf 127007486173319)) (node (lf 9150634525732254580904) (lf 1126010968322555978) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440961) (lf 1126010965704917014) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92919001325703) (lf 3539325) (lf 1099005860212736104) (lf 92919001325703)) (node (lf 3288719405) (lf 6715425577628246376478) (lf 3288719405) (lf 3288719405)) (node (lf 7583965261) (lf 9372026971011221946454) (lf 7583965261) (lf 7583965261)) (node (lf 136905775538391) (lf 9224479997138087886856) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 96217938911367) (lf 981883680853491747) (lf 96217938911367) (lf 96217938911367)) (node (lf 3825639449) (lf 7896107275837910876200) (lf 3825639449) (lf 3825639449)) (node (lf 67626206978123) (lf 1107974028415385612) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609606779068) (lf 78072573493262) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 4093878285) (lf 7896026197850478526480) (lf 4093878285) (lf 4093878285)) (node (lf 17114325167) (lf 7896026217641687826484) (lf 17114325167) (lf 17114325167)) (node (lf 2105565) (lf 137449758998550) (lf 2105565) (lf 2105565)) (node (lf 3408153) (lf 909818389160312852) (lf 3408153) (lf 3408153))) (node (node (lf 1035923583082487942) (lf 6862900449926877265948) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027399367) (lf 9372026955618059157562) (lf 14027399367) (lf 14027399367)) (node (lf 13429788193594314408012) (lf 1157562559563251828) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3260747) (lf 891802893421166628) (lf 3260747) (lf 3260747)))) (node (node (node (lf 106507) (lf 981863889644052496) (lf 106507) (lf 106507)) (node (lf 16174686381) (lf 7822257243650597011486) (lf 16174686381) (lf 16174686381)) (node (lf 185823505596500) (lf 10805583894) (lf 185823505596500) (lf 185823505596500)) (node (lf 113643749955258445950943288) (lf 1044912086343385100) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 79724190736521) (lf 1144016568389681187) (lf 79724190736521) (lf 79724190736521)) (node (lf 1531963) (lf 9150566937645734903848) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 1157533965415399438) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 738668411462385678) (lf 1056889) (lf 1056889))) (node (node (lf 52231030431767) (lf 6641530511643681980440) (lf 52231030431767) (lf 52231030431767)) (node (lf 1515697) (lf 9298140896832749518900) (lf 1515697) (lf 1515697)) (node (lf 15638241445) (lf 1157562554194542628) (lf 15638241445) (lf 15638241445)) (node (lf 3260709) (lf 1099005860212703252) (lf 3260709) (lf 3260709))) (node (node (lf 92919941079177) (lf 8043555121041219354652) (lf 92919941079177) (lf 92919941079177)) (node (lf 12175328519692063703115) (lf 9371927884122838220872) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1974385) (lf 7453124191697502322696) (lf 1974385) (lf 1974385)) (node (lf 3408225) (lf 9076897052742051069988) (lf 3408225) (lf 3408225)))) (node (node (node (lf 95118293082253) (lf 1134992876326117404) (lf 95118293082253) (lf 95118293082253)) (node (lf 133053390684306) (lf 8043735266125826129950) (lf 133053390684306) (lf 133053390684306)) (node (lf 7986667543) (lf 1157516372826439688) (lf 7986667543) (lf 7986667543)) (node (lf 69827377979483) (lf 9076536751577721241612) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 47830836387863) (lf 981902372551442467) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107765) (lf 9371873825534146887724) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 141298384551956) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 9224263827654508593166) (lf 3326211) (lf 3326211))) (node (node (lf 1319057) (lf 7895963151853741735960) (lf 1319057) (lf 1319057)) (node (lf 116561924391044) (lf 7896161326730020814902) (lf 116561924391044) (lf 116561924391044)) (node (lf 1621361844068098120) (lf 1157562554328760358) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3506477) (lf 909818389160312854) (lf 3506477) (lf 3506477))) (node (node (lf 12550791341) (lf 9371783744745506291740) (lf 12550791341) (lf 12550791341)) (node (lf 114912724082829) (lf 9150666036628746534988) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007157) (lf 74774038626312) (lf 2007157) (lf 2007157)) (node (lf 3178861) (lf 9076843010646034153510) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 1204357) (lf 3285391) (lf 9076897053841562697766) (lf 1204357)) (node (lf 1523886) (lf 9371864809538799108124) (lf 1523886) (lf 1523886)) (node (lf 14832738445) (lf 9372081008709192351820) (lf 14832738445) (lf 14832738445)) (node (lf 1675407239156768852) (lf 7453223270889304653832) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 774704907479523460) (lf 819741997224189982) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11363716799950966136868) (lf 8855419026968287068190) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1108007568621101254) (lf 909801900177178632) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69827243630683) (lf 747674511205515276) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1252047979033116695) (lf 1080983764853276707) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685107373) (lf 9150404811357684154414) (lf 12685107373) (lf 12685107373)) (node (lf 8523604055) (lf 141300800765972) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 9224281842053018107918) (lf 3514795) (lf 3514795))) (node (node (lf 1315079681179164706) (lf 7822230218754297856024) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 179225630408775) (lf 9371909859828724056118) (lf 179225630408775) (lf 179225630408775)) (node (lf 136904835915945) (lf 108862456561734) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391797) (lf 1125991174495322134) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122313) (lf 3473785) (lf 9224480031222948347974) (lf 1122313)) (node (lf 4228243495) (lf 6715371534432717832222) (lf 4228243495) (lf 4228243495)) (node (lf 113813078204559) (lf 8855419056655101018196) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298262528114529304756) (lf 9224263824355973709832) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 43433863667727) (lf 963864884028997667) (lf 43433863667727) (lf 43433863667727)) (node (lf 16577405111) (lf 7600878305864728363048) (lf 16577405111) (lf 16577405111)) (node (lf 14564384969) (lf 738678858970333196) (lf 14564384969) (lf 14564384969)) (node (lf 68727732019293) (lf 9076842996352382992396) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6107389981) (lf 7822122127965194256400) (lf 6107389981) (lf 6107389981)) (node (lf 4228243487) (lf 8855401021365870575662) (lf 4228243487) (lf 4228243487)) (node (lf 761945) (lf 141300532297750) (lf 761945) (lf 761945)) (node (lf 3490065) (lf 135247849242644) (lf 3490065) (lf 3490065))) (node (node (lf 1324087979945549858) (lf 8855401009271242670104) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1035945575462789254) (lf 7896161328929044070458) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315742795) (lf 1157559260223012968) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 135247849947158) (lf 3162439) (lf 3162439)))) (node (node (node (lf 92919001391241) (lf 684626310546522128) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288702993) (lf 8855247890182446678046) (lf 3288702993) (lf 3288702993)) (node (lf 101553901283135817486237712) (lf 9298239996915272777818) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 135805995245751) (lf 7453124193896525578252) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 927828394321764486) (lf 981884780365135907) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416639157) (lf 9371864816135868874792) (lf 12416639157) (lf 12416639157)) (node (lf 8255135819) (lf 141296773791758) (lf 8255135819) (lf 8255135819)) (node (lf 8523833407) (lf 891790796242731022) (lf 8523833407) (lf 8523833407))) (node (node (lf 120958896832669) (lf 7896107262643771342864) (lf 120958896832669) (lf 120958896832669)) (node (lf 466993) (lf 9298059832039456702516) (lf 466993) (lf 466993)) (node (lf 2105553) (lf 1157516374705487908) (lf 2105553) (lf 2105553)) (node (lf 3195163) (lf 1125991174495322132) (lf 3195163) (lf 3195163))) (node (node (lf 57727112241189) (lf 8855148809891132719132) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906183) (lf 9150512912042392404040) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584178255) (lf 6124949611188743929864) (lf 7584178255) (lf 7584178255)) (node (lf 3490125) (lf 909817291930681380) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1155085) (lf 702645107102547992) (lf 1155085) (lf 1155085)) (node (lf 12282405011) (lf 9297996769550045495326) (lf 12282405011) (lf 12282405011)) (node (lf 7852499029) (lf 141304022384673) (lf 7852499029) (lf 7852499029)) (node (lf 136905775554777) (lf 909804095509020684) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7674638256168252850312) (lf 1144026463994478627) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16845873339) (lf 9372026945722454507560) (lf 16845873339) (lf 16845873339)) (node (lf 6241755165) (lf 141296774512654) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 7453232281387094294542) (lf 2105585) (lf 2105585))) (node (node (lf 122058542678175) (lf 6420178589958019465240) (lf 122058542678175) (lf 122058542678175)) (node (lf 2105505) (lf 8043618185729653817398) (lf 2105505) (lf 2105505)) (node (lf 15638257863) (lf 1044926383820439590) (lf 15638257863) (lf 15638257863)) (node (lf 3227943) (lf 1126034055449444372) (lf 3227943) (lf 3227943))) (node (node (lf 97318121808009) (lf 6863008536317934354460) (lf 97318121808009) (lf 97318121808009)) (node (lf 119860593524939) (lf 9372062992111659581512) (lf 119860593524939) (lf 119860593524939)) (node (lf 111225898279994892218925104) (lf 74768267247624) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3539297) (lf 891803992932794406) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 11074084997) (lf 3482023) (lf 909835983628353606) (lf 11074084997)) (node (lf 59926403915789) (lf 8043735265026314502172) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523106831) (lf 9298122896727891165262) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104664576213) (lf 9224110701968642834440) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 918828892453707908) (lf 954849988058570782) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12685058213) (lf 9150666011339979096094) (lf 12685058213) (lf 12685058213)) (node (lf 1108007568621101254) (lf 88519813726216) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 13946306041455445885018) (lf 7453376395475658784780) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 84628054252200188107210772) (lf 1117024657037197347) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058205) (lf 7600959373956556062766) (lf 12685058205) (lf 12685058205)) (node (lf 14967070935) (lf 17247862804) (lf 14967070935) (lf 14967070935)) (node (lf 3211529) (lf 9224416950041839468558) (lf 3211529) (lf 3211529))) (node (node (lf 125905692598437) (lf 8855256894083166552088) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007486189767) (lf 9150666024534118629430) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803273) (lf 1157560357452955718) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424567) (lf 1098987168514752534) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 9224416983027188301898) (lf 40134926082057)) (node (lf 11879702695) (lf 8043537107742221467678) (lf 11879702695) (lf 11879702695)) (node (lf 8191291231262545068174) (lf 9372081013107238862932) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69827109511223) (lf 9076707886164538376200) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 9961593105864873598986) (lf 927837185984806947) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1107989974287311014) (lf 9150404808059149271080) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711885013) (lf 909815644810723340) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658288700) (lf 9224479999337111142412) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1270064574955225098) (lf 7895918111459421437968) (lf 1270064574955225098) (lf 1270064574955225098)) (node (lf 12819325103) (lf 9371927869829187059758) (lf 12819325103) (lf 12819325103)) (node (lf 1827037) (lf 141302814277654) (lf 1827037) (lf 1827037)) (node (lf 3293461) (lf 909817289648668692) (lf 3293461) (lf 3293461))) (node (node (lf 127005338443943) (lf 9372026936926361485336) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745223) (lf 9298122885732774887482) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930667) (lf 1157562558757945448) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293511) (lf 8560036937906308562980) (lf 3293511) (lf 3293511)))) (node (node (node (lf 6198790635083801870468) (lf 783705503086960656) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7583703057) (lf 8043600158137004769310) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 9372081016405773746266) (lf 14027448465) (lf 14027448465)) (node (lf 9372063017957968363702) (lf 9076437672385918910476) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1187857) (lf 1144014369366392867) (lf 1187857) (lf 1187857)) (node (lf 12416622761) (lf 8855392010868080934952) (lf 12416622761) (lf 12416622761)) (node (lf 122060556427466) (lf 738678859104550926) (lf 122060556427466) (lf 122060556427466)) (node (lf 1153061709118619838) (lf 1098956382188781582) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 2080563215) (lf 9371873810140984098832) (lf 2080563215) (lf 2080563215)) (node (lf 1564849) (lf 8855392017465150701620) (lf 1564849) (lf 1564849)) (node (lf 23757406242) (lf 1044925282161328164) (lf 23757406242) (lf 23757406242)) (node (lf 3391773) (lf 1107994367903711252) (lf 3391773) (lf 3391773))) (node (node (lf 89462576903014139050622984) (lf 6862945485923151052828) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 15638143177) (lf 8043744296414825070664) (lf 15638143177) (lf 15638143177)) (node (lf 8523702319) (lf 9076428662987640897544) (lf 8523702319) (lf 8523702319)) (node (lf 3227987) (lf 1044925280752042020) (lf 3227987) (lf 3227987)))) (node (node (node (lf 42334217707533) (lf 1134990677302861848) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550856851) (lf 9150485867354883948574) (lf 12550856851) (lf 12550856851)) (node (lf 16443482325) (lf 1157503178686709768) (lf 16443482325) (lf 16443482325)) (node (lf 136905641238713) (lf 1107962482066112524) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 46732801155093) (lf 1080977167783411747) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548349) (lf 9371765739143089799212) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 1157560353694859278) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 9076545759876487626766) (lf 3219847) (lf 3219847))) (node (node (lf 270367) (lf 7895918115857467949080) (lf 270367) (lf 270367)) (node (lf 13758963845) (lf 9150485880549023481910) (lf 13758963845) (lf 13758963845)) (node (lf 15503777959) (lf 1098969579348983846) (lf 15503777959) (lf 15503777959)) (node (lf 3375401) (lf 909817289648668694) (lf 3375401) (lf 3375401))) (node (node (lf 128104447385737) (lf 7379535384781250838556) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 8855392030659290234956) (lf 1679437) (lf 1679437)) (node (lf 1153054011328954544) (lf 1044909887320129544) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3260771) (lf 8560199068592405823526) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1351813) (lf 3211639) (lf 1044943972449714246) (lf 1351813)) (node (lf 90673421238059478307602444) (lf 9371909845535072895004) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302214671) (lf 9371927887421373104206) (lf 5302214671) (lf 5302214671)) (node (lf 136905641074869) (lf 9002758780282980319240) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 25839664226315) (lf 1116979577059827742) (lf 25839664226315) (lf 25839664226315)) (node (lf 1098981675520925860) (lf 7527046293573482151976) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401625) (lf 1157560353292206088) (lf 5973401625) (lf 5973401625)) (node (lf 140204578660539) (lf 9076689873965052117004) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 118757994471560) (lf 1144050653250650147) (lf 118757994471560) (lf 118757994471560)) (node (lf 16980091037) (lf 9371864819434403758126) (lf 16980091037) (lf 16980091037)) (node (lf 14967038159) (lf 137449758998548) (lf 14967038159) (lf 14967038159)) (node (lf 3244301) (lf 9224470993237368012814) (lf 3244301) (lf 3244301))) (node (node (lf 125906229502117) (lf 7822320290746845429784) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007083520135) (lf 8043681238323460374586) (lf 127007083520135) (lf 127007083520135)) (node (lf 9150666052579048063176) (lf 141300801044554) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3350935) (lf 111057922768918) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989886728962057) (lf 3416479) (lf 9076897073632771997770) (lf 1188989886728962057)) (node (lf 12819226767) (lf 6862972508620426952734) (lf 12819226767) (lf 12819226767)) (node (lf 5436465225) (lf 9371927891819419615318) (lf 5436465225) (lf 5436465225)) (node (lf 1684415537923153974) (lf 1107960283043561480) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 96217938927759) (lf 1116988373152940067) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655833) (lf 8855274917277769089064) (lf 3825655833) (lf 3825655833)) (node (lf 16711884953) (lf 141296640294924) (lf 16711884953) (lf 16711884953)) (node (lf 139105067049149) (lf 891790796242714638) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1946329101) (lf 7527046280379342618640) (lf 1946329101) (lf 1946329101)) (node (lf 12819292319) (lf 9298276001523035996206) (lf 12819292319) (lf 12819292319)) (node (lf 1826977) (lf 141303619682326) (lf 1826977) (lf 1826977)) (node (lf 3293463) (lf 1107975676205760532) (lf 3293463) (lf 3293463))) (node (node (lf 127005875298439) (lf 6346391615862070296604) (lf 127005875298439) (lf 127005875298439)) (node (lf 12101532535098593321030) (lf 9298140900131284402234) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 68727060930605) (lf 137449758998636) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539273) (lf 9224119724561060380708) (lf 3539273) (lf 3539273)))) (node (node (node (lf 7379454317793767399558) (lf 927820693310300176) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16174686383) (lf 7379535385880762466334) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 9372081032898448162936) (lf 16174948553) (lf 16174948553)) (node (lf 9372058511608756486326) (lf 747674506507747340) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 82209907429036952849072140) (lf 981886979388424227) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622825) (lf 9298122875837170237480) (lf 16711622825) (lf 16711622825)) (node (lf 137453853434058) (lf 747675612126429198) (lf 137453853434058) (lf 137453853434058)) (node (lf 2105473) (lf 7305649321597894688782) (lf 2105473) (lf 2105473))) (node (node (lf 6375596047) (lf 9298275985030361579536) (lf 6375596047) (lf 6375596047)) (node (lf 1548465) (lf 9371909858729212428340) (lf 1548465) (lf 1548465)) (node (lf 16242229476) (lf 1157559255659610148) (lf 16242229476) (lf 16242229476)) (node (lf 3178789) (lf 1107996566926999572) (lf 3178789) (lf 3178789))) (node (node (lf 89464347826477860678565896) (lf 9371702679952213475356) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1663051) (lf 9371909869724328706120) (lf 1663051) (lf 1663051)) (node (lf 1648379043382935598) (lf 6051171642093026263048) (lf 1648379043382935598) (lf 1648379043382935598)) (node (lf 3391829) (lf 1098968476817391652) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9887797121270329483274) (lf 954848888546943004) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 102266796671122) (lf 7896134291938117009438) (lf 102266796671122) (lf 102266796671122)) (node (lf 6376054807) (lf 141296371154952) (lf 6376054807) (lf 6376054807)) (node (lf 9445854496202495295672) (lf 8560027917512914272268) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1243039680132481045) (lf 1080980466318344227) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8389107771) (lf 8855355984270085161004) (lf 8389107771) (lf 8389107771)) (node (lf 14832803997) (lf 17247158292) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 891790798793261070) (lf 3285391) (lf 3285391))) (node (node (lf 1319071) (lf 6641584554839210524696) (lf 1319071) (lf 1319071)) (node (lf 14295867525) (lf 8855364996966898057270) (lf 14295867525) (lf 14295867525)) (node (lf 66528037642281) (lf 1125991174495322145) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506473) (lf 1107975676205760534) (lf 3506473) (lf 3506473))) (node (node (lf 8560118005452542083208) (lf 8855274910680699322396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249052440094493458444) (lf 8855419052257054507084) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16846348531) (lf 891787497707847688) (lf 16846348531) (lf 16846348531)) (node (lf 3211625) (lf 9224281855247157641254) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 11208351879) (lf 3375481) (lf 1098987168515063878) (lf 11208351879)) (node (lf 12684992653) (lf 9371927859933582409756) (lf 12684992653) (lf 12684992653)) (node (lf 114912858300615) (lf 9298276019115222040654) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298276040563618513108) (lf 8560181037701221892104) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 43433863553039) (lf 981877083783626787) (lf 43433863553039) (lf 43433863553039)) (node (lf 11437260579666835849238) (lf 8855220874082240544808) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 8120901705) (lf 88520081440780) (lf 8120901705) (lf 8120901705)) (node (lf 1135045111048782010) (lf 9002920912068589207564) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 2080612363) (lf 7895891089861657165840) (lf 2080612363) (lf 2080612363)) (node (lf 8523341883) (lf 9150512897748741242926) (lf 8523341883) (lf 8523341883)) (node (lf 14966972575) (lf 141298250317846) (lf 14966972575) (lf 14966972575)) (node (lf 3293455) (lf 108856348950548) (lf 3293455) (lf 3293455))) (node (node (lf 1026919682362613892) (lf 7896134288639582126104) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127008023044231) (lf 7896134307331279798330) (lf 127008023044231) (lf 127008023044231)) (node (lf 9150666052579047833768) (lf 1157562556744679498) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473729) (lf 1099005860212703254) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110512261111943) (lf 3359103) (lf 1126027458379612264) (lf 110512261111943)) (node (lf 3288719401) (lf 6862999530218191224862) (lf 3288719401) (lf 3288719401)) (node (lf 5436448785) (lf 9298276023513268551766) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672215) (lf 639588114377064460) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 113810124955783) (lf 1116991671687872547) (lf 113810124955783) (lf 113810124955783)) (node (lf 8120639541) (lf 8855337967672552390696) (lf 8120639541) (lf 8120639541)) (node (lf 778331) (lf 1157560353560641548) (lf 778331) (lf 778331)) (node (lf 1153060609204125884) (lf 1107963581577723918) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6241361933) (lf 9150404794865009737744) (lf 6241361933) (lf 6241361933)) (node (lf 17114325151) (lf 8043600170231632674868) (lf 17114325151) (lf 17114325151)) (node (lf 1810593) (lf 141304022384662) (lf 1810593) (lf 1810593)) (node (lf 3424537) (lf 1044926379994693652) (lf 3424537) (lf 3424537))) (node (node (lf 1035927981128999046) (lf 7379409283991684235292) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14564270279) (lf 9372080998813587701818) (lf 14564270279) (lf 14564270279)) (node (lf 13429788193594314407980) (lf 1126035157578367094) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3293515) (lf 9002902910864219226148) (lf 3293515) (lf 3293515)))) (node (node (node (lf 5033271307) (lf 1080943082922598416) (lf 5033271307) (lf 5033271307)) (node (lf 11879653521) (lf 7896044219945569435678) (lf 11879653521) (lf 11879653521)) (node (lf 22683500628) (lf 141302814277665) (lf 22683500628) (lf 22683500628)) (node (lf 113643749955258445950812216) (lf 1125976880844013580) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 114908697059465) (lf 981894675969933347) (lf 114908697059465) (lf 114908697059465)) (node (lf 8254906427) (lf 9298140890235679752232) (lf 8254906427) (lf 8254906427)) (node (lf 6241820749) (lf 909815644944941070) (lf 6241820749) (lf 6241820749)) (node (lf 1056881) (lf 9002749776382260445198) (lf 1056881) (lf 1056881))) (node (node (lf 86441664369572614550765582) (lf 6862891440528599253016) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 9371927873127721943092) (lf 1515681) (lf 1515681)) (node (lf 2007269) (lf 891803996489564198) (lf 2007269) (lf 2007269)) (node (lf 3309861) (lf 1108013059601661972) (lf 3309861) (lf 3309861))) (node (node (lf 128104447402149) (lf 6862972507520915324956) (lf 128104447402149) (lf 128104447402149)) (node (lf 12175328513094859710474) (lf 9150666034429723279432) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7584194665) (lf 8559928836122088685576) (lf 7584194665) (lf 7584194665)) (node (lf 3440993) (lf 9224471005331995918372) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112710479126669) (lf 1144000075715076124) (lf 112710479126669) (lf 112710479126669)) (node (lf 133053390700690) (lf 8855392005370522796062) (lf 133053390700690) (lf 133053390700690)) (node (lf 65427317907479) (lf 891801246032773128) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827377979451) (lf 9224110704167666089996) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 47832447000599) (lf 1080981565829988387) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009373) (lf 9372026947921477763116) (lf 4094009373) (lf 4094009373)) (node (lf 6376087639) (lf 108862456250388) (lf 6376087639) (lf 6376087639)) (node (lf 3350935) (lf 8560199055398266290190) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 8043537104443686584344) (lf 303139) (lf 303139)) (node (lf 125358017413252) (lf 9371900852629469298742) (lf 125358017413252) (lf 125358017413252)) (node (lf 1621361844068098088) (lf 909835987185123398) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3359023) (lf 1044926379994693654) (lf 3359023) (lf 3359023))) (node (node (lf 12483674284) (lf 7527172387765978988572) (lf 12483674284) (lf 12483674284)) (node (lf 14832738507) (lf 9298239989218691383372) (lf 14832738507) (lf 14832738507)) (node (lf 68727597867093) (lf 1098953083653898248) (lf 68727597867093) (lf 68727597867093)) (node (lf 3244397) (lf 9224416963235979001894) (lf 3244397) (lf 3244397)))))))
set_option maxRecDepth 524288 in
private def p35435 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27b40428aef0b6e0c04109415d8dc61b845ca86d70a6a0d9c1a984e9060614b41a4815d02ce29528ccd19b233a46628cdc6e10dca2e4c2a1836706c20b148d0918ca3331b843728b9316fe126c3718b950bfe1b9c5c8919b0b6a2dcc2db8aef0dae0d941ad866310461c0c39191a3191a462c64989410ab2093c314861f23321554110818b0b31468e37086e517262dfc24d86e3172a17fc36b8663104e1c143ba88230e061c8c3738b91233616d45b985b715de0d941ad919f233208841b683d30306369c0eb862903162ac28ccc067010225040ba9198a3430b0c1628ab1009a264a8cfc24d049e2ac40258940a33b1b843738b910dc62e541b58b730b6a466e64883d31b45466622280daa32f0bf43595139a27227b28cac30309d2198c35991939042464641b8834a31f462c4a08029231b04744c9518b8a8e0d9c1b2808101d1461e8c38b40a3131b8c3708b950dca2e4c5bf85ff22f9461e0c582968e8b1c243a251859a2a196c6854b7b96f6142c52a5183905a1fa28c0c54306ce0d8408c517f8a7a0d9c1ad814aa2fb32ec370853d06b60d9c0a489ed026e34428bdc06307bd45e60e38ae6a2ef10446c951758ac2422e2fa908a97f31b9c3728bf90b6a31123e8c4630deb000c3e888070de91c36416870ca2e7429c0d450df8eda437c1c45171850606228b7c6e10a3a152a8b6c259031645428b5c259031607c28b4c4950dba0ae41908631069219848a0879ca2cf14d4219516586a614d40b451638a5a1b2c41f87daa2c30c3c8afc179028d452619a81ab229145762f98556a2b712b4238514b889614448aa914b0a960f9425683828bdf1b9c22b85eea2b314d429b8368a2af1b9c2f7515589d613b41c1479b8f360d228a9c5df0bad452e225914b0a9545460f881fb0ad207028a7c18b03f54536328800b072a12228a5c3bf085d19561c8800a8ca319442aa8654a2930abc8a3c5f904f945162fb864ca2871c243f351418e06208a89fc34904221e6c89ec8370ef144ae18c912aa27705e427d9139810a052289bc8370fad1f8e38387e30a5944d623d8fc08f8f13942dd821707f21df43f287c6a2671dec4078838907f210441f4733905e1cca898c4c31f9944ae17882b3069244ac142512f906e1e1a896c1f900460f52895c787106e1e6a894c4b30ce91d2640c8748a24f156c1c051258b2a19da891c259061a062c654cca9194e0da26adcd5b1aba0da2890c17b221e150c1b4475182860a243a88789904a1e2288fc5f70aad44762b48556a2370c3412c8368822b05ec08a416382ee058a88cccfb19fa0da288bc4f90d7d44560bb817b12c9430e8618732a2270db42ab511182f612d408d510f82f6046a886c1770662058a38dc71b105e1ee2885c7bb0f9d44263a687d91065441e40c871ca20b088c881447788ee11d4296479390821e4a881c2ed040d440636d84e90692050c3cd90ff906e1d3a87ec837101943ee3e790f9903220c287bc3c1074143d610e8086a1e715842ab50f18bf2155a3fec82d0ff91bae37587fd0b7943be85381a4977f1fac2a74ab98ed21cd64038734956f1b9c37186e11846172c60d4ab38dce1b8c3708b3b166a16d458b468d8a7a14d42684689898a432a341c36506b6005c00a82208d031b8c37086810d061a243468c4e8d0f1b9c3728ab9156615d455b46818dc61b843438bb90d022efa343c6870cf62eda876d0d5070d43ae3ec87ae8dff1db423186ff0fa943a600c80c6a1cf42543b150e58de21d22866c6e70dca4332871c6ff0ed943863b6838b21bf1bfc3d850dd8dde1ea41c550db829e04cc057874721b320bc38d50d78386072c0e38c971ab2003c0ce50d58f5e1f643b550d38dea000a868c0110015433e37386e50af215ec5c750cd8af215ec61c50cb88f243261c590c788c643163d490c3905e1f323ddc8190f751ba63748002a183168c2a747618dfe1d823f7c1c70def1b94371854f0fd21fbc37586f70eae1f440c384610502119431150bf8bf6155a85ec6e30dc2154c85150bb8dc61b842fd90a2a1731b8c3708555214542de00a8401070541b602e906ca0e3000c83881888e5720b4395413180ba04dc09850a5830242923e9c7d90fa542c6858854ea16b1814859c54f08c242c63f790af900e1f42856c239040d42ae1e08596a153153c3f586ef040e1d9411181a8a14f153c3b2882f0fd5429611481a8a1470bb434d50a18b56168c6cb509f802a002a84ec0ef1a21426e01f81f8a13304dc07c50978fde153a84ac82d0ead424e0c0907c8e2b20b438a46f190321bc2848c0dd00320322847c633167142363188c20a1171b9437182930c41422683c83e2a10f1f643df50859a96071c6ca50838042002a840cd57038e369a83fc6e70dca1b845758ae30b962a8283ec3e10f761bcc83dc6f1000541e682d87baa0ef41743dc5063a0c61d9283ac54f0fe21be637d86f9000541ce00190718eae20b4374506f80ca083c1fa906d826e01e2835c019001541a60c0854ea0cf0e2c832c7a920c71bbc376c6ed000541862a7838b20bf1fac82ec82f0f51416e37990598fda153a581c6e50dc62c0c58f86011641415e60b85cb18254156244864ca0a716e42dd8c46a0a320643f6504f905e1d92826c06508220f8a825c1810351412637286e30dc2194432682650aa21882823c56d0c9d) (ReplayFast.packedGroup 6 0x1b9c600822b0aea2f0c2bb8ac70dde252c3718c070a7a0d9c1ad8af90ee316dc65b806b0ee12fb637086e5180a1b9c600822b0aea2f0c2bb8ac70dde252c3718c070a7a0d9c1ad86011692062c0c88af90b421dc2377c54706ce0d9402580e884571b8429e836706b608ac37787718296281a115c7710dc21b9460286e3180e150c29e822b156717fc2388bf0845745f437386e50dc2301456382c30b3e239c0c1822a8ee345f447386e103061b9460286e70a7a0d9c1ad85fd0296281c3778ac70b3e0b0c115c6e10dc6301c1ad853d06ce052c503830309d205c42a1836118c6252c115802717d908ae37386e11802111412686e3180e1b5c1b2835303ae1dc43b987010e0620d4391879d0d6603641a48093045608e45594c638dce1b84600824d0dca301436b854706ce0d9407480270092075c4cd877509461c1441386628ddf1b843778b4922fa1b8c60386e71802151c1b38365031606440f78af901d216844a548e78aba1b9c372856903be1662377c6e50dc230143718c070c021bbc8ba8db28ddf45d437086e718021b8c60385af0dca301415f82fd0c020a048be855d0306239c36b82870f0e1c044108663093e2f0c00b854f033e16243f586ef0f521d9437286e1180a1b8c603860118c60bf48be855d11ce1b9c600854706ce0d942cc8597038607bc0ef83ab01d235c44a581a5034e093c8b483890782362a8bec6e10dc6301c6d191752273369c3528c61a17636ba3f4c7e90a9d2fb60148b7a97271b943708c050dc6301c1b0835b0bfa180414b8b4897231d3c41b873c96ff2c5c04f8bec96f704744cd4b7386c20d6c2fe829696e3007c0734b4186c20d6c14b4aef801a08822d0c135041216dc0358091196d167e2d085510b3d2ac62b78db5053a35b23dac6630776209c314c80f0f69188e31485530c4527b6009800a9283005c00881fa90730d941b081f303f22036007906a87f3060c14b4085810a0fe4270c5430a7a11c20aec1ef0339021637086e717221b945c9815d16e215d422086e3172a1b5c29e85fd010a15642cb85550c42138457782490b6e0c042f3880d0e0220d435984e922c227b2270c0850ab21b9437186e702ba165c2aa86210ad216842fe86e106ca0d841ad916b0316009c11084e12302264a270c0670dc21b9c5c886e5172605745b88575093e110436b82c50cc6208c38184e102e61c8c4f6807d1282093c06d44e180ce1b843738b910dca2e4c0ae8b710aea127c3718b950dae46545a085b5128202045b940858dc21b9c5c886e3172a1b945c9815d16e215d46d185b516e616dc57785fd093e150c1b383611072019c0408085128227b42708b4090731b843738b910dca2e4c0ae8b710aea342c29e836706b632cc0a5813713d90fe637086e717221b945c9815d16e215d43718b9516fe17fc3e280150d0645f457783f90b6e368a3e2c381224e157c6d344e1858a04644c943f98dce1b9437185590c3e15542cb415d8dc21b945c986e717221b8c5ca84e116e616d40ae8b7f0bfe36cc1a2c6e50dc6157c8c6415d8a8e0574013854316f60f542b986e10dce2e442708b73087a1b8c5ca85b509ca1b945c986d706c20d6c8c4806707f21f0c3e287010e0a203441c85e7068a092412686b315de2ac42fe8601230d2dee1b986e10dce2e443718b9509c22dcc2da8c61087a13940ae80270dca2e4c36b836506c20f048c78da30aee2ac40fd81f90ade07048c4806707f244e43e187010fba14b45bd9199843a022a5bdc6e10a8e0d9c1b280e7017602dc5bd51898dc213845b9815d004e151c1b3836501d246244a0518f8dc21b9c5c886e3172a13845b985b502ba009c29a836706ca0d841ad835300420e540b591211a662e1c52a80fd132513861b586e10dce2e442708ab102ba009c3718b950a860d9c1b091990b6e463c57751998dc61b845ca86e517262dfc2ff86e71722138455885771b4636cc2ac919889c3057401386e10a8614f41b3836106b613841b58b7f1a1e04744c980ed028e27b28ccc6e50dc646362fa861ea273057401386e10dca2e4c2a1836706c2128c8c64b418dc61b845ca84e90dce2e44222824f02ea1b945c986d706ce198c41187030e461f7c06b852d02ae024c8b28a5489c31b843738b910dc62e542db8aef2336057401386e517261b5c2a1853d06ce0d841ad836b16fe17fc24d84e1168215cc33188210e021f5c235811d132603b489c4b418dc61b845ca836b16fe1b945c985ff06da1b9c5c8815d004e16dc577836506c207ec0c586290bbe369a0aec6e10dca2e4c3738b910dc62e541b28361233215cc2bb8ab102ba32440fd85b70b6a158c5778b7303160dac5a086290c02324a0aec6e10dce2e443728b93233215dc55886e3172a467c026804b132625040b9844502ba2dcc27285b52312019c06d87210e021f0c1fc51898dc21b9c5c886e3172a16d465b806d2345057637086e717221b945c991990aee2ac40258941009a264c8d0919f02ba0dac1b6919d23122bbc03591a3a2fe27b28c4c6e10dce2e443728b930aee2ac4371836506b608848c4818b0c51467637186e1172a1b945c98b7f0bfe1b9c5c8836506b632dc65d85b70c522bbc0c5822082bb1b843738b91088a1b945c984a302e61b8c5ca806701b61c8439187250e021c0c38287790e7e1e7c3f0811102ba)) (q (ReplayFast.packedGroup 6 0x5ac549919d01b61c8c381873f022203f42448c3ca33b1b8437385470a6a10e42198c1c8f0f1b8437389550f0e467421f8439088600f460e8be3000a002432a85470a6a100421647878dc21b943738c53230226bc16284a302e61b5c1b283610482092c1238b3515ce2bfc0d68787022631cc3a1801d0e0e33dc414821d231a07cc31585730cc1467637086e712aa00143728c53230226bc16284a300ce1b8c62a836506c24664013802b00522f8c573912d0ae6467c0f8878715fe022c8ce85ff06d630b28cec6e30dc21b9c62a830103061b946299181135e0b1425180670dae198c41087010ef208423c3c02706c20d9437086e700522b9c8cf81f1030600ac5f1912d0ae61b9462982c509461b8c62a86d7233a45ac5b186010f0e0a228cfc6e70dc214d41b38353003e06b4663816b166a026c549519d8dc61b843738c550a7a0d9c1ad83032337051c510519982e6044c06d91978e7e2094391518f8a8e150c1b2836103f20f54115518d8dce1b842a1853506c20d4c24782af231330f407f8084a30f131c624517f8dce1b842a3836706ca0e6c00e8395183a039c5f1895500560274637516d8dc21b9c2a3836506ce039c4aa8535087210fc60e803d080210ba3c5c8410f1544863f28742958f15e456350fd9b0a10446ca509d803e002a0a1c3030285417e3009196962f35c469b836106a60abc6dd829d01092b0637386e1158215d458b4ac18dce1b845608be2980b0d941b0914e956715dc5594c0196fe1f6a5fac52d17e31cfc41287de97271c143924b7f90821d4a40bc82f102d2dc62b0862096930d941ad80890441266e6c484791b69085e37386e30dc2085c4cd8c54962f15ec5734af98ac2067a560c57715812b1e0168c8c936726cc31889a894eb18c461e4a078dca1b8c3708c570c62310a4cdc5b91601252e05980b51676173461142178dce1b8410b45a186ca0d841ad835300364482115c6e70dca167c3708c53135e2b9c5f1857b005e323210bc5b50b762bfa01ec03d17e217f45e18067045615cc10b86e50dc230143738c010dae151c29a836506c216848c0899b02e6128c33188230e061c8c5038b711296093c22280db01ae009c04981f1004606b42198b7e940f08ac5f885590dce1b941b083530b3215a42b282af06b62fc4372822b0ab21b8c37385990aaa1b846008ac7049a30142b985fd007a1b5c2d091811336128c33188230e061e740b98009180e2e4c2db8af90a7a0d9c042827f03fa2c5c0a38321140e0c0c1a445a184562fc42ac86e10dce1b8c2d086e5180a150c29a836706a6002c5a485990aaa159c2b2862104ce4604042899b02ce122453a8bf501f618c469d4b498b42085c37086e718021b8c6038b930b6e2be4005822b17e215641ad836517861b942a3853d06ce0d842fa8621028e099c044837f07a6039c0f8823522d900f637085a10dca301416182bf05722b1c5a48085007a3166133800a97e3085c37086e3180e1b9460285430a7a0d841ad8297230211c45a4899b17e2180484e4b718a8e0d9c1b2836100722dc40f847878cc61e1c41b8820807b1b943708c050a860d84162899b007a443a5c9c2170b4208ac62c8b931b661564631c3d306fd316664886e106ca0d841ad83531a6644844cd810b1a1d2f0e370917f140e1b9c60086e3180e0d6c1b2821704422be42db8b7b996e04dc68745a18456085c37086e3180e1b9c60086e50a7a0d9c1b2835b0b422dec1108af90b6e32dc648814b140e01ac4a580410086167a5bdc5a1045615cc10b86e50dc230143718c070dce300436b854306ce0d84033800d1726324462c811d0b6e266c57c84a3058a01ec331894b1056093c22280db0e131c2439445a1802a16823b8c5f50aad16860138365042e1b843718c070dce30042a3853d06ce0d6c11080e915f21dc44a5422b842e0d941ad822b044200542d04ab3805232322d0c6e50dc230143738c010b422b1c2bb821704560d6c1b282210a7a14d41b383532302342c0a38d2f02ce266c044810b14ea2acc64645a1842e08ac1ad836504421b843728c050dce300429a836706c20d4c0fd81f3003600342d08bc30aea4604697816700a229d4559c0dd0ea3053c67145a186b60d9410b8221001a14f41b3804b028e0222115c2170dc21b9460286e3180e1b9c600836506c22be42db8da30aea15dc5e18ac703f6012c022894b0b42281c045917e842f1b843728c050dc6301c3738c010456004c10b8ac70aee1d4457c819d0b6e15746d14751843a08aa377d05f0a9d085e115806703061b843728c050dc6301c3738c010dae1bbc5e1849f088215d410b8af903162d2430082fd057e198c41085e78e021e1c1434217849216dc18082170bce43f43bc46ef8dc21d4402586ef12951d4637086e5180a1b8c60385430a7a1d442fe8ab28ea308ac009806703061b943708c050dc6301c2a1836706c22fb4503808f09d20c0c0c58b49057e1d440758b7a8ea305c43a84bed86ce14f41ad81468ddf033c1158013233108ae0c186e50dc230143718c070dce30042a1853d06ce0d841ad822b0aea15dc5e18ac70dde252c5f6817518c6062c5a482fd0296281c8c3811d133603ac2ef8d0ea30f0afc013804d1336128c0758113051244bc39e512d8a8e150c1b28361007e44b28bec02303f1318e37086e5180a) (ReplayFast.packedGroup 6 0xf5c66184d3230d01fe37186e10dce31541818171007e1b94629854706ce0d9439e882100fe2d8c8c089af09460b14088810f004e03b40748c2d12aa00a40158ae717c60afc0c1818b15fe01ac123836b007a10fc3e342bf8dae0d941b0835b052e07ec2fe85730cc508966858137196501fe37086e50dce314c39e807f01a746044d7407f857e05c425180eb021d00fe37186e10dce31543728c5300ce46044d7817309460b1401f8b6300fe2fb4112407f8dce1b848c089af044e2a4c07e8c3d00fe150c29a86f3091500fe37086e7002a00fc8c089af00fe1bcc005826701a610e404246fba30a3442379c6e50dc215b415685258bf2193a272c80f0ee910e637086e50dce314c2a185351a76122c53a43ad904a1cfa113c53506ce0d4c0b34225944213a407581431722043a06ac79d069101fe37086e7230226bc03f803f002a002c3718c550dca314c29e836706b6034c5b1860101aa1c1468840d5a30201fc37086e7135e00fc00a800b01a61b9437180d5042b157c31040d58dce1b842a1853506c20d4c2f882af09164622069c6e70dc214d41b3835304ce02140b380fb152502f66b88d57038a324a03fc36506a6035403f82388163156c2cb407f807e01fc37086e50dce314c8c089af058a128c0b9806706ca0d8404980b1004e003406e811112aa013c028873f07961c0c0f98723043a034c1238afe816300fc03f80b10026087400580bd0ace15742ab81c984da068205ecc771a461b9c370836506c234bc0fc80bc81ab348c37086e50dce314c8c089af058a05cc03386e318aa1b5c59a8229044e089466584e50162060c10e8aff060244fa05ec1cb15cd01fe37086e50dce314c8c089af058a128c0b986e318aa1b5c2a1853d017a009c08887430e0e20a403f85730cc617f42ff8471185901fe37086e50dce314c8c089af058a128c0b980bd004e044439f87030fbe1cf438087790a6a0d4c1b380d502d62a4c6658d271a460d941b08d2f00fe07cc8bc8d1e80ff1b8437286e718a646044d784a302e6019c3718c550dae060c10e8aff0602084410a82470392085c4aa8ae7007a012c03f8be314420eb427481570a5902f61a980d506ca08e405e40d59a46349c8c086e70dc2244c292822301aa463c05880130aba08740ce81c3034a1d9c37988050baa168c69940d5812600fc37086e50dce314c8c089af058a128c0b980671226009c00680dd0222255402780510e7e070c1d58703034a1c8c3b580d50df610e43d783868a4b1b843738b35017a139604986e10dca1b9c6299181135e0b14251817300ce009c06e811112aa1cfc12087030e46034a05ec0b1043a080a058cc771a461b9c370836506c207c468f81c515cd00fe37086e7007e02f401080b3016a30740588d27082234ac101808107d102c637086e7007e46044d780bd01622a4c0108019003e463c2b986e518a60b14251817300ce1b8c62a86d70a7a0d9c1ad918d01f618ac042866110421c043a78147144213a40908143177a03ac20cc26516c502f637086e50dce314c2a3853506ce0d941a980e7007600e40b58ac10b3e2a4c3a88d2e807f1b84373836506a625548ce80bd004e006400e801b007e2f8c22184190ae6139411c8b3489cb1b84373853506a60d9c0b58a930dca314c8c089af058a128c0b980670dae090404d80db19961c8c8c687030c56208c33044198dc21b9c4aa919d017a00fc5f184430036009c1b2836103e6060c37086e7230226bc0b980670dc6315410e8aff0602091c10880db0ef220dc39040bda33a1b843738955230226bc8bf80bd17c600ac20c8c6f19021b9c37085470a6a10cc20e8c1c8833002437386e506ca0d8400f883918ee07c48c6855d0aca165a05ed19d0f0e1b843738955230226bc29e836706c20d6c89685730832024c00f8525183a10e43858b35017a2a4c272824715fe45ac5b1870581d6466a272c6e10dca1b9c6299181135e0b14251817300ce1b5c1b0835301ae1c8c272870306461c12385c6e10dca1b9c6299181135e0b14251817300ce1b5c1b083530482035c39184e50e060c84382c823010a198431582ae8a4b106400f8093233a44b42b986e10dce46044d789550f0e1b9462982c5094605cc03386e318aa1b5c05f80c115262cd4193824109ca035c0698525087e042c01e815f06d61d4c616870b0bfe207c33144e58dc21b943738c53058a128c0b986e318aa1b5c1b087230e4a1c0c38288230f3e198c1a4860106022d8c8b58afe88331b843739181135e25548ce917f0a8e45b48b3919d0dc21b9c4aa86e518a646044d784a302e6019c3718c550dae30748d08b35013e090466e80d7083210443928ce10e0a10043f0803d09ca14b28d0c36506a6467e0d68238a2ff002400286e70dc21b9429a836706ca0d841a98021004605ac0fc81f11526159c2ae917f0b2e30f432a80fd183a0274665519d8dc21b9c4aa8009000a46044d7817300ce2b9c014824b233a08ac8cf87030e46036c06984390126307432a916ca33f092c01486e10dca1b9c62982c5094605cc36b85470a861cfc3b988230222467c1ea857303aa19840d1862b2319467e00480050dce1b8429a836706a619540108c1d18de05ac04e8a92a33b1b84373895515ce092c8c089af00521b9462982c5094605cc03385430a6a0d9c1a98019003a))) (q (q (ReplayFast.packedGroup 6 0x1b84371841908ee25643da803f088a0d6c29e8367029628943728c570bfa46044da82c5009215cc36b84a30cc620a43f28743104620943ef81730a6a0d4c6378c6b18e604440a0852d02d6056c54a47b5807e093c36b86e30dc21b9462b85fd083246044da82c5009215cc251866310462094222872302e60d9c2a3853506ca0d4c013801d0036006406c816b086608e454a8c23014e2cea23bc3670a8e0d94074801901c91066024841907a61b8c3708477230226d223bc4190dca1b8c3708be9004e17f462b803f0dae0b143da4419883211dc37186e50abe17d41b9861e8833012420c87b38ace157c3b844198dc61b84372836706c2150c08e89b50092157c29a84890bea1884273841918b22e52273c6e50dc2159432644778dca0d84024855f0dce0d942cf85970ad2422c0f84441891e1062024c3670a7a0d6c0a38048868f11ec69740498dc61b843728c57007e0d9c2a38365068e46044da8049088211dc5f480e9225a256423fcab315d9012637186e10dca315c8c089b5058a28942fe803f0dae009c02487b517d111de37086e3068e46044da8005144a0d9c2a3854306ca11045f483d508ee0084073808888831b843719181136a1b9462b82c50bfa00fc36b85750f6a342c21ec10b1a5d0fde006800a868f1b84371883516ca28940b885fd0dca315c01f86d707ee2fa42208575093e342c21e80270f6a0eec1a382c3058a1ecc57689b5104a011c3918959026e036a21ec03f0dc61b843728c570aea0d9c2a385430a7a14d41b28361023a32344da802f00562bb44ac81fb180a03a40c8808f0802365426784c3189d0fde37086e3106a2d9451281710bfa1b9462b803f0dae0d9c2a385430a7a14d41b08049023a0f544da8217058a128c033801508ee301c047843d09ce301457685770cc620844118837104a1f0c3ef83f70a5a0f5c25f84cf189d11de2af86e50dc61b8429e853506d61004617861f01da17cc68c8d07099a130462740498dc61b843728c5700920b0c1628aed009a26d2024c3c3004e17f437186e10dca315c01f86d70a8614d402489b5094611dc2bb8aed009625641278445135e197c3158487188611fc603836b185e03b44aa8d0088ff05c4273806d01b61ca439287a5101e1f9c3a0852d08fe04424d7c03f088a093c37186e10dca315c2518171104620a441287e50e461d0c06d811300da03b4603836b185d11de37186e10dca315c02489b509460f0c01381710bfa00fc36b85430a6a342c33180ed104620a461788250fca0dac3ef8743180e044421e84e708ee19762448c4280930f0c01381710abe17f437186e10dca315c01f86d7009201344ac8aed049e11142bb8d8512aa36ac32e85f11046187c412836b0e46301c03680da92ab1b8c37085430a6a18ac23c848718851ed62208575093e1ed241ac55f0dca1b8c14085f50c411f5e104808e8f8f03b40a38a248f0f194420c47798be215643bac5650aad16262c485568ea7151c29a84308ea300fc37186e10a8e150c1b2836103f60f54576874f958e2fa2069c0d300791cfe00883c306fd106637186e1140e1064621473d8dce1b942b385988e430f0c02a47078dca1b844d9441981fe34ea10bc6e50dc60d941b0870722ea17d438585510ade159c310861f03e609a4005807f0832085c1bb8bc2883314f41ad8367029200fc37286e116f610646d1470b8abe155a115c22b143e27f409589cc845708ac534812317711c1e102917500fd1c162b782388e03109c1f64419944615dc4eb42bf8786014a115c12702422a3203fc36506b6088201fc6e70dc214f41b3835b007e01fc0a58a2081a7085c65b407f8dce1b8429a836706a6059c549807f0246312203fc6e10dce150c1b38361057e1b8437383530a6a01fc1b3816715261b8c2a1853d01fa03ec61e808501a6134424586470d35034e37086e706a614d403f836702ce2a4c3718c550dca314c36b85430a7a128c16280fd01f630f4042848b09a218ac33c80d30c021062069c30309d21abc8c9865e817f02fc8b2407f807e329403f86e10dce00fc1ad836501a6088457f820f1a3d01fe37086e701a601fc38088350dc6315418184e90dca314c36b905f0d662dcc5b140d3845601fc38087d70dc61b843738c5509d21b94629854306ce0d84069836b185a17fc24d846b01da0afe08c89ae81a701fc38080d30a8614f415f85fd08e10afe03f8701007a20d437186e10dce315418184e90dae14f429a86af0d6619e415f83f5026e341c381c4d107d50afe01f91751975034e37186e10dce31543728c53185a17fc24d80d30fae13a423540d38dce1b8407680d2845708ac00782bf087f158c1c04439842e00f215fd17509c108ae37386e100fe1c0421c8c2d0e9e1c0c15f86e10dce0d9c1b08543023a26bc0758b630a8e0d9401f80e912aa2f8c115843f031601ac57f47038dc21b9c2a3836506ce00fc07489550dc631542748171028601b45e1836b17c61b84373854706ca0d9c01f80e912aa150c1b0811d18e600ac4d744398dc21b9c3eb86e318aa13a43728c530bfe126c23586e70dc2150c1b3836101da10e221fc6e10dce151c1b28367007e03a44aa854306c231ac0158439823a26ba15fc6e10dce151c1b28367007e03a44aa807f0e021f0c3718c5509d214f429a836b007a01b421f83f72176) (ReplayFast.packedGroup 6 0x10d4053852d1802057a026c00321ca04b201dc2c5094614b45f8810e807300ec01c86e30dc21b9462b83670a8e150c29e836506c20d6c0088015002e052c0748297023a28944ac8b65136a03ac6888c730c0600ac617837317d100ee048800b0dc21b8c1b383610076150c00c811b136a007c02680b10ab6246437386e506a6138414c82af0aca17e42cc859709ce070c1d584730cba1bec2d08d23021631f237dcd270216320232eccfd1a02168686f81a689c31b84371836706c200ec2a18019023626d402680b10dca2e543c3843d8a860ee629a8488812310f402680390dc61b843728c5706ce150c1b080911a220f4c08e89b5077230bc3018b6504ce089c5ca8cf701f62a5221ec04d0dc61b841b3854306c202441e9811d136a0ee461780ed17da2892048c04d0ab600e42a1853d08e20e02026c03b01261b8c37086e518ae00fc1b385470a8614f41ad8091077230bc24d843d0aea15dc5f48aed07aa012c02680270e4e25644da8175088a03641628725101e1d043e38112887b342c37086e3077230bc01c84691b4d0ee601c84e0844b10241be4091844a00fc37186e10dca315c21e8be90aea00e42a1853d01220ee2112c011002e089223fc235040d10f637086e30dca315c01f843d0aee2bb41e1803906ce150c29e835b230211c423f8147136a30bc0768a24887b0f0c64686e30dc20d9c2a183611a16047421e89b4844b1b8c37086e518ae00fc1b2836103f62bb42bb83b881631b9c372856700930f04058403b809208941e082250076012437186e10dca315c01f836506c20ee42bb8aed08ef0f0c0fd422580761b8c37086e518ae00fc5f48575044a0ee601c8da71aa21b8c370836106b61d0a112c6e500921b9c2b380b082d70b0c0eb403b809200e437186e106ce151c2a1853d06ca00ec4ac80e7001e0f0c048c471087d00ee024809107861b8c370835b0a7a0d9c048800f02d6052c512803f019e00ec3728c5717d2014c2ba81ef044905ae013803f088a093c0ba8049070a1b8c37086e518ae019c06d87290f4a1edc0b58be90aea127c1dc416b87860122048c0490dc61b841b3854306c204744da816b00ce004c23b8be9012231cc0148aed078211fe01c86e30dc21b9462b836506c21bec37981f881231b8c370806708ee2fa41b383610a8604744da80cf00921b9462b803f17da0f04048847e88ef1b84371836706c2150c08e89b50dca315c23b803e82d71b84371836706c2150c08e89b50306012401f853d06b6052c2d08a2501da03ac6178b650ac605ac035806d1602301c0c5836b15da1cf43a7416b8dc61b843728c57007e0d841a98c6b08ee00a45f48aed06d6448c069404980721b8c37083670a8e150c29e836506c20d6c02480e712b205ac08e814b136a28942d080ed08e230ba2d0cca118e603446634419880202220b5c6e30dc22fb4033854706ca0d9c02480e712b21b9462b803f0a860d8408e89b5002a11dc5f4841900522bb4048816a883301246378419190111de2518445049e05d42ba802b01b60eec39487a50f6d05ae66384191a01012637186e10dca315c01f83670a8614d41a9802708ee15d42bb8be915da1c9c026804b136a25640b982c50946111402480db0e4a203c3a0811102d62a5407e865c812300e437186e106c20d6c51280ed01d630bc5b2836b052e062c04840498dc21b8c01f86e518ae11dc2bb8aed0b42077402445a180ce00fc37086e30dca315c23b857517d215dc576804d136a15cc1b2836103e6168401c86e30dc21b9462b86f30df5168601c86e30dc20d9c29e836106b6052c14b8a2501d62d9223bc47707a616823a1cd0b052e0a0c5b24727807e1b8c370824d049e2bb4025895888ef11dc2d0cce31b0a106637186e10a8e14d420e841888ef1b94373859f03ca01262a3853506ca0d4c02444419b6635541418d0e883310cc611403b8a6a0d4c01d801b003a151c1b28049886608e420c403b8dc61b8401d8be906ce151c2a1853506ca0d841a980e712b20124011811b02d626d454a802b18de026c11c8b3a809300fc37186e10dca315c01d8be90aea151c29a844119c636140248d95085e104c61144418a8e0d9401d86e70dca14d41a9859f0866467c20cc6e30dc2308c3a1803e80931b84371854706ca0d9c0738959007e1b9462b803b17d215d40028ce3191a1d44068856306fe1004659403b80761b843718049184505063f287268093002400286e30dc200fc37285430a6a0d941a985cd167608e42d081b3004626d45ca914d088100e637186e10dca315c01f86d70bfa01242b98419230226d40b982c50946198c41188250e460504033847700722564127844501b600ac0148be915da00ec61191a10e8500ee2a38535072210ca01cc6e70dca0d9c2a3836501ce00ec01c859e88ef050403386e30dc21b9462b85fd083246044da82c5009215cc36b84a30cc6208c412872302e600fc049815b129625620adc24f088a035a0a0c6e30dc21b9462b85fd083246044da82c5009215cc36b84a30cc6208c412872302e600fc1b3853d06c20d6c0a58a2508ee256412784450f6a0504049801f01ae0364035806d005600a45808c0717d22bb48b5836b0c45050637086e3083211dc4ac9181136a056c0a047438b9a2cea0adc15b01a2331c0858cca82b732840858ca48283)) (q (ReplayFast.packedGroup 6 0x1a145d8867d175d02ce2a18535091214f42688547085a02cc6be8d3f1b3e11ec8bb8b7c816702cc56a904b0eda1e5c40581490d03104423d8d2a82931a0437185db0f8e1a144a540b38dce1b844eb868517622eb42e48b9e80b31b842a18535090e1a340a480b304460d841a98059055e089c34685430a6a121c2aa85510dca1b8c5dc8af514160fb42058b3513421314310826913ad2cd659d838a962f20644024a0b95ea1a342a18535090e151c2168a0b1b36104457ec4c31811282e29a8af517721a342a184870dc2282c4eb86850d862ec2505c05904d2282a059c36106a6016415782270d1a150c29a84870aaa154437286e30dc2081c13486211342282c0598d9295af1b0c262847d186d282e2a1853d0aaa1b8c2a886e50c4211c429a84870dc22ee457a86c300722c5c612860516ad10e614e847d170101662a18535090e1b8429e84d100b205266c98d8f01671b0c2628ad7186d016629a853d09a201642aa85510dca1b8c1b0835b06a602cc1f683eb0182002c1bb82af0c3e005c069c29704f502ce02c8bb90a6a14f42688543090e0d9c2a3835b085a2cd45b181fd01a6427c00280b3028e021a069c6e106ce151c29e835b0292102421c86c308222bf450580d300e200f25b1c55517912cd66cd841109822bd46044059840e0b7402c8d931b1e35842d486c3030213145ba40598a6a14f42688543090e2ee45f3805902371b845b1405987da0d9c2a1836106a616a42628b35003201641578af51a76046c5408b8101f6269259acd750302427c59a4be78a8614d4243854706c20d4c2168b91055e2bd439e87b7140d2e4637386e11722366a5dcc5350a7a13446be8dc1030211e45e88bb907d92f465e891771b3d2f8e2bc8adc97a337046cf84c321952f261b08353055e09fa5e1c6c30d252ef62da803c8873366c6cb86c308712eee2d490689773102c1c587a9174b36e441787eb21812e8e6ca8b9b8b5a01945cac4c707c52df60c0806520cd2dee2a3853506ca0d4c6798cd919ba2dec2b282390866338c1038b9509722df416e85a90aca338c0c086e70dca1b8432882990a9e1fac3f6882f10321ea43b288310352069c34987b70b960e1c5ccc57b18312e5637386e107da33845c8c411098e415c58d4b7d88e6081c16e85a903021b9c37284b90a9e1fac3f6882f10321ea43b2883107160e2434987b70b922cc42bd81a493af1b8c37089d717552dee6798cef19ba33640c086e10a8e14d41b28353047210cc10385a90d860b745bd83ed19c210442638c1696f712e45bac69320b620c25b9c5a916df06048304b6d826e01ca5b4c40b07d92d9637386e517b231142bd8ada953f1b9c3728a9e8d0f1b9441c89b30d0e2b9c2bc857717352d8e3618479098a30da59dc7ab0b521b0c40c88050bb52cd665f805d20e92cbe57a8ad71b1d2bd623c8af4965306045524b13897213041f68ce09623308458f85cb1831281e37386e1140e2c62587c22322e52c1e37286e1007e31042ba8bd696032dd43178c0c95ff1b9c3728c390c5e2e0a4d0c5430a7a11c41b38361023214d42438d8f1a2a34ec6dd846908f629ec5be80fb13412a762b7819103622a7423c8ad788fa349a54eca25153a172c569c6e715a50646005855506ca0d8413d81b903222b5a573ca250dce1b944da867f0d0e2eec2bd8b98936b1b9c37286e313692b065738a250cfa1b0c5608a1e95eb11ec69d4aed8a6a150c24786e11b0a36ac69786c3090200fc59586390b9a2074575d0eb07152ab629a8543091e1b9c6c98daf1b8234fc2408aad15a72b4c8668bd095cf2b9c51286c3158334ec23d8d8e944b1b94370803f158228942bc8be695cf1b9c55786c31b1e118c3e6882f0f520e2c1c485c9219a2b4a56cc69321f6118a56bc01122a12b5623d8d228f5f06a43b5876d0fb21e5c3d7880b070e175c2ba857920fd2a7637386e515392aee2bb857916252a7e5988a9f0af62c42557c6e50dc200fc620857715b12ab62ef8db8953b2ca454e8577164d2a96858846295271b9c3728a93219e2db42bb8b6e95271b9c3728aad155e15d45524a8da14e069a53acb83155215dc5c24a6995962b342ba8aba944b1b943708ac115d5288e36185da8e7b1b94370873c94431b9c3728b1f163a15d45874a1f8dc62b5c8668bd4940f30442e58c0a8e7b1cf4503862f0c5a2c12503c6e10dca1cf404286311655200e417880293fb15d456a49d7986a19fc61b47f38fe6153a4e6d1751a9526d66288ae50af62f824d9c5470a860f544d7c01921a12566371808516ce19f45b446858d161a1401c49558f8e305c4a5c67f182920d62088d8890471544410c01506fd1f1e37186e117422e9433e8ba28f87330c1fa8db88f6f17442e6803e8f6b060487747878dc20d941a98cf30822131c66e856f0ad608e467786c3007e1734597471d97f62fdc2db8af48de32c3c5e485cb178902fe0a780af00061bc438e405986ce02fa02bc059000a015a3a8c17101da0b0408946198056091c03591988c1f183c30c85568e9f096c07247438a261b5239ecb07211e2ca2394c45b04c6039a393c3170d791c9622884ed0a951bee22c80e48d631b8c16986150ce5052e0bc814a8cbb0c0c35844e78bee1dd2270c0110ab6318a21ac52f0a6610221b9c4a70a2e112c2a5411d86ba0d34382409182de) (q (ReplayFast.packedGroup 6 0x7f44d08aa1155a1a1c4cd49a193422aac6dc4ac18a8614d424386e30dc2281c5918b21163619f45564a998a6a14f42688543090e1b9c3708223140e2a6455649b38dca26ca55dc5cb173129a637386e514d129d637386e514e92ab66c984791b811d5e3ab8d7495571b9c3718c0b181e16dc57d4aa19b0a11e46d54a9f8cfa36f254ec6e70dc22c644fecb270b922caa08dc5350a86122402c811b0a6a151c04984330a7a42e41a983650472081c26883ed0fde155437286e10ca241244fe8265153a2c6c58184c51b792a7654e82291ac12a761148ad4953714d429e84d10dce1b9458e8b1f16362a6c26285771b5d2a66262905693fb14d42a3809308661fbc50349b3953e2aec55085751531046e08d8d8f00b2024c2a3853d0a6a0d941a990b91b8210cc11c84d107da2e424d0c53d0a6a134457a475788f235820c8c6e50eae06423f7c417083a36023c3cd61053a349a344c6890e0d046e02c809306ca0d4c11c811a8e0f35f414e8d3e8237081c881870704ca14d429e84d10a8e0164049843307da155437185510dca188408d8d611b02362c11484171605046e29a853d09a2150c243811b17711d5e3728ad3219a27f2383c5350a7a440c2688543090e016439e82291ac2046c6be46f79b0a1a246d740598aaa1b8c37090a300b106465698bd30aee2af20a3c18900ff153c8c1875680b314f429a84d100b215b42b785430a6a121c370854700fe33cc66e843319de2c4c3618479186d01fe02c856d0ade150c29a84870ad208d400f807f032226cc0d88aad028e2b046d5414783220a642b6856f0a8614d42438569153a2bb203fc20700b215b42b785430a6a121c0d185550aa21b94371826f04d2089c310918113421cf403f85cb0d862bfc23c8d9280ff1b8436b8039007e02143838243064205cc15b822d0f06203c3cf879106920a7c17e80ff16ad01662aa86e30dc2428c34680590ad6159c37286e100fe0fb41c7842719e6338c67786c3098a00fc626857517b901fe02c856b028e159c2aa86e506ca0d841ad835300fe33cc6be8daf1b82367c0108839030216ac261800b167e2cec555878704ca08140ca8d5b038e2b7437b8b0e8f0f15542a886e50dc618846de865b16b642d4625407f80b215ac0a385670dca1b8c2d484c500fe33bc6d58d751072060459f87ef1b761e1c16e867f166a2b7c2bb8c4a8fdf06042aa91750fdd1e1e0598db480ff1b0c0a38059098a01fc37085470a6a10c46708787182d01fe36185a90ace1b84010883900162cfc5708d6916b22d7c1328205032a35440e28c8d001a01fa5afc6e1121a00e42aa85510dca1b8c3108b5f216a369a5acc6c30b52155413f808505ba2b5c56c4aab8dce1b945c58b890aee2aaa59fc6e50dc200fc626857715c12cee37386e50c6618bc6198c4515ba0e4c2bc8bda961f196c6de4ab18a7a14d4266495992b21a145584ad78dca1b84361863118992ac6371808512b219fc5c6414780b215ac37085430a6a1a34245814719e633bc56b8cca828f15ac34684390e02051a21cc5350a86122c3708d7d1aea2b5c691414786b60d9c29e8147044e1a342b585670dc22ac421c8daf167636aa21cc56b0d1a0d841a982af0a6a150c2458b0f167e370421c8d3e967f15ac1ad83670a7a051c11386e1166a177c6da8b3b8d8608aa3f7c7ef1ab12cd637386e3007e311c33f8bb2956315ac29a854309161a342b386e1156236bc6d58ad71a5d2ac634685550dc6154437282690c42150c29e8471044e00240038ab103fa03341c783809563159c2b585510a6a150c245836106a60abc3738365034207cc5878ab10bbe00fc5c48adb186218cc86b4ab18aa21b8c2aa86e50c4211045588b3e961f13142618d9e956315ac5588d3280b3155437186e121460162573c5a3212d2b4625c846280b301645bd4acd962e1eaa4ebc5ff159d0d1e00b819c816716a435290c10d2243e43f6405980b2159429e853509a202cc6c98d611b0a16a42628347107226cc5b287af8bbe36221a3c1810dca1b842a185350912194414c826f215102ce29a853d09a201642b280b310720d1c6be87af08f634fa3d7c5651b5e26cc2a185350912289437286e10ca22b4c14c85cb0b92287a1a3c5430a6a12241a34687898a177c6094681944a172c2628b64868f15944d988390dca1b8432882990d020fb420587af040e05241118ad5068e275c3438ae70d0a15d45f147af8dc21b9432882990aca15541329049159a2b540c085a9068e2c3c2d481810f5e1b9437084c5166a172c01c8a25189a2b445af4b358dce1b943718c4716ca2d646228ad18c02369a566c6e10dca194414c85651416088c50f8d691ada177c5694a1fa1c2412a505c6e70dc213145928c370b9630c2340c3530a6a0d9c0b38547085a287c56a8a0b04461a04825876d0f2e202c3b587d90f7e16a437289d71746175c2ba85791599282e2a38535085a282a378c6e70dc21bc250fc5470a6a10b44a58af521fa287c51290cd0cfa2b4257ac6e30dc2303c608867d1811282e2a88203019a032c002801923160dfa4a5c6e30dc22f5c5e7867d17a902ce29a853d09a201642aa85510dca1b8c3708543000e1224328829904de099c1038621044611c405983ed0816252c4eb8d7d15aa05224ebd0ed2095252e2a883ab0701052637186e113ae) (ReplayFast.packedGroup 6 0x35c46b686a50f5f177c488404192aa010221ec4c12191063e20e90ca8083064421e90bb1afa063c2a38535008210cc679841d1071010685d8059046a1ea4103826f0f5e01042ab48398a8614d424386e70dca37046d78aad0eda30345038c0b0aee06ac56447ef8a8e14d42168d9f22ee25220c7c43d217606443f785470a6a10b441c818f129314d429e84cf0a86121c6cf8aad15f920e62a18535090e151c21682352206367c5569177140d1fbe85d8d7c8edb1db437286e11341010602c8235003e01040de418f8fde1044670404186ce14d41b2836106a608d400f82030016063c0b381fb008203123abc53d0a6a19e42668543090e1d5c6b2841115e910f6597843d0de2150c29a84870cf2151c29e853509a20fb4219823514151f1e041800a8f5f01642a3853d0a6a09c426883ed08661ea611a801f03811bc62a18535090e151c2168b2f0d0314f429a8679099a1b8457a84111b3613143618c36887b150c29a848703220d941b08d691aea1d5c361843d155e196c0f991751ae110f633c86e50dc61b8429e8535187e310433e84d118650ee611a801f0aae06a613881c083230ee40c890bb1b2506460c8805903021a041dc90bb0dca154c370864f053219342398ba5035106461dc8681217637040d185430a7a14d42438aad17a206441038223087a0a6450f840b0ddf13441f6443d8aa609e4529894883230ee434090bb1b5e068c2a3853d0a6a13441f683eb08660db40c8883904de1bc46dc43b98dca1a042a980590dc20ee421e41a983021ea43b2838b0f6e06a21dcc6e50d02154c02c86e10772193c3268473053206042d486ef0f8e0e2a377c5a903021bba37bc5a90d862dd21dcc5430a6a121c1dc86790d0214f426883ed07d6102c1b686f7165e0e2c4a587b121c61eba37bc6f71b551ebe0d1818106ca0d848668191034a07cc111818f040510f63d7843d0c991ebe33c86888773150c34085530dca1b8402c87af077219323e3c7b722e51ebe29a8543091e14f433c84d30a8e10b437386e1098a2cbc57a8c370b9230c2342c7c70d0a1eba340c68112ab016437286e10a8614d44fe48358d4a369a3d7c6e30dc22552344cd8f1b0a364c3d786c3007d1a0602c85570dca1b8429e8535217617d4268868903461a0485d8207044614d429e84d1106a0fb4205899b1b822ab44a7499b8d0242ec29a853d09a2150c2438b2f029120d629a853d09a2150c2438bd1098a052459a8aa10bbe266a39ec0850b962e0a340c0590aae1b94370853d0a6a42ec2fa84d10d021a266c78d851b26362c361865b098a3132340c5350a7a42ec26880590aae09d42a184870346151c340868907da0fac101840b0866088c060883900160dbc5978191129e36aa344c681217601642ab826b04e209d42fa82dd034606041b2835317a21cf42628223047220e40cd85a90a9e1fac3f6882f10321d9441881a50d22421484086a5133620d45b946818a6a14f485d84d100b2155c13882750346151c0fe8689105e1ea439e83ed0816459c1c3838b10720eac5508aad0d0226ca344c5350a7a42ec2688543090e068c2a387eb0e7a0fb4205916710722eec6e08daf155a1a2453a473d8a6a14f42688543090e151c2168bd117221cf43db8a9894df41941c3471f8fb21c7a0a3c17f028d29a6240838a94a70d941b0819303e527f62fc9054929f1a2450f494986c20d4c157853d0a6a13440a48dc11b5e1c1c53a493f949a027449e481b94f2026c4a740bf80c202fa3b6c6e50dc21db484680848edb18b43198b788d0f0d9c2a3836501ce0034072457b803643421ccca53013a24fa1c9ca6f013a25220c6c6e714d206342bd85771789063637386e5183215e45e34189900e206a08dc17f0311016602c83610236159c2b7836503f206341c98473003a0f0c1d14059831a0164049811b0ade0d4c1b282390ad6159c29e8535217213441f6839904522a6c20b8d951b3e366c36184c5167d0e666b48d751aca35f426086c3167d063602c8093023615bc1a983650472080c2b383670a8e0d841c7839d073207cc0fc821d031a0394510439980b2024c08d856f06a60d9411c839308e615ac2b38399030208a44d98dab0e7a0a640d490b90eda36bc3cb85a90fe50e666b48d75144a1b0c8818d7c87270164049811b0ade0d4c1b282390ad6159c1b385470a8614d41b0820307320e4c0f9821d01ca27f4245840b0d0d27f61b3916487270e6420580590126046c2b7835306ca08e42b389fd07261edc20b89b31b2a0fb485c868c93fb0e6402c8093023615bc1a9836504721b9c37087b713f90e6602c8093023615bc1a98365047215ac2a18535073229dc2458a0694ef0164049836506ce151c2b783530472080c2b3836103e6087407281f9003a003c1c78a21a3020142378cb070bbe2bfa1ccc0590126046c2b7835306ca08e42b585670dc20e6450383930de235a46d5822916461b0c63046f18de21b9c3728a2114490e6602c80930ade0d4c1b282390ad6159c370838f073206446b48dab04522cac36190b91b5d28865348abb144126865808c108d0f2a7404f80a7125d046e2a18535023615b4243854700b2024c21990b90d0e1a3411383ed0fde2cbc5cf8a7702563022343d0b90a8614d408d856d090e151c02c8093086615a4373853d09a20fb43f78a991582))))) (q (q (q (ReplayFast.packedGroup 6 0x30b61b283530042008c11c4c258b5241d2611c2290349308603086f8983b00741d34c19800e065413e4b31a3221e82588cb310dce1b943708b10982f1bfc8254c15a1c6412a609c4c108c530462608aa4966717245994c0f8312425a323c647181529460c09058931f263c07e8a5080ef016c03b4c0d9b5e1b0c6d545c58b8a153a605c5430a6a122a3acc1850eb2413c0d34583977e1f842c14b398e261ec2598c7b70dce1b943708b310b922ce2604c01b037926ce4d987b70319301e6038c8d038e31f2603c1c5039a35a2602c2cd0ce9300627584d297f7005c1bf4bf184ae17b25f4c02303812f9e19d816897c7177c5ab85c097bb196c2bf4bdb8756166a5ebc0cd018e2f5612a80e897a71f4c2314bd188f20e2a5e7cd2f1a5a0da25e4c7190f812f1e35791910f352f1623e845e97770a740d34bb98ac608240d0828107de16ec4d084650c152ec60b380cc975f0c34128836896df1a8434d84ef16dd2e2600b8563171209841bf845322ad2eb62588118974b09742f64ba38d5a136c3d14b1388fa2c4a5cfc47907112e6622683a497230b3c0fc4b8d852609ea5c5ca7910212e2600b85630bde098412e819c96fb0a5457c4b7b88aa1d3a57fc3d315fd2dd6839818496e71a7c34d83390e852dbe18886be96cb0b343394b6383861ed25afc1cb034d2d6e2ad83c106fd2d6616b867287770eec31487da96af1ff43f44b3b8986422259ac4530bd92cbe22685ec9657442c2304b278bbe1602591c46908bd2c7e2f985590aad2c762618a52963711942304b1980462b82589c29d020d2c3e00883c307012c1e1de83a49607159c1e083a4960307140c24aff8022449a570c56715c12bf6208838a95f70a7482547558eaa0d22403c189100d2bd683b83e295db17ec56a4ae187820e9a56fc3ef15bb11941c14ad7895219ca56ac55b0aad2b4e1d5846507012b06360869a95770ec41c44ab78532070c0df4aaf8cb6182241bc8370a9d2ab6862845e95570a540ed8af89543158c4164407880e0e0a54ec41320cd2a6e23c847d1ed92a660e6818494f311cc20583a894ef130c1d283a7081611cc529c3e322162042511c7d30ebd282e18a86be940f0eac20583a480ef034483d871700ed27f60e1822303791c2e2f9870a81230c9c04849a18ac60e0a4cdc563002e0e0a41bc7d308bd20be8588810905b005c0d048258dda41741c448198be643ca409c3c3003a0142408c4c308c5203e209838a900f18e423186c10fff12e435046198886186201dc17300751fde36d91948feb0b248a447e582e244023a8c49d0ea11c860088720857f004415f465d8db619720a1c17102851f66167911a8f2f1b9489246638dba198a330c6dd0cc11b2e36c86ca8cbf1b7432f418582fe06120c3c17f030d036e0ba80da81af05d406b411382e6044a087c173021d04460b981108d5f1b6c35746b38db61aca3aac7e50ea9000e3cb80028e731e5c39c47318f2e1cc238cc7970e311c4e3cb8712888f1f64223474d8fb21d3239bc7d90e6d1cbe3ec872e8e231f643884783901e1e0a3bdc80f0ef51e3e412878e8f2b20dc3ca47f1900e204a3a5c8070e951cb6403872c8fcf20643ff471790321c5a3f0c82f0fed1c3e417870e8fbf20b440847dd905a1fd22a7c7f10a9d14b63f3852c8fb71f8429647c98fbe14b23d0c7dd0a591e7e3ed852c888f1f2422343498f420d2237ec79f0691000e37e800281b305d406c41a78302069a0d2c1810349057e0b7815e8e871b843a1494f8dca44a2393c6e30e4d1d3e0be874e8df705f437d4419802a106221fc017087d056e0ba815a929705fc8b84841859e45aa418c01321e9201637191168fdf1edc55b40e982fa03a2071c17d01c503860be80e081cf05f407340e582fa03920a2c1790289059e0bb81668bdb1b9c2f645eb8dce17aa2f4c6e70bd1045e0bd8116823305ec08c46bf8dc61afa33bc6e50ced1b5637086d48ceb1b9433a46738dca19ca338c6e50ce105960bb816482d305dc0b446d38dc21b4a368c6e10da11b3e37086ce8d7b1b8c35e46bb8dc61aea35cc6e30d711ca60be87288fdb13c48b047eb862644ea3dfc1d50f3b0d243ce8773904a1dca3d2c6a30d3d1e8e1a4852d22861e8a3ccc79906911e1e1a487a50f451dfe01083a88ecb0374045443d88f210f23abc54f20a2201239ec229083a02fa342c5a914451a06420877e808342ec0204367a0ba1d62020c9550082151c29e85350d021cf43ab805906ce151c1b286848eaf10cc37746818d02364c6c786c31b1e0d841a982af0f0e021239ec6811b26363c36185430a6a121c370853d1b0213342608b2f186d1a064aa86808de311cc55246818a6a151c34084330a7a1bbc37887ee8d03010402c83670a8e0d943408685846a007c3d4847f040606f4137822703ca002c062807b01d11a0634085350a7a1bbc2a18535090e102c3428aad1afa3704373836106a60abc383873d129d1a1629a853d09a216a45978b6f08711a062a38535085a1a0411389488d031fbc29e8535099a151c2168543090e1d5c34085a90302153c3f5882f0eca1efc34284c50f6e10448258ad71b351efe3f6881910621fc43ec87bf0b520b7426286930d8641346cd468985ba06461048204808301040c88d6121761bcc3444949846a007c06648398dce1b8c0bf8d4722ea) (ReplayFast.packedGroup 6 0xeda1b8c6e30dce0f6405e8c1b0082158c2af86e30dce2b943728c510072156c34c837107860e346158c3b167e18b46ac81cd192d1a662ad80390aa61b8c37089b5181a2d5c34c47b78dce1b8c1b683750ab626d459f8c2a87b32a942de855f07b2366435290bd1b3d0f661ec803f0abe02f42b188011aae05fc4aa8dbd0dc21b8c2a98699097216f485087b720b125562de90a10d8619f44aa8dba9003158c5528041017a156c2af83d9227216f485086e70a8e14d435290bb1aba05fc82c8b1722a6200400e80230042301c2188aca9003088c02c86e70dca150c29e81bd1afa071c57185ff08e22b3a3dbc7bb0de301941f143d98abe156c05e8aa50ac616f485085530dc61b842ef85b51aa236546d3817f0d4a36bc34c84b920f20f7205ec041154a01642058b29082e156c40080bd0bbe2c84671836d18f902f6400855f16521edc2058041154a158c02c89d700420e941b6837107862b0c5ab85530dce1b8c37086990de20f645fc8b2d046a02f42ff8c268de300fc37386f1153e2fda561c6e715860f645ab8ada93af20042af855b1652105c20580410ac61b9c3728cd319c633ac4d983710786275c637480196521edc205804100b21b9c37180391002172461683a506da2ffc1ec8c4716af16f46254b3f8dc61b943738c511b4e180c5a08b60966745043e44b298f6e102c02085630b7a016437386e31a962ca401c88010b9230b457283a50b7a156c1e18d95039a3222594c5bd0ac6352c2058041154a1b9c372855b0abe36546cc85df13660dc41e18c8913af07344eb8ae2936701641d28c2d13652c862e48bbc8eaf1d5c3424aa599fa158c6aa8aa51b6a16f46cb853d0a6a19e436184c1099a2cfc2ad8da2954b05fc2de8d972142154c02c86e50dc2193423990bd182236e2450c023037d20e660786348b0722842c146f18dce1b945fe85ff17dd170e8c087208b7b170c1048cf719ba168c37386e30de2177c41c891120b21f9c87c85bd07de08141f582dd09721a4241cccf719ba1bc42ef803f0d861a9441c855f1b7520e62ef803f0cfa168c37280590dc2154c32684730de62a940c0883892ab154c02c86e10dca193423986f3165235c2378c55b0de1200601c86e70dc62ccc59047ef8446080a378ccf719ba168c2a980590dca1b8437885fd0d4a20d43618dab0c9e0a6437989551ad206043f990e3214a412c67184270fdd1bc62e1820919ee33742d18da70ac235440bf82050de20b7482c90f9098a1a42378c5a30aa6016437286e10b6e00fc361867d1b561bc432645c399ee33742e18d068f5f053411180cc8b87344467b86e500b21b842a987af0c9a11cc66e85a30de6347c40085c10b86177c3528b571ad215646b84b5783022d5a400cbd31001347e2628cf69a2333dc33c853d0a6a0fbc3814b5797a617123d7ccf719ba1ebc68586c30abe36ec352855b0b461b9c3718dab0bbe16fc4888b569a1700fc2da80388f5f1ebc3618d078ab6157c41a47af8f5e36ec2b08d5902fe34023d7c6a50ab61b9c3718dab0f5e340241ac03f0072177c41a4d018b461fa45f187fd1b56170c2ac86a51b7533de2b18cf70dc21b8c2a986991aba33dc1f583ef0dc21b8c2a9869919ba34041078401198534060bf85a317c6156c6d74cf78a7a14d485d84d099bb33746994ce78302429c8524cdd8aa6337402c86e50dc233dc327829919ce33f685d8db899cf010429e85350cf21314268846307da1f34213904f0de6339c8528d6c99ef154c66e86e30dc2150c29e8535091633dc16e869b09a205246dc4cf79b6a154c66e90bb1b7216a42628ad98d862b6266ec0590dca1b84239847d0c9a36d2663c47d154932fe84a811a996f1c7c05748b78036002a410c06121b51c1e20083e88c8f013c2c6805087bf0f7c02045258bbe2ff21efc573075622dc85d852500b20f7c2058b1b0742191c54943df875622dc85d8525104201641ef87b9209e1c1c1d3801d0046326c5af8d7c8e0f22dc85d83ab10420f7c3de90af1b3e11cc40843df9b72367c2d383de8a4b0a6429287069043367c1f788210f851c1e6e080590a8614d42458707194b008c1d3452580b21b94370852499270874009819c991b01642ab418d8ae62c6c0c643df80ca0f7a640c3ef0e7d31ce11487b48c8f191c2ab4c638bee122a62cc5470a6a08d42184c538036003c0ee8054989f003c6274b1b80b20d941b083a5003a45f245bc3ab116e00fc62985a518c619f46398c590dce241c84b90af163531f601083a498e7151c29e838106f600542044c63916e318a635c5f90c99318e37386e30a7a19e429a84cd098a311a629c8b70dce1b8c6cb8c5318b213046234c598cf22ac2629cd970b5a22dc01f867900b21b9c37286e10a7a14d433e86c31b6a13344839097215e17e43268b1188e6118a45bcc59075615d42ef80410b5a01642a38535162210c401083a708e622dc60846358d8618d245bc181116e08d46b648b78dca1b8445b85cb122d2c4602c8c53162131865ab85c298b3177c6cb494186ca0d844a04c57803a0afa62ac1c70349314e61683a4989f07740ce4c4d8506061a03fc07f1296342a625c53d0a6a133a624c1c7030a439c0d24c43850209ea1fbc01d07ed3106556838a987b102c61ac3a908e62b4656883ec9867053c0574c31a1d60e1a617c2090309)) (q (ReplayFast.packedGroup 6 0x3572025c0410a8e150c29e836506c2012c0588683002a004400b83dd02321024074849b093e42ec1a2803d1986083c6ae449f8dce260449b8af715662a5a24dc04b002a0edc01e90bb0f850f76058894087332efc3f08b26844f270c07d89608097011402c8399223e0e641138bed076e0194261804b1622127a025c04115620edc1a285a7007a01143e787cb0f7642541f083ef1902023c02580b1193608746d78a991ab90e660428041076e0d142d3803d00b2150c29a848b0752102c85d83991b81089e85d8226873301941cc422797da151c29e840907ba089c01e83b70f862ac424d84c3140a29c40908b9c8937011402c82750aad12564db8a33024e28c2223c0dd00a10f76042800a873311f458e4395808a32321a2ccfd007b0104058803c8097082437386e320a6012a0c6c181151900fe0e581a4807b0edc2d686790082021402c86e10a7a14d4266803f1b46130401e86f3181a342c486818c807b00f401f8015076e13042d68d6903020e520c6d0590f76425c857818d07b900fe1db84c1008a0f7c29e86790a6a13341db85ad0082021402c86e70dca1b8c36b83450bbe00fc6228c47120e1b0c36286c70d521a943538bbf212e153c85987e1215e126c2c08bed0586118c50c865f08e605c4414882b07521f8c3c3840b07e2092c2234345807a14f433c8535099a00541db85ad068a0e560208085076e016484b9059216642bc3dd846308e60ea420583dd07de11940228382868b1b841ca403d8a7a19e429a84cd076e16b437084c5007a0d141cac181121a35b41c9c6c30de636d21a2d0b308ca0d146d984691a1d00f62a3853d08120edc2d686e7072632cc02f83f507c200f44708bf7210e17121c9c5470a7a10241db85ad0dce1b8c1c983f5072a42cc48585b5120d0e562328345197611a465043938dce177c5fb418d88162c441d440858082021402280590dce1b94011818d093e0e6c1ca8597097a35a20c6c0850046008466c854706ca0074073853506a605a402280590dce1b941b082af1aea0e641cd83950b2e2c6c6b483df031a2894549862f07250e6604280231aea0d841a982af004233641db8753082e1db2042c08501620102042c04103460edc2a385430a6a0d941b08353003a0084887816901ce07e424a83ab07220e5424f82af010a0e646658c6f19de072c14e8583944e2aa407e897887330d841a981a3093e0abc1cc8a750afa072c64b829d18ed15f65168ac9013a24ca1ccc36106a6068c1578543221e1b941cc857d1a6631dc69d85a7039618c42c1457d853a040407f8c97039625921ccc6e70dca105c5bb8aa70aee2de2042c36106a6068c24f82af0a6a05a4372836506b6338c5e78dab0eda0a74042893f0c5a0e6224ac02103020edc24a849f08e615f467190bb00c636bc26087d08afb068c24a849f073612f61b28361003a07e44d944958a8614d424580210a6a01642a38431074110ee8398b00876f01041db804500b2151c29e8535004610ec1e180110e7e0e94204843101ba288221dcc89092a366425e80b11b2a01141ef8d970b460edc372836506c21bcc2fa91751b36352c0fd81cd0876160a25ec17f139912566cb80b11b2a177c1db86e70dca12f424a890e897b365c0588d950bbe01141ef85a3076e1fa43ee857d092b196c3798d9a8877011437286e30cb6366430f8465106e11f469543b780820edc0108495044635946cb804500b21b9c37284bd0b2e0e946ca840b0b4610ec8a944bd892a365c2d180410446359402280590dce1b943da81c30b3236540e583c31911125602080b1008a36541ef8d970dce1b8c29e8535092a177c01f8be12176367c266867d17b112566958d951aca365c37386e506c20d4c24a838d0bbe00fc24f8d9b055e0a745c7862d1705127e02c86e50dc231aa24ac3b7004214d41a98bb088772c5c52843d9976e048450e43b78a7a42ec29a84cd1b3e33846cb804500b21b8c1a981691a5613140a78a8b0d4a1dc46cc420d80c230ca03fd0d90159012e37386e30e3901162b1820d06c201fc1b2858d008201140f9912d0b7a0164379820318b2302c1d4404580fe08342c6836106ca07ec025804506da14f41ad915f16910dc60068764841b156c2b1807f06ca0d840f981fb00360d6c020820d0442004403f85bd0a8e150c29a8361163610c406e811900a1083603f85bd00822c6c62c8202817b130c230407f954a0dc405e85b90bbe158c2de90a10ab635440bf855f00fe369a05ec371154a177c2de80bd0ab6365205ec3d900720dc42e58aa50bbe178c05e80410ac616f42a980590dca1b8c37086d70a8e14d41db836d17d62c545628c0311ca10c41c680c3058619345f98a730c5a1254283816f06563564330881f105620fc3c386cb041a34021dbc3d900720dc42e580bd008216f437386e50dc6151c29a859f076e307c6018ae9166e2f942188379185a02ec0298ac712ad0ede37386e50b3e0f641b88aa50bbe158c37183b717820de41ba855f0f8a2f345a08603168d0ede55283710bbe158c6a8817f18be0f6401c85e1017a01041c285bd21421b5c24f83b70c52416485d87bb1b5e0f7436284bd0fb50dc61ec80bd00820e142b1855300b21b9c37286e30dc2314460d8ae505860dc4315864d071a2f844da849f0cc2209c314843b17fe157c3db443b8876) (q (ReplayFast.packedGroup 6 0x1f0e117825d04051ede28e86d28f3b0c4c102479782fe060401482c10edb1e740e7476588b6098c2f647538d8618e21a9c4a706a51cc688584628e4b1b0c486471d914615dc48b471b85ce0812379c8990cfe226a377c3ff077e012a371c56f00461b8a373c203065a1b9616486a88dc706f41648207065a1b1636282068dc300042a686d7882e0f8c38d80ae8d8f08cc10346c584061aa612c830700891a9e230868d8e621f52343c1b90d070cb410345e38432080a2f0c01f0b1116362a2853702fa05dc0bc817b02fe06042f080070012163467d8d431a4220c4655813710ce21cc08580fd029e31ec43c8cd500a212241c680c68b1b0d7c0be817702f20d641b1835102f605fc2de85e30c52163467c8ccf18f2053c028887310d204dc0768ca9111e0dac04446299a36170c63a45e38b7a05f40bc817f0bc6346c67a8cc9106218a465145e38b7a05dc0bd817f0b1a33e42f18cce8b8705f40bd801b0b8517860be81790302178441886830d0e1a3465186a70d5231ec007800a8d5305f40bd85c318e91a9e0be817901a2212409b8cf48d3304dc67d468d8bc205e40be88310d061a1c0c08d210b7a3322343c17902fa20c40bb817b0302163467d8cab026e219c439810b029e1a1a2c6c17902fa20c40bd85bd0b1a170e00785c28d0f060466a880d18f51a0e0bb817902f606043418cfb195604dc43388731a42042c0a78c7b00323352341c17d02f2007c00d858d199233d46518c750c5304dc06888488b1b05e40bd858d193a31b466281370216219a2c6c17702f2053c439858d18d204dc638458d82ee05ec0a788690b1a042c64f45e182ee05ec0bf81811a8633e42f0801f0036333c68d8c790bc7053c08588688bc3002c0bf8cf90302350c1af817702f20d641b1835102f600142de8ccf1a36053c4398869026e042c654800d18f1170e0ee804e8b7b05f40bb85888b1b05f40bb814f01a2212a2c4c235018915f623d90c8814705f44a68177125e029c49c858901f624fc051810b10b60d7c1a882af035606cc0da857d075200bc00187b1071233fa2c4c17d02ee05ec4cf891f013a25ba2a5c44d04ae455a2a3c56f0749150e2a686ec88af115c2f4453d8a36059229ac517009514ae2fd827c8a4b0cc428a8166899b16b45ca44bd852609e21b8c0dd001a0dc404484b78626457a24fc0e90937095410144758a4e14a4295867f063e2f1a220c2d70f2d10e61038203060e096c11043f3862a1af2038c3f300da01c449a43f393b601bc49243f184c603a21eec5f5052209e21cac4b702310e4e2c6858886e715740cd436984060cbc1024365811e022412d80e686c3436439980af14f2041a01cc039175d0d4e01c8724857f00e41b941a98072452a02cc0390fb1012e01c854a808b00e41b440418446454a01cd0bb007100f625c8b688073011401e839506ca0d4c01c8041057e08e4101853d0a6a13441f58683040e09d41f686550bea17e421c81810dce0164372859707de08240d4804b0b5220d45f18c0c857f00f4020853d0a6a109c37741a98072012c2d4836506a635b40c0854f0fa60afc0d48238857f012c2d480391ada0e5452890f90bf236d4361820705ba131434941a9808200f402c8427004230d2058c2dd040d00e6020839500b2008c01c81a9040d00e602080230072002c1f8804100460e5401c800b00b209c41ee81be80731bcc605839504ea01040118059074e02c4379803882930f64545403980720e5402586e30a7a17d4346918104e609b48ad814912b218cc68a84c506c102c637980b1072a012c35285f50d1a09d46058dbb057e34da1b0cc2916ba03bc4d5435b824627ea058c041004602c40058395009617e434682751b6a302c69982bf88fa0522058c04b072602c210bc05b0df102c611a86870082008c370836106b6005410b801707ba02c415f8d55052e11046d18c91039a2a8a1f8c68304090f7e5858b0d0cfa2c221dbc60b08c20d163e98814810b288c230404b9b721b9c372836506c20d6c1a9804b030205fc6be8d5b22ea1bcc4738dbd1b8236bc32d849e809701040428041007a012c1f783e9084e33cc2058db90b46011402c855720b22c5c8a982230452081c6be8023035102e62d19074809701040258085816236ba025cdb90082168c0258c2d17c60824101404b9b7200f402085a300b241642a78be3162e1f4c1048203044630f48a9403d807a012c85d8d3e80971b94371804b010a02e41a284bd187d0d1605c8085068a0f7c02586e70dca16d425e8c3881af1434195916281730f7c0258345007a0104022854306c232048878c9b09361b9c37286e3135a16d44d8408588fa11d401e8473099a0104042805907520d141ef8d0b0a0e0edc1f983f507e2012c37286e30dae151c29a87e30fb6210c5c986cb06860cac19484310126035c05c85b5166e02ec4ab40b98dce1b9454780b912a513366338c6500b21b943709144897b011402c85430a6a11de631855687bf42ec01e8041016236bc02583450dce1b942a3853d07be102429243df8082011401e80b11b5e0f7c23b804b076e0d142d386e70dca324c0e18399093f177c487449b8216346223bd0bb008202c401e808508ee070c2e1849a88ef011402080b1007a36bc1ef804b068a1b9c372836506c2177c571847717bd126e6d78c9b039a) (ReplayFast.packedGroup 6 0x182a5c7c3eb08920fb25c3c3c318392e0e20b908896f31f041f14b778a421b425b4c2930bea189a5b0c23704620112203c015080d2d7630f82d30c4d2be613e82c704fd26861f289a08dcb0cb40d086e515f11336032841115fa41dc2664b57877e0e025a4c5a30fd12d1e396875c968300348354b3f8aca2b5259bc69f0d360cf43a14b31854e2cb6146827896530d2c1758a2113992c8682c8b1722a52c6e2d18fe6962b159c1e0855b0b352bde0038088812f025c29f8537099d2a1686e87cc812f01740be817908322a1404b840b097215f46514ae5841e0612050c47d01412b661568b72950b2b6404b83e5151a2a1256ccaa900ba32b24e8c29315f1025e542817d02ee031c04b801f14562ba40bc841913a12a160be817908320292058c223016126a602b8051001e07ca4d3c5a317c524f60bb817b17062a0c07d89a68ee305dc0bd8b87150a03ec4d446ff8ab21dc2243c239220502862d48ad8812f05f40bb8aa90142088c04b80cb00ba3272052c05d00c23272050c92d0a8a14dc24580a10147159c87b40a1897224b4554817d02ee029424380a1003e031a050c5450a6e122c25c80a11622432402e8c691946327404c80a2890f05f40bd801b03ca2bda052c17d02f602945728a2b1622118c3e6905d209e0e241d5805703860694655805b19a902965728b1106a20d7c15785450a6e121c37f84630f9a4174827893d1ae632f469c80a5209524f60be817b071224f463a802d005e247a49ec17d15f632ac63d80a5005a24f2572c35106be0abc2a28537090e05f40bc8cad1b1a34946af847d053a2b9237fc5450a6e121c58a8d8d1a4a357c23e86ff03492c561a8835f055e05f458884630f9a4174399904f034a32ac6908c7b014a0e2449e802b02092c4623c847b1a712aa60be8179083124b62b285f915a902960be817702f205ec55440a1995a016c66d409782fa05dc05080a5012e24b2554c22700d22aa2515c17d02ee43a24bdc97b01fa28aa586d0ed03492c2e0be817b15ef004402749d180ba32ac6568cb10a8a0d7c0bb81790a920d8c63481f907aa072c1d889d095d305f40bb8021084e031a572c93d00d227a2571cc75038a346a56dc6650c412b3e3528c6095970d7c1b181fb003607ca564c3ad01a9246e18186ae8b1306fc2a285370ada15bc247409580220054634835106c60d7c1ac8017195202540e181c5159232aa04ac011002a31a464f8095021600546514095802200546348017000a16341af817d02ee0d8c0bd891b12f625b40f880370e1e1bb404a858919392b2600a835106c60d7c1ac8017195200142a28ac9039a32c42b4855b0b3a06fc156877116c92b2664f817b12f6042c65149d193a2047c51542e58bf60b9434d40bb889e02ea563c2cf058e06fa472c55103d6011410d88e4958b13142314ac389e2052a559c3cb003a0e92306c5990b3612cc169860d0bf219ca558c14f1d652aa649780fb123d2a9e02a804f094e11640254491858a128c088919701b11236248853109192a9604d832702bd2a8e1648253035607e254fc2c50cbd2a5e2628460904710044114a93895a12941d341c98aa60722547c4f109a12a3621383e894eb0e3415f8bfb09e610fa2f7c5ef1732455a539c251008929c62b6911e916b0fd41f048af8e1a00d2456c47b08bd2236288843290c713f48af4861858e00e242fc563033d216e65b880890ab006c007885505a20b2c456819e90af08741024855809e1bec62948518d721afc29784ef0daa1a82427c4f90d79213619f852102d1212627786bc908f03444238855005e2132053c8b50136225204fc0a7111a027c42540a79092213c05388569093026c04f88ae8aeb217c427885110922154431886110b6090c0b883030aea45a2529c205040e086c10c8a33846601121b4c21d06d128c622685e8944f1574273492594421b4a1b4c203040a0da44a6491389661932488c4f9124902ee12a80bb01c9236646c89130cfe2442512c90d024621fa478c67f0d16242a477c8f1144a22d42e888ee944b172c2e488ae94430cf4199820691e323c448985cd1171281625984af087d1a0e19a868293b7240c31888cc93af0cf448049cd8d3a26de35085f30d7d258600b856312c124961f989250d7926d64d083e89367143c02584a7094a10fa15fc2bf0a2e10fc252804a9343005c2b189a107d62fec256851109d6112c02549ad87d222161f683a507520d4e28783528b83177c2e0409f813e0274442495986d208e24a6c013043a324c4a68959034126ae2a684c316561bc24cfcb310d5d26060028961840a080c0ce81a112aa0c144b04959860a25624b2c20504062586197895984a601124abc4fb029525560d082cf03390d161a28aae92a7003c0f5819e929b08740098c93059e06822a3c0230a8d24e600781dd1271250632d88ca927f13cc0254939833a0c340cf493780460ea249ac21b04092496185820491cb0684471c305040922b62a881be9157112421848a59156238c45285b711c922ae45585b90b6a22b2455c8ab0b762442487c309010d240628e86d491cf232c317862d1189232e46589010c66245a464c8c9122618bc48748678136219241ac01b03c206e2406c56f17d1200608580368fb3130452947d18b2a07ea0d8c1b104061f14343825b00891f1610383070405)))) (q (q (ReplayFast.packedGroup 6 0x12843c442898bfa184c1ec84e90d5d06be0be89430496093c55a8149176505ae086817d02ee05b40bc83df035e048417a893102d6148c2948527093a125c25084a314fa2a045368a8905120d0411583f90a0e1e1c125824f145e164c54345078a8a05dc16082bd145e291430b844087f315141af8177108a20f4365862b0ce617f43098826868314dc1a8863f0da90a260bb817906320c7c5278641045505ae0bb81af024205f449882f507be0d7c0b6817906b20a24517802904960b041a0822b0fb62a1c36f84450a0e0c645278641151215dc2c8919901b603ac3918a4522821dcc331816b0bfa0fe22c8c2c1049600a40bb817906b20d8c033806b026e125408982210e82060c272816a8a0f0b04125802906921aac0a0863a86830f7c160817d02ee0484498824b00520bd40b6854906c61b6418f86ab069204dc0a080db088a20aa144c177035e04840be893107be04340b6817906b214fc14487d106820adc16282bd149e2a245228149150e1114320822b0d6218ac3228a810a0e1b2c42187e30b221b2630a86be8d6305dc0bc81210c8208ac0be8931088a0bd42a2816d0d622d942c88a8b0d3a17f46df86af10761b243f146418a6e0d4432086d48fa306bc090817702f21f4418d8319063e28ec527822b10332064494c53706a224a240cc1ab0a6e0d7c1ac853f06c60d4435e86bf0cc207cc36a864b103124a636a89630da51f460d7812102fa05dc498854906c61f44127882b8bda2a1a413c6af15151f460d7812102da0a2417a87990f261f42235c0ed08d51f460d782f5021a0b822c9c54906c6164c8ab47898056110c089863b826e036a144c1770dbe1b745438149151106be1ef835f02fa05dc0b6817906b214fc1b189c512520c7431d8a1d0d7e17f40d786150c26279450782f1057a03bc24e8c5b0d56274c0a48a19049e03541d6878902260a24013802b03061f4450146ab8052092c5648112835f14fc1ac81790c76287435e86bf0be617f40bb89c5063a05f449483df0a920d8c50d82c5094625ac8ab8a19049e11144f586ab05e60bc44ee89e50c36155c0d789d3005215dc331882705262e4c110806701b506be1af8363031607cc0d782068d5705e40be8929049e128c16286dd0bfa14dc0b683510f0e20ac35549eb82f218ec50e853f06b226de4db86bc92e317cc350496b8a7e0d6435e86bf0be61a84330c53706a21de436a463b82ee05e44e2831d07be0bdc31d8a1b058a128c33086a30bf61a7a4b1c5f70d3d1aae54f862b0da919860bc8177021a14dc2a4836306a236dc33086d104561aac2b9915712c51aae0bb8179138a143436d817d125205b43ed8a19049e11143c387a310561aac33147db8a920d8c2f646618db605e40be892902da152431587db0ae619844158787048e093c4ee8ba514311f6e0868db702f215241b1896a8c771a8c0bc83df021a15241b1863b0d3a36dc3ed896ba2ae36b44b1c5df14311f6e0868db702f205f44948177138a1f6c50c85b713ba257c64c802b0052280c2ca89d292bf257c1e9817d06b20d8c0bd805700a207bc577495f803233c40a78d3c8fb705e40be892902f605242c789d300ae00a464c463b8d46151429b835f06a218ec36886730be61a7a31dc6a302ee05e44e283df021a18ec32089eb01f61a7c69e410d8a6e0d4433c86d302191efe0be81771256093c531475582ee05e4532812313f10d6e0bb817906b51ace0bb817902f6257c091896a8cf7056c09b810e8b2304842748a8a87bf05dc0bc817b12e204844b142a38dba0b142518b330cc105262a483630b22455a086c53f06b219e435e817702f208ac0a48c0b13ea2edc274830314c21434195817b132a05f44a186d90a6e05b42a483630bda2ecc2e5824f088a17241ef8ba1054610b421880930cf61f6c3cf87a317262dfc06c810d02bd19ee24b84a117560e345cb42a38a7e0d6433c86bd0292302c2a483630bda2ecc2e4817d1286093c2e586c302ee29840bc89f5176e13a4181867b0a1a0cac0bd89950db205b41a88c0d0bfa1d5411c81a30d662ad40d58b6701f60adc3cc878b05451ace127802905821e1c3df883d0bbe1aca3aac17d128615241b185ed1766093c0bc89f5060605ec4ca817714c216340b6809315d208d43aa8a1f0bbe1fcc871904b1ace1de46b94c0d8a7e0d6433c86bd0292302c5d0817d128615241b185ed1766093c0bb8a6102f227d45db83030cf61434195817b132a1b642c6853702da30342198093046a1d5450f86a50fe630546b74a1f9b0e35ac50f80fd1a611d5607d82b70eaa057a606c427181a1a94672814f1a613036674814f1a6905260bb81790d1619fc0a44c0b82ee05e433e835b86b6299a603c17d02f20d641b18221180700540444bff8802005438383eb151a06a41bf4bfd973a1ec41c34a939526012a5fcc03d08c12fde19e82390ada1b525f9c25104412fbe278915e95632ac478d4bed89e212da19bc51f02ce0d2c1a6833706622fae14b82788deb1bd42304be9829e3b725f2cde91646382a5f1c2e304092f86287848897bf1d240974bd985a212c48874bd3846a06f25e6c1f503f60b243d44bc785a6185c33b4bc184b603a25dec06100052ebe236846f00952e760c08002963b019458e4b838b56018c5c14b99874e112c1d44b9582fe252c141854f0b66) (ReplayFast.packedGroup 6 0x111412786df02f6256c086854506be0d6429f86bf027a272c34f822b09b60bdc6db831f0bbe04fc6d684a30aca19cc4e440d7827205e401d806d025605f40bb812712421f6c4e38445049e1b7c0bd895b021a15141af83590a7e035c35f89cb09b60bdc09e822b0d3a0c7c6db85df1b5a04fc24b84a10946270c4df89c90ce6162c31e8556827f05dc0bd817912b615140b6879f0f4620fc15b82c50d9626ec4e4862b16c904f629f83590d7e24a206bc13902f200ec036812b02fa05dc09389210fb6271c222824f0dbe05ec4ad810d02da17f406b89cb09b60bdc357883b0fc6127424b84a31382270c4e48617068226e411582bd08e9035e1ac853f0d7a17cc06b861b0aad035e29f83590d7a04e40bc803b00da04ac0bb81270fb6271c4e6817902ee26e429f83590d7a17cc0be8921088a05ec4ad853702da0d4436a862b0aae183c30889c1139213640778d0d0bbe0a8a036c17d02ee15241b180d7125601b422285ed14c501b62a483630bda00ec0bb817901ae26f4036822b024a163453186f90b8901b601d86b300da1d5425182c5027a05dc0bc80d7137a049426e810d0b1a14dc0b683590a9214fc1b1835102721f8c414883b0bda1b54531862b0cbe17f435f835b0cba16bc83a4139897e00ea036c13d02ee035c01d8179027e01b409c84ff0a06297c1a0822a827b05dc06b817906b2152429f83630dbe1b6436d8a630456299c8ab86610d7d01b60bb80d702f226f401d86b3021a15141af849d092e128452e8a5f14ae0d04115813d0f7e01b40a186750cee2f1c3228613147e29241ad82fd01d60af419287e4828704f43df817714c60d0409f817d125614dc1ac85490a7e0d8c1a8817b0ae6165451480290582036c391877303aa075c0d181830b96172451b8a5b04720e34060842d040a27341f582211932020c027406d82ee05f44958179137a01b41b58a58827b15241b1813c827f05dc0be892b0a920d8c222844314c6295c09ec58f22ad04e601d817702f2035c4de84dd02fa24ac359816d0a920d8c3f187a10a5a20ec3bb90ff226e1c243a2813914c6455c0a4858f1452295c12582c10f1104e601d817702f2035c4de84dd02fa24ac359810d0a8a0d7c1ac853f0bba093c09c85fd0d7e19dc339835b0ae6159432e85b50b6e296424a813d14ba04fc51f82bd0f120dac52b413f82ee05f4495835f06b204fc03380db00520a5c0c58a28827f0d641b182210aba062c1b5859a827b05dc0be892b02f226f41ac836301da18140a18a3f00ce08840c1818b145200a416081d6827305dc0bc89bd06b214fc48d8a670d7e184c2358a5c81af04e429f8359136e05f40bc803b0246248c3ed89f7088a093c0bb813904561b6406b85050d6604340b6835b0d3a136c6db85b70bbe27646d6813d0eaa0b1425187a30fc61ab44148662827b05f40bc892312be3264015802913de16544e7413982f200ec091854906c604e42f689f6827300ec091817902a6277c06b817d12461414359853706b214fc1a886d50da604f431585f70eaa128c09f84db13f61afc2fe8139153e1924325881f13e6279c5bf81011549054e06b803b0a0a048c359853702f20d6429f836306a21b54369862b0bee04f43aa84a3027e136c4fd86bf0bfa04e454f864917ee192c40f89f30126279c5bf810102bd04fe01d86b309460b140be81790246248c22286df0a0a05b41ac853f0fc620a432f85fd0d7e1a7a09ec53706a21b540be81790246248c222824f0dbe1414359835f02da0d6429f83630c820d044f389f301f60adc69884970bbe2f3c33286bf1a6a2e8c1ad413982f20d6429f84db09b227ec4f8860f0d7d035e0be81790076048c49186b302ee0d0c195815502a20c9c191822b13be279c3ed864113ee1d542228491005220644e7403b82d615241b1828902f605ac4ca80d7176a128c16283df02f227d40be894302ee29841af816d06b214fc1b1824f088a00ec1ec86bd0d7e17cc0a9813f05f60bfc09c813d16862bc48cc861b004e00a455a818b108244740fd415382f626540be894302ee29840bc832b02aa05441938323045612445848b670cc2009c0148aa3156904fe0a98445049e1e8c1a4813b027e0504890815b029e043a0a9c24f02a500ee12784a3058a0c0c01d815382b2055c0a983490282448433d403b860613a4222824f09460b143d1852d02aa0544384815b026e00ea06bc3df02d605ec4ca817913ea05f44a1817714c204342a2835f02da0d6429f8507035e0b0415b82bd156a2d9c5a181490c822ecc11584450a1a0fe435f867308820f643158b9709d2128406b43f982f626540bc89f502ee29840b685fd0c2e18545d483d909c612744cf43df82d615241b186df051317b45d941af82d6148c28381af02f626540bc89f502fa250c0bb8a61021a15141af816d06b214fc1b183490f3603540a0912107be46443b98b9707f22ad4014875117520a2435f867707b215cc2c784e90cba075c5d98183088a16dc06d8af100ce08821fcc16b0a46141c0d7817d128604340a483f9088a2eca291c17714c205e41958323045619045b3450782f205ac4fa817714c20d6429f82fb06062d0c36483d887f305ec4ca817913ea05f44a1817714c215140b683490f3644848c883df172e11041448ba909c6127407687a302a6043a1efd1210282)) (q (ReplayFast.packedGroup 6 0x177c573863f0b4642bc1118bbf2166118c062880308ca11cc23e80dd0ba60df47a783d50d82244a4dec46907d612e423087cb0e564254324c007050619224dcc469050605fc2cc85a30e5a26e41ec46ef8dde23da4ddc55122a62c9c11181c3038e07340de8e168ddf154c2ad8707066e102c0bf8009000e26ec20086ef07d63c8c79284b9169218fc2d1870d044642cc0628465019e03741be89bd1bcd26ee2a9855b0e0e0cdc205817f0012001c4dd84010dde0fac7cf8fa509722d2431f85a30e1a088c85980c508ca033c06e837d1bfe26f61d581cd006926ee003828308d210041f584b908c21f2c39590950c9126e683a89b7824a03e24cfc47b150a22b24cac2ed220608dc10281670102031a4c4c66305da440c2948b60930b0374848895b92b6031a47bc55f11ed258e28a895b8676059a47bc5530aa2256c7df8f2d08d2156c7dd87070802108419b8fbd07d617a425c85a30bbe0f640c088f71f561c842f0852d06e2097c5e6495b8aa21bbc7ba8f1b08023dcc1f585a309720f640c08f6b126311fc13787a88ddf11ec383840108161bbc1f546978abe256c0bf89310d2e3be475b8ef308d2130c4b18ef68d2f24c44ad855b02fe1a5c4c489851d923b3c75884c307b1261623d89849313154c343866305da440c415823304f20ab44b5c85116e51a5e0bf86971d9a3b2476789691d611a5e23d817f12d62614343869705da440c102822304121c6c7818ee71296439c62a49858fe620dc3848f0308d23ae24b5cf0b1dfe3aec784896988d2130c4b1c5a72165257e26187090faa11724adc9311dae3b64761894d88f6250e2618411219124de23d83888dc711ec3714931800e1c1c200846b111a0faa495c115023212d40294929843e2f8a27dc087011613ec8af492389122f8428b83ec924301148ac891b8a8a1222480c4730a0923960e381c51bbd238e1fe804b083e0fa242ac3ed07d2143c27684d0908b10941fe484385a619da41fc43307d120f60bc817d010d1fbe187830d0fde0d5c187830d01ce021a41dc3e90a22134241cc2ad037520ae2a8800904d22b1c102830d052d20a618688e2904f1a94348482586ce0e1a40fc7b10711206624284308eab169c3aa46e38b461b8a3f7c08f08aa021a201c32d00890ff61fe8402896f12dc045416d865a1fba093c81902da26e40938a4482db04ac0b6481993c22d0c0918a3e8fdf0cbc40647e58616218a3f1c4811dc114d61f68b8f0a691f6e2d58efe8faf006c0df47d1967a28f407e89848f7f1efc52180fb13111efe08080ff12d11e862d1854e8f3f0cf436947978b56153a3c4c4c307c11e1e0f280548ecf0ab4329475580ca41d23a8c17f0fe61d840e28b010d5e1ed23a2c5a30b523c523a0c479106d1cc62d585a31e011c9e3af81868e471964304472189d613cc1f5471b8e121f54408470980ca000a34bc6971d711bbe25c90c88dcb43ac3e986ca8dc7425c2a790af21d61b2e1c586c988162b42359c2ed04f900f601e845c8d63071458081a50d5f08243f743cb803a0f2c1d346ad8986019483e46ab80ca209234bc5a71d791a565ce87f28d0f1a1c2d685a51e011a1e78385a71e2919ee26085ad2165198e10f871a8807100c025466186a60fb232fc4ab0741197629884d08c9303e44a581350fad191600788e48c7f168c59041b182fa06c231dc5a91071186600b8bb88c2b019453b43f985920fe20eac17503a918362aa860c8c27018c54e461182ea1e5a1ccc5a3073117560ee88548b6b158437245af8ac629d22d0c32f1299166e1de86ee8b3305fc573459582fe1be22c9c4a10c3111ae224846a8a87016c2a1459184661a1a24fcbc1093d163e371880c8b1708bc2f14447801a111a09ec565027904e62b281388a5b007c5e941f78ac22da20fac1f706ba07d20e4c007039114a62fa8b308a4f0b2c08c44bd8bea12f2291c33d0da9141e00e872089d313a432e422b866608aa282c56f126d140e2b38ab289ff0cfc5bb44f58ade32921f8c45b07e10e5616c839487e713e41f944e38ac62fea26ec4fd0e4d136e1f783e889af2e7c23c8aac83b306fc0e081db03b228ca26ac2e3051e09e225fc2d50231127622780e4892b0c54248c4f50d7911d62b7855688d714ec2a0844b06fe0df42af847088830b8c5b043f9866a0aba1efc4d70a5e13521ecc46921650d6e58b8766869317d4312434389de1aea1a0c30b0d2a1aea181cef508223bfa151c55107f60dfc144c44b07d108ae34b81d78a261b4a0abc5df1a6104461278445022214b438480d88223053c0ab8bf502210756125802905821bf427281d6835f426439586e882db04844f2416b8fbe182a0acc56d0aad055634f869d0bee24020a9c22301950526205908882870d441b190ac827f111406c413d8ab219942cb41398ab219942cc410d9006175206bc73107c101b62d28ace807705dc0bc803b00da04ac09387db138e05ec4ad853706a2035c09e810d0daa19243bc864b138626ec07f8d310bbe34b2086c13d0bfa035c09c8179007601b4095817d02ee049c49087db138e111412786df02f6256c086858d02da0d6429f822b139a0c7c35e8db71396177c26d82f70d5e36b441d883d0ad2159c3f187871af2364424b84a105820adc2d0413d81ae155409c8179007601b4095817d02ee049c49087db138e) (q (ReplayFast.packedGroup 6 0x1cd44568467022528de2ad855f14ae169c51b8a5782fe01041c2902b1ea211a450c81af0faa182474d4a4f838e2dd2304cbbd0c11292657a85d2901f104c57a880e946f05fc51b435b8bbe0d6a51bc47b146d291650c87d313bd290e2b18fc6946f153c87587d30ba6118c1ed90749467157c7d24a2f8abe3bb24f7c55f0ab640f2233c46717e91f0e3e185ea921f243c27d49e19fe227c478049dda0ca24da4ecd0290ab240c24e6ceb9038e27c479e49c7a1d624da4e2c5631cf1256e2af8fd6907f256c06446ef8a3e059a1bac5630abe3dd2020c9dd00821bbc49183850ac6157c78d8f75026e01743ce8469138a157c2b1818110ee28dc390847106ea024c2a08531107d27167b985530006271c3ea8f7908c2440c17689bd0972290a491c5631cc11e862af8e6c8ddf01044ee855f0dde01740bf87a113c202e479247a182fe02e47d246ef8abe05fc7368e6b1ca60a0c4ef84690dde1cbc4f740418ab6158c02046e3826e11a443b40418abe1e8437189c508f6273451789d9101206042a6847b13ba0e143ce8041026e11a443c8877094a248a020c551001228cc7958f311e66053c0838299083a01040e04a2f8abe1e844ee86e308f627142b18a2983023cd47d9879d145e04dc4f8814f10f214f443946e393ba28a42b189dd1caa39e4234899f0dc6060420e8a1e9453158c73d49e188d206ba3d0c17f138a27642af847b13ba29140bf89dd13ce1e8474389e114511e860bf87a093bf20543af89de948b20543af8e5d1d4a277c75149c588f601744e24a4397e60c5434f41af80ba05fc14181ae947f01740014a3d841e252a51dc937218a22b23cec14506130c243ce47238fbe1c8a51bcf6b13e23b0a519cf2b13e23aca517cedf13e23eca514c9f11c95287e72089f11ce11c6e2b1871a943b158c76d4a1b8ac63f4250cc4691159283e02e86f8940712e41ba83ea93f70ab40df49f9895a12c422349f78ed6412a4fac1a5015227ce0e180cf00a51e9625c87a50c1527c600486e693df03e409286f893bb158c20083eb0e0e0e143468511000e27724f5cbbd0fe5279e0e3875f0ed627960c286af18a927865de89ba93bf11a45ca49dd81261c224ecc47b21d61f4c36485d293a72bec4e7cab91625273639a87330f5a1f3436549cb8abe156c7ae40dd81ba013a4e3c4c50b4a42ca089c103020e0adc08949c5800626ee3d887d50d9526ae23d90c7126d25a608480f6926310742be4913883a0e1a412c1c7164d1b9e2de8551046a1ea429686e708fd1fe62d185a91fb51c9e2d18f408e37156c7e7470988d610ca377c46121660edc3e585b3197d191e00480070c8d1a5e23583eb099610ca346c6970c12157c19b4371839a16543934337866e0dc42ad868d02fe1bbc38d87090eaa3d32384c7091f1e3e2c2618469039a11843d3ca2318991c26085817f000e130c03289c90e1216543749019203e1f043af870d039a169c1f08a9900620fbc489471b82fe388c6f589691c411bbe7a48e1d1f12404480686ad82160a0c23481cd01ee2d1c626468d8aa23ee47df8f2d08d21bd40c089311f550dc64dd83708c131a5c19b882506e2157c4d5817f023e16c4304806500063c942d387f28c13047c304855b02fe01944e486f91f3e3e943af87f9039a0ec454c85a70b0216e4356460982fe27246ff45b182fe0b6e23d871a823f05fc08f8df91f323c8414184690ab63e540e68c4d0ebe1cbc3e986f901f20494230411f82fe047c6f6855b1ea23d4c0e683b1126e1e9c82e90950fba2efc54c85b10b01047e08f89c70ab640ac1d886ef167224da08fc47b02fe38b4642828308d21a3445681090f9a1f2c3ea87330e5642543ef800301f231344a58609023e070c1048659020e0814101829904d20b6c22049ab938a272c4a68f751e3611a437a84111355272e7978f6f1f9211ec085846908be1f343e587d50e661cac08180f5029a047c4a48b9d1f5927166fa8e0708f62f943e6905d15f90dc647b852f0a620dc41b689bf81ba002400389be938708244dec2ed040926ee19b89c2904b157c4dd817f08160cdc4e1855b139626f44128f21138a3c92412c17f104a27244e28fa48deb130c03286f4904b3e547cc81cd0762209462649bd937a27340bf8f531ea207341d88398939b271c4e689bd205527363778b390ba5272e0bf89cb1bfa37fc6f389691bf1272e4e589bd1bd9272e4e589bd88f626f24e5ce2d08d2267a4e4c4c300ca11a437a49c782161a324e2c5a700ca2cea346c469050622b434680f69377157c4dd49bd898643224ddc40b066e001c4e189c508d6156c205842d137614c428b851106ea0db408b89bd1ee23dbc7ba8f1b076211a42618bca937b11ec2e987ad215e271c1d889990216204479749bb88d626f4216853108e226ea4e3c8111f8927166fa8e071c1211ec2d38b1c9387002406e800708d626f421683710a620db44dfc447097f12fc02949bd8a5e14ec216435b8bae0d6c62a49bb87aa0df24c2c2ad0f510cde2af833691ef00244c246ef8762073440045d388f60e2a19bc8f70aa61bbc2ad8707066e174a489c209019e022a2e9c40107d612e43838421081605fc00480070ba6406480f8b490c7e168c3ee8223177e42cc062880308ca03744dd83ab06f9174e1f584b902fe002400385530aa226f478f8f4b1e9a) (ReplayFast.packedGroup 6 0x2f8619a825700892f6e044844f016a0d925e9c4a50a6929be1d88a6e979b13ac252850f00952f2e5c7916f07d92f2616382cd0c412f1e28b8430927f0e041bf84a5127d2e56200837e966713143c446458ed64292054c14f0151142e2b3856b1fa506de0f38644836306dc0d840918a1602422e1c01b0b850f9e22583e6943f155450f473d83021cf21fcc1b507f118362a9860c8c23092c30843c78ace0f1a3c3c01b0f0d17561ae85d495b7156456d49d98ab22cca40ac02113b10f262b583c8888f006422348138022204a1e5c567079504460ba81108cbf20545ca44b5896a197a5e1c05d1c892ee639680f4930b15b44c24759838e1d62514c01314511b9e00f86e68faf168c81845bd804616f20f2c56903ca1f5a5dbc733176b1f342314bb383de003c0cf477f884e21543bf4bab8d4a3baa3bfc4270efd1c6e010871a95b717c456d4acda2a62b341c34ba7830205fc7b54a7b974e28340908a7a968f2d1c84c4ba98b463f1a5d1c40b18812a9682e904f070e2a940d24b758d82194249cc5a31ec5170e49c85c303ba313c10c8b749743168c8074b978b463d4a5c9c23522052e2e2d1902096f3168c7a64b7788a62d0a5bac59100892da61d5893696cf16745a1c2610bd92cf623c845e94eb168c53a4b3b86d23ed2599c5f10cca187a413c5a5104d05662f881588eeb17e43ba4b31898a130c80a4b2b8b52168c7b24b218b522c262d1902295eb11e42088b1c887b104421e4af1898a3e72266c47b09992bbe23c8ac4959f11f414e8181159d2b4640e8638959f04a43b5881d153a153a094c1290df11d5623e8754959306040bf8fb0958312f41fc89d0956b0aac25e46f189861bc23aac29d0ea92ace861845e955b130c3ea87c117161bc2552c1c317b52a7654e8afa825311f439b87d302512a7e2d4903a953b173c31c4a8f8b522f0a228c5a908a11d5626087530eaa118a544c10b020905262a787d31022130c0328148950f16a48024a858b52383a53ec5a91f9929de0a7813294eb16ac2d4903481af130c59580d6829311cc0a483a894db130c7fb4a678b5216ac7ce4a658ad6447a4e4d0e30ec22722531c5190da5297e61781fe81bb002400380dc825304a4589466d80c2053c52f90d2878f0f1c33685968f1301840a7878921a50da66b983691d15298644788d30256048447a8a8f10ed297e39a810688a3425c0c4875287cf14ec299845109a20f9a52ec5f10cca1892330cae9084e19845464a5b843a068252cc4c707c1125631284950c41295e0a78a498d86226a522cac7008928de563803886c315bc0a7836094670ccc36a4a2986d2087441e45bd8b7a08d42c749eb830227aa50fc00904e6072410d81d893e717ac10c82570405277e0bf81c713bd27c684a8a9893cb168c114915293c3168c8a9435b8b460d6a07bc10b01ed0d8600481bf037a0a641b049dfa0c6308a215c42b0846012a4ecc48508560ea219bcef9066e3a524e6c0cf026a02224e4c1c713c9176636085d88eaf16a43ab49c580ba391a491c9bd1246440a4cfc9bd22063bfc491c209044631220d3c76b034d2116049814f108a223a471c14f111d22d60c0817f1f5522162a880090e350ebe2a880091a120eba42dc229101d211628f8164905f1a8c560480f8b46203a241c48309961324471480f90b6454a3d0c17f13d51e263a5813286c3088c1b047558fa62072241c3ed108a0faa1e4c48307920e9a38dc42715d226b2304c47d106d16c61f6846707d104a6094846287c7154400483e288cf0f942a383530a09103e24183a687c71c8454943af9d762a3421388848083158c02041918216072c01b4103898601942088a4881af01943c440418082040c06b8f728083040c06b8041070a0024003847b0e36256c5218065098615f44d5881108260eac1d887cf0f961a3470487170e921cac4e28f3308d204dc09880f505ba042402880cf032201ca081c0d7020628cc792817f008227247cb41038b6205fc06b804102063d4c1d78a190faa1f4c5de89e713c10ebe2af90308207010406b817f070a27647a98469143206bc3ea86091d39035e02083850206035c78d8f6f0986169c03283af07c60f8420983f50d1a248a1d7c7bd215e0dd416dc46908c1035e1d780650b4e040c1c2847b0986203c34680d705b6118c1ec87cf03021eec45a8a1e85b7040c1d783850b4e130c23d8065101e1a342af8e7b14520b6a06bc4c300ca169c72a83f501ad0ebe0818041070a0ebc02e80610d1a39d21d7c04102063cbc2af8fc914321f54234899f173a3eb44f8811f883a3b62029c5eb08ae098c13080528207040c0bf8385075e103c2d380650986047c34683d90f42106e1fa906f17920f82207c3af0abe040c0bf8041070a3e64141846913be1cbc61090990d1a399a1d7c10302fe01043aa8f20823f01942098bbd16f1040e0bf847b0206169c4174103946e157c0208385075e040c3468a4502fe010400480071e063a7c08f805d041e04dc4ee86f90dd20eac3af8715030a27cc039410388f605fc0308c21029e2ef44ee90d30dda1f541d583b10e6a436456281030212277c00480071c5a40e402880cf220a02a21d7c55f00823d546828d03146e05fc1c283af0d1a396c02e820f0df21d7c4e68184875f11ec030814f177a419c4ee90d30faa106c20783af0762)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72402282cd12121b7403e8893063a03520e4c2e312690546171821b09aa072413b40db8b1a09e450f827681ab224c0b7809b066a0164023806f0b1a0114158828b059a0b2445e89090422242c06a82ed03fa066c2b086b881ab224c46b8857024221ec27e814a80fb0cd40b14059849e05fc03e8ec300fa05fc4498cd103023b546668059008e026c037858d02a2036c02282b1054a231c07d886d05b20b4416a8909117a227c06a82f105f2235c0fe88a881ab05fc0c086fd0f360354272912f0f1e0744143865b054108460bf82fd0c02179c3cd40db91260b8c46b8121061221ea03ec05900de163406d807d054a0114414806f00b2163406d807d054a011404d81ab113e0ab402388bd0576058c17188d705de05fc449816f063a08443cd879502420b8443d8679062e1b3c478890c8423053c68e407d80b2011c04d806f0b1a05fc463824f11260c8c03e82e303fa011445482b102ea1e443c684e50ef644bc12588bd05f208441428067026e0bca125c2b1064605fc0c082d105a60b3c4368909113e03ec36e81cf03a20b04013857710ba1ca4483407d81b6093c44988c700b2011c037858d02fe092c00482c3008a01f40df85550ade15b413c848d05a623f448481010c623dda161c8c70586243418784f7905209e2187c5f90bf61b3a161c2ef11260c8c0b781810db20b0c45e82b301aa1e3c0a7829e8587235c16188928497235c463858d04fe09dc2aa85f90bf61b3c486824b008a0b0e187812110f5093e02c8162849705fc16882d3158e21b4484801b0c5e38347bb810b1e6d0926414827683a705fc0c082a71ed611f47da415f89fa1aea02cc09b02fe060419d823311263b540a78f6a808f026c037817f0302011c42e824f120e01640af833b0466224c76a809d165e23b20afc04710ba092c44f809b048e22a40fe805900fa235c037858d008a0c4c43d816302b70484449407d82fe0d341aa82d5059e21b445e816311262ac407580ef10f623d427b915e80b3026c023885d0496227c0378059069a076c11c4059808e217412388a90496227c0c5821b013607f446b824f120e01bc2c68181008a2f84529833b067a09e44498bf1165e24342fd853b11da1af404e88f11de1011e04d806f0b1a06040af890704920934454889f00b2086c0c5821d117a0394070853b0a66011c0f581dd10da0594022814b11260cd443d88c701d603ec78e4059813607f4037858d02fe036c0d5823300b222f413c85f502c6224c558807d008e0784436804501d60c4c43d407d81c2039c03e853b0a8221ec23880f111e9036e0bf81811daa026c7b5814f11260cec0b1409b9166026c1218241120e057c42e409b9166074c037858d02fe06040ad885d0586224c04d822d0f021dcc3c780db05c60ba402282b102ea231c16482cb113e21b401481ce82eb0ac40c0829f0542040407d862b11fa21b416c89090c5e243428c8a3281b722cc0c081d302b621741618893013608b4340817500de440c2c688d7024221ec3be84dd12161b6c17b87990562036c022477d8626080206dc8b303a60b0c449818102b6217404d822d11ae048443d868102ea440c06d88c711ae137448586db05ee1e6415c82b7088724241ca886c81b7235c459815b10ba0b0c449809b2206060419c82a9121a3bc409080db11e10b0e886820683a70ca4193890d109a224a0afc06f02bd056e03791031166056c483815f88b617b20adc5cb0b9a24344768a210f6d036e26e887a80df01bc42e8263120e036c459834f0b96173448688ed22061eda037c0db11660d5c11d818103a6227c12c82611152241c0af889301360c9c11687850282056c033806b00de21ec4ab88e083a70d3c0e98169109a2fd448641d386ba14340e180db116608ec0bf81811126026c193822d0f0a1e040a087730efa3b546eb80d903a6073c60484430ae60b0c2b688df129e2422286c0290a1a21b23bec0db1166060411d889301360c9c116868102ea0d5c10c88a90b16335c5bf88c7056a1df43cc4b7f9152036c45981810476224c04d8327045a1a040ba8cd716fe099445e82f918170aec3cc4b7f81b607fa0afc0db11660d3c4268169121a147c2e888ec81b70d3c12880db02be24344de86d290c73ed43618fb685e7051443d415f869e036c128825510ba094c44f8257120e1b7c0b48893065622a40af8b7f10da03ec30888c705f20bcc43188bc96ff094412a885d04a6227c12b89070dbe05d4454835d06ae08ec3be850d0eda0b0c1ca89088edb05fc0c0876c8a1b009c016911111bd057e286832b10ba05d44548357047605fc0c0877d181622f415d87990dfa2dfc272877b02be073c068821098170d5c454823b10ba0cac160886d0efa0d74605887b22be051429c84fb001a443a605c32b02ea05fc0358211227a1e6c15a8121118e218e13288d68efb0c0417f876f9216218c43d42c182fe060401482c10c22073c17c82f30ede22f446b878b04ca0a7c46340db8a6214bc12a885d04ae241c2228253113e0944117835d06ae036c8af885d02fe06044188087001a302c70140db8a6214bc454889f06ba0d5c11d817f029621ec03582ff04221df40a080db004e302e014910f10d92fee1ab915e97eb147c47685d11166095c2e4890697cb21ac46280fb112116d600480050bea0a4c13d85b504f9) (ReplayFast.packedGroup 6 0x5fc0c08b3b1f0a3d147f5813708f621e208ac20712c6011a04dc4d100fb13b41f4406f8472094410240598d8622e4433889a808f01f4103804700de01f449a80590b1a08d411b8b6105160b341648909040a217c45e88d70302001c60c852b0bea0c3c35c890d121623c4300900880fb01bc02c8047013601f206cc58b0089026e17482e30b1a0a9c04d40b7818a1bbc064407d85d20b8c03780470b1a01f404dcb610bc6011203ec2ed00fa22cc04d8329064e05c204dc0590592227c03e88b3047e0b2c4368173059a242436e82b104ca22f417680470126060411682110d02242c3cc84dd05f621ea03ec059059a2424165886d09460b2444f82b104ca22f417682e300de07f445483730332066c009856113e6051435c890710f6242c06c85770c021fda037c059008e16340bf818100de01f417482ed013611040a882a71f69026e02c807d04ca22f417482e3008e024c2c6809b054e011405b820281b316dc2dc890b109e238205bc23b0b1a05fc0c086a904b6097444f885d120e0aec2868445039e03640a08776813701f417682e900de05fc0c081511f6901f6037805902fe060403e833506720aac88180b680fb011c0378059013608c403e82c903e624b4157407d830201bc0bf80471e562e9c04d80590b1a227c08a807d16c20a9c16581d310da23f4085848d0a0e380a03ec06f02fe0604189807c822b057c45e82bb02fe01bc0c08f2b174e235c1788d451a82016445489bd048a3edc0a882df1f6a1db4153802702160454436415f813601642c682c7027f00e4102409b91ae011c0bf818100de35146a0805901261634459910303fe0c6c0a88fb5054e026c44f823f045a1e14340814102be22f4186804504b6097442e89070a1a04fa0afc2f11815026e02c806f030205fc88181511f6a0a9c0ff858d04b20114795877d00fb087c43d81371ce101be0238235040e016415482a50b1a0b8c0228047130a08d488186cf121a22cc2e885cb11da241c13186ef0bc10166023858d02fe231c02c807d220601bc4c2880d01c2081c10182e90d52123436782d511fa2434436863301fe3dda037c07d220601640bf818100de17e41038fb505d20542037c05900de01f4881827905d2026c0a8c62b030205fc7db86cf0e49026e463807d11660c8403788bd05660164023809302fe06047da82a10bf21e443c1822d0476090c120890710ba116c59f915680fb231c03788bd05660164023817f030208d411b82311a8235140a882791ed60b74176807d03fa3edc45482f901423ed41508b3f0f163ebc3cc85e5048e241c04d885c82a305fc0c085f90bf60c3c05bcfb50e4a3eda037c059118e011c0bf818102a208d46a08d4500de235c18c815f059e02dc44f415f82a2011c2c6815b90522d8205bc17f0302011c11a8d4505020b44146886d1f663cac23483b708c20bdc3e586110e56217407c80b702b501be023858d05c60bb403e844103fa0ac4168828d059e22a4436889f00de09143c5879906020bfc485815f10f505d6174820682a301640238151059e163410382e90d89054646388b30642024c0bf8181113e08fc15a822d0f021dcc3c781cf053e03840ba82d102a105d6013817f030204540a8cf2b021621b2070c01f037101664638047012616340bf818100b20a3c145829316c222cc881832101c208b43c087730f1e054444f82b5039e074414f82a1004e15cc31581150ce221b448480fb050d05c6142889282a3011c2c6828f05162d840c5820281c308fc11e889f031622a202cc8c7008e024c2c6815100b20ba403e817110da05d43c080e111662d840fe82d5049503862c68181045a038411d804482eb05c443688c700b201f417688bd056606043c782a10c56098416c817512120a1e449862f050b13fc486426180b205c443682e902a2163402282190496079c08a4171918e016403e82e9117a0acc0a88047012616340c0817302e22d8402288b30476086411688a904961a0417c82610f321b7c4834171918e016403e88bd0566011c049817f00de1e443c68783225e038445981fd1152092c17c82d7050a0a1c48480eb0c0221ec3f2890a81c30d740c0822d047e090c120889f120e21740f6809b88b6455a03ec2ed05d20c94191890d11261484369406f85d206040ba829f112603fc0b3851b11f901660a888bd118e011c2c6818104f209dc06d85530bf2001c1038857033e2d8411b814505aa0b5c187887b10da242448680eb0c5e3d12023c05900fa011c1478150808f01f44638059008e026c037858d0302038446b831902e20a2c022833b067a224c486816f0db20ae443682b701f60b0414f42b98db205bc46388d7063206041ca8909057218bc15082c18f161e6409082f70edd093e2fc827e82e301f446380e111ae0c6402c84bd008e05fc45e8279056617ec42b86b9028a242c43d86db02e244ac10880eb0885038603e8059013601bc2c682e903fa0114145824b03b60b54436806f0b1a0ba4022805900fa026c0fe828b049607ac45e88a90302158c2d080e110ba051443d806b01d6395a125c19b0332154c06ac00704f501f602c809b00de16340c0833503920114152828b059a0b2c16488bd121221b444f807d11ae0bb40fe819b03321584009800f0d720384485885d0c0200a470b407d80de026c19a858d00b2)) (q (ReplayFast.packedGroup 6 0xfc208ac46914c103be48189050cfe235206ec15b0cf2011c103811501ba04fc0bf818101de3b547b5814f040a094411c834b067a2124120415b808e081c08a80dd027e05fc0c080ef02b63eda121c0391379056e0c08047040e045406e813f01de05fc1218fb31ed617ec76a822302b60d2c19a833d04fe09e434d80070c3618740a789bd0dc22fcc1c184011f59090e0238207022a037409f85fb0bfa056c0afc34b069a0cd45f5415b840e0374077806e824305fc48c88cd10de245407d824281df081c119822f0b1a057c02282a50496011c08a80dd027e05fc077827f0bf60c3c0eb815b06860904558824d039e2fbc09040ef840e08cc117858d02be0114152824b008e045406e813f02fe0024123867903ae0d0c0778ac70fda15b43a182411562093409081cf88d2073a077c2a5049605fc13c8555061e06fc12082d705aa2ac4126823b118221bc07788f8849b3b7c0a78f74849717d459642478012081c119822f0b1a057c02282a5008e045406e813f02b617ec13c8ac70ada1d0c5b742438c5e3dda116c889113621cc440886910960c7c36c82f50c21057e1038233008e045406e813f02be0f74116815b0bf613da0adc17f1dc63f7c7bc81d702b63ce2116c3dd105209e42fc830f0459057e414815e8243048443e42418de622220afc2070466011c156874302be0b9411fc31517c5057e1038233008e0ab43a18299022a037409f817f02be09f42fa822d1dc63f847bc814f08fa2edc083422d845a05fc11f86a51dbe3dd452b8fdc847f05fc7b98fd917d22922116c20506260c5443e88990243048446d415f840e08cc02382ad0e8606d40d58355045e045406e813f04e6155c102804106260c5411f855f03ae08f40af81d715aa17ac116423f82fe00047718fe11ef23f0c1b0847d176908b60bf88d9047608b211ec17f113221f447c88c101e303c4558423b8422073a116cfd70bbe286a108c6050bfe22fa0ebc4eb0cba11c20e7c8d30cfe23ea0afc55b0ce104fe2c6813f046608bc06d81c90089036e14582a501b504fe0af813f000e24d442481cf0bea0a4c2b084bd158218843218556839f24d41ef88571586081410c858d1092001c0c081cf08ca10fc4d0856322aa1bec26885130332075c44488990cfe3d1c234900883af06040e881d711a2214c43a809d1d6a04dc72141d78cfe048443e41d183023bc40a78f86839f24d41ef8857040a08642c68849000e06044d089b507f603942b1915509a214c4289847111f6223c46988f911d2216433f809d1de104fe0af813f04ee09f42a987f502e104fe2c68181051e0a2c149813f04fe154c2fc8857158608140ca818b00720cf41ef89a1136a455442a83fb09a22fc4298860d08e219cc0e781d108d23d144a08f3e83a3060480390091ff61b0c38e88c8839f223c43b812111a504fe145858d027d057e2c685fb02be14ac13f828b027f0cd409f415f8bf6163449a89bd0432057c145829316de0cf4022415f800e17ec2c68279066a0114164885e82b711a447140dd822a081c023858d046a056c0e781d101ba24d45b0815f0bf6074e0eb827882bf24d4360800707be215c5618563033e0b2416b82790aaa17e43bf848d11ce050206ec1d10d82073c1038231046a16340bf818101ba057c7db82050bf22cfc13c8faf054e2d8418a8ac90bd6177c46c40dd8302011c103811502b608d40bf8f2b174e074436081cf0012001c2c680010bf626f434d827904120c5414c8b6105960b240e984630f9a1f3c3998717020a042c701804f01ba033c11641d1839e011c103811502b6002411b823502fe06040e885fb137a09e40eb8ba71e560844231846103a611ec23482af1f563ecc2b5870a8423082411a82230b1a05fc00081810a9a1f343e78803102e1c5c2ed840b018e033c1088b61043e08b65b68e7084230a640bf8181054e074c31c8fb483af17ec0038237046a163449a8b6104220a9c4b541d1839e011c103811502b608dc11a81d1126a215c56181d70333226c0cc88dc842314a456041d1800e05fc0c08ba71e563edc0e88fb30bea157c13c915509a214c4289850f0a4e226c43880fd120907460bf81810a9a11a423087cf21f2084434741cf840e08dc11a858d02fe060414081d11e56073c7db820500720a347d98469076e08463528fb0839f073c0c08047040e04540ad823502fe07447958ba704da0a0411b82230b1a15344de8039051a3ecc2348461076e1f343e586a310061cac34d85db213203dc289840b1ce223dc70141cf8302081c0e8823502fe011c08a815b1e56099c1368281000e08dc2c686c1039e26f434d80390d460a347d98469076d073e360858d02be081401c82d30ca2193c287855102e74554268415b846a16340b981d10422073c0af85f904fe0b1c0ad4211846e16342fd89bd10c209fa0e7c23703ae073a0e8c58d126a0a2c5b041cf913608d42c6817f030220a45b082c705a2233c43880fb1ed50666090887e82e708dc13e830f0bea154c8a3852b04ee08d40bf81810fea0abc1aa82b1059a0b2c1a181731136246446e88c31146245c438816f063a1b6c17b82110c0218441268fb32012219446c885712a60fc20b9c27d0aa6451c295815f02e3005c0cf415f82fe06044314151891a06040a086c31f0e3d1c804847d028b11a453d4141891a) (q (ReplayFast.packedGroup 6 0x1ea40b485f90da2011c24584a90233131405dc17f1fc23de4771814f017503be05380db000212e41f6851701aa17e436885f50aaa16341f580a1171e011c0bf8207040a11fc11787eb07e605a4219848b004612a4255800b0106039451b82770fea08b411e824d0422298206dc2e90d8d035600084b907da145c05380ef01b60b4c16380d50f6e411c24540db814e03bc06d858d000212e41f68517008a08bc2c7820704ca035424440ef81b6163413d82a5055a1234022822f0b1d036e171882904f90356254858d000212e41f680a704f609fc41482e90f6e411c246858f0ade008c1178a448177221c44b862f1135029e023800102fe06042628fb6808f011c14580bb014e17d45b882d7059a03545be40a7848e011c06c80ef014e02ec1458355069a000425c858d030208740a58563027e0b5c16480dd07da0fac1fd82bf02320dac06d81fd04f209dc2aa85f900120e9c4eb84710a6205040b388cb024e18044ed41198302131474686e31e8d036e023828b0ac6254c10e835d000212e40c080d9027e0b2406e83eb07f603a4077858d07da0afc0f68b8905ae0d540a580bb069a0dac2ba80db001211c42988167018a13147468e1b01a23bc206dc1810002011c06c828b027e0b2406e820709720fac1fd80ef0b1a0fb415f81ed05ae029c13d85f908e214c451984c5201625047ff40d981b2036a077c0010972060406e83ff07d502ee02383550d72011c14583550bea1af40778aab054a0352023c58d008e02ec17182e9008a162c35e80ef800212e40c084f907d6037205dc047023a24d435c404782e2011c2c68a52808f05c402380ef0a6214bc00084b90b1a060406e83ed07d608141038bcb126a215c28f8429084a02ec3f582190ac6011419a8199023211c40958279031608b40e8868b0cfa236a095c5f902a1011e2c6811d05c60ba4023411d840e158414985f50b1a0474095827d126a001c0228219034104ae08e858d05c607f40228253013d04761748335097903be00084b90b1a06041238219043a086c02282e902ea2d845f38233066a0cf406e83ed07d62e3c2198b2f093a1fac08e8195032e062c0778557073a24ac1168123025621d2077c0010972060406e83ed014e09b42fc860d00161954338839b003a10fc5ec813302e6232c0ec865b01de3ffa0b9c18106d2211c70c4133898a3bc208ec58d04f209dc2aa800907fe0afc2cd83a681bb131453640a780020604262900881431c845e94047808a08644b2809e800300042c6804701ba0bb4050811d014e2684600899a814f13b41f284d2813f0a4c2b0819a8003028406e82ed008e026c04f817f03023dac06e82dd05da028404f817308160ba40b4817f03023b547db80010a9a053c41081330e9a20cc34980a7089a0972053c0dd05ba0bb4050809f02e60ba40b4817f03023b540a78fb70a9a0004099874d1066102c41086930e8e436405582230406172c5d280a682e7047420580dd013e0bb4023817f03020f7c21388b50afa3daa08ec04701ba0284176809b81360f7a04fc0dd008e149408e80dd05d20b8c2c6809f046a17840b982a50362011412f852c82e7047404f85e11292113c37382350142037417682e905c6011c2c680e104be01141018835178201ec0b9411d81ba08ac023409f8142037417682e905c60b74023858d02fe027c11181fd045e01141528261023a008c0df81e30bde0f7c26885b108ce13bc20588a51dba20847b9426181ba0284176804704c21342139c14f0d863dda133c88f1106212c445886910e603b42c9426382fe3b8c7618ee11bae3acc361810b10e1098629d84ed08660fa41ef41d9919618b431888ce813f16342c781d9013e028424441d98142150421981d90405027e05080dd05da0b742c6817f02de027c205815b089a113c22584f504ae01647708f771042053c44d825d8b96225212bc9051162172c47f405982fe095c76180591ef1095e0bf84811f86295c76b415b8b1e10ca04fc16f02fe14140ad88ef0eca027c76b87e31d8507665d288ee8143011c28985110a66037405081d906ba0a2c09f81ed04ae07f48ab88ee84af0284123c58d12c1076606e80a102e30ba4171858d008a08644b0413f8ac605c206cc2e905c616342c58045054a0ba4171858d0b1601140ed828b01b215442aa827b000e067a06cc2e905c616340ec800501b2154c1358981033e07f40ed86c481b3163417181d900120ba413d828b01b10286023850f0a26028409f816f8bf20ab42b68656827f011c05085110b1a037417683df0b62011c28a8511129205fc09f8ee11eee24c47e0413f808e143c288851302fe04fc54d815b91d624142e888b0827f011c28785150a26037417482e30b1a05fc0fe822f008a0ac41528a9b08c6224448288a7118a1f340b786d9065618bc82e88cb05a60b5c16c88bb113a21ac17c82450eda03ec01783891ed9028606e82ed008e0f7c28a85130a220b742c6817f03023edc0ad813f0882091c0508fb4848f06040bf850f0a2617e415386570ca215ac33488b51f663dac795847b03ae11a447940a182fe06040508f6a827f0fa406680cb027e23ba0adc0dd008e14441f485150a2614cc17482dd02fe060476a815b013e080c040874e82b705fc0c08ed5044608e412b8f6b029e208444d85c9112904fe10180190102) (ReplayFast.packedGroup 6 0x11e420e8c4086ef073c32243738b4609ca1b4c3c1224d0d8600187d48693000c40f434382ee05ec1a1898b12da04044cc434386862dac07e8a4a868703fc07d8a6a868326444c6862d13250cee0c4823c867314dc29f84cf00750cae07f810112cd0ca61c380030f610c9e3dd8244864b0eac5fe432189a600ea18fc4c31ac504762a2854908ea047218ec17d02f22bda08ec56907a90006000811c842f000410b4319800229ba189c0010e810c3e0008a3e861300042284129800204a2180c001141d0bfe0008694829300040a442fd800219ea17dc0010c110bde0008cc685e7000433640b9800202e2178c0010f2d0bbe0008a4e85bf000483842d980023082166c00117790b2e00089dc858700044af42c180021bd215dc0010d550ae600083d880db000403642b5800241d2159c0010c250ac60008b828557000485942a780022d22150c0010c7d0a7e0009088850f0004573428580020e62139c001106d09b6000875684cf000431d4263800241f2130c001134d097600086f684af00042e2424980021bb2123c0010dd10916000907a84870004869424180021fca11ec001212d08ee00087e8845b000482c421d8002153a10ac001177d000e0008002817f000405f42138002419a059c00101650136000804c8423000461241e7800210ea0f1c0010f1107861ac8363044107660e681cb1a8501de000807683a7000459941d18ad643c20e7c0010df106ee21680c6836712e416e803a8363031406580210859069e2ae8bb2833717e413d419984b207e20cac5f51719060627984708297076c145814b033e15442a981bf001209ea0bfc55b0b3905ce28b848a82e30a4c2b083488233158c00b81e70232015a0b4c56d107105762b682ad02b706fc12981c082a312c4293414b800a001c0df855504f5051612f80e8828315740ae4133865a0aba095c5630339049e10e81fe824308640f3819c823b085c0d3411984b6067208ac2c7080503c623486a7213103be2348c4d1296426407c860b048a0c04109913309d103662fa827c814f159c2ab40598f7e1f42023c06114ed00062c68001008e17ec17680a700b211fc8818b6101de036414581d30a5503be053858d00b2011c8818b610bf6000425c82ed0d3e1a841f683eb13ae13e429486be80b3029c023800109720bb42fd86a10b1a0164077827906720814539820681df011c8818059008e000425c82ed0bf61a842c6833d0485016602c8047069a0d7424340d982fe06042618fac80b3029c02385fb000212e4176869f0b1a0164119822f008a0364152824b04fe09e44158a7110a1029e02385fb000212e4176823f0d3d01668818047800205fc0238059014313148984059814e000425c83ed07d62e3c06d8059046a10a43e282030142059c2f040a18b1a020412d8bc1008a020e152883480b3000425c83ed014e036c04187b70ade15b42b480a1171e011c21985310a3e016408c867505b205fc07784c51ef103be0bf8be501772a6c89a40598142029c00084b907da020c2b78b8f0866147c2b485e901b61edc2b6804702fe0a940da81b104ae016489a8f768107029c06a80bb0105035623f86e7077102ee05380db000212e43db83ec8107029c06d858d000212e41f68b8f010602ec06a8045054a02840b78167008e10cc0118115037d0356053800109720fb45c78083014203bc1f582e304921f140d9843300160dbc27a40bb845e056a041c0ef000212e405080a701b60fac1f680470b1a14bc298851f0a3a10a40b7808305c60354022822f04061b141f981bb037a30241328271221e155c2af80ba81ab05bc152811905a60b6413d85f50682047405dc01b08e205fc8af8263047a02ec33e8f791fbe3ce42348844817705fc44d88fb118603c443f40838142029c00084b907da14740b784290a3e14c429780ef01b62e3c1f580470b1a05fc1038205045e1fac1f980830366006c0d6827f04ee039c2fa803905a60b4405d822d08e22ac412681cf0241020e00084b907d608141f987eb014e081c11780a107da14740b784250852147c29880ef01b62e3c023858d02fe002c51b80d5010609f413b80e50bea06ac1bb8527047a08b4093824d1fc2084454d8a7a81df000425c80a1014e036c5c783eb07da011c2c680090256081c102847f01de08bc1f98a370e421edc0b780d5026614c423885f5042904ce54984328257002400084b90142029c06d83ed008e1634171826f03821ea40df87b7045e058c0b78045022b0b5c08c40ef8012000425c80a1014e036c1f583ed008e16340bf8207040a11fc11787eb07e628dc0b187b7047a05bc06a8623024e04547f08fdf1e72109454d814481ab035429880ef0ce62d9408ec2d7037d03be2fa86ff180a09e206acb8f086613d425983fd04420d5433a86ff0ce5028605380db000212e41f583ed008e163428b80a101aa00240b3811d01de081c102847f0fd60fcc51b87b7047a0454254848b0bf20ab413c411582fe188c0938fdf022a3ce2093c62302fe090411d824c823b15b42b7848c81df000425c83ed014e036c06a800904de1edc13a82e30a2e059c003858d01422e3c1f5804703821ea40df822f03fa10cc022838d05620b5c16a81e1208e039c13180bb09f6255c133817f04e6289206ac00109720fb428b80a701b603542aa80ef04e2)))) (q (q (ReplayFast.packedGroup 6 0x300c04b80d307de328c02f83eb1a51034e1a18ca300ba034c664834319460b1411182291a42080c10481e1030601dc31442c581a633240358d351a62073c40482c51a4a107410989e107250b160698cc90686328c0358d350a8a14dc0be836306a205ec12291070abe204c63a80d100ee02b4104840b040608e40ac848b0a09034e0be81770bc2034c6948ae91a4a0b14690817d02f60e6c00c8a2b064a01421cdcd2100d634d40be817718ea0e6c20580cb044611340e189d115c50e6e0358d3504260c641c9cd2d0ef22c42162c0d31a5201ac69a817d02ee00141c98cc9001a17840628ae9018e34f469082231a4a102c5ce844d17fa16a440586850bae34e42bc82c487270e4c0088c74872733d41a18ca301a201d61238715026e01d21a1c0d3155234a209dc0051079034e2d5813b19920d0c692841322f61f041eb80d300050d0e1a184b9098200ec1768d3c86870f5c09d80d3199234c42d5806b1a6a0d7c1ac836306a20f843dc880307260d0c2f9915d08ea105c2b38d2113ca2f3a1c9c06b0abe34d21a1cd3d19920f5c0358d350a6e15241a884310da60e4c20b83431a710e4e2f8856b0aad0d0e0be81770d86206c34242c58ef234b209dc00d1a7a13040be81770bc234842d58065212501ae1af817d02f20d642fe806b0276328c4188296849f1d84120413b80d60a0467a8469022301742018cf4813b016c001406b99ea17f42a2817d02ee05e429f817b08d211c4088813b049e31d44098d25058a1064651805b0006091c3d887d5212a118425c806b1382278c04e8283070e346c1d5843e80d705e40be8419194605ec63a88131a4a01ac4a58d1b0c520fb421f8d21064b102c19242c59a4a024c29b81790a9205ec694842f0826267450480eb1695093e049817d02f203446518419002a034c1238087212a08244a588311a3504ee0be817902f624ec49380eb1239044629f85fd0a8a11c467a8469199204441af817d02f20d641b18351049e10645748ca31a4a248409d805d026e156c0018a0d0faa2c4454b8565217e34f2127c2c11a5104ee1b1835106be0d645e78c750a8a05e42a4817b1a4a0f541d88a01168a03ac4cb4111999214fc2fe854508e233d4234835f02fa0d641b1835102f6204c57f80110032248402883ab00322c2c0e18d2506be17f42a28677004e31740be81771456031420582230a9604441418629161a3482088c17d02ee05e40bd89e3148224ec4c38b4d16a22d3c09d8509092e0b1408841979062328a0c9c99101fa2e120a1c17d02f20d641b184190441034e66480631a51013e006836306a2440c3829103001a0d8c1a88239217e0bb42fd83590a7e008c027870b01a60ab41cd40d384fe09e42c481931055013e881804f05da1c2c2fd85450a6e0d7c1ac853f0cee1d9c29186bf0d35013e88182ed0bf6013c00683590a7e159c1c986ff0d7e034c0118ad9037d034e1b183510471013e006853706b215241b1802909ea15bc2a3804f137a10c455485630441013e2a2853708ed00a60a1800d86be05f40bb836302f6178401480191456003402780d3071e26a2069c17d02ee00a400c80c506c600341118a2b081617841af817b1616070c0f9800f00a20eac0698d6b1b0e34c42e990d50349034e06981a50ed61d8c87587dd070e2c9c6c140d39abe359c2d18acc809f0034014801902fa05dc2f0835f06c62c2c0f98563217d0036014801906b20d8c06985f7144e013c00682211379034e0cb835f06a200a40be81770bc20abc2fd8b1f02fa05ec2ab86470aba034a0cbc029003205f40bb85e106be0d442aa8565009e0abc003849c81a70d7c1ac80d2809f05f40bd80510726013a014c02915d2055e1768338805b073c4f34029849e05f40bb85e106be0d642a4836306a2121c26a85f709ba00a4690802d03f22f3c1d881cb22ae055c55f402d89aa17dc59f402989aa17dc59f824f090e00a40be81770bc2151429b835f06c607e4016848908f605f40bd8933005625f2016c5450a6e00b4017848902fa05ec23d891e805313542fb84dd090e093c0be81770bc20d7c1ac853f06c613940fc84e906860bb44de802909da076460c89d10d7e1a6c32590f10082065c29544ed82ee05ec4bd402982fa05ec4a3899900522af2275c05d0691139626a85f709ba13941a184e98a6e246a272c4d50bee13740be81770bc20d7c1ac85490a7e0d8c1768a270ef207c435f85ed0d3619042cf44dd8a8a152459f83d489ab121c588817d02ee17841af8351055e17ec176803b04fe025c00480c7099f102c10944a38bf61276176827e890f093c692817d02ee17846af82ed220600ec1118097039e1dac0d28afb039607146c68d83144e35220ddc53702fa05dc2a481ba849f119c29b853f099e0bb463a8ae918fe11ec0be81770bc231ec04b84b9040e088c109840b018e002460b8c7505320a741278c9482870bb40a1446785da00ea22dc4c50739114616687b11225113e0028380889b0ff40d24445882e110e2d586f0887733fc09b8cac83b310ec0ec8d66871b357c1c68c7a887707140e58d4c88074264395824687fb073c3b543f1a15e08f21ecc1cf13ed0ee682e8214873b0d84231409582621d241224071812a05f40bc807113fe25140358af287371afc5b94399883a084a1cac56915a90e361d88d668713) (ReplayFast.packedGroup 6 0x361a014c06b090200a4109840b039e05e40be8419001a0fb41f484b907de025c006853f06b21af41228717039e00942a28537009e123c0bc81111a2e36dc09b8079142a16cc10e4111801a14fc1ac86bd039e04441f08d0c822314dc1a88025001a1b442a2804f091e05e409b8095142e19fc50a409799820f8465a4029801a025c02e826e801b003401285450a6e013c247815702f205f420c802903b2050c088806b029e19e40bb817b059a120409682490faa084c1a482f312de1ccc205829b07da12e40f1811301da117a089c2f502ee05f4497817b12de00ac250806b02261cec3c982e0828705e40be8157083200a4012814283b301ac0bc817d02ae10640148025009e336c67684810327000c4dd4143997a33b4689813702590476165806a8223013c21d812d19b503061038bf30409013e0ec8563009e155c0ec80170a8a14fc2fa85fb08e204741b4826b04ea002c01180c0809f013c0bd817d102600942a2853706be15241b183510ade159c15781f922ae050c19c8ae9091608e4088414383b2158c00b835f02f605f4409856f06c6159c0fc819f02f2152429f8269028620c4204800b072e138a0a1c1d90ac6005c1af817b02fa204c2b783630ace07e40cf82690a92455c1a88025055e013c574823900160e7c088c1930285013e01285450a6e122c14c81d90ac6013c2b7880d022207f4416826b0aad044685f811c809f076400b856306be05ec0be881306c60a640f881f9033a009429b85490a7e0d4436a9157044a050c2e581110472013c0fe8ae9064107c60ec80170a8a14fc57083690012065423841d982f605f440980250a8a14dc1af836306a2122c13882af03e20d040ec832b00d509c629b8545004a122c0bd817d10260d7c0bb854906c617842b7802309ea141458c81fb037e10c4027811d064a09c488943418a6e1514245817b02fa204c1af836306a20abc0f8834103b307642ad856707822b8423b859d000a00242fa83690c2e09ea0ecc1d9191631e40e38c7a868301ac0bb817b0b050cae195810101fe4452195c06b02ee05ec4be80fb1459064e1a885370daa01ac0c987710b962c120c9c3510a6e1b540bb8193146a172c52a41938a8a0d7c33a806b02f603f40c9834112f215dc6d4414380d605dc0bd8143131e24f2088c06b02ee05ec0888402844b01ac0bb817b0ee2040407f8974828701ac0bb817b127a040407f8972822301ac0bb817b065502962b38ad4805300340524025804a044411280290bf22cfc2a2835f0ada0ab4538870b0ac6050c33b864f04560812112c467004904460ab8025804a43c408e856b022106c6205813b8772174a088c5370a7e13440be81790222019402e813b083209bc656413b85ba08940d881bb195e07f409d426f80d611ec0be817908320fb4660840b03c31314864411182220924121905d215e01ac2e9847b08162b141f68afd1b3904461088d9081830d7c1b18017001604fc84d843e80e315b487840258ac604440a18071001200142ad855f0bf214dc1af83590a7e134419283ed06da080c24380c1052e09ec15681e10049044629b855b00e215141af855f0cee15442fc835906c60d44088802112421b4c32641118a6e14fc269803b05ba08940e788330abe0d0c6788ce519d20e3c41340718ab615141af855f0cee15442fc853706a2044401d807104de1b4c32742258686019466f407180e2005441e87c7073501c62ad835f0ac60d8c2fc855f06b20a5c13d82ad03e60a641a8806b02fa05e40bd8071102608941c683791a8635bc88c8c7b0d320a0c085895c86f30d642b1835f06c60d441bc8d531ab616941ecc05d05690e362ad835f0ac60d8c0f983590a7e157c35f81791b4a36846d68c8b1a121a940ec813713a90de62b1835f0abe0d6414b806b02f61d640e3820f092e34346d8810b050625da112c55b06be158c1b181f30abe0d6414b806b02f60892038c56306b20d8c2ad835f0bf2157c14b827b055a07cc14c8b0b09ba01c2112cc9f196232ac6538cb918d20a0c0e3810b12ed01c6038832506f2002a038c53f0abe1514238855b06be158c1b181f316160d641108549044a1024038820303760e3411180a507b1125e634820f191d06c629b817d02ee15240d8448782fa05ec02b8acb00a111de2b385450a6e0d7c1b18673091616741e584f503e103ce08582430e5a03ca0a0c00f028110be2d1821c87cb133c1f6406980d611ec0be817907ca0e74508806912a1100e51c80fb13050f862d2821c825b01ac121874b02590e6e0be817901110e4e02e839c836711ec109412d829e04b40d98196871f337c2638cf0868701ac0f181d30986367218ec4c704c50b1623e839c83c30d8c1a88ae90471065e0a78bdf0489047601d81118a6e14fc26840d38b5a1f62046c47b073901ae06983ef011a0c74651800703c201ac69a85f50abe0e0c23281cf048604443b590af05022a5c69e915d05da440c13c8223053206d48258d20811b047469480d307de05f40bc808d1a62301c1fa8196811b034c1f7817d02f2023465183f51a61047655482c5023a1194651834302220a04359411d80d634d42af80d307de0e0c1bd801106860eac0f080d307de42fc1f4811d08160e3c6908bfd1a490d0e06983ef064b14dc29f8702858b01ac2fa8d3483c3034c1f7817d02f2)) (q (ReplayFast.packedGroup 6 0x178626182b889db11a427645db8f4e0b6a2e5c1c7024917262d385a08b8b001c101825509f513b62a880090b460a9c13987dd08e60e9c1d483ab081613b459345c1939209022dcc5ab0b410bc60e782f0824b0a0c626875f0e5e1f4c23482db01f204940e745b78b5615440a445b5800e243a2d9c20f05bd16c6121872d01ed16be1f780d68b43154400481488b37088c05f449b829e126c05741a98aa200241d2855100120ea41f681a907d1165e2ce8b770b2d14961f689490a4a11fa2c9cb670b2d163e3108627095e3012274c4e904fd163610386630375162613e81790335160e011856f0022121e5c383c30af2121c1d2457988d62c1a277c1cd030d10ae008842a896713bc35f419780c2065a034c06500d10ee625983b8892f086c24b444180c61102088c427022105de0088176810b11a4042457780ca296212cc2cf04b10c962ad83248aeb00545ca4121801e04822a7c55914b915362b58814879300741e445498ebe197a28cc6650be2156430f831114b9135632985190c9d100e1d881cb08062aea267c009000e05fe2b384ce827b0dfc2b284d5027a19942998b4302fd13760048007019a031c26e854917a9137600484dd17ad152e08580090e1e1ccc4008ab702090c761078b0080bf16941fa805f0639095612a895883b30fc423140e380a2012c25580e501c6097c0ec454988aa0dfa2a2c69f0a261a6a29fc4cb07d9096612c914e81db124c07644139f223e6c2098ed089931444264841f0095078620e81e08a6f168c2e0417787a210fc258805082b3048c1fd83ff02ee05641f6429189860ac2146c28d0522011229ac009000e121c1d3445388a62e92296c5a3054e177c3754085810a252a294c05705a22eb2293c3ef009f0194027435387620d4a291c2a303f20e0a1c7c4af071d051604b814508b20dfa1e3c0230ade06f21cdc5670782156c2cb83c70cd612bc1cd4521840a1a7427c8a0a899f0f04267451d9e3e11e4793410f9f66385c0e68ffa81db03b4087451b8a661504244450d80be02e2284c42300420ef41d1450587f6012a241c707172a42dc22584828a0708a415044ff80ba0232089c41f022513f687582f089ef0654602817089db27f415043338ca6193c1998a6289d3056c0e08ac705e50f8e1f18aae876f11a414183b6811302245f6808a89cb15442aa862489bb112c22c80c689ab0e0409e845303f1134e217841d15d5133e2ad83a7074a0c942ad848682e70e9c0b983a4898f12e415c44a18082002a24ec47d15662c4a24dd10704590d1e02d834682970a940a54341851600e2061c063039d01f628a834109a20f7c061807c888316ac36b43418a2a2f9a04ac05d01290ade2fd8440821f0adc07f810e860b0d044264115860a045224bc21914420112247c25306ba0d3c0bd44878a2e0b82196c55b00220f2c57f873f0a0612942798517064a012a0bcc32d0342067c164817886c30d8422f448383f20dac26583ea81d70f4c00880eb15fd11de234846108cf1f2c3e990950cbd1106176843b84fa09fc163820706a20812215c055175a10fa20cc56f114105f62a384f5089205f2201cb39006d0f962088c3105e10f8e3ef823a867f0174121432f867e0cba1f0c2c900890ee62a084a909ea10ca11fc23f0d710e7e03284c70b5a0a7a1cdc55b06d242ac58a800505ae2b5c5704307860e0e5e1758044871f0f3c893432f8a42059a04bc455012d0bce182832f008904ae00b80230ade06f4450813f02560cd4179438d800a0de61f48363823a0faa1afc40102450d661dc8b9e86a70ee41c34351866a00e21a3c137032d0d0e02085568683148419f89850da90ce62d48ce6821b177c0868214865742dc383846517450c962248321879a0dfa18fc51706fe1124170416d84fe09ec0b6830500890bd603082b4801b00342da42f3801a28da170c00d127d0afe0068bca8537003429a4115801a0452138c00d143d09be00685b084d700342154265801a0f8a113c00d09050896006898883f300345d741f1801a2ffa0f2c00d088106de00681b683c7003452941d9801a2a9a0ddc00d16c106a6006835282fb00342d7417b801a1b120bcc00d0d5105de00689b282b3003415f4157801a25820a8c00d0b35050e00689ac825b00342c74123801a26d201cc00d0071047600681a8809700340254045801a0112089c3fb07d10446006802107462f341f640fb96261ebc57d40eb83ca05443c3409781022f02035c0e50e9e126a034c5ab009f130c131402b89720f92014c55f02b100962b18346801b01ac012804f001a00a40158d8d1afe2cc401dc065058900ae29b853f001a00a4269803b00d611ec16e834300d200a402785370a7e003426980250a8a123c1a8803b05ba0d0c035847b06be05f40bb817902f60e3c2f082af0056089c4f4402b8052013c29b853f001a134c0128545091e0d4401d82dd06860e3c0dd801902fa05dc2f0831f06be0abc035847b02f60494091811d149a25bc497802b053a3252034c351001a14dc29f802909a600ec0128545009e123c035835f02fa05dc0bc817b134a2a0450880fb17020abc13285e116aa03ac6624029804a05e40be8419005232f40278d8d001a36fc2a28537091e14fc268832507da13140344029809e05e40be8419005232b402e81cf009e00340148d9107c2) (q (ReplayFast.packedGroup 6 0x39840afc05d06c1041602090b70aea1c1c080c721095a03f6214804a81bb3eec2b48faa8127133c0498465008242dc73b805d01723f3a049c04101ba142c267809281bb133c7b88fcf08fa0dca049cfd3223e3f3c7ea85a3098a0aaa020c5630ab6037407e8f71008203f404980dd0ac6168c08085a11edd040602081a90816221407e80dd0ac6040404983751d8606f428180fd01ba158c7b5410181fa158c06e8f1a81fb010406e815f01fa158c0808f2f0352102c442855b1e62024c75982a10a06088c0968f2a820316e402040fd8082024c06e855f0ab6158c0c888850352102c07e8a1b1dbe0934030880f044608a40968fb281fb06440208009110a1544003857903521094132816508d20bd400485510ab6010422b809301ba28742ef828714fe09cc39a810101fa04144d1419181ba157c2ad85630322286c11f8fc48323010406e855f0ac61544004819102923f220c8c257008203742b18551001211a40a48fad04e609042398713074e2e1c1d581911c0d095e020800901ba157c2b181bd0b6e3f220dec4ed0125010606e855f0ac601047df8f2d02be06f42f08fb8837b057c0de8563008203742af8fbf1e5a057c26383ea837b03742b1804108020f64739415f8b46024a0a3c06505e103de0df81c10386088c304409381ba158c799856301ba01047de80931dba22147e3823f12b5024e2b180dd12b611a4030809300823ef412182c1215e3f1c54b84f502be3f6a06ec0dd0ab6158c02080f71e963d340a3868d1d6e3964373805d041e0bbc79d414780c20ad406e804116f203de07b8147037a0a0c06e80411f1a11a412b8f7b038e11dc2a48c4d098a1f4c3ae8f930fe20bb42f74257837a010406e84691f1a0a0c2af855b0ac61b9c3e1882b1d8e177c1488477169e280c7c441bd81ba157c0208f8e828f03dc06e855f0082051c80f81bd1fd21b9c2f18ef8837b01042af80dd0ac6279c016830100c20cda0a3c28301ee03742af855b0ac601042a88009028e04940e181c71fce1b9c3e1882b037a164477b822302c6053c2e38a46828f03dc06e85630082168c0a383a906da1a340498257125208242e243a9841e095a1b6c5cb1d01095e127894a828f168c14180dd0ac601042a8800908d204940a3824105f6070c10782cd037e1a341568e9681ef03742af855b008215440049019202e0a0c7c58469024a070c2d182fb203603dc4fd8fe481ef010406e855b202e158c4f585b30d1a3a42042c5a70986021206bcb8708e603da042c085076e16ec06b423f88d20b0207bc46905062c8c0d787cb03861cac4b4850681bb037407b823f124627245958240847f03dc06e81c71246279c0e789c90482157c0308065024a1d1444287d6835f31345118b2281bb03dc24d855f0aa20024003857901ba40047a081250b6e070c0e68ff11c2a22140d4842504ca0f0c62b837d080201aa06ec0090abe126c0d7823f0b6e0a9c79e909508ee252c4e180dc847f16dc7f941af8936157c44281af0bc63bb20d7c55f093622140af823f001215440b280f70ab6115c0d78f1d1d6a3d1c2ef814f0d4a2a420d7c49b110a057c2a88009000e15e4092828308d203dc24d8551001207340d7836d074e11cc233845e835f06a42128265110a001c1f5837d0972134427883c301e2180207bc49b0abe156c2a88009000e03dc7fd8ff90b463dfc2bc8f3f0bfe11a414185b105f6384c7fe83c3170e0f241d286150a2e012c7f783ff0e420df207bc55b01ee27bc7ad85eb08d206bc0e7824705823a8c3af872b2052100432440f7875206a42058425110a126c00485510ab6115c2af815f02ca08fc49282570b46157c2ad823b212a27ac7658f0b147a03da12bc55f0ab60ebc7ae822904ad0ea62ad83a90b92178c77f43a98abe156c207902b00ca073c286875f0ed63a9435883a91c65103e2ad85c91ea23e5414185a30b6603de14184690ab6154400480070b3208ec139872d212a11cc07c80f712960e9c5c3813504120db40478dcc877f0efc20743a98aa20f0c5c389bf0956111a0b2c53d02ca147c1d4415f8abe158c2a99103137a0bb4128815f0471126e2af85530ac620ac096822f0466184411f85510012001c2bc86e702c6088c2ad84570c2606a42128265124a188c0d4840b0abe156c24d861d0a963e941508f9e89372cac24d82a104ae272a24dc06109363c9212bc06105423c8c7b0814f0d4a02bc5488a950e3e095a311c1a90816088c00485510ab6115c2af86230c3a3af415083ae8c473c441508f0a8c3b0a0c23484f5169e2d4c3e982568c27088c1ef8613001216dc2af855b0c3a152c7818eff09da3c0230ecf9d1f323e5c30dc6a5098a0eda2a5c0610abe154400480bf059a102c12487d507520e9423983ab07862b142a58b231c75184e2af85b91d723d647aa8f21029e131454586a51ea504362d1810c8c2326f41768279054a0ab45b980450d6e282a304c2a1140e0a12300c3651b8d16ce02e85b28bff156c0208fe500ca01847f788851dd10ebe2ad8041075e3d2a082c551001204240828473074e2e1c1df81168bdf154c3d284608bd7156c03280610bd640a22e3c061056a171c05f445788ae28c41d244f585b62c8c25c847307d60db427a45eb8ab6010480b88851e1117a617982048bcf016c12145e588160a822f1c0610171) (ReplayFast.packedGroup 6 0x180474845ff8c0617fa172c55505da26f41d78829062a0b94302c64b04f1180e2f785550c03159429b447788ee0a9a2f0c2ed137a440c12885e08bff00b405c901685bf0a0416f45ef856e001c08045eb88fa066a080c10105450d8e00a810085471544411801508020d8c38341018aa2208c85b8707054604022f4c5a30ea1179e2b585550a6d178611c834b075d1096212853e830b083c0c2453785da26f488180f5166d0f960308376830b06143ad87e70a6d0cce0e2826587fa308a0fdc061005907062aa81b504660a3413c41bf88ca0bea0cdc29d15f61da42aa90af100d05ee1d883e482bb08a43424109855a057400d810900e1057615685f902d20024020815d037e070416b81fa82d30ab42fc819b04fe0ccc16982e904ca05ec0b445cb8a8a1b52243c16d090d172600f909e84af095c54c452f853e14bc1ce45c784ba08ec16e909514bd171626082b08b77082403b434585020d122dcc2ad094516de03182b48b6707e430f406f80de081a2d8c55f21e10146028844a866717e4199827e8b43119415542fd85fa2bfa024cb1500920e6c5ac459988f20e722c2c76b15f5103e2fd840e890f004400e848688bb004400e8b8707860e9422e831e89ab09043b081c502ca1352056c5fb217e010405642fd88ca0bf21d3c3a708e6304a2a5c479128514f614e818c8a77071c0c644a38946010485f44d5838a0632253c3b106b105f60be84e2838315b4327865309aa1e7c0e0851b01ba129a1b3c47906cd119e23387528127024c0384419938e10ba1e3c3c70832088c14c826d061214be20589008a3f01b435283ef15ba182a242c0110ad60f0c00e8484880711ec201450b8ad6001c0048485874e15e424282e08a0b150420444f588fa0a745448ab9177513c601c8206863b093c18e44038216100a25fc559014d12b653c839c80a312c42568050889712fc02843038606107420b900c859f112c16744ed88ca0b02248c3b121da00fa186c47d00124174399904f0716102c07d430b80120ada044c01501110a5e1858490811f00540474221861a0a5c1ae822081fb108407e4105820a427a238c52f0a6211c2275c37906fd13a639f8551170d13962b18a2889af158c64944d180420e8a264c01d0745131e380851509ba420a1f9c3f30d7a0c44550444f87420e8c2a8844e871f2b842238005071d12a60028ae0894f0014170449d81e6427a24dc02f213d12265978b3507d1120e06d804488ef42545724467903a1cdc54444498a761504224445d8082002a224c471077b0ef41c0837b000a11245834457803a43421bac11300421c04213871b0cc2044428787070aa22c3c1ba44478ace0f042ad85928537044c254804b0a1e0a6a207c3b70aad0f26003804107010ede02082b6875f2fcc10343898abe00542414375907e03a45ea834f17610dce1ff850486db0fa426483ea85130a241bd436784e62b4c1ac4345868a2f1219dc47d050611a41a28b22815b0bb413f827d16de0a6405643378e321f52194c1cb0b0107ce2f986b50c4106061c0818106fd06de1648aa304a60cd40db81f286471eac3e782f3926e2b4c45642f18c0a180c4d842ef80820adc26842cf8e4212b40254039846208dc01c85e88087010c24f428780c2390a132c22f05c6011212cc6c30219095e1b38aba849b16a475540ad8d8202b211fc041001e22da0eac479037b08743e98ac4835311e44dd4107829e11ec083416d80820fda0b2c2991886061a0afc2dd0875056e3af876b0d61042602085530aa213a413d40f9859e0bca040c08116f503d618a8bf281e71c1c210810481bb129c24440af84b209ea049c551055a024a056c65b067618da049c02302b601042a9816d158e09ea02ac41114d100be02081f08057010400382a3005615d42008707020a0d8a015c093005e0eac015846500aa11a405680af1cee01741658f70815f024c017802b08ca015423480ad075615942b483d3015e11ec49b84eb0f5a39f47388dc50e6a0a7454440af812600bc015846500aa11a405683ab02ca11e42758e60815b3eec7398fbf0b0a0f4c02e813709ca381414080f31ed901560498f2d000e0104015846507060ffc01783ab05463cc42b28569079e012c78d89370f5a1cd44d584b907da10a47958f3715622c4a015c09300aa02b47dd80dd00563b5a056c02f0756135c05785650ad239f47da805d015902be73b8fd300ba15b47d780ad973a2ff43ea8bf880ab00bc1d5809300c2015403cc41d065101567398fbd007b085c217402f81260104003837f07020fbc232803d02be00bc7dd80dd0aca3f040c88f6c805f01840d48389005e353c73b8fd30bce04dc180841d0ada1cb4124824701ea03e43b58faf21b21c548528c23045202b4057807906460be40ea402f80c2002400385650ad239f47da85e7026e0c04114841d0e5a0ca407a876b034a04240e1802f00aa38320d4c3891e62159479b4191829e12720afced71db63b742b2815f1dc100f600380410702119401e415f8b460c4a01ec093007a03740af8e770ad239c20afc19108f6057a0c8cf710ad23daa0b2cf770aca3dc201ec09300563eec73b805d00063dc43d887d508f600f42e9402b8aca00ac7398fc11536057a015c1651cfa01747bb800308f61f54015845c82cb002423c89bb18821ce4871840b01f6))))) (q (q (q (ReplayFast.packedGroup 6 0x108c06f883e8d0b15ac0a44681839e1d7c54c467d9cee072c6e24467853a119a33dc9ed008228a233bc1cb0f6919c60098a5a8cdb168c2d58ff08ccb16ac53e466384c23a12330c5a3150d197e2ef810d105e16fa27ac02109e919767d082a11f4d195e53a82f4896b016c1084117896a045a32ac05b0569194e2d18e9c8c9f3b742f380b88c93072c1324547838e192220fc20f04c10f1620f83c50a8d192611485a90f69166e2cd81428c7304b40a18223081609b2312c0b92009166e096840b0b350ce614e83388be70b74059450781ca0d7412f8bad0a0d06660cf819903410dde14e83768b87169c2d6904482fb29d415a412b825605f40e186388b13005c0bf45498e2a091a07bc02301ed14d62d68548838308bc0e0450b8082142a1c7c541071d137602084dc89f317e42c44459808214d2024c56700910a261fd8288836f06ac0db404388b2010a1f9c4f907e50ee629883b88b1b00145ed4559847e170a080c01502010efe2b583be81f3094c07c4075830601d209ec5590279148e2a885228b0b159c0248447165e0d74339457780ca08422a4cb9b0aee102c1f7864889eb108c583441980ea08941138f2f00823dbc20c8e070a923ee424284f51f95152611380751ede3f1c29bc5a301dd13d688284ec8833089c03a8f6f0396100c27a8fb90bc23f2a16fc2b11dad0a36334862484c7042c01842318a6e397203ac2df00e9089626180650082001c2d5819a84270104003819a83e7130c0cdc2ab15be098a03ac92300e903be23d8419033609ca03ac2b7008201d410982270cf23d447ca90bf2206088c276902d0bc2403423d81f301de40aa0f9d103046208dc4de82ed0bf6089414683af04f2190c0f944e98986076427482628a6f2d046f74527809e2b7c16044e79cca2d046fb407580ea0b7e2fd82ed220626f4111820900ca0b7a1fec4110587130c032829e85770b042328527070503ee23e8811163a1f342058733209e03ea125c47b05760b0c0cdc3ab0b0901d615b80750426089c02084e70cf2066c81b8f9b1eae03bc267847b0ca5066e33c84cf049611e40cd80ef0082001c1b384791e420a7418687cd0c021eb43d8818921c62a72077c28308d22c8c3e587d30e5642543ef854901dd066e02090bf05da440c0cd8f98849701047c490bf05da440c23e819a80eb089c15b853700ea01041098b1f09ce17cc020800707fa056c02e90eb0e6e1f4c3008f9b1eae3a8423d8a8905da092c2c645f39c5e0bb488184791bf2066e111819a8a6f2bfc23683d3056e17cc10985db137e14da03ac2b70082084c1138075099e3e2470e81c51e9213d432940758012001c26784e115fe0f4c1f7846d137e112c7a48e8f019e017403a464d8b4640ca30ac5670c29191e2d18e2a8c2b0f0430a45db8ab20f4c008813c87fb073c0ad43e580ca2e74556433387fa2bea109c213056e089c19983e500ca2e742ed45e1808229921f2c227056e084c19983e500ca01040168ef500ca0b042328b0f0bc10f9611382b704260a44199c333133e018439e89df1f290cce4cf80610082277c1f2864d0c8e3e5414e83c30a1640b2109c2b7044e0ccc109863f80ca000c2edc7c108871044221458588ca0f22109c21300823b2488284ed09ce3c12276c1290b09084e03080030f82111403080030faa1ec402085fb000e1804020873d04263e6a199c2b7008217ec3278227066613b431f81c51d6e3b1c26184f50bb63bec3bc8ef889db010405384ed1bb5149e2d5852689db13b457f464f856e089c14883338012001c199817f1de50cce03083330c9d194e27390128c9f01840048007039e09143b5910702fe38747c483d3029e08a44fa464d8666277c714464996b60014581464793be4032259c4b30d3519160e38c7284ab0954045464180ca16ac17f45d98ab60dea109c56505b220240308249083a08a41f28213154a0a6423985dd0bb2195a2d7c73f0b5e2c3a31fc567217d13a61f7847309d116be23285ae8c7712a41b44639875600d2078c28301e118de0328061138918be45782468c5b2d5c1b6462987620ca2311ce7300ba1872310c56b0e350db6212836c8c3f02e47b9461d81723ef22f3c05d00c239021b1c05d01710b9610e82a38fa643ac23c86ca844f0a8c11382e506c6103a172c5e703460b9415b4227844e15cc576802b056d179e2f3871a86f3159c38d42a386f20adc02082a3217d182e20e885a868700ac1a1436d86e60db2113c60b0112089a125c2990495089e3058227070a005420086970e0d0b6e4db82da81130054200870708d60fac044810481cf0d945fd80e685cb187402082e5223d18762b8840e8c2717ec29b460b8bf6103c172853685bf073c3b5904b05320b7c13c4609859a06a2281c41d0a05180e0e38ae48c032cf45698b9e8bdf119457f45a180ba018472442278bde10942d0822700422a342138994844f17bc2d082270cc618042a08539002a10048af83648c0316842f7801d0935095612a82028537150429c844705360e3a2f0c02d039e056c6ef45a18bde05441bcc1a30bc10996030826486eb0df425c85a082a31c042658427151a00841ba8151074502d600a840106f215d2044c0b50111047600a84010e0e0fac2ad811d06fd17be2f7840e8bff2eec0a789ce8bdf17bc2aa85ff00ba3a4c2d182411392) (ReplayFast.packedGroup 6 0x3f02038c02900563ee402982ed08fe3db476b84c3029e4414220402b80a617ec0148f2d044e3eac20782ed056e15b47b6910300563f040e081b51f7e09e4234834480a700a47e185770052014c7d581d900e23b5c030855b0eea3f041bb8f6c80e3014c0ec80291f723f0c2ad84c50eea02247e08e7300ba0b147b6405380523f0c0298fb909820b7c7e18fb9098226147e086c307be01947b680bb091a0274069405380523f0c06d807b1dae01fc00d801101d615ec7dd80411eda058c7de805300e2053c05d85df091a2a0a03fc02900f63b5c702807f097204ec287851302de01847b682c51f8104ee014813b00f701ec079858283e3008c2b78ed91db604b40a182230bca3b72088c111008226ba0f0c56f078611642bd41d78abe07c204dc4270e361c0454688550aa2026c268836b216e0dbc26341318262442454741bd9e361d5479b41b18ad611520c7c55f080e276428c86bc82d3126c00a84010e0e0fac1c883748167008c2b78ee31f9a383c24d812d028639fc111840b016504ee0a9813b1ce5054e00a87090e0d04ee01484b51dad01fe1f583ed07de10042058e7300b601dc357807e82230f0c58781130221047e3fc82b481d31014190408393ae107203dc0db003e427411a852504061f1405b842104b601ec0748083008903062d58ba880fb0194020800703e500a6014815300fa030408f847b0ba6250c3d587ad1db2441c857820d158a088c8818fcc818301f40a9838508f603044a181d9125a11ec4a180c1008204ec1769103217e088c7d685eb1f9504ee23d80a1099a432c23184110f9a0c347d640c188f60e1411a89852206133424680a107be2c9486585d1013b102c61b8305129101f61eb81530082001c1c2807d09d6100404e835703b215cc1a1827501810276020800709d610040388613008201c43fc813b01de027203ec3d700120e140798583069207642b9802b081e1bfc3fc81b101e60fb40eb807d15fe13720a9c1530c7e3dba0a9c041070a0f5c7b985a302d23b0c030839908f23ddc038877502a505a61eb8041070a03cc2c18e6102a63dac02e8775173a06a47bb406d88f616a40de4029856e05a423d8943005217e40368385167e0762014c06d005205a433284cd031e26bc2408af51f9a3eb42338f2e80db00a40b4806d130a047c050857c80db05a4014866500da063e26680a1031d01b6266847b0b9201b20b4c0290cca0ff47b7406d80da141c050839280db2bd47e64029870a0f5c0b481e10b1a00a44c2806c83c305a423d83d7070a07840ec855b0a7e0cac7f041e182d214fc0f085c90b0708d400f834882d30f5c1c2858302d2163649681d882d305a42c1c7f905ca3dda195cac5065642bc19f8e7c8a4317d421d441d92e2148209dc041000e0d9c770406d8276102c20e83e907da3b8c76f83ef097201b476e413b8ff204ea10fc21f213d0d5e1a5835704721f12059c05b00fd01b6059868900d915fe2af85f10cce16ca08fc411023d13367f084cd1f95078623d8fe103c23b8229fc2a30ff2087228ac0610731063e0c785148533017473a421f88021c1c10f82988a2b14fc76c439f88220e7a240c5151c1d119e24084668a7f10f4771407f81a201fc12445159c0e10f470645079cea10f473e450388da11bc0fc80fd0a7d13fe2b2855b00220f4c27085db0b2e19ac0c0415d883a05720b4c56d02d1127620e8bd083b312745d481d8893b12740ec44ab8faa180224fc4c500ba166224ec44d0b463ec2248c47b00ba064a226c2270ff1100e2d48fd4813b02747ec4353898a0ae204ec479065626ec04e8e78812b131404a431f843a1f4c23d86c90275076624e81531f723f1418f8e07002227ac76c906b1ede106423d81d8863f3dbc2018f2e82a712740a98fbb044e3f542628f7108f615f4562840b215e1c1c19f8e7685330fac5f7858c82a712740a982991c0a0c7c4d780f30c450c7e76b80610c390a667de81cb044e3f0c26285df085e0a9c52887b5031a1f4c3ee90f904460a64562857f040e11cc32c863105ba3f045ba869282a712741138153002211344d780190082014c079879d063e0d24111835308160fb41f484b907de12447b984ff1cf1124611e810d0a5a03bc3a5867f1e3604c4730435385420d4a1a4c20708720ba405b431f9fb63de479c8e7f0bbe11ec09b805d0692284c1d5831f10a911361138507089a102c20e87070c9d11361a9850302763b0a1a9cf73098a15f20a9c227092212ac1d881cb050a054c205835282a7089c38383ed07d239e404d83fb00ba145424f8153089912ae70784ab08161c1c70483631b8912ae262857d1be9124625583b103960a142488edc8653017419445079dc63de47ed814f00c2182a255cdd70a063822248c41d04521242194c1cb07622e745fe844d0ff61734194449d9f5a3ebc7d584ab093a002400c8e031ed60ec423d89370f5a42bc56282b71f6d127625582b500ba127473844ad87620d22255cfab1daa10747b5847b0ba61eac3d69107215e0834562822322063eda0a4c4c3029215440cd4455895a0a7a01dc4c30075112e0fc8406887f00441e1801d08da112c22a850681c700441e1801d170e038c1d2442382da160a204c1bb040d038e28b81730a8212ac29c80e283b302840ec40df8ac60f0c21f84e309e600745148409086a)) (q (ReplayFast.packedGroup 6 0x377208fc1bd1dfd03b623c851480ab0154076806100ca3c12076c385023e11ec0d982cb0a2a0c0c1d88de280ab11e4076806100ca26f402a81631dfd03b623c839900aa12b43ed82b480ab015427e8ddc807b00ec1c2804301de03b401e8de31e1a04ec789403d870a04b401e85a9056a016c01a81b0807b373c01e8e36825b38f40dc90431e32032482241098e8a0b9207bc1a90546000c02d81f3043903b60d482e50006038e3a2805b03e502ce156856d0946042201fce2f0b8a38f201dc0b3007e00ec049c0930ada24b40844093855a15b4251403b80763b1c77d8efd0b52131417b403b9df63b1c021803b1de5010e0e081b4807f024c0218173007d010e05980430126038c3a28093004615bc0768ed31d963b446ea8ecd078e18e40e680f703563b2426085c681db024c011856f0e8a03b478c8f131e1a378c11d85df085e073484a87dd0b021f4c57283ab1c9e0e9c24d8f0481db1d1423e823d215e118c0768ac509863c1a076c4b9025a0fb4111840b098a03b2071c56f0846038a0afc70b0425036e0af81d28167036c059806104222c2415a40bb839a11da01fc02316060f0458c80bb0a2e22ac01f848a81b7036c0598a750f41036e06d8173878a008c2b7855b16060f0404981730772164a06dc0b30126036c2b780230286102c09682230cba178c011856f0c723ea206dc56f0046166a059c0b30bf60e52059c0db0086070410f856d0442018416682b50f8202cc222900d20260cec7a4422185223e2210fc5b9042717ec17690bf09462dcc02082a910a20c4429541b58bf6103c1768101220626f411081b504f1036e06d81c1881e0bb40e0910281b717ec06d82b7220626f4004822f02de0884308420d893a3a820f9c5a3049907c623d84791f35078600181d8832711ec0c941d98f6212aa0dec43d1e1d00d610e90eb0e2200d20dcc0ef1d5d06c60778ea681ab168c06a41a58b52066e2d19044813316a471e4035839a0ec401a8099070d039e07384b706c905be05a909e82c7082412b41538b460c7a09dc3b1039a0a1202acddd1baa01546f1412f8e5e1f4c16d411f870a3e847008413063103ee6e4805f1c4103be200870707d614440a940ed9e1e0a8478a40c780b6031a06ac5a91c71032602d820f0d01031e068862e8177008c2b7855b16322c0c2248bc6816b010405a40b38b56404203dcb9300f502be2d5864c815b16ac5d040a18b56191a048c4431f3501fe23d821d04e643ac03f407b8b7a01ea03ec24f09dd01ee03d80510082001c4c28a7500fa2cc404880a105ee404a048c041000e02847c4407d80a201ec53a898500fa131404880ad03aa03bc81940ad83aa3e6a03ec07b00a229d44c28041000e01f41b3903a814301940cd409180ca084a03fc46516d20f22038c47908f639ba028c235003e03542aa856908fe080c3e282e9016e096c02282a5106a02bc0dc403f8abe11b41bd40378a8219ac1e78592805700ac01b803f0bf60edc053403f805600dc01f85fb05da0adc10380410bc2106411185571fa617ac7b840438bf60edc23a403f807e00dc2fd802b0086168c2d58a4308ea3eb2021c037005600fc0388043007e00ac261806505620142038c5fb014a3eb47e2856f01261c2c7e580ad1f91014676a8ed90126130c77082c51d85010e01b803f05da00ac15b847f1ed617847d68065098601c201fc0370bf60bb401583d7081e0adc212822702a2081c102800904a22fdc3ff80ba806f031c0288065014219940598043005613a4332807f00ca0b0c160839d048a091c12480c9009e102c20a840d082e119424984730e921c3482784df19a23acc6668dd71db6113c3e481cb16be00fc1d583ad1002024401b80ed025d031e02880a10166010c0158fcd1db208a407d8e07065a031c7e28fcb04b23f1a07dc061173a09941ce87d5039611cc54b8fc508ca18ea028c0430056044c07d801d0786004424d800b00d601441e440fb8056010c07d802f0bce047a07dc02b01f602cc0d180430276179c15a84030b522a143248ee28277100410f801504a903ee08983c10ace156c3ba86ff0536161442a83a0816702cc1eb8043014200ac03285ab0a5e0a4476a40c980ca0c9c29a40c780220f0c00e856b170e15e440c83a4817f14cc2a0848b0a1102ce021802b016616a405f82f51db102fe01580430166131405d80050012008c00e80bf043e100412a40bb8936179c05f809304de15bc05d40bf9daa39c47b583471e5502ee2058113025a088c5f880bb0c3e02fc0f840bb8dfe0e6c2c240b39f6e3f342b780230166050c08981e0808702ec015809d01421994010813b01f61a14010861500ca06f41f285510b5e149c14f81cf048a0e7400a840b0ed61d2423984d1008603240638223029a069409781370cf903ee0108f391ef203ec7f0856b0a9a0efc27a804b1fb60ae42868fdf1cfe157c225413b813a02840108fcd1e5e3dbc0698fcb0ad615341df84f500963f1c15c8fc90abe07e4203842f0532073a069c29d08fa0c2205dc02b013a028433280210b7a3eb40328f6b036201c204ec111013501fe7718e0f1f9a030c20b82290ed620242eb803f034a17747ea81c3162901c61628fb480a7109c088849b09b900ae014805300563ee42d580711f56130c16f85fb056e002402084191eda155c7dd80fb0aca) (q (ReplayFast.packedGroup 6 0xcd40af83e113a1026600185fb03920bb408f8099013e1b544288544813f000c04b840e81330cf4881409785da17ec0e489bd2206047c09683410c0902061498adb0a9e159430740038346000c2fa85610aae072403bc2930ac217d403b8097000e27440d08587092901de14985f500ee01c4003819501b202043218171052e2dc2038c2930ac217d40384097813e0a4c2b085f5032a036417482e3008a2f24337829702e1020614980d9032a15842fa858f052e1af429c84f680ef0a4c2fa8561001e04840d881a104361254022811905d22ad433a4071954204fc0cc82d70929016605a80808007158c0018059024206c40e4804505d208141048a2900be288434181bb001e088c0ac80e5010201dc51480710e8a038c0c8814f0326274c5c54071843a1f4c11d87df042a413c82e812307f60fbc51487b52096070c09f8281012e118c038809915f618cc7c5810d1f19026681090250a3e409a038c2410e320c7c038906d0a39025e25c84c507da025c77e82171d31025e2058433070e14c40d440778bf2026202cca29000601640408077001e02bc02c8121012d02be1e1873f161e06042798504812f06940d180dd012e17e411c879f05d20cd404cc65102ee09e204bc637056a299c0b9868701de076414e8739020d01de0d88121039205d202cc1b1039206ec00780af034a00640a280cd02ce0cc410340038ac6005c001805880bf07240da820280070724272812302ae0fbc104821900061dd40d5804505d2081c11181bb0912012404b81f30e8a038c0c880770131000e001822300be055c104812307de056427281a3016e0d343418a21046e06640c881f30e8a038c0bb80770ca202661998098816f017c0ab800303fa0864104812307de072427281a3068201140cf81c3059209e42fc8239013602da02fc0030446056427281a300be0d343418a21046e06640bb8651042a413c82587b50196072c2d082b481970874065829d13d63752065cdcf042e378a02fc22302ae0d045b1819e8007055c10c820902460ffc1f781590392139410382e9008a0a2c0cf817903860b5c02f8003016e026c0c881f30e8a01dc2ff8098816f2c840c881f3064611ec38b86e50ed62eec83689388007055c091820907de1394001809b056a017403085a104c2392a001c15902460ffc1038157043207241748045051605e40cf82d700be13940018097856a025c0308bc2812f0c7c1b380611da1017e3288925045614c415f400382ae08640e4820705d20114145819f0482070c091809709ca02dc00484f90212000c02e8e970a7a399202cc5631452005c2b18059004a2a844aa81c3051e017c0f4804501fe0ba4100405f80b22a8401281a31722094c53a825f069e032c02f82b48197158c00b81a500b22a840d1802517220d3c1298a7504be05140b382b5019618da0a2c46b0859016610c821b002e01640d5804502fa005c02c81ab0371016610d8563002e1ae40d181bd027e06640e18145069a0b5416b82c900b203fe1118a750f69016653a8241034a1b4c0b380590006017e31b8021016d016653a818d043a1f4c06e865102122cc402f82ab08c6016429e80ff0a4e0bc481b41bd843608641458045037a05f611b817c821302cc1b38108837b0a2c0dcc219043605d20bec63702f906d610c817582ea01120d9c541079a060206ec51b01ba0b820bbca051085046629c84af0d7a07da072c01d001e158c08983c302222c3c0c081770962046407241b18516254a0d5c55d051607b40cf4055803a0f0c587818108e201542528431074506a61d58180834b11c421a838282d71a942d2816b0475027e10c81e9013d05061c1838107a20dca040c1ef0282069c1e984e115fe0204294413d878204f202fcf931cca3e2402f8f8c8323168c2d48fa880030a7400041738b862a7a0b1c6370005057e10c819d04a607fa099c307081104b62fb82eb0d9a047e25986a0821339bc7d083291c0103be07785a70b5a408a082c05d05fd03de2d1903e807300e410140f393923a42077d00f0b4a4052076cf0f208606447d1404b8a9a00842b583bf09ea012a075d08316820f5206fc27b026609f205ac1ef07a6006421540b3842a08f4857905d05e500de2b28036815f044406f40538012014a049c5310afd0246082816e80f703cc05a4055803227e2021c5d5003500fe03d801a807b16a42e3403b87de16ea01ac1810c7a12a200dc02b006a0044075803b070a02cc00d803d0e6200fc0a38f0503aa3c1a01fc73102be15440a383671e0900f60088657059a1f04030815f0aa2078428a847b0121006e01d803501d60e14059801b0022010c0b784a109d60fbc01e8745063e3b34765841f1c7d00f617a80f7034900d601d8385012600ec01a856902be00f401f80550d0e0ff478240558ad2057c53a85b7206607c4269403f807600d401e803f0ad2057c343831308ca11e410e87d308c643ac2ad838b06b20ad41ed83ab1e0e176413386590b2d00fe01d8035007a15a40af855b007e005453a8366807f057c53a84790566087415a90eb00b6083201ec56902be0e14077803d007e3b443a2831e807f069418f82b500b639ba01ec109070a03bc07b4035807600f402a80ed006a378c786817b1e0900d601f80af043a0ad40618035205903b601d80ed0d0e047c2538de5087a) (ReplayFast.packedGroup 6 0x3ad47758e43054e4254053801b145e0332053c01d093617f451e80e50055024e0078eef070a11e42b8870b0036087475a87d3164501c6007832d15fe3b9423284ff06263bba006c5f50abe3bac0538ee9001a005c00a80110056390c05d8dd88073003c11d400d8abe02e47738093019a37640068ef100e200e4015400d8abe024c0668dd90cf20034038802a8173157c15d40718abe024c721820f00e23ba44f882a680e3003c1b4813d1d8a119417d8eee801b01c40068588815b390c772849f1dde3bac0568107017102b67728a2f015a3b9c85b857508ca0eac51d8ec4815b3b940568779003501e603c8ee6815b05ec77440a9801e3ad42348eef01520c4c77240a98ab617f40ac4079858211a475a4073801e0872037c00f07e10166007875080a7003c082403b801e000c01584d5047603bc6ef401b8076014c032800f00360bfc7764053804a3c0a01dc00300763bb2012cecf001e009477c816907b23932012c00f043a11ec08186e51e05007e15a800f8086007c029800f004a054458d8089023212440864053804a003c00f835705da0c2c4de816f0e4e0ebc0a2810c804b0094021c03f0077162c0e4814b09050096007866080470c0416c8e50801f003c00f802302b6000c11381cf05b201743a2808903e5008e001844d003f16ac02980430cda008c39886e7003e08d423f8a2904060b74329820900e62e5a011c02500c2008c03c80ac804b01642d58053001e0eac26b84e3004a00ec3294059804602b402980430cda162c2d58a75001e070c0ed81df0222215c32980c70762168c8144023808619b42d58053001e16f401187310cf6194c06885430e1e04aa029c0e3008729d40018075018100b603080a8801f003c016803f145208fc02c400f801e00b601680c4801f00fc02c81dd047e1564007819f00860b1c11a80e0805b000c06a806f005603b401685a30b52014c8118609208a07ec49680f6805b03542d4802d00a60002076c02d00a61d1206ac03f018b014c3304073826e0174123804d0e2a053403980cf018900b601685a30b52014c4d78e38817b080c0f28204805b00fc0298041017a43c42b2802b0b52168c53a80530cc201ec0f9805d005a40fa05ec03f0b4616a402990450cc2064414e847d09da04a42e78ad080df014c53a405981aa014e029803f00a6052c2c580bc80a70164050805302120bb405088570e4e04341028209001e158c091801907de12e4265814108ca41b419b846080a7014c02c80a10231014e0768059065e0284176806f056e01ec029810d09222c6a037c0ed144201ba076c0ed13790406800820f1d1103b602c82b705da17ec03d869b062a0eba050c003044d016602c80a101d902f608881e28143016405e8101014104461738396820308fc2ac8a29008502f602c81010b161b9c11a847f040602f40508835022a254a080c05901db000c336405980b2038e01f866c80c7000c014405980ea00aa000c059005e057c065800101c6018c322902e81c700bc0328f0680b3000415a402f8002038c017805902be032c04e80ed1d52191472840ed8caa3c5c1d48f1480b30004065855f005e03343a8809b13d63792017c0e3019600040af802f002a420c1fb805902c231cc7878f171bca1ab476940e382be032c0008f61038e3d942ef80e31ece085411d8285209e1f8484a83ab18462f745728ec11ed2397c010850b213d038e2af80e3003a126c06640e382be032c7b08f65000237cc0718ec10042126c18e8e5e81c708a41ad8c490816083c3838e5e800300040af80cb038e03da000c00102be29d438d80cb0e8a07ec07b40018ad6038c53a810103e6066c04d874500020642071c45d0ad6154458784650196057c53a81010222038c01680ec82c3071c0e28e3482bf1ecc2ad856721e2057a01ac0350091057e2ad81598ace1124024c049088e17b41ae867315ae0e3a09fc1c7027d055603285a70835012e02585a507b23a2a07cc1fd004a03e45504071802e01c20a2c157024608241f78098827f071470f413380063eec03a901c809716940ea4019840e09441f6840107fe2ca420e815513ae282c07a823900960062097c5f3087504b61f5888d07d1048641d83ea823f0fa41f585110a4502962b585b0806b15ac2d88113078202942ad8447053600d208cc5a31f0104362d18e868213168c70a410780ba0a1a07fc20f013103f611d80efa12a03ba02cc55f00b103be0e381650a75039e141816a81bb01d4065c0030055024e080848700b3100485b811308de039a01cc4250ac2005c08980dc8033055c10d821902460ffc1fd85f1167e005c01c80cb07e60164049804500320dca06ec36d03f22d5a066c73f161e044421f40398be2048c1fd80170ac2140c01c82950519006600c80fd02c206ec06640cb82460fec1f9809302ae086c10c8159002e158406583d5052a0e0424b80450c2e1a0c32840cb8be215840d081990cd2125201cc0390432123c0ce4039807202f610d8132807300e40d040b78822110c3dc87bd20ba42bc1c38ad3017901660f58b7c80af07bc0d383d300b20b4c168859f0eca015a05aca97066e41b2057c469025d027e1f78122813301742a4906c806f00dc1e08180812f17ec0e4840f05da047c04b88051442172a001c00305da072404c85610526036425e9103000e)))) (q (q (ReplayFast.packedGroup 6 0x402c0198e1b090a092c7f64081803217d40848041039201de04080770aad020600389d1081e440c17684bd036e02041fc407f800600ac03a808300fe0104004800701ee0aec059902f02fe4052041c07f0006089c03d802f014a007c02e8e9880ff000c01580190bea010403f807b01062cfc0e880a700da03cc071408380fe01ec004800701ee2b3c00f805d1d4e05fc0368e9680ff0064004800700fe05fc3bc8041000e0aec03680730252404a03fc0f70082001c15d80d3205a074403f900c8033042402080070032020c06a8091021a04240278ff9010a3ebc234807b0246055c04b8e8507de082405a8ffe810b11a40848283010a01f403d8e85168e28f2042c4690109024600c80830212013c06a8041000e06cc004800702fe11a40848041012202e43ba8fea812304240208009000e28644a680db215e01f419f877501223a2a06ac109008200240038f3f02fe3cec3ba80db1e89020e02080070576042c0418003003200ac03a810f022204940e280d51c6213fc81741118012001c815817f00fe4042087c075159e40ec06a90368217020c00c80410012001c15d8f511ea605fc29b8f488107020c03d801902163d6c1b18e5c82170104004800702fe1dd403980b302523d3a041c0830006089c00c80410216133c0e8802f01a64102085c0190082001c08585f9167e02cc80c410b8082001c03980b302524092060c0d10035020e03d80190082001c04185f9167e074406380b3098a04ca041c003044e11a403980c701820c04262847d1d5d006608580cb0032010400380b30212026415d818900fa020c7a280b908fa196c31a84651e8e3cec02080070c59020e04c90af08d2031c5e28a970972402c1f683eb22060bb404140198082001c05980cb0031043615d807c80330104084800703a23cec04c82bb08d2031c857807d152e12e47f683eb137a0bb400c410b8212013c065c0f701950426004803f0b16052c13881c9008a0ba415482330b2209e40c581fe81fb01040e8403380ca0104003810b049201a438783ef06fe0e0c1d584650066273407e4105828e01f2081c465018904061cf8f9a81fb042c5dc8242801f003c07e40f7801e1702077c00f02d103b6007867680ff003c03f40e7801e0522072c00f0a79038600784d481b7003c1b340d7801e0bda068c00f13d5031e00782b8818b003c15540c1801e09ca054c00f14a10266007823c811b003c1164055801e1a42027c08d1fd23d0c00780c100aa385c054807d09860264744801500ca3e0c162810b053e013c803840b07de15ac5ad840f021e07d41ef811712fd015604c8e89002a02a40468fe9078605b40c0854100a902660608fb301323d0a046c0a900fa130c032808d1f05026603380a900fa400408083f50131030600780a900fa005c2b18526815302a47d984e51d1205147a140a9801e02a47f49001018240242fd840f05da26f488185670412088c1168ffb0fce197a060c00f01523fa480081830182401c153909502d2044c744804915ca3fec08781c304b2315c1118438818302a47f485f90c4207440068f830082036a054d00102a63e0a052c00f063d021e00782e480fb003c03e8fad043a139405481ce80fb003c03e8fe31e7a021c7f98469018d021e04380e080fb3cf40528fef00fa0a0c7f98087018a3a0c70881cd007242545728ff080fb003c0528fef01823fcc062807d1c2103060528fef1e7a035c70886ad1ef9029679e855b0ace0f040528ae108e6030437f8ff308d206bc59181c30f961c8c2ce40c19e7a0a0c37f8ff2814b0cb40c180a51fea001401083691efa119423e80c106c102ce00780b2810f157c0438fe3001e00540734087801e03442678fef1efa3cf42fa8015018a38442af84e504823eb43898761039a13bc54c826310020a0410480cf075613ec04385b50a160c5c2c7827881a3003c00a908301820ad2062c0e5018a03441fb8fe2818b003c008855f018a3f8c073c0b31ef903160078e830abe0f0c39f8b0f09e61194236827308e6132413580c481cb03940688fe281cb03947be40d1801e00442af80d108ca0e041d58451001a41ac03f8f7c81af003c2348283065a035c7f7856b07c63fd2072c00f0786142c1e481bf1fe9038e0078240814b3df42b58e111f5a17e456a80a51fde3fcc3568f3c80df01bc59140e18152007a06ac00f06a5034600780c784e611ec7be40c5801a016c00f40c180c2003205dc061003d02e600782fa815b0c2c84f4037827a00da054c05d1d0501e600782fe80e3003c10a400d801a003c772822d0f7601c42218ee6801b003400d807900e33bac05480111bb23ad400b802b002a01c4778861b0036003405640a9801e02a477280b901663b1205cc0711de202e400d85631dd600ac30d8eb4815302e400d80711de23ad477584690152158c073802a8153003c0388ef10172006c77586a51d6a11a40548eef006e3ba401c85df0a5a05ac3fe87df0b7e0a0c30c802a8173003c0388ef10abe08f4857821d152e0c0423290b71c8502a600780a90abe00341b38ee48153003c0388ef104761f7c315801b01523ad477484690cb62eac3034093820e007a038c093014e390c0078eef00e204740b48dd91dd2129c77240a7801e0f62049c0931dca15ac2074093801e0c7c762407180e2024c772801d0936) (ReplayFast.packedGroup 6 0x240208089125a04fc23b802c801b0024050800d00b20104713400d801a00240208089005b17a46e4400d8c360024107805d03ce01047128e23098a00340984025801201640208e208047002400980a10046034477e40238012002c001802b002603440398ef70c3600942af802306023912014c07900c200ea009c013014e00bc0058009000600a40438385006626e401680f71d4900ce00480a10ab624b40118ead0c363aba017c00901a2004c0058009000600a400480f7010e01e402c8073005e24b481e8283015d00be71b80411e25008e2ba84010e0e42dc02b838d08520b3a009c55f0bea016c2ab80a700260024001802901ee021c03c8099215e023487c8039212a17d401782dd00b6157c00484c501a22a5c02a84650d460a243138b5d0502046c0c382090386080c05e8bf10b4204e472740138012000c01480a11d56021c75785651d5227244f385df0ff6008c31480411ba1002e00481470026000c01580751eb202a458b800b1ea200c46f68009125a0cb40088f571e92005c0ae8eb88027002c0048003005601d4009803f1ec23d7c01c808d013201c484a90f9215e413c3588def098a2bbc54780331e960b74205801d02861554017403f8012000c0158013007201c484a904f0d62010c01f400d85ba0032021c099215e010c1bc8ac50a3a034c0368f4e8087010c6e98df10672379a021c099215e2b1423983cb0a3a034c0688ebe807f002403a80731ed204a479440138bf200bc16e800b0012000c0158075125a3d8426280a901c6010c3a48f23008e0c3c009403180b20022009c04b1d75002e0658009803e00c401f80310012002c37384e50c6d002e018858b009a15640288013192619c4029800b0fde06b402282e9024d0146018800900a218da026c14b00630024082400d8bea00c41028207001a01341a8405b807a157c0374007800e037a01dc0070075003e003800e80af001c84f4051800e0142029c0072139013e00384e68097001c1184043800e0382020c007135d00c600380d88033001c5a04017800e41aa005c00700150036003827e8013010c00382b7001a005c0048f41098a00642a9855f025e013a00cc1d11e8a035c78e4009800e0adc00680090056131400c8007056e075c03b809b020e16540394017800e0adc006802d002e3a0479d80310bf210ec16e809480633a047f58007056e0034004802b098a04c407882dd0a42013a00bc007001200ac01680170ab601cc0528093135e00c47c04017805a024c00389af001200ac15b800d00e6038c04380170eea00c41878e8680630c04742813b1b8d005e02590028013005c0ab82090ac628a40538008802f001c0ab82190436005c09180570356017c02280f90d0610ec229803110821832016c70708020fac288802d0e420b3c1778574805b001c056870708020fac2888015216e0df42ad82ef07ce14e4075812c801b00b47db800d00fa158c00b82ba805b02040298083005900360208fed000e003422b8e1a801b01fc746808500b60032042c00700fe3a3484184270042005c58190051f6e3ffc0e684db030901fe03f8083005a020203fc35f1f6d000606e800080ef157c0664069802a03a2026c00715f100c60038276805b01dc00680311c3600b403f4031800e01dc00e800a805b01846bb8d7b039a1a041b8820905f202147468f87200a082c01683ef080201a403e402d829e01841229107048e1c34045808f019e04d43178031005a02ac0cb804d076a0ecc15e850109760c6c3d14077801a005400880171d1a386c7db80771ffe021606490048107001c00a908301033fb4020cf8701063a3400a8081009e11ec0204083a00a1434052807c8103157c059407f80ee3ffa02dc05b0c4901ee003908280ef04142ad805300df42dc20087210241014e0538e8c808301bc7a3403d800e0ada019c26d01620972017c00708750066063804e8013027c3318e86800f00cc03b807500320104003802f00f6002403f80db057600f402980811e4211942348e67031e3e62004c07b00120064020800705763e22040c019020101fe03b807b006601d400c8041000e02dc7ce407b801201dc020802f0eea00cc03a801900e61f4c02c807b00fe3e4c6fb85ef152d01fe03b801900a6021c737402f80ee00640208007005e0aec7ca807b00a639a201ec03300ee01d400c8041000e031415d8af0805f00cc07b8076801300cc03b8075007a00bc03987d30012119454b4009803201dc02080330012001c0bf80390fba01641e48b0f075637ec4128dfc807b0024003803d00ca039a01ec03300ee01d400c80fd008200240038f9b1f3a13140bf8f95038e00f4062822308ca03b45878df880ef00640848041000e01dc15d8f7c80ef042400c807b014e398a019c02b000600640848f1d006601f403d81451cc500ce01580030032042478e81c90082130c063804f0bea01da00cc0330102006403f82ed220626f420785f502120e241d780f506960d541ee869b0c960aba03fc07f0212089403e403380fe042408280190bea00cc0208557000e047c48884c5003217d4020807f0212038c06282cd08ca00343138b5d04d213c2019c07f003217d40848081005601040038f47200a00cc03e855700f6047c74683ef01fd00ce03f8109010200ac8028f470082130c0aa80d71d1a)) (q (ReplayFast.packedGroup 4 0x2c00880130bea00a200bc00d0c6e007a008c009001a004400e83c3002e00042628019170e0e942bc8bc6803315440114013818e0302007c013001a003c05d8019007a009200cc63f001d004e00980090036003a009c041001a006400486410bf2002401e80031c0e38c46f68e2b0026186c71487791c590096783806d1d91006e02c801a8047040c587400f8012000c015803d001a00940088017001e40541488efc801f00940088017004e0034039800f005a0bf406180231de900b60048f891de60ce4809400f804a004400b800d001213fc0078ef30a8e4032007c009004a004400b807309fe17e4061800f1de900960068031003e019470e40238032008c1488efa8047006400480030056071c07282911d8d0066004800d004a006400180411c3a321c6418e0700e603dc0114019804a152c0208025007a006407d8e268033019c00c8e270eaa013a012c00d004a00640a380a71d4100960068e251c5e2534700402388f243ac3e98b9f07162cf42318499086e140426c83ba8037018c0044013801e0022006c009000600ac00680090142027400680ef0226002405d806b002617d403b84bf11ca038c02c87611b862b946f04013801a044c004800b0036016409281c3038e315c01a8dde801b002c0098009000600ac0118025001a) (q (ReplayFast.packedGroup 2 0x14cc2b3855b08921de40038005064a122c05140078ace156c1de846500d213d40068b9908e6117c0b187d48007003c0af800f000e003c0048003005601ec00a8011001200340a3803101c638a46e58e2b0ec2180a003c0090346005c00a800b0ab6111c01b83690092185c2fa866f000d002e0048001098a) (ReplayFast.packedGroup 1 0x1e00240068003000a015c00384f517320004239863708b5001e002856b017e015c00b4005800a008400540058a82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35435 : (runProg 6 (evenMask 217) (s35435,get4 s35435 0) p35435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h41 h50 h51 h55 h57 h69 h74 h75 h77 h85 h89 h98 h105 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35435 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3816,(R Z7624 u118 118),(R u1 Z13 1)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5150,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u98 Z1957 98),Z5813,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2959,(R Z6777 u75 75),Z2959,Z2959⟩⟩,⟨⟨Z289,Z4189,Z289,Z289⟩,⟨Z1307,Z5298,Z1307,Z1307⟩,⟨Z2209,Z5996,Z2209,Z2209⟩,⟨Z3113,Z6962,Z3113,Z3113⟩⟩,⟨⟨Z531,Z4681,Z531,Z531⟩,⟨(R u32 Z1534 32),Z5508,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2403 48),(R Z6200 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3331,(R Z7147 u118 118),Z3331,Z3331⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4957,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5693,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6572,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3539,(R (R Z7327 u75 75) u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R Z7789 u118 118),(R u65 Z127 65)⟩,⟨(R Z1147 u118 118),Z5189,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2007,Z5836,Z2007,Z2007⟩,⟨Z2994,(R Z6851 u118 118),Z2994,Z2994⟩⟩,⟨⟨Z314,Z4301,Z314,Z314⟩,⟨(R Z1382 u25 25),Z5337,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u48 Z2260 48),(R Z6036 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3157 u117 117),Z7014,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u13 Z621 13),Z4751,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u32 Z1577 32),Z5564,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2437 112),(R Z6242 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3393,(R (R Z7180 u74 74) u75 75),Z3393,Z3393⟩⟩,⟨⟨(R Z934 u81 81),Z5036,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1812 u97 97),Z5727,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2680,(R Z6654 u118 118),Z2680,Z2680⟩,⟨Z3618,(R Z7386 u75 75),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z179,Z3881,Z7840,Z179⟩,⟨(R u32 Z1209 32),Z5240,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),Z5861,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3032,Z6887,Z3032,Z3032⟩⟩,⟨⟨Z345,Z4461,Z345,Z345⟩,⟨(R u32 Z1430 32),Z5381,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u41 Z2312 41),Z6098,(R u41 Z2312 41),(R u41 Z2312 41)⟩,⟨Z3211,(R Z7052 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z689,Z4848,Z689,Z689⟩,⟨(R u32 Z1628 32),Z5597,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2481 112),Z6349,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3436,(R (R Z7222 u74 74) u118 118),Z3436,Z3436⟩⟩,⟨⟨(R Z988 u81 81),Z5066,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u98 Z1847 98),Z5759,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2757 u50 50),Z6712,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3670,Z7537,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z4037,(R u13 (R u1 Z205 1) 13),(R u13 (R u1 Z205 1) 13)⟩,⟨(R u96 Z1245 96),Z5263,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R Z5934 u118 118),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,⟨Z3077,(R Z6918 u75 75),Z3077,Z3077⟩⟩,⟨⟨Z400,Z4601,Z400,Z400⟩,⟨(R (R Z1488 u21 21) u25 25),Z5411,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u48 Z2360 48),Z6140,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7093,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z770,Z4915,Z770,Z770⟩,⟨(R u96 Z1654 96),Z5648,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2557 113),Z6416,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,(R Z7282 u74 74),Z3496,Z3496⟩⟩,⟨⟨Z1023,Z5116,Z1023,Z1023⟩,⟨(R Z1896 u33 33),Z5784,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u55 Z2843 55),(R Z6743 u118 118),(R u55 Z2843 55),(R u55 Z2843 55)⟩,⟨Z3761,Z7566,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,Z7631,(R u65 Z25 65)⟩,⟨Z1095,Z5165,Z1095,Z1095⟩,⟨(R Z1974 u118 118),Z5823,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6801 u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z295 u69 69),Z4209,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1333,Z5304,Z1333,Z1333⟩,⟨(R (R Z2237 u75 75) u105 105),Z6000,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3120,Z6968,Z3120,Z3120⟩⟩,⟨⟨Z565,Z4697,Z565,Z565⟩,⟨(R u96 Z1548 96),Z5537,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2408 48),(R Z6210 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3339,(R Z7158 u118 118),Z3339,Z3339⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4985,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5698,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2664,(R Z6584 u118 118),Z2664,Z2664⟩,⟨Z3566,(R Z7362 u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z158,Z3863,(R Z7803 u118 118),Z158⟩,⟨(R u55 Z1167 55),Z5197,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2018,Z5845,Z2018,Z2018⟩,⟨Z2998,Z6857,Z2998,Z2998⟩⟩,⟨⟨(R Z321 u3 3),Z4349,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u89 Z1397 89),Z5357,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2274 112),Z6048,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3167,Z7026,Z3167,Z3167⟩⟩,⟨⟨(R u13 Z633 13),Z4763,(R u13 Z633 13),(R u13 Z633 13)⟩,⟨(R u32 Z1581 32),Z5574,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2466 48),(R Z6262 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3399,(R (R Z7187 u74 74) u75 75),Z3399,Z3399⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5046,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1817 u97 97),Z5733,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u55 (R u49 Z2692 49) 55),Z6666,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3644,(R (R Z7391 u75 75) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z185,Z3977,Z185,Z185⟩,⟨(R u32 Z1216 32),Z5247,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),Z5865,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3042,Z6895,Z3042,Z3042⟩⟩,⟨⟨(R Z349 u69 69),Z4497,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1444 96),Z5391,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2329,(R Z6106 u75 75),Z2329,Z2329⟩,⟨(R u55 Z3228 55),(R Z7060 u75 75),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R Z721 u77 77),Z4865,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1642 32),Z5624,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2485 112),Z6366,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3445,(R Z7257 u74 74),Z3445,Z3445⟩⟩,⟨⟨Z996,Z5070,Z996,Z996⟩,⟨Z1853,Z5767,Z1853,Z1853⟩,⟨(R u55 Z2795 55),Z6722,(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3694,Z7543,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z249,Z4053,Z249,Z249⟩,⟨(R u89 Z1286 89),Z5267,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u41 Z2146 41),Z5954,(R u41 Z2146 41),(R u41 Z2146 41)⟩,⟨Z3082,(R Z6926 u75 75),Z3082,Z3082⟩⟩,⟨⟨Z405,Z4621,Z405,Z405⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5415,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u48 Z2364 48),Z6158,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3317,Z7101,Z3317,Z3317⟩⟩,⟨⟨(R Z774 u77 77),Z4924,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1658 96),Z5661,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2605 113),Z6428,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3503,(R Z7292 u74 74),Z3503,Z3503⟩⟩,⟨⟨Z1028,Z5132,Z1028,Z1028⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5788,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z6750 u74 74),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3765,Z7602,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3842,Z7773,(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1116 u21 21),Z5178,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u55 Z1989 55),Z5827,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2983,Z6810,Z2983,Z2983⟩⟩,⟨⟨Z299,Z4229,Z299,Z299⟩,⟨(R u89 Z1340 89),Z5308,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z6012 u118 118),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨(R Z3130 u57 57),Z7003,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z590,Z4713,Z590,Z590⟩,⟨(R u96 Z1558 96),Z5547,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2429 112),(R Z6224 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3357,(R Z7164 u118 118),Z3357,Z3357⟩⟩,⟨⟨Z923,Z4999,Z923,Z923⟩,⟨Z1798,Z5704,Z1798,Z1798⟩,⟨Z2672,Z6598,Z2672,Z2672⟩,⟨Z3577,(R Z7368 u75 75),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3869,(R Z7809 u118 118),(R (R Z162 u2 2) u3 3)⟩,⟨(R u85 Z1177 85),Z5211,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2027 u119 119),Z5853,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3009,Z6862,Z3009,Z3009⟩⟩,⟨⟨Z331,Z4397,Z331,Z331⟩,⟨Z1413,Z5362,Z1413,Z1413⟩,⟨(R u112 Z2281 112),Z6078,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3182,(R (R Z7037 u74 74) u75 75),Z3182,Z3182⟩⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z4779,(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,⟨(R u96 Z1601 96),Z5581,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2473 112),(R (R Z6274 u75 75) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3420,(R Z7209 u74 74),Z3420,Z3420⟩⟩,⟨⟨Z971,Z5054,Z971,Z971⟩,⟨Z1828,Z5742,Z1828,Z1828⟩,⟨Z2738,(R Z6678 u118 118),Z2738,Z2738⟩,⟨Z3651,(R Z7496 u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z189,Z4001,Z189,Z189⟩,⟨(R u96 Z1229 96),Z5254,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),Z5869,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3048,Z6900,Z3048,Z3048⟩⟩,⟨⟨Z354,Z4521,Z354,Z354⟩,⟨(R u96 Z1451 96),Z5403,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2344 u77 77) u105 105),Z6115,(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3260,(R Z7066 u75 75),Z3260,Z3260⟩⟩,⟨⟨(R u13 Z736 13),Z4889,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u96 Z1646 96),Z5635,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2506 113),Z6380,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,(R Z7266 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z1011,Z5078,Z1011,Z1011⟩,⟨(R u98 Z1859 98),Z5775,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u55 Z2807 55),Z6730,(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3703,Z7554,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z267,Z4117,Z267,Z267⟩,⟨(R u89 Z1293 89),Z5280,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z5962 u74 74),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3100,Z6946,Z3100,Z3100⟩⟩,⟨⟨Z478,Z4645,Z478,Z478⟩,⟨(R u32 Z1520 32),Z5459,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2378 112),Z6166,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3321,Z7106,Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4932,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1752 98),Z5671,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2626 u119 119),Z6440,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3509,(R Z7314 u75 75),Z3509,Z3509⟩⟩,⟨⟨Z1036,Z5141,Z1036,Z1036⟩,⟨Z1927,Z5801,Z1927,Z1927⟩,⟨(R u113 Z2921 113),(R Z6762 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3773,(R Z7607 u118 118),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3854,Z7784,(R u65 Z115 65)⟩,⟨(R u85 Z1122 85),Z5183,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u55 Z1994 55),Z5832,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z2989,Z6816,Z2989,Z2989⟩⟩,⟨⟨Z304,Z4245,Z304,Z304⟩,⟨Z1360,Z5330,Z1360,Z1360⟩,⟨(R u48 Z2253 48),Z6026,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3152 u117 117),Z7008,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4729,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1573 32),Z5560,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2433 112),(R Z6232 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3380,Z7172,Z3380,Z3380⟩⟩,⟨⟨(R Z930 u81 81),Z5015,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1808,Z5713,Z1808,Z1808⟩,⟨Z2676,Z6620,Z2676,Z2676⟩,⟨Z3614,(R Z7374 u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z173,Z3877,Z7816,Z173⟩,⟨(R Z1199 u119 119),Z5229,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2039 48),Z5857,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6877 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z335,Z4417,Z335,Z335⟩,⟨(R u32 Z1420 32),Z5370,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2295,Z6090,Z2295,Z2295⟩,⟨(R Z3206 u118 118),(R Z7045 u74 74),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u13 Z677 13),Z4820,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1605 96),Z5585,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2477 112),(R Z6286 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3430,(R Z7214 u74 74),Z3430,Z3430⟩⟩,⟨⟨(R Z983 u81 81),Z5060,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1843,Z5746,Z1843,Z1843⟩,⟨Z2750,(R Z6688 u118 118),Z2750,Z2750⟩,⟨Z3663,Z7531,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z193,Z4021,Z193,Z193⟩,⟨(R u96 Z1238 96),Z5259,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),Z5874,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3052,(R Z6908 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z378,Z4537,Z378,Z378⟩,⟨(R u96 Z1458 96),Z5407,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2349 48),Z6120,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7087,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u13 Z740 13),Z4903,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u96 Z1650 96),Z5643,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2550 113),Z6396,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3489,(R Z7271 u74 74),Z3489,Z3489⟩⟩,⟨⟨Z1016,Z5091,Z1016,Z1016⟩,⟨Z1873,Z5779,Z1873,Z1873⟩,⟨(R u55 (R Z2812 u51 51) 55),Z6735,(R u55 (R Z2812 u51 51) 55),(R u55 (R Z2812 u51 51) 55)⟩,⟨Z3756,(R Z7559 u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4165,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5291,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u41 Z2203 41),Z5974,(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3105,(R Z6954 u118 118),Z3105,Z3105⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4665,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1530 32),Z5480,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2388 112),(R Z6178 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3325,Z7142,Z3325,Z3325⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4940,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1757 98),Z5684,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2647,Z6446,Z2647,Z2647⟩,⟨Z3528,(R Z7319 u75 75),Z3528,Z3528⟩⟩,⟨⟨Z1040,Z5145,Z1040,Z1040⟩,⟨(R Z1950 u34 34),Z5808,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z6771 u75 75),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,⟨Z3799,(R Z7618 u118 118),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3820,(R Z7625 u118 118),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5152,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1959,Z5814,Z1959,Z1959⟩,⟨Z2962,Z6793,Z2962,Z2962⟩⟩,⟨⟨Z292,Z4193,Z292,Z292⟩,⟨Z1327,Z5299,Z1327,Z1327⟩,⟨Z2223,Z5997,Z2223,Z2223⟩,⟨Z3114,Z6963,Z3114,Z3114⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4685,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),Z5513,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2404 48),(R Z6201 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3333,Z7149,Z3333,Z3333⟩⟩,⟨⟨Z883,Z4973,Z883,Z883⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5694,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6578,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3540,(R Z7329 u75 75),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R Z7790 u118 118),(R u65 Z130 65)⟩,⟨Z1148,Z5191,Z1148,Z1148⟩,⟨Z2010,Z5837,Z2010,Z2010⟩,⟨Z2995,Z6853,Z2995,Z2995⟩⟩,⟨⟨Z315,Z4309,Z315,Z315⟩,⟨Z1385,Z5351,Z1385,Z1385⟩,⟨(R u48 Z2261 48),(R Z6038 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,(R Z7022 u118 118),Z3158,Z3158⟩⟩,⟨⟨(R u13 Z622 13),Z4757,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1578 32),Z5565,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2457 48),(R Z6244 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3394,(R (R Z7182 u74 74) u75 75),Z3394,Z3394⟩⟩,⟨⟨Z936,Z5038,Z936,Z936⟩,⟨(R Z1813 u97 97),Z5730,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u55 (R u49 Z2682 49) 55),(R Z6656 u118 118),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,⟨Z3619,(R Z7387 u75 75),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z180,Z3885,Z7842,Z180⟩,⟨(R u32 Z1210 32),Z5241,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),Z5862,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3034,Z6888,Z3034,Z3034⟩⟩,⟨⟨Z346,Z4465,Z346,Z346⟩,⟨(R u32 Z1431 32),Z5386,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u41 (R u13 Z2313 13) 41),Z6100,(R u41 (R u13 Z2313 13) 41),(R u41 (R u13 Z2313 13) 41)⟩,⟨(R u55 Z3222 55),(R Z7054 u75 75),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z697,Z4854,Z697,Z697⟩,⟨(R u32 Z1629 32),Z5603,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2482 112),Z6350,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3437,(R Z7224 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z989,Z5067,Z989,Z989⟩,⟨(R u98 Z1848 98),Z5760,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2759 u50 50),Z6713,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3672,Z7538,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4041,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1247 96),Z5264,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z5942,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨Z3078,(R Z6919 u75 75),Z3078,Z3078⟩⟩,⟨⟨Z401,Z4605,Z401,Z401⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5412,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u48 Z2361 48),Z6148,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7094,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z4916,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u96 Z1655 96),Z5649,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6418,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3498,(R (R Z7285 u74 74) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z1024,Z5120,Z1024,Z1024⟩,⟨(R Z1897 u33 33),Z5785,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u55 Z2844 55),Z6746,(R u55 Z2844 55),(R u55 Z2844 55)⟩,⟨Z3762,Z7597,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3825,Z7632,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1108,Z5171,Z1108,Z1108⟩,⟨Z1977,Z5824,Z1977,Z1977⟩,⟨(R (R Z2971 u50 50) u57 57),Z6803,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z296 u69 69),Z4213,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u89 Z1335 89),Z5305,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2238 u75 75) u105 105),Z6006,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3121,Z6969,Z3121,Z3121⟩⟩,⟨⟨Z567,Z4701,Z567,Z567⟩,⟨(R u96 Z1549 96),Z5540,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2410 48),(R Z6212 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3341,Z7160,Z3341,Z3341⟩⟩,⟨⟨Z920,Z4992,Z920,Z920⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5699,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2668,Z6592,Z2668,Z2668⟩,⟨Z3572,(R Z7364 u75 75),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z159,Z3864,Z7805,Z159⟩,⟨(R u55 Z1168 55),Z5198,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z2021,Z5848,Z2021,Z2021⟩,⟨Z2999,(R Z6858 u118 118),Z2999,Z2999⟩⟩,⟨⟨(R Z322 u3 3),Z4353,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u89 Z1399 89),Z5358,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2275 112),Z6050,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3175,(R Z7030 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u13 Z634 13),Z4773,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u32 Z1582 32),Z5576,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2467 48),(R Z6264 u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3412,(R Z7202 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z967,Z5049,Z967,Z967⟩,⟨Z1818,Z5738,Z1818,Z1818⟩,⟨(R u55 (R u49 Z2693 49) 55),Z6668,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,⟨Z3645,Z7492,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z186,Z3981,Z186,Z186⟩,⟨(R u32 Z1218 32),Z5248,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),Z5866,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3043,(R Z6896 u118 118),Z3043,Z3043⟩⟩,⟨⟨(R Z350 u69 69),Z4501,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1445 96),Z5393,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2335,(R Z6108 u75 75),Z2335,Z2335⟩,⟨Z3234,(R Z7062 u75 75),Z3234,Z3234⟩⟩,⟨⟨(R Z723 u74 74),Z4875,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1643 96),Z5625,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2487 112),Z6372,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3446,(R Z7259 u74 74),Z3446,Z3446⟩⟩,⟨⟨Z999,Z5071,Z999,Z999⟩,⟨Z1854,Z5769,Z1854,Z1854⟩,⟨(R u55 Z2796 55),Z6723,(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3697,Z7544,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z261,Z4097,Z261,Z261⟩,⟨(R u89 Z1287 89),Z5271,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R Z2162 u34 34),Z5956,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3086,(R (R Z6927 u75 75) u118 118),Z3086,Z3086⟩⟩,⟨⟨Z471,Z4625,Z471,Z471⟩,⟨(R u85 Z1507 85),Z5416,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2375 112),Z6160,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,(R Z7102 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R Z775 u75 75),Z4926,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u98 Z1749 98),Z5666,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2615 113),(R Z6430 u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3505,(R Z7307 u75 75),Z3505,Z3505⟩⟩,⟨⟨Z1029,Z5133,Z1029,Z1029⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5794,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2888 u118 118) u119 119),(R Z6755 u74 74),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3767,Z7603,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3847,Z7774,(R u65 Z67 65)⟩,⟨(R Z1119 u21 21),Z5179,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1990,Z5828,Z1990,Z1990⟩,⟨Z2984,Z6812,Z2984,Z2984⟩⟩,⟨⟨Z300,Z4233,Z300,Z300⟩,⟨(R u89 Z1342 89),Z5309,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2243 48),Z6020,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3131 u57 57),(R Z7004 u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z591,Z4717,Z591,Z591⟩,⟨(R u96 Z1559 96),Z5548,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2430 112),(R Z6226 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3359,(R Z7165 u118 118),Z3359,Z3359⟩⟩,⟨⟨Z924,Z5001,Z924,Z924⟩,⟨Z1799,Z5706,Z1799,Z1799⟩,⟨Z2673,Z6600,Z2673,Z2673⟩,⟨Z3589,(R Z7369 u75 75),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3871,(R Z7810 u118 118),(R (R Z163 u2 2) u3 3)⟩,⟨(R u85 Z1185 85),Z5217,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2028 u119 119),Z5854,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3018,Z6871,Z3018,Z3018⟩⟩,⟨⟨Z332,Z4401,Z332,Z332⟩,⟨(R u32 Z1414 32),Z5363,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2285 112),Z6080,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3184,(R Z7039 u74 74),Z3184,Z3184⟩⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z4793,(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,⟨(R u96 Z1602 96),Z5582,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2474 112),(R (R Z6276 u75 75) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3424,(R (R Z7210 u74 74) u118 118),Z3424,Z3424⟩⟩,⟨⟨Z979,Z5055,Z979,Z979⟩,⟨Z1837,Z5743,Z1837,Z1837⟩,⟨Z2743,(R Z6680 u118 118),Z2743,Z2743⟩,⟨Z3654,Z7498,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z190,Z4005,Z190,Z190⟩,⟨(R u96 Z1232 96),Z5255,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),Z5870,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3049,(R (R Z6901 u74 74) u75 75),Z3049,Z3049⟩⟩,⟨⟨Z374,Z4525,Z374,Z374⟩,⟨(R u96 Z1452 96),Z5404,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2345 u77 77),Z6116,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R Z3261 u119 119),(R Z7067 u75 75),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u13 Z737 13),Z4898,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u96 Z1647 96),Z5637,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2508 113),(R Z6382 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,(R (R Z7267 u74 74) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z1012,Z5083,Z1012,Z1012⟩,⟨(R u98 Z1860 98),Z5776,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u55 (R Z2808 u51 51) 55),(R Z6731 u74 74),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,⟨Z3704,Z7555,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4121,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u89 Z1296 89),Z5283,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨Z2189,(R Z5964 u74 74),Z2189,Z2189⟩,⟨Z3101,Z6950,Z3101,Z3101⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4649,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1521 32),Z5464,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2385 112),Z6168,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3322,Z7137,Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4933,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 Z1753 98),Z5679,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2628,Z6442,Z2628,Z2628⟩,⟨Z3510,(R (R Z7315 u75 75) u118 118),Z3510,Z3510⟩⟩,⟨⟨Z1037,Z5142,Z1037,Z1037⟩,⟨Z1932,Z5805,Z1932,Z1932⟩,⟨(R u113 Z2924 113),(R Z6763 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3774,Z7609,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3855,Z7785,(R u65 Z117 65)⟩,⟨(R u85 Z1126 85),Z5184,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1995,Z5833,Z1995,Z1995⟩,⟨Z2990,Z6817,Z2990,Z2990⟩⟩,⟨⟨Z308,Z4249,Z308,Z308⟩,⟨Z1379,Z5332,Z1379,Z1379⟩,⟨(R u48 Z2254 48),Z6028,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3153 u117 117),Z7010,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z616 u75 75),Z4741,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1574 32),Z5561,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2434 112),(R Z6238 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3384,(R (R Z7174 u74 74) u75 75),Z3384,Z3384⟩⟩,⟨⟨(R Z931 u81 81),Z5028,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1809,Z5714,Z1809,Z1809⟩,⟨Z2677,Z6624,Z2677,Z2677⟩,⟨Z3615,(R Z7375 u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z174,Z3878,Z7817,Z174⟩,⟨Z1201,Z5230,Z1201,Z1201⟩,⟨(R u48 Z2041 48),Z5858,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3026,Z6882,Z3026,Z3026⟩⟩,⟨⟨Z336,Z4445,Z336,Z336⟩,⟨(R u32 Z1424 32),Z5374,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u41 (R u13 Z2302 13) 41),Z6092,(R u41 (R u13 Z2302 13) 41),(R u41 (R u13 Z2302 13) 41)⟩,⟨Z3207,(R Z7047 u74 74),Z3207,Z3207⟩⟩,⟨⟨(R u13 Z678 13),Z4831,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1606 96),Z5586,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2478 112),(R Z6288 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3432,(R Z7218 u74 74),Z3432,Z3432⟩⟩,⟨⟨(R Z984 u81 81),Z5061,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1844 u34 34),Z5747,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2754,Z6704,Z2754,Z2754⟩,⟨Z3665,Z7533,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4025,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1241 96),Z5260,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),(R Z5887 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3054,(R Z6909 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z379,Z4545,Z379,Z379⟩,⟨Z1463,Z5408,Z1463,Z1463⟩,⟨(R u48 Z2351 48),Z6134,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7089,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z742,Z4904,Z742,Z742⟩,⟨(R u96 Z1651 96),Z5644,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6398,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3491,(R (R Z7278 u74 74) u118 118),Z3491,Z3491⟩⟩,⟨⟨Z1017,Z5092,Z1017,Z1017⟩,⟨Z1886,Z5780,Z1886,Z1886⟩,⟨(R u55 (R Z2813 u51 51) 55),Z6739,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,⟨Z3758,(R Z7560 u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z285,Z4169,Z285,Z285⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5292,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u41 Z2204 41),Z5978,(R u41 Z2204 41),(R u41 Z2204 41)⟩,⟨Z3107,Z6956,Z3107,Z3107⟩⟩,⟨⟨Z518,Z4669,Z518,Z518⟩,⟨(R u32 Z1531 32),Z5482,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2389 112),(R Z6182 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3326,Z7143,Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4942,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5686,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2648,Z6447,Z2648,Z2648⟩,⟨Z3531,(R Z7323 u75 75),Z3531,Z3531⟩⟩,⟨⟨Z1041,Z5146,Z1041,Z1041⟩,⟨(R u98 Z1951 98),Z5809,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z6773 u75 75),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,⟨Z3800,Z7620,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R Z7626 u118 118),(R u65 Z19 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5160,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u98 Z1963 98),Z5815,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2965,Z6797,Z2965,Z2965⟩⟩,⟨⟨Z293,Z4197,Z293,Z293⟩,⟨(R Z1328 u25 25),Z5302,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2232,Z5998,Z2232,Z2232⟩,⟨Z3115,Z6965,Z3115,Z3115⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4689,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),Z5526,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2405 48),(R Z6203 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3335,Z7150,Z3335,Z3335⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4979,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1765,Z5695,Z1765,Z1765⟩,⟨Z2662,Z6580,Z2662,Z2662⟩,⟨Z3542,(R Z7330 u75 75),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3861,Z7794,(R Z139 u75 75)⟩,⟨(R u55 Z1155 55),Z5192,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z2014,Z5842,Z2014,Z2014⟩,⟨Z2996,Z6854,Z2996,Z2996⟩⟩,⟨⟨Z316,Z4333,Z316,Z316⟩,⟨(R u89 Z1388 89),Z5353,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2269 112),(R Z6040 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3163,Z7024,Z3163,Z3163⟩⟩,⟨⟨(R u13 Z627 13),Z4758,(R u13 Z627 13),(R u13 Z627 13)⟩,⟨(R u32 Z1579 32),Z5572,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2458 48),(R Z6258 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3395,(R (R (R Z7183 u74 74) u75 75) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5042,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1814 u97 97),Z5731,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u49 Z2686 49),Z6662,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3620,(R (R Z7389 u75 75) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z183,Z3886,(R Z7848 u118 118),Z183⟩,⟨(R u32 Z1212 32),Z5242,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),Z5863,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3035,Z6892,Z3035,Z3035⟩⟩,⟨⟨(R Z347 u69 69),Z4489,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u32 Z1432 32),Z5388,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u41 (R u13 Z2314 13) 41),(R Z6102 u74 74),(R u41 (R u13 Z2314 13) 41),(R u41 (R u13 Z2314 13) 41)⟩,⟨(R u55 Z3225 55),(R Z7055 u75 75),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4859,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1633 32),Z5610,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2483 112),Z6351,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3439,(R Z7225 u74 74),Z3439,Z3439⟩⟩,⟨⟨Z992,Z5068,Z992,Z992⟩,⟨Z1850,Z5764,Z1850,Z1850⟩,⟨(R u55 Z2789 55),Z6717,(R u55 Z2789 55),(R u55 Z2789 55)⟩,⟨Z3675,Z7540,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z4045,(R u13 (R u1 Z212 1) 13),(R u13 (R u1 Z212 1) 13)⟩,⟨(R u89 Z1281 89),Z5265,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2136,Z5946,Z2136,Z2136⟩,⟨Z3080,(R Z6923 u75 75),Z3080,Z3080⟩⟩,⟨⟨Z403,Z4613,Z403,Z403⟩,⟨(R u89 Z1499 89),Z5413,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2362 48),(R Z6150 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7098,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z4921,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u96 Z1656 96),Z5652,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2603 113),Z6420,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3500,(R (R Z7286 u74 74) u118 118),Z3500,Z3500⟩⟩,⟨⟨Z1025,Z5122,Z1025,Z1025⟩,⟨Z1899,Z5786,Z1899,Z1899⟩,⟨(R u55 Z2847 55),Z6747,(R u55 Z2847 55),(R u55 Z2847 55)⟩,⟨Z3763,Z7599,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3827,Z7770,(R u65 Z62 65)⟩,⟨Z1113,Z5172,Z1113,Z1113⟩,⟨(R u55 Z1980 55),Z5825,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z2976,Z6804,Z2976,Z2976⟩⟩,⟨⟨(R Z297 u69 69),Z4221,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u89 Z1337 89),Z5306,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R Z2239 u75 75) u105 105),Z6008,(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3125,Z6970,Z3125,Z3125⟩⟩,⟨⟨Z573,Z4705,Z573,Z573⟩,⟨(R u96 Z1556 96),Z5541,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2411 48),(R (R Z6214 u74 74) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3351,Z7161,Z3351,Z3351⟩⟩,⟨⟨Z921,Z4996,Z921,Z921⟩,⟨Z1796,Z5700,Z1796,Z1796⟩,⟨Z2670,Z6594,Z2670,Z2670⟩,⟨Z3574,(R (R Z7365 u75 75) u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z160,Z3866,Z7806,Z160⟩,⟨(R Z1169 u21 21),Z5202,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2024 u119 119),Z5849,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3005,Z6860,Z3005,Z3005⟩⟩,⟨⟨(R Z323 u3 3),Z4361,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u89 Z1401 89),Z5359,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2279 112),Z6066,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3176,Z7034,Z3176,Z3176⟩⟩,⟨⟨(R u13 (R Z639 u9 9) 13),Z4776,(R u13 (R Z639 u9 9) 13),(R u13 (R Z639 u9 9) 13)⟩,⟨(R u96 Z1599 96),Z5577,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2471 48),(R Z6270 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3417,(R Z7206 u74 74),Z3417,Z3417⟩⟩,⟨⟨Z968,Z5051,Z968,Z968⟩,⟨Z1824,Z5739,Z1824,Z1824⟩,⟨(R u49 Z2698 49),Z6670,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3647,Z7493,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z187,Z3985,Z187,Z187⟩,⟨(R u32 Z1219 32),Z5252,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),Z5867,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3046,Z6898,Z3046,Z3046⟩⟩,⟨⟨(R Z352 u69 69),Z4505,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1446 96),Z5394,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2342 u105 105),Z6113,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3250,(R (R Z7063 u75 75) u118 118),Z3250,Z3250⟩⟩,⟨⟨Z724,Z4877,Z724,Z724⟩,⟨(R u96 Z1644 96),Z5632,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2501 49),Z6378,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3447,(R (R Z7260 u74 74) u118 118),Z3447,Z3447⟩⟩,⟨⟨Z1005,Z5072,Z1005,Z1005⟩,⟨(R u98 Z1856 98),Z5772,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u55 Z2797 55),Z6725,(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3699,Z7545,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z262,Z4101,Z262,Z262⟩,⟨(R u89 Z1290 89),Z5272,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R u98 Z2176 98),Z5958,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3092,(R Z6929 u75 75),Z3092,Z3092⟩⟩,⟨⟨Z472,Z4629,Z472,Z472⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5417,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2376 112),Z6162,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3319,Z7104,Z3319,Z3319⟩⟩,⟨⟨Z777,Z4927,Z777,Z777⟩,⟨(R u98 Z1750 98),Z5668,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2616 113),(R Z6432 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3506,(R Z7311 u75 75),Z3506,Z3506⟩⟩,⟨⟨Z1030,Z5137,Z1030,Z1030⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5795,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z6756 u74 74),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3769,Z7604,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3848,Z7775,(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1120 u21 21),Z5181,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R u55 Z1991 55),Z5830,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2985,(R Z6813 u118 118),Z2985,Z2985⟩⟩,⟨⟨Z302,Z4237,Z302,Z302⟩,⟨Z1348,Z5312,Z1348,Z1348⟩,⟨(R u48 Z2248 48),Z6022,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3138,Z7006,Z3138,Z3138⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4721,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1560 96),Z5557,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2431 112),(R Z6228 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3372,(R Z7166 u118 118),Z3372,Z3372⟩⟩,⟨⟨Z926,Z5007,Z926,Z926⟩,⟨Z1800,Z5707,Z1800,Z1800⟩,⟨Z2674,Z6608,Z2674,Z2674⟩,⟨Z3591,(R Z7371 u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3874,(R Z7811 u118 118),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1186 85),Z5223,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2032 48),Z5855,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6873,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z333,Z4405,Z333,Z333⟩,⟨(R u32 Z1418 32),Z5368,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2286 112),(R Z6082 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3191,(R Z7040 u74 74),Z3191,Z3191⟩⟩,⟨⟨Z671,Z4803,Z671,Z671⟩,⟨(R u96 Z1603 96),Z5583,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2475 112),(R Z6282 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3427,(R Z7212 u74 74),Z3427,Z3427⟩⟩,⟨⟨Z980,Z5056,Z980,Z980⟩,⟨Z1838,Z5744,Z1838,Z1838⟩,⟨Z2748,(R Z6684 u118 118),Z2748,Z2748⟩,⟨Z3656,Z7499,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z191,Z4009,Z191,Z191⟩,⟨(R u96 Z1235 96),Z5257,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),Z5871,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3050,(R Z6903 u74 74),Z3050,Z3050⟩⟩,⟨⟨Z375,Z4529,Z375,Z375⟩,⟨(R u96 Z1456 96),Z5405,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2346 u77 77) u105 105),Z6118,(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨(R Z3262 u119 119),Z7082,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u13 Z738 13),Z4900,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u96 Z1648 96),Z5638,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2512 113),(R Z6384 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,(R Z7269 u74 74),Z3465,Z3465⟩⟩,⟨⟨Z1014,Z5086,Z1014,Z1014⟩,⟨Z1869,Z5777,Z1869,Z1869⟩,⟨(R u55 (R Z2809 u51 51) 55),(R Z6732 u75 75),(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩,⟨Z3706,Z7556,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4145,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u89 Z1299 89),Z5284,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R u41 Z2193 41),(R Z5966 u75 75),(R u41 Z2193 41),(R u41 Z2193 41)⟩,⟨Z3103,Z6951,Z3103,Z3103⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4653,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1522 32),Z5476,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2386 112),(R (R Z6170 u74 74) u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3323,Z7139,Z3323,Z3323⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4936,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u98 Z1755 98),Z5681,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2645,Z6444,Z2645,Z2645⟩,⟨Z3512,(R Z7317 u75 75),Z3512,Z3512⟩⟩,⟨⟨Z1038,Z5143,Z1038,Z1038⟩,⟨Z1934,Z5806,Z1934,Z1934⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z6765 u75 75),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,⟨Z3793,Z7610,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3856,Z7786,(R u65 Z118 65)⟩,⟨(R u85 Z1127 85),Z5185,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u55 Z1996 55),Z5834,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2991,Z6848,Z2991,Z2991⟩⟩,⟨⟨Z309,Z4289,Z309,Z309⟩,⟨Z1380,Z5334,Z1380,Z1380⟩,⟨(R u48 Z2255 48),Z6030,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3155 u117 117),(R Z7011 u118 118),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z617 u74 74),Z4744,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1575 32),Z5562,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2435 112),(R Z6239 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3385,(R (R Z7175 u74 74) u75 75),Z3385,Z3385⟩⟩,⟨⟨(R Z932 u81 81),Z5029,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1810,Z5720,Z1810,Z1810⟩,⟨Z2678,Z6626,Z2678,Z2678⟩,⟨Z3616,(R Z7376 u75 75),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z175,Z3879,(R Z7834 u118 118),Z175⟩,⟨(R u32 Z1203 32),Z5235,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),Z5859,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3028,Z6883,Z3028,Z3028⟩⟩,⟨⟨Z343,Z4449,Z343,Z343⟩,⟨(R u32 Z1425 32),Z5376,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2303,Z6094,Z2303,Z2303⟩,⟨(R Z3208 u118 118),(R (R Z7048 u74 74) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u13 Z679 13),Z4843,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u96 Z1607 96),Z5592,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2479 112),(R Z6290 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3433,(R Z7219 u74 74),Z3433,Z3433⟩⟩,⟨⟨(R Z985 u81 81),Z5062,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u98 Z1845 98),Z5749,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2755 u50 50),Z6708,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3666,(R Z7534 u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z4029,(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,⟨(R u96 Z1242 96),Z5261,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),(R Z5891 u75 75),(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,⟨Z3074,(R Z6911 u74 74),Z3074,Z3074⟩⟩,⟨⟨Z380,Z4549,Z380,Z380⟩,⟨Z1466,Z5409,Z1466,Z1466⟩,⟨(R u48 Z2352 48),Z6136,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7090 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z743,Z4908,Z743,Z743⟩,⟨(R u96 Z1652 96),Z5645,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2552 113),Z6400,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3493,(R Z7280 u74 74),Z3493,Z3493⟩⟩,⟨⟨Z1018,Z5097,Z1018,Z1018⟩,⟨(R Z1892 u33 33),Z5782,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2840,Z6740,Z2840,Z2840⟩,⟨Z3759,Z7564,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z287,Z4181,Z287,Z287⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5293,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u41 Z2205 41),Z5980,(R u41 Z2205 41),(R u41 Z2205 41)⟩,⟨Z3108,Z6957,Z3108,Z3108⟩⟩,⟨⟨Z519,Z4673,Z519,Z519⟩,⟨(R u32 Z1532 32),Z5487,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2390 112),(R Z6184 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3327,Z7144,Z3327,Z3327⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4946,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5687,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6448,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3533,(R Z7324 u75 75),Z3533,Z3533⟩⟩,⟨⟨(R u85 Z1070 85),Z5147,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1954,Z5811,Z1954,Z1954⟩,⟨Z2946,(R (R Z6774 u75 75) u118 118),Z2946,Z2946⟩,⟨Z3810,Z7621,Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3823,Z7630,(R u65 Z21 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5164,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u98 Z1968 98),Z5816,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6798,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z294 u69 69),Z4205,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1329 u25 25),Z5303,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2236 u105 105),Z5999,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3119,(R Z6966 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4693,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),Z5529,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2407 48),(R Z6204 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3337,Z7151,Z3337,Z3337⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4984,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5697,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2663,(R Z6582 u118 118),Z2663,Z2663⟩,⟨Z3564,(R Z7331 u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z141,Z3862,Z7796,Z141⟩,⟨(R u55 Z1166 55),Z5196,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨Z2016,Z5843,Z2016,Z2016⟩,⟨Z2997,Z6855,Z2997,Z2997⟩⟩,⟨⟨Z320,Z4345,Z320,Z320⟩,⟨(R u89 Z1390 89),Z5355,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2273 112),Z6046,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3166,Z7025,Z3166,Z3166⟩⟩,⟨⟨(R u13 Z628 13),Z4761,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u32 Z1580 32),Z5573,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2461 48),(R Z6260 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3397,(R (R Z7186 u74 74) u75 75),Z3397,Z3397⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5043,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1815 u97 97),Z5732,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2687 49),Z6664,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3642,(R (R Z7390 u75 75) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z184,Z3973,Z184,Z184⟩,⟨(R u32 Z1215 32),Z5243,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2053,Z5864,Z2053,Z2053⟩,⟨Z3041,Z6893,Z3041,Z3041⟩⟩,⟨⟨(R Z348 u69 69),Z4493,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1440 96),Z5389,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u13 Z2315 13),(R Z6104 u74 74),(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨(R u55 Z3226 55),(R Z7059 u75 75),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4862,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1636 32),Z5615,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2484 112),Z6352,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3443,(R Z7226 u74 74),Z3443,Z3443⟩⟩,⟨⟨Z993,Z5069,Z993,Z993⟩,⟨Z1852,Z5765,Z1852,Z1852⟩,⟨(R u55 Z2790 55),Z6718,(R u55 Z2790 55),(R u55 Z2790 55)⟩,⟨Z3677,(R Z7541 u118 118),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z247,Z4049,Z247,Z247⟩,⟨(R u89 Z1283 89),Z5266,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u41 Z2142 41),Z5950,(R u41 Z2142 41),(R u41 Z2142 41)⟩,⟨Z3081,(R Z6924 u75 75),Z3081,Z3081⟩⟩,⟨⟨Z404,Z4617,Z404,Z404⟩,⟨(R u85 Z1501 85),Z5414,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2363 48),(R Z6152 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7099,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z4923,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1657 96),Z5658,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2604 113),Z6426,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3501,(R Z7291 u74 74),Z3501,Z3501⟩⟩,⟨⟨Z1027,Z5127,Z1027,Z1027⟩,⟨(R (R Z1919 u69 69) u97 97),Z5787,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2866,(R (R Z6748 u74 74) u75 75),Z2866,Z2866⟩,⟨Z3764,(R Z7600 u118 118),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3830,(R Z7771 u118 118),(R u65 Z64 65)⟩,⟨Z1114,Z5173,Z1114,Z1114⟩,⟨Z1984,Z5826,Z1984,Z1984⟩,⟨Z2978,Z6805,Z2978,Z2978⟩⟩,⟨⟨(R Z298 u69 69),Z4225,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u89 Z1338 89),Z5307,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2240 u75 75),(R Z6010 u118 118),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3126 u57 57),Z7001,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z588,Z4709,Z588,Z588⟩,⟨(R u96 Z1557 96),Z5543,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2428 112),(R (R Z6216 u74 74) u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3352,Z7162,Z3352,Z3352⟩⟩,⟨⟨Z922,Z4998,Z922,Z922⟩,⟨Z1797,Z5702,Z1797,Z1797⟩,⟨Z2671,Z6596,Z2671,Z2671⟩,⟨Z3575,(R Z7367 u75 75),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z161,Z3868,Z7807,Z161⟩,⟨(R u85 Z1175 85),Z5203,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2025,Z5852,Z2025,Z2025⟩,⟨Z3006,Z6861,Z3006,Z3006⟩⟩,⟨⟨(R Z326 u3 3),Z4389,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1411 u75 75),Z5360,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2280 112),Z6070,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3181,Z7036,Z3181,Z3181⟩⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z4778,(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,⟨(R u96 Z1600 96),Z5580,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2472 112),(R Z6272 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3418,(R Z7207 u74 74),Z3418,Z3418⟩⟩,⟨⟨Z969,Z5053,Z969,Z969⟩,⟨Z1826,Z5741,Z1826,Z1826⟩,⟨Z2736,Z6672,Z2736,Z2736⟩,⟨Z3649,Z7495,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z188,Z3993,Z188,Z188⟩,⟨(R u32 Z1221 32),Z5253,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),Z5868,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3047,Z6899,Z3047,Z3047⟩⟩,⟨⟨Z353,Z4509,Z353,Z353⟩,⟨(R u96 Z1450 96),Z5399,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2343 u77 77) u105 105),Z6114,(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨(R Z3259 u119 119),(R Z7065 u75 75),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u13 Z735 13),Z4882,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u96 Z1645 96),Z5634,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6379,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3452,(R Z7263 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z1010,Z5077,Z1010,Z1010⟩,⟨(R u98 Z1858 98),Z5774,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u55 Z2802 55),Z6729,(R u55 Z2802 55),(R u55 Z2802 55)⟩,⟨Z3701,(R Z7552 u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z263,Z4113,Z263,Z263⟩,⟨(R u89 Z1292 89),Z5274,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u98 Z2179 98),Z5960,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3093,(R Z6930 u75 75),Z3093,Z3093⟩⟩,⟨⟨Z475,Z4633,Z475,Z475⟩,⟨Z1519,Z5453,Z1519,Z1519⟩,⟨(R u112 Z2377 112),Z6164,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3320,Z7105,Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4931,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1751 98),Z5669,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2617 113),Z6438,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3508,(R Z7312 u75 75),Z3508,Z3508⟩⟩,⟨⟨Z1031,Z5138,Z1031,Z1031⟩,⟨Z1924,Z5798,Z1924,Z1924⟩,⟨(R Z2892 u118 118),(R Z6758 u74 74),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3771,Z7606,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3852,(R Z7782 u118 118),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1121,Z5182,Z1121,Z1121⟩,⟨(R u55 Z1993 55),Z5831,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2988,Z6815,Z2988,Z2988⟩⟩,⟨⟨Z303,Z4241,Z303,Z303⟩,⟨(R Z1359 u74 74),Z5318,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2249 48),Z6024,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3147,Z7007,Z3147,Z3147⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4725,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1561 96),Z5558,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2432 112),(R Z6230 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3375,Z7171,Z3375,Z3375⟩⟩,⟨⟨Z927,Z5014,Z927,Z927⟩,⟨Z1801,Z5712,Z1801,Z1801⟩,⟨Z2675,(R Z6612 u118 118),Z2675,Z2675⟩,⟨Z3613,(R (R Z7372 u75 75) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3875,Z7815,(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1188 85),Z5224,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2035 48),Z5856,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6876 u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z334,Z4409,Z334,Z334⟩,⟨(R u32 Z1419 32),Z5369,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2287 112),(R Z6084 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3194,(R Z7044 u74 74),Z3194,Z3194⟩⟩,⟨⟨(R u13 Z676 13),Z4804,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1604 96),Z5584,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2476 112),(R Z6284 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3428,(R Z7213 u74 74),Z3428,Z3428⟩⟩,⟨⟨Z982,Z5058,Z982,Z982⟩,⟨(R Z1839 u34 34),Z5745,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2749,(R Z6686 u118 118),Z2749,Z2749⟩,⟨Z3660,Z7500,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z192,Z4017,Z192,Z192⟩,⟨(R u96 Z1236 96),Z5258,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),Z5872,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3051,(R Z6904 u74 74),Z3051,Z3051⟩⟩,⟨⟨Z377,Z4533,Z377,Z377⟩,⟨(R u96 Z1457 96),Z5406,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2347 u77 77) u105 105),Z6119,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3264,Z7086,Z3264,Z3264⟩⟩,⟨⟨(R u13 Z739 13),Z4901,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u96 Z1649 96),Z5642,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6392,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3488,(R Z7270 u74 74),Z3488,Z3488⟩⟩,⟨⟨Z1015,Z5087,Z1015,Z1015⟩,⟨Z1871,Z5778,Z1871,Z1871⟩,⟨(R u55 (R Z2810 u51 51) 55),Z6734,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,⟨Z3708,(R Z7558 u118 118),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4161,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5286,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u41 Z2202 41),(R Z5968 u75 75),(R u41 Z2202 41),(R u41 Z2202 41)⟩,⟨Z3104,Z6953,Z3104,Z3104⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4657,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1523 32),Z5477,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2387 112),(R (R Z6172 u74 74) u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3324,(R Z7140 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4939,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1756 98),Z5683,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2646,Z6445,Z2646,Z2646⟩,⟨Z3514,(R Z7318 u75 75),Z3514,Z3514⟩⟩,⟨⟨Z1039,Z5144,Z1039,Z1039⟩,⟨(R Z1946 u34 34),Z5807,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2930 113),(R Z6770 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3794,Z7611,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3858,(R Z7788 u118 118),(R u65 Z126 65)⟩,⟨(R u85 Z1129 85),Z5186,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2004,Z5835,Z2004,Z2004⟩,⟨Z2993,Z6850,Z2993,Z2993⟩⟩,⟨⟨Z310,Z4293,Z310,Z310⟩,⟨(R Z1381 u25 25),Z5336,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u48 Z2259 48),(R Z6034 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3156 u117 117),Z7013,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u13 Z620 13),Z4745,(R u13 Z620 13),(R u13 Z620 13)⟩,⟨(R u32 Z1576 32),Z5563,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2436 112),(R Z6240 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3388,(R (R Z7179 u74 74) u75 75),Z3388,Z3388⟩⟩,⟨⟨(R Z933 u81 81),Z5030,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1811,Z5726,Z1811,Z1811⟩,⟨Z2679,Z6628,Z2679,Z2679⟩,⟨Z3617,(R Z7385 u75 75),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z177,Z3880,(R Z7836 u118 118),Z177⟩,⟨(R u32 Z1206 32),Z5236,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2045 48),Z5860,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3031,(R Z6885 u75 75),Z3031,Z3031⟩⟩,⟨⟨Z344,Z4457,Z344,Z344⟩,⟨(R u32 Z1426 32),Z5378,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u41 (R u13 Z2308 13) 41),Z6096,(R u41 (R u13 Z2308 13) 41),(R u41 (R u13 Z2308 13) 41)⟩,⟨(R Z3210 u118 118),(R Z7051 u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u13 Z680 13),Z4846,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u96 Z1608 96),Z5593,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2480 112),(R Z6292 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3434,(R Z7221 u74 74),Z3434,Z3434⟩⟩,⟨⟨(R Z986 u81 81),Z5063,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u98 Z1846 98),Z5752,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2756 u50 50),Z6710,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3668,Z7536,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4033,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1244 96),Z5262,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z5930,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,⟨Z3075,(R Z6916 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z386,Z4569,Z386,Z386⟩,⟨(R u13 Z1482 13),Z5410,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u48 Z2359 48),Z6138,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7092,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z749,Z4910,Z749,Z749⟩,⟨(R u96 Z1653 96),Z5646,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6414,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3495,(R Z7281 u74 74),Z3495,Z3495⟩⟩,⟨⟨Z1019,Z5104,Z1019,Z1019⟩,⟨(R Z1894 u33 33),Z5783,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u55 Z2841 55),Z6742,(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3760,Z7565,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z288,Z4185,Z288,Z288⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5294,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2208,Z5994,Z2208,Z2208⟩,⟨Z3109,Z6958,Z3109,Z3109⟩⟩,⟨⟨Z522,Z4677,Z522,Z522⟩,⟨(R u32 Z1533 32),Z5505,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2402 48),(R Z6198 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3328,Z7146,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4947,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5692,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6570,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3536,(R Z7326 u75 75),Z3536,Z3536⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5148,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u98 Z1955 98),Z5812,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2958,(R Z6776 u75 75),Z2958,Z2958⟩,⟨Z3813,Z7622,Z3813,Z3813⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35435 ok35435)
