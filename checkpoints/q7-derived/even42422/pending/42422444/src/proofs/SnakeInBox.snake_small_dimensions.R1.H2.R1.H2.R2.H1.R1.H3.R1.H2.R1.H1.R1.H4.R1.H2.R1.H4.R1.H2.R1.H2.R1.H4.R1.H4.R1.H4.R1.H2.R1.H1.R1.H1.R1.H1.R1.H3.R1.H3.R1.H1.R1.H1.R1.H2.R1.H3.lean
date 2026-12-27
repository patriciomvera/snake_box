import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s38881 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3440987) (lf 129753513033766) (lf 1204363)) (node (lf 11879702671) (lf 927843788759089210) (lf 11879702671) (lf 11879702671)) (node (lf 1695823) (lf 7896161319033439420456) (lf 1695823) (lf 1695823)) (node (lf 62129722695761) (lf 82472768438294) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79724190736521) (lf 878288798419763216) (lf 891795194289405974) (lf 79724190736521)) (node (lf 135801968320663) (lf 1144046257687216240) (lf 135801968320663) (lf 135801968320663)) (node (lf 1531287651155116117) (lf 7527109351664846848054) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 1144050661371592886) (lf 111059801817130) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 87421711769739) (lf 927831143905607708) (lf 945847186716246054) (lf 87421711769739)) (node (lf 4228341815) (lf 6862999526919656341528) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 107761669251086) (lf 14564270233) (lf 14564270233)) (node (lf 1056895) (lf 1044919785341386778) (lf 1056895) (lf 1056895))) (node (node (lf 1319057) (lf 810742501865848876) (lf 1108015258624950322) (lf 1319057)) (node (lf 118211393167559) (lf 8043537107742221467678) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 1044926383820439590) (lf 1827033) (lf 1827033)) (node (lf 3195179) (lf 9076473702282449567758) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10403029131) (lf 3342691) (lf 15570108466) (lf 10403029131)) (node (lf 7583703057) (lf 1080973872671359048) (lf 7583703057) (lf 7583703057)) (node (lf 13893197967) (lf 7527091331768779194412) (lf 13893197967) (lf 13893197967)) (node (lf 132506789224625) (lf 78074452787214) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161240211) (lf 981874338628845584) (lf 1107993270539960342) (lf 14161240211)) (node (lf 8120639529) (lf 7379400270195359711248) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003847) (lf 9298140900131284402234) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775325369) (lf 129755526529132) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8043618172539944263818) (lf 783715955963707422) (lf 9076843010646034153510) (lf 8043618172539944263818)) (node (lf 17114325175) (lf 7600770212876601507868) (lf 17114325175) (lf 17114325175)) (node (lf 14698569931) (lf 1318962) (lf 14698569931) (lf 14698569931)) (node (lf 3547567) (lf 134149814779946) (lf 3547567) (lf 3547567))) (node (node (lf 100066833784994) (lf 1135001675037114412) (lf 1062977068562481256) (lf 100066833784994)) (node (lf 114912455614601) (lf 7379508364282998194206) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642313) (lf 141303753916458) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359031) (lf 1062927584633176078) (lf 3359031) (lf 3359031)))) (node (node (node (lf 918828891648401546) (lf 3211639) (lf 135253218738246) (lf 918828891648401546)) (node (lf 168229171806259) (lf 1135019269370642508) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965201) (lf 7896161321232462676012) (lf 7583965201) (lf 7583965201)) (node (lf 1675407238955171892) (lf 15570370664) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 100615985488019) (lf 878300893584719896) (lf 891797393312661530) (lf 100615985488019)) (node (lf 34638576115755) (lf 9298239956233342550032) (lf 34638576115755) (lf 34638576115755)) (node (lf 122609976631447) (lf 10805674113) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114751195) (lf 9530605582) (lf 17114751195) (lf 17114751195))) (node (node (lf 34636696870935) (lf 981874339568369694) (lf 135253084520490) (lf 34636696870935)) (node (lf 96718788214909369626001440) (lf 8043591149838238384156) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 747680010172940310) (lf 6376087631) (lf 6376087631)) (node (lf 3375385) (lf 1062958373106712646) (lf 3375385) (lf 3375385))) (node (node (lf 1044931881915957384) (lf 819754099167117364) (lf 9076743951245441122378) (lf 1044931881915957384)) (node (lf 1663051) (lf 9371783745845017919518) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 129755526299681) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 9076743918260092289038) (lf 3293511) (lf 3293511)))) (node (node (node (lf 113810124972175) (lf 3441021) (lf 6125012669280108625942) (lf 113810124972175)) (node (lf 34638307680295) (lf 1135023665269669972) (lf 34638307680295) (lf 34638307680295)) (node (lf 185823505580115) (lf 7379535397975390371892) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528440148023) (lf 891797397742075930) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 119309428007063) (lf 1134996726496591896) (lf 9002902905366661087258) (lf 119309428007063)) (node (lf 8389107765) (lf 9371648634557661675544) (lf 8389107765) (lf 8389107765)) (node (lf 8120901719) (lf 84671790850074) (lf 8120901719) (lf 8120901719)) (node (lf 16980484285) (lf 1146922) (lf 16980484285) (lf 16980484285))) (node (node (lf 105014031999119) (lf 900827139132686376) (lf 127556503011378) (lf 105014031999119)) (node (lf 9445588753034933305504) (lf 8043699236229295472668) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587343) (lf 909811792090505242) (lf 17114587343) (lf 17114587343)) (node (lf 3408159) (lf 9529802766) (lf 3408159) (lf 3408159))) (node (node (lf 11068532865974057410602) (lf 1144013272338382900) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 12249124504285802504266) (lf 6863008542915004121128) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139104127393965) (lf 1157552661139882058) (lf 139104127393965) (lf 139104127393965)) (node (lf 3408207) (lf 10335109146) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597587) (lf 3375457) (lf 1605674) (lf 1597587)) (node (lf 12819226767) (lf 1080966176089964602) (lf 12819226767) (lf 12819226767)) (node (lf 12322848423588720623630) (lf 9371909852132142661672) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 13577380161132188794928) (lf 13154484360) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 114908697059465) (lf 783715955024183312) (lf 107762206261270) (lf 114908697059465)) (node (lf 1107986675685179542) (lf 1144052854756982908) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 134704738771141) (lf 9371864823832450269238) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440393817) (lf 134149546344490) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 120407060603027) (lf 963859940924637212) (lf 945863685028069414) (lf 120407060603027)) (node (lf 4228309039) (lf 9371765728147973521432) (lf 4228309039) (lf 4228309039)) (node (lf 51133398278219) (lf 909805195020738574) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105599) (lf 107763280740390) (lf 2105599) (lf 2105599))) (node (node (lf 434217) (lf 837764099630121004) (lf 1044943978355294278) (lf 434217)) (node (lf 117661570228418) (lf 7600833264370896437278) (lf 117661570228418) (lf 117661570228418)) (node (lf 1777873) (lf 1157554857747251238) (lf 1777873) (lf 1777873)) (node (lf 3326251) (lf 882796795959492622) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13624369291) (lf 3178861) (lf 13289160774) (lf 13624369291)) (node (lf 16174686383) (lf 1144024267454660680) (lf 16174686383) (lf 16174686383)) (node (lf 14966972559) (lf 7379535393577343860780) (lf 14966972559) (lf 14966972559)) (node (lf 16443662547) (lf 1062927586512699406) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836387863) (lf 1144003925214478352) (lf 9002920917566147346454) (lf 47830836387863)) (node (lf 12416639129) (lf 8043483056850111528976) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907479) (lf 9298077857433082495048) (lf 65427317907479) (lf 65427317907479)) (node (lf 136904835801273) (lf 1044943974328762438) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1279055281669775386) (lf 819744752982736926) (lf 108856349179946) (lf 1279055281669775386)) (node (lf 516157) (lf 8855148809891132719132) (lf 516157) (lf 516157)) (node (lf 6241869909) (lf 17248600134) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 111060070252594) (lf 3260687) (lf 3260687))) (node (node (lf 3825541159) (lf 819750800632234030) (lf 8707773038774536716358) (lf 3825541159)) (node (lf 128107132035269) (lf 6863008537417445982238) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361844068098120) (lf 141300800766002) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3506491) (lf 1044942875219787790) (lf 3506491) (lf 3506491)))) (node (node (node (lf 25840603766799) (lf 3375481) (lf 134153975529546) (lf 25840603766799)) (node (lf 7852171315) (lf 963883580894396494) (lf 7852171315) (lf 7852171315)) (node (lf 14027448465) (lf 8043744281021662281772) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028053) (lf 747680010642702358) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 963857191877664914) (lf 900809545872900120) (lf 1107970178647670810) (lf 963857191877664914)) (node (lf 11584834534455804051482) (lf 6346382606463792283672) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 135804653068487) (lf 1319048) (lf 135804653068487) (lf 135804653068487)) (node (lf 139654889947322) (lf 78074721222670) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 52231030431771) (lf 1134996726899245086) (lf 1107994367903711274) (lf 52231030431771)) (node (lf 1564833) (lf 7379535384781250838556) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 891795194289332246) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 1044946173620453450) (lf 3490073) (lf 3490073))) (node (node (lf 32438747504683) (lf 900827139937992756) (lf 9003074072938827055186) (lf 32438747504683)) (node (lf 1486246156383649867) (lf 8043735266125826129950) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1941613) (lf 141303754555510) (lf 1941613) (lf 1941613)) (node (lf 3424585) (lf 84672461881366) (lf 3424585) (lf 3424585)))) (node (node (node (lf 113811198828687) (lf 3359103) (lf 9076491721079005593622) (lf 113811198828687)) (node (lf 65424633258023) (lf 981902377450422358) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211795902611) (lf 9371783757939645825076) (lf 118211795902611) (lf 118211795902611)) (node (lf 1684412239320891446) (lf 1098962980601495578) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 972878685320454294) (lf 734173611149213724) (lf 9002956948562189631514) (lf 972878685320454294)) (node (lf 12685107381) (lf 6641539518842936737816) (lf 12685107381) (lf 12685107381)) (node (lf 5973385241) (lf 13154656396) (lf 5973385241) (lf 5973385241)) (node (lf 1720445434923499614) (lf 13557137482) (lf 1720445434923499614) (lf 1720445434923499614))) (node (node (lf 8191075032088930599054) (lf 954855490918711336) (lf 909835981346619442) (lf 8191075032088930599054)) (node (lf 1728707) (lf 9298113862040845713436) (lf 1728707) (lf 1728707)) (node (lf 778333) (lf 91270269976614) (lf 778333) (lf 778333)) (node (lf 3522847) (lf 111060204470286) (lf 3522847) (lf 3522847))) (node (node (lf 129754989985965) (lf 918834390481076278) (lf 129754989985965) (lf 129754989985965)) (node (lf 130305886871749) (lf 7379535391378320605224) (lf 130305886871749) (lf 130305886871749)) (node (lf 138554371571884) (lf 1157560357721391178) (lf 138554371571884) (lf 138554371571884)) (node (lf 3539279) (lf 111061009776666) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 110512261177481) (lf 3490145) (lf 15570108458) (lf 110512261177481)) (node (lf 3288719401) (lf 918844286085726280) (lf 3288719401) (lf 3288719401)) (node (lf 14027448519) (lf 6862999537914772619308) (lf 14027448519) (lf 14027448519)) (node (lf 16175177937) (lf 127552745177192) (lf 16175177937) (lf 16175177937))) (node (node (lf 114910844559501) (lf 837759150552727568) (lf 1044917583901769750) (lf 114910844559501)) (node (lf 3825655861) (lf 6198790635077291409424) (lf 3825655861) (lf 3825655861)) (node (lf 134154714497220) (lf 9372062982216054931510) (lf 134154714497220) (lf 134154714497220)) (node (lf 113643749955258445950812216) (lf 111059801817138) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 102815008776339) (lf 1080953531236483100) (lf 7748524314949199642662) (lf 102815008776339)) (node (lf 8523341871) (lf 6198817663272125448220) (lf 8523341871) (lf 8523341871)) (node (lf 52232909840411) (lf 1098966829294845966) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 1107976777194455078) (lf 3219847) (lf 3219847))) (node (node (lf 30239724216359) (lf 927836092177694764) (lf 945866985576218698) (lf 30239724216359)) (node (lf 1477229061658452038) (lf 8855211861385427648542) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1712289) (lf 17247387690) (lf 1712289) (lf 1712289)) (node (lf 3162419) (lf 107761669324814) (lf 3162419) (lf 3162419)))) (node (node (node (lf 112709673787531) (lf 3408241) (lf 15839297644) (lf 112709673787531)) (node (lf 11879653521) (lf 954875284275494988) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 7527172396562072010796) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 10335879194) (lf 2007157) (lf 2007157))) (node (node (lf 1252047979033067543) (lf 878288798956634136) (lf 747682203894595610) (lf 1252047979033067543)) (node (lf 16711622837) (lf 6641539514444890226704) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215052822) (lf 9372026965513663807564) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302006923448) (lf 945866981549686858) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1279072875734892573) (lf 900827138461597726) (lf 134148203626538) (lf 1279072875734892573)) (node (lf 1056831) (lf 6862945485923151052828) (lf 1056831) (lf 1056831)) (node (lf 6241820749) (lf 17248878696) (lf 6241820749) (lf 6241820749)) (node (lf 3440913) (lf 135249326424114) (lf 3440913) (lf 3440913))) (node (node (lf 128104984289447) (lf 918829992434565166) (lf 8707809067571555745862) (lf 128104984289447)) (node (lf 128106595131529) (lf 7527109338470707314718) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 135247849472033) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408193) (lf 7748524301755060109326) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1215997190170869775) (lf 3473785) (lf 134154512400466) (lf 1215997190170869775)) (node (lf 134153036562613) (lf 1135020366734786638) (lf 134153036562613) (lf 134153036562613)) (node (lf 16174948553) (lf 9372026947921477763116) (lf 16174948553) (lf 16174948553)) (node (lf 1135043461982863572) (lf 891795198718820374) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1253401) (lf 927831143637172248) (lf 1062934181702942746) (lf 1253401)) (node (lf 104466222637210) (lf 7379400274593406222360) (lf 104466222637210) (lf 104466222637210)) (node (lf 8191327264458147414166) (lf 141300801273930) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366077) (lf 945833996469288974) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86441664369572614550798358) (lf 783718705078321192) (lf 1062964968028782634) (lf 86441664369572614550798358)) (node (lf 1548449) (lf 7896044218846057807900) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 1044917583901630486) (lf 8523603999) (lf 8523603999)) (node (lf 3277083) (lf 1062964970176479314) (lf 3277083) (lf 3277083))) (node (node (lf 1342130966160048171) (lf 954862087988478004) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 981897982156300482) (lf 9298140884738121613342) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 68726792233005) (lf 1157540566243360838) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195211) (lf 13154566166) (lf 3195211) (lf 3195211)))) (node (node (node (lf 927837191354318991) (lf 3473791) (lf 7305658333195195957270) (lf 927837191354318991)) (node (lf 65424633159703) (lf 1135024766928781398) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 9371864822732938641460) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204444672215) (lf 891803994811842598) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 32437673631771) (lf 783715955829489692) (lf 9003074042152501477402) (lf 32437673631771)) (node (lf 12685058221) (lf 7822176175558769311768) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 141300801306698) (lf 14564384981) (lf 14564384981)) (node (lf 17114783967) (lf 16375709812) (lf 17114783967) (lf 17114783967))) (node (node (lf 1318945) (lf 981877088682983464) (lf 1098987168514752562) (lf 1318945)) (node (lf 116561655931074) (lf 9298140883638609985564) (lf 116561655931074) (lf 116561655931074)) (node (lf 761945) (lf 107763280912422) (lf 761945) (lf 761945)) (node (lf 3227943) (lf 134149948997646) (lf 3227943) (lf 3227943))) (node (node (lf 1433647) (lf 981884785264377910) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 8043681228427855724584) (lf 114912724033677) (lf 114912724033677)) (node (lf 16174932143) (lf 1157554862176436328) (lf 16174932143) (lf 16174932143)) (node (lf 3293523) (lf 134150754304026) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 109962438246537) (lf 3195235) (lf 1605682) (lf 109962438246537)) (node (lf 3288702993) (lf 954873085252239432) (lf 3288702993) (lf 3288702993)) (node (lf 13893198023) (lf 7896017206044386557996) (lf 13893198023) (lf 13893198023)) (node (lf 16174948529) (lf 9530572814) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674638256168252850312) (lf 918823943845543952) (lf 891820488425783318) (lf 7674638256168252850312)) (node (lf 3825639465) (lf 6862873421732043227152) (lf 3825639465) (lf 3825639465)) (node (lf 65426915254343) (lf 8043708259921224646714) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775554777) (lf 108864805601350) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 120409073901723) (lf 1144003926019784732) (lf 9002920926362240368678) (lf 120409073901723)) (node (lf 12819325087) (lf 6715326497336932417564) (lf 12819325087) (lf 12819325087)) (node (lf 14967070931) (lf 11141390374) (lf 14967070931) (lf 14967070931)) (node (lf 3416479) (lf 111060070252586) (lf 3416479) (lf 3416479))) (node (node (lf 161631833538599) (lf 963877534184423468) (lf 1107996572161851466) (lf 161631833538599)) (node (lf 119310502125765) (lf 7822203200455068467230) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990819) (lf 141301337702442) (lf 1990819) (lf 1990819)) (node (lf 3309875) (lf 1062927584633110542) (lf 3309875) (lf 3309875)))) (node (node (node (lf 112711552868493) (lf 3506545) (lf 115462009143366) (lf 112711552868493)) (node (lf 32439284441139) (lf 981896882039767116) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965261) (lf 7822338316140471222316) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 1605768) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118207768879251) (lf 878296495538143256) (lf 8707610884998695272474) (lf 118207768879251)) (node (lf 9150418326558640242840) (lf 8043492064049366286352) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804250415303) (lf 9298276023513268551766) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114833083) (lf 1108000966181830738) (lf 17114833083) (lf 17114833083))) (node (node (lf 846764701413228684) (lf 954852741804097566) (lf 115461874925610) (lf 846764701413228684)) (node (lf 466993) (lf 9297933718055750565916) (lf 466993) (lf 466993)) (node (lf 6241755165) (lf 16509747233) (lf 6241755165) (lf 6241755165)) (node (lf 3211543) (lf 129755526561900) (lf 3211543) (lf 3211543))) (node (node (lf 128104984289417) (lf 1080959579020197934) (lf 9076861042636729712710) (lf 128104984289417)) (node (lf 7969930299079227113608) (lf 8043618172535514284062) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136355549880520) (lf 141300801765450) (lf 136355549880520) (lf 136355549880520)) (node (lf 3522881) (lf 9076689875064563744782) (lf 3522881) (lf 3522881)))) (node (node (node (lf 87420906365067) (lf 3219847) (lf 135255500439656) (lf 87420906365067)) (node (lf 1499191) (lf 963886881576763476) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 6863008549512073887796) (lf 1728595) (lf 1728595)) (node (lf 1135043461982617780) (lf 747682209665957914) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10330573028833030774806) (lf 963859940656201752) (lf 945863684222763034) (lf 10330573028833030774806)) (node (lf 4094124061) (lf 7895909108658213191704) (lf 4094124061) (lf 4094124061)) (node (lf 9076798001593970114710) (lf 134151224230004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025498287898684) (lf 1107963583054921742) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 105014032031895) (lf 878301994170105896) (lf 1108019656671526954) (lf 105014032031895)) (node (lf 2105529) (lf 9297996768450533867548) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 747686059164614682) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 1108015260101427308) (lf 3391773) (lf 3391773))) (node (node (lf 3288703019) (lf 981883685752750132) (lf 3288703019) (lf 3288703019)) (node (lf 981897982089117834) (lf 7379508369780556333096) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429788191944845393964) (lf 1107994367903711265) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3391821) (lf 127553416003606) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1225023081257508878) (lf 878285499884830736) (lf 9002758787979561713686) (lf 1225023081257508878)) (node (lf 135802102669463) (lf 1144034163059310682) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327403610195) (lf 9371909858729212428340) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204310192311) (lf 1107976776926019622) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1270046982769180699) (lf 878304192388087836) (lf 107763279937574) (lf 1270046982769180699)) (node (lf 16980091053) (lf 7822194189957278826520) (lf 16980091053) (lf 16980091053)) (node (lf 14564368585) (lf 141303083008108) (lf 14564368585) (lf 14564368585)) (node (lf 17114587327) (lf 84671790989338) (lf 17114587327) (lf 17114587327))) (node (node (lf 270353) (lf 1144006675268616232) (lf 1107996566926999602) (lf 270353)) (node (lf 1468220762757857351) (lf 6862945487022662680606) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 729121) (lf 1157536166049300518) (lf 729121) (lf 729121)) (node (lf 3375401) (lf 675618012786769934) (lf 3375401) (lf 3375401))) (node (node (lf 25841409253391) (lf 1144014371850010678) (lf 25841409253391) (lf 25841409253391)) (node (lf 936861435992506508) (lf 7896125290236420390952) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16107815086) (lf 1157560360003092588) (lf 16107815086) (lf 16107815086)) (node (lf 3424597) (lf 13154697254) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 1335435) (lf 3490139) (lf 134151559610406) (lf 1335435)) (node (lf 105015105872015) (lf 963872585778118714) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 8043735271623384268840) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722695729) (lf 91268861460518) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 97316511015053) (lf 756694357259911184) (lf 945838390623158294) (lf 97316511015053)) (node (lf 855785096552431766) (lf 1144046259834699888) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311307530437) (lf 7822257256844736544822) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144050111280234678) (lf 115457848393770) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 102815008792731) (lf 927848736091652124) (lf 1098969576328544294) (lf 102815008792731)) (node (lf 4228341807) (lf 7379508360984463310872) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 107762945212430) (lf 16711884953) (lf 16711884953)) (node (lf 1056893) (lf 1062934183850901530) (lf 1056893) (lf 1056893))) (node (node (lf 1368227) (lf 878300894926897196) (lf 1108019656671526962) (lf 1368227)) (node (lf 963883583378350274) (lf 6862963501421172195358) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1827025) (lf 1044926381672955942) (lf 1827025) (lf 1827025)) (node (lf 3244331) (lf 882790198889627662) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13624254603) (lf 3211625) (lf 15838576690) (lf 13624254603)) (node (lf 11879702701) (lf 1117002669690388552) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 7822239236948668891180) (lf 14966972615) (lf 14966972615)) (node (lf 9445818463007429755056) (lf 107761670094862) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 115459056910483) (lf 1080953530431176720) (lf 7453376400973216923670) (lf 115459056910483)) (node (lf 8120639513) (lf 7600761199080276983824) (lf 8120639513) (lf 8120639513)) (node (lf 47834326425623) (lf 9371927876426256826426) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641238745) (lf 135253084668022) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8043618171440365453450) (lf 878297595452440606) (lf 9076861025044543668262) (lf 8043618171440365453450)) (node (lf 12819226783) (lf 7822131141761518780444) (lf 12819226783) (lf 12819226783)) (node (lf 14698569883) (lf 1605665) (lf 14698569883) (lf 14698569883)) (node (lf 3383707) (lf 135249326424106) (lf 3383707) (lf 3383707))) (node (node (lf 100067236438178) (lf 1144008874291871788) (lf 1108013064836268136) (lf 100067236438178)) (node (lf 128107668906183) (lf 7600869293167915466782) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642281) (lf 108856349179937) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522871) (lf 1107963581577969678) (lf 3522871) (lf 3522871)))) (node (node (node (lf 918828892453707914) (lf 3252619) (lf 115462277578826) (lf 918828892453707914)) (node (lf 1482805) (lf 1144026466477916236) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 8043735273822407524396) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028083) (lf 15838806124) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118208171532435) (lf 819744752580083736) (lf 945840589646413850) (lf 118208171532435)) (node (lf 34638576050203) (lf 9372026932528314974224) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804116164807) (lf 88520216551438) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114554555) (lf 693632417336082446) (lf 17114554555) (lf 17114554555))) (node (node (lf 52228882915351) (lf 981891931754414110) (lf 909835981346619434) (lf 52228882915351)) (node (lf 1564861) (lf 6863008536317934354460) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 1157516373765963798) (lf 8523604059) (lf 8523604059)) (node (lf 3408153) (lf 1098987170125742150) (lf 3408153) (lf 3408153))) (node (node (lf 1044936279962468488) (lf 878301994975412276) (lf 9076861044835752968266) (lf 1044936279962468488)) (node (lf 50033081294923) (lf 8043681222930297585694) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 141303083466860) (lf 7315742763) (lf 7315742763)) (node (lf 3342663) (lf 8707908115977032499214) (lf 3342663) (lf 3342663)))) (node (node (node (lf 113811198713999) (lf 3473789) (lf 693636808805924886) (lf 113811198713999)) (node (lf 34638307680279) (lf 1135023667417153620) (lf 34638307680279) (lf 34638307680279)) (node (lf 185823505596499) (lf 7896044232040197341236) (lf 185823505596499) (lf 185823505596499)) (node (lf 69826975031351) (lf 909811796251590682) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 119309428007049) (lf 1135014318682636312) (lf 9076689881661633511450) (lf 119309428007049)) (node (lf 4094009373) (lf 6198817661073102192664) (lf 4094009373) (lf 4094009373)) (node (lf 5973401625) (lf 91270270779430) (lf 5973401625) (lf 5973401625)) (node (lf 139104664527037) (lf 1146930) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 122606218043535) (lf 918826693899681832) (lf 129755526299698) (lf 122606218043535)) (node (lf 1614019) (lf 9298077833243826683932) (lf 1614019) (lf 1614019)) (node (lf 14966972575) (lf 1157536165243994138) (lf 14966972575) (lf 14966972575)) (node (lf 3440927) (lf 9529868302) (lf 3440927) (lf 3440927))) (node (node (lf 130304007577741) (lf 1144021519816441908) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495254456089575501) (lf 7379517376979811090472) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 138554573168844) (lf 1062960569982205985) (lf 138554573168844) (lf 138554573168844)) (node (lf 3440975) (lf 10335174682) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 106663500726410) (lf 3408225) (lf 13288128554) (lf 106663500726410)) (node (lf 855780697969049742) (lf 1116994973108994106) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12322848423588720590862) (lf 9371927866530652176424) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13577380161131920359472) (lf 108861047504966) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 114910844559503) (lf 878297594512916496) (lf 891795194289471510) (lf 114910844559503)) (node (lf 9076653869361651826838) (lf 1144052856904466556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098997070630109380) (lf 9371900852629469298742) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 66528440393785) (lf 135249057988650) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 102814874558603) (lf 963877533110681628) (lf 1044942876830400550) (lf 102814874558603)) (node (lf 4228309023) (lf 8043618169236979400728) (lf 4228309023) (lf 4228309023)) (node (lf 51133398212635) (lf 1044913185855119374) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105597) (lf 1044926382411153446) (lf 2105597) (lf 2105597))) (node (node (lf 434221) (lf 900814494413422636) (lf 1062958376864809030) (lf 434221)) (node (lf 1646665) (lf 7822194193255813709854) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 1098969579348983846) (lf 2105561) (lf 2105561)) (node (lf 3506477) (lf 7305658328797149446158) (lf 3506477) (lf 3506477)))) (node (node (node (lf 909811796654784651) (lf 3244397) (lf 13557596234) (lf 909811796654784651)) (node (lf 11879686313) (lf 1144024269602144328) (lf 11879686313) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 7527109346167288709164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023667) (lf 1098956383531728910) (lf 2023667) (lf 2023667))) (node (node (lf 47832447000599) (lf 734172511369134104) (lf 9076743922658138800150) (lf 47832447000599)) (node (lf 16711622839) (lf 6198817656675055681552) (lf 16711622839) (lf 16711622839)) (node (lf 65426780905495) (lf 9298239987019668127816) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812360920) (lf 1062958372838277190) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1279072873855819802) (lf 837759151492251678) (lf 111055640870954) (lf 1279072873855819802)) (node (lf 516153) (lf 9150296715071022415900) (lf 516153) (lf 516153)) (node (lf 6241869901) (lf 14093533217) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 115458116829234) (lf 3293455) (lf 3293455))) (node (node (lf 7046766631) (lf 837765199141748782) (lf 9002920943954426413126) (lf 7046766631)) (node (lf 114912455598217) (lf 8043600158137004769310) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361844068098088) (lf 141301337702450) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3522875) (lf 1098986070748332046) (lf 3522875) (lf 3522875)))) (node (node (node (lf 43432789811215) (lf 3408249) (lf 135253487173706) (lf 43432789811215)) (node (lf 11363716799950966136882) (lf 981897979403911246) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027432137) (lf 8855401020266358947884) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028021) (lf 82472499232790) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 963870386017198226) (lf 900827138058944536) (lf 891797393312727066) (lf 963870386017198226)) (node (lf 11584834534455803985946) (lf 6420169582758764707864) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 135804653068439) (lf 91268592222241) (lf 135804653068439) (lf 135804653068439)) (node (lf 138554707230906) (lf 107761670127630) (lf 138554707230906) (lf 138554707230906))) (node (node (lf 52231030431767) (lf 1144003926154002462) (lf 945866977925742634) (lf 52231030431767)) (node (lf 2105535) (lf 7527109337371195686940) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 891801246972297238) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 1062960572129968202) (lf 3522841) (lf 3522841))) (node (node (lf 58827026571307) (lf 918833290969448500) (lf 9076897078030818508882) (lf 58827026571307)) (node (lf 1486246157188956235) (lf 8043744273325080887326) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 68727060930637) (lf 909835981346619425) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457353) (lf 91269531746326) (lf 3457353) (lf 3457353)))) (node (node (node (lf 783713206245908618) (lf 3383707) (lf 747680004334469142) (lf 783713206245908618)) (node (lf 65424633258007) (lf 1080981569252753494) (lf 65424633258007) (lf 65424633258007)) (node (lf 133605361377491) (lf 7896107282434980642868) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684415537855774774) (lf 1107970179856252954) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7969822190145161576584) (lf 878288799225069596) (lf 9076743924857162055706) (lf 7969822190145161576584)) (node (lf 12685107373) (lf 6862900447727854010392) (lf 12685107373) (lf 12685107373)) (node (lf 8120901705) (lf 17248583820) (lf 8120901705) (lf 8120901705)) (node (lf 1720445434923302974) (lf 14094008402) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 8191210140627843104918) (lf 954870334661230632) (lf 945864778902454322) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 8043744272225569259548) (lf 117111747322053) (lf 117111747322053)) (node (lf 778329) (lf 141298384584742) (lf 778329) (lf 778329)) (node (lf 3178789) (lf 115458251046926) (lf 3178789) (lf 3178789))) (node (node (lf 129754184654988) (lf 927841589735833654) (lf 129754184654988) (lf 129754184654988)) (node (lf 112713566560397) (lf 8043618178033072422952) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135039063399170220) (lf 1044950569250865185) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3195219) (lf 115459056353306) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 110512261243017) (lf 3514795) (lf 15838576682) (lf 110512261243017)) (node (lf 3288719377) (lf 918844288233209928) (lf 3288719377) (lf 3288719377)) (node (lf 114912858267791) (lf 7379508371979579588652) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177905) (lf 129751768432748) (lf 16175177905) (lf 16175177905))) (node (node (lf 114910844559497) (lf 878304191582781456) (lf 1062931982679687190) (lf 114910844559497)) (node (lf 3825655849) (lf 6346364587667236257808) (lf 3825655849) (lf 3825655849)) (node (lf 134154915848388) (lf 9372080996614564446262) (lf 134154915848388) (lf 134154915848388)) (node (lf 113643749955258445145505848) (lf 115457848393778) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120407194820755) (lf 1116982328255512604) (lf 8560181054193896308774) (lf 120407194820755)) (node (lf 8523341855) (lf 6346391615862070296604) (lf 8523341855) (lf 8523341855)) (node (lf 50033349713947) (lf 1107974028549603342) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 9395650602) (lf 3252619) (lf 3252619))) (node (node (lf 1324087980348211239) (lf 954857689941966892) (lf 1044946177378549834) (lf 1324087980348211239)) (node (lf 12101532535098593321030) (lf 9297933719155262193694) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1153043564894748832) (lf 17248583722) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3195187) (lf 891790796242894862) (lf 3195187) (lf 3195187)))) (node (node (node (lf 112710479093899) (lf 3441009) (lf 16376168564) (lf 112710479093899)) (node (lf 16174686377) (lf 963882481382768716) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 7822320301741961707564) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 11141185574) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1252047979033116695) (lf 756694357796782104) (lf 882796796764799002) (lf 1252047979033116695)) (node (lf 12416524441) (lf 6862900443329807499280) (lf 12416524441) (lf 12416524441)) (node (lf 119311441748167) (lf 9372081008709192351820) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854496202495295672) (lf 1062960571861532746) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 103914386186381) (lf 918823944785068062) (lf 135247849472042) (lf 103914386186381)) (node (lf 499769) (lf 8043537106642709839900) (lf 499769) (lf 499769)) (node (lf 8389369941) (lf 17248911468) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 108864805634118) (lf 3457297) (lf 3457297))) (node (node (lf 101716168335497) (lf 927837191689322542) (lf 9002956972751445442630) (lf 101716168335497)) (node (lf 128107132035209) (lf 7600896314765679738910) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803241) (lf 141303753916466) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440961) (lf 8560181040999756775438) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1216014782356914191) (lf 3506553) (lf 135254024044626) (lf 1216014782356914191)) (node (lf 16376070325) (lf 1135020368882270286) (lf 16376070325) (lf 16376070325)) (node (lf 14027399313) (lf 9372080991117006307372) (lf 14027399313) (lf 14027399313)) (node (lf 1135043461982863540) (lf 1044917586049695766) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1261038684137005078) (lf 927848735823216664) (lf 1098962979258777626) (lf 1261038684137005078)) (node (lf 1548349) (lf 7526974227183351070744) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571222) (lf 115459526557778) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025498824900700) (lf 1044913188271620110) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 86441664369572614550798350) (lf 810740302842593320) (lf 1098993765584617514) (lf 86441664369572614550798350)) (node (lf 2105533) (lf 8043618171436002656284) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 1157552657650221078) (lf 14967070935) (lf 14967070935)) (node (lf 3293467) (lf 1098993767195508818) (lf 3293467) (lf 3293467))) (node (node (lf 1342130966965354539) (lf 954870335466537012) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 8043708269824413548682) (lf 9371927861033094037534) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429788193594314408012) (lf 1044943972181000225) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3244363) (lf 108861718052886) (lf 3244363) (lf 3244363)))) (node (node (node (lf 927837191354310794) (lf 3506559) (lf 7453232285785140805654) (lf 927837191354310794)) (node (lf 93696104730989123407757334) (lf 1144031964036055126) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929206032956583854226) (lf 9298113875234985246772) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140204444672183) (lf 945847190340386854) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 50029859676187) (lf 810737553593761820) (lf 9076861018447473901594) (lf 50029859676187)) (node (lf 12685058205) (lf 7895963151853741735960) (lf 12685058205) (lf 12685058205)) (node (lf 14564384969) (lf 115459526590546) (lf 14564384969) (lf 14564384969)) (node (lf 17114783935) (lf 16509927542) (lf 17114783935) (lf 17114783935))) (node (node (lf 270367) (lf 1080956280485314600) (lf 1107994367903711282) (lf 270367)) (node (lf 116561924366530) (lf 9371927859933582409756) (lf 116561924366530) (lf 116561924366530)) (node (lf 761937) (lf 141300398866470) (lf 761937) (lf 761937)) (node (lf 3260711) (lf 135249460641806) (lf 3260711) (lf 3260711))) (node (node (lf 26941189349415) (lf 1080963977066709046) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323533) (lf 9371846801737359360040) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114456239) (lf 1108013059601661985) (lf 17114456239) (lf 17114456239)) (node (lf 3342675) (lf 135250265948186) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 109962438312073) (lf 3228003) (lf 13288128562) (lf 109962438312073)) (node (lf 7583703085) (lf 963880282359513160) (lf 7583703085) (lf 7583703085)) (node (lf 113813078204559) (lf 9297969755648862617644) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057856721) (lf 693632417067646990) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7674638256168252833928) (lf 918841536031588368) (lf 945863683954327574) (lf 7674638256168252833928)) (node (lf 3825639449) (lf 5829873768000938803216) (lf 3825639449) (lf 3825639449)) (node (lf 48934106488855) (lf 8043735281518988918842) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775554745) (lf 111063828856906) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6862900449933387776138) (lf 756694358199435294) (lf 9076707902657212792870) (lf 6862900449933387776138)) (node (lf 17114325179) (lf 6862900449926877265948) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066907) (lf 11141128230) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 115458116829226) (lf 3449251) (lf 3449251))) (node (node (lf 100617059377319) (lf 981879287706239020) (lf 1062964973934575698) (lf 100617059377319)) (node (lf 128106595147973) (lf 8043564129339985739806) (lf 128106595147973) (lf 128106595147973)) (node (lf 1597603) (lf 141302814277674) (lf 1597603) (lf 1597603)) (node (lf 3326259) (lf 107761669390350) (lf 3326259) (lf 3326259)))) (node (node (node (lf 112711552966797) (lf 3539313) (lf 127556637229126) (lf 112711552966797)) (node (lf 1378133375436881971) (lf 1080976071694614604) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436448785) (lf 7896125292435443646508) (lf 5436448785) (lf 5436448785)) (node (lf 1675407239156768852) (lf 13288669254) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 100615985504407) (lf 783715955561054232) (lf 9076545766473557393434) (lf 100615985504407)) (node (lf 1531963) (lf 9297870661063897497616) (lf 1531963) (lf 1531963)) (node (lf 119311441649815) (lf 9372026973210245202010) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980533467) (lf 1062977064535949416) (lf 16980533467) (lf 16980533467))) (node (node (lf 103364831715468) (lf 954870333990141982) (lf 127556503011370) (lf 103364831715468)) (node (lf 466977) (lf 6862972507520915324956) (lf 466977) (lf 466977)) (node (lf 8389369885) (lf 16510099574) (lf 8389369885) (lf 8389369885)) (node (lf 3277079) (lf 135253084700790) (lf 3277079) (lf 3277079))) (node (node (lf 128105521160329) (lf 1116988376039227438) (lf 9076897071433748742214) (lf 128105521160329)) (node (lf 8560226109437932765320) (lf 8855274911780210950174) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136355549880488) (lf 115461874925601) (lf 136355549880488) (lf 136355549880488)) (node (lf 3547567) (lf 8707773007988211138574) (lf 3547567) (lf 3547567)))) (node (node (node (lf 96216999387275) (lf 3375485) (lf 134156257230956) (lf 96216999387275)) (node (lf 31339772796967) (lf 981901277938794580) (lf 31339772796967) (lf 31339772796967)) (node (lf 50033618231379) (lf 7379517383576880857140) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 84671522488346) (lf 2023543) (lf 2023543))) (node (node (lf 1261056277933719577) (lf 981891931351760920) (lf 1107993270808395802) (lf 1261056277933719577)) (node (lf 8389107771) (lf 8043483061248158040088) (lf 8389107771) (lf 8389107771)) (node (lf 1777753) (lf 78074721083406) (lf 1777753) (lf 1777753)) (node (lf 114852675792886373586534460) (lf 10067476502) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 122606218076311) (lf 837761900606865448) (lf 108864805060658) (lf 122606218076311)) (node (lf 1450145) (lf 9371783744745506291740) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 107762474557466) (lf 14967038159) (lf 14967038159)) (node (lf 3473693) (lf 1108019658147938420) (lf 3473693) (lf 3473693))) (node (node (lf 59926672416811) (lf 1080962877555081268) (lf 59926672416811) (lf 59926672416811)) (node (lf 1679437) (lf 7527082322370501181480) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 945866977925742625) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457357) (lf 134150485868566) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10035389090458612408334) (lf 734172510832263184) (lf 9076545764274534137878) (lf 10035389090458612408334)) (node (lf 105015642742935) (lf 1144034165206794330) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327672045651) (lf 8855419039062914973748) (lf 64327672045651) (lf 64327672045651)) (node (lf 1144050661371822294) (lf 9127215146) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1270064576834273307) (lf 900809546141335580) (lf 107763280003110) (lf 1270064576834273307)) (node (lf 16980091037) (lf 7895981166252251250712) (lf 16980091037) (lf 16980091037)) (node (lf 16711885013) (lf 134151224262772) (lf 16711885013) (lf 16711885013)) (node (lf 17114783967) (lf 107762475434010) (lf 17114783967) (lf 17114783967))) (node (node (lf 1319071) (lf 1144021519011135528) (lf 1062964968028782642) (lf 1319071)) (node (lf 179225630408775) (lf 7379454321087469649950) (lf 179225630408775) (lf 179225630408775)) (node (lf 1056849) (lf 945847186716147745) (lf 1056849) (lf 1056849)) (node (lf 3424553) (lf 882787999866339342) (lf 3424553) (lf 3424553))) (node (node (lf 11142112670088899641358) (lf 1144021519950659638) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1062963875027697804) (lf 8043699242826365239336) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139654084542638) (lf 1108019656671526945) (lf 139654084542638) (lf 139654084542638)) (node (lf 3359063) (lf 108862791794726) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 1597579) (lf 3539291) (lf 135251071254566) (lf 1597579)) (node (lf 12819226791) (lf 981886984287633466) (lf 12819226791) (lf 12819226791)) (node (lf 52232104534031) (lf 9371900844932887904296) (lf 52232104534031) (lf 52232104534031)) (node (lf 13577380161132188991568) (lf 9396355114) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 114908697059469) (lf 774708755769425936) (lf 1098960780235456534) (lf 114908697059469)) (node (lf 1107989974287311014) (lf 1135043456478969976) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134704738771155) (lf 8043618185729653817398) (lf 134704738771155) (lf 134704738771155)) (node (lf 2039929) (lf 127552476479530) (lf 2039929) (lf 2039929))) (node (node (lf 120407194837147) (lf 954852741669879836) (lf 1107976775717503014) (lf 120407194837147)) (node (lf 4228341791) (lf 7896017195049270280216) (lf 4228341791) (lf 4228341791)) (node (lf 9150562459341049888920) (lf 141300398669838) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056889) (lf 1098962980869931034) (lf 1056889) (lf 1056889))) (node (node (lf 3557138473) (lf 819749701120606252) (lf 909835989533933638) (lf 3557138473)) (node (lf 113263121064130) (lf 7379472335485979164702) (lf 113263121064130) (lf 113263121064130)) (node (lf 2105567) (lf 1157552658723962918) (lf 2105567) (lf 2105567)) (node (lf 3260715) (lf 9076491716680959082510) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10403045515) (lf 3309929) (lf 16375513138) (lf 10403045515)) (node (lf 11879702697) (lf 1135017068199903304) (lf 11879702697) (lf 11879702697)) (node (lf 122609439662223) (lf 8855256905078282829868) (lf 122609439662223) (lf 122609439662223)) (node (lf 16577896691) (lf 891790800672309262) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 1116982327450206224) (lf 7748524306153106620438) (lf 1237015)) (node (lf 12416639157) (lf 7822122127965194256400) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 9372026955618059157562) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641238713) (lf 909835985507401798) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8043618172539877081226) (lf 810737553727979550) (lf 9076897053841562697766) (lf 8043618172539877081226)) (node (lf 17114325167) (lf 7895918118056491204636) (lf 17114325167) (lf 17114325167)) (node (lf 14698504347) (lf 1605793) (lf 14698504347) (lf 14698504347)) (node (lf 3211535) (lf 13154484274) (lf 3211535) (lf 3211535))) (node (node (lf 1384489) (lf 1144021519279570988) (lf 7748542346939895201862) (lf 1384489)) (node (lf 119310502125705) (lf 7896017198347805163550) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 141300532297778) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359035) (lf 891820487888912398) (lf 3359035) (lf 3359035)))) (node (node (node (lf 918828892453732493) (lf 3277175) (lf 127556905664586) (lf 918828892453732493)) (node (lf 3825639475) (lf 1144026468625399884) (lf 3825639475) (lf 3825639475)) (node (lf 14027448521) (lf 9298113870836938735660) (lf 14027448521) (lf 14027448521)) (node (lf 139104664576213) (lf 16375677044) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782210711) (lf 837759151089598488) (lf 1044919782924959770) (lf 118209782210711)) (node (lf 32439015923739) (lf 5829873772398985314328) (lf 32439015923739) (lf 32439015923739)) (node (lf 118211661586583) (lf 17248583713) (lf 118211661586583) (lf 118211661586583)) (node (lf 139654890143962) (lf 747675612864626702) (lf 139654890143962) (lf 139654890143962))) (node (node (lf 34636696870927) (lf 1080953531370700830) (lf 945864778902454314) (lf 34636696870927)) (node (lf 1564857) (lf 8043600157037493141532) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 107762206122006) (lf 6376087583) (lf 6376087583)) (node (lf 3424537) (lf 1107994369380499526) (lf 3424537) (lf 3424537))) (node (node (lf 8560118009301034123400) (lf 837768497676632116) (lf 9076897073632771997770) (lf 8560118009301034123400)) (node (lf 58829979639883) (lf 8043699237328807100446) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 141303620337780) (lf 7181262891) (lf 7181262891)) (node (lf 3375433) (lf 9076842997451894620174) (lf 3375433) (lf 3375433)))) (node (node (node (lf 96217938911371) (lf 3506557) (lf 693636809342795798) (lf 96217938911371)) (node (lf 65425170161715) (lf 1144030864524427348) (lf 65425170161715) (lf 65425170161715)) (node (lf 120410953392339) (lf 8043618184630142189620) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684415537923154006) (lf 945840593270620186) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 828750302635278472) (lf 1144003925751349272) (lf 8560235090792355086362) (lf 828750302635278472)) (node (lf 8389107757) (lf 6346391613663047041048) (lf 8389107757) (lf 8389107757)) (node (lf 5973385289) (lf 17248124970) (lf 5973385289) (lf 5973385289)) (node (lf 1153060609204256956) (lf 1605772) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 122608365592727) (lf 918841537642201128) (lf 134153572876338) (lf 122608365592727)) (node (lf 1630403) (lf 8043708243428550230044) (lf 1630403) (lf 1630403)) (node (lf 17114587295) (lf 1157540563290570778) (lf 17114587295) (lf 17114587295)) (node (lf 3473695) (lf 13154500622) (lf 3473695) (lf 3473695))) (node (node (lf 130304812884109) (lf 837769597188259894) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082885) (lf 7896026211044618059816) (lf 114912724082885) (lf 114912724082885)) (node (lf 138554573168812) (lf 1157554860163170378) (lf 138554573168812) (lf 138554573168812)) (node (lf 3457359) (lf 13154598938) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 92919001391241) (lf 3440993) (lf 13556596778) (lf 92919001391241)) (node (lf 1450033) (lf 1135009371618508858) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 9372026945722454507560) (lf 14027448523) (lf 14027448523)) (node (lf 111225898279994892218925104) (lf 111060070760522) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 97316510998665) (lf 810737552788455440) (lf 909809593067388950) (lf 97316510998665)) (node (lf 1107989974220062870) (lf 5756068777307456864272) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 118761551708356) (lf 9150548930943806783542) (lf 118761551708356) (lf 118761551708356)) (node (lf 66528440295513) (lf 13154451506) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 120407060603019) (lf 981874339434151964) (lf 1062957275339915302) (lf 120407060603019)) (node (lf 8523341879) (lf 9298122867041077215256) (lf 8523341879) (lf 8523341879)) (node (lf 52232909905995) (lf 1062927584633036814) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105593) (lf 1062940780920668198) (lf 2105593) (lf 2105593))) (node (node (lf 160532187676712) (lf 900827139401121836) (lf 1098987173883838534) (lf 160532187676712)) (node (lf 57729796874311) (lf 7895981169550786134046) (lf 57729796874311) (lf 57729796874311)) (node (lf 1777825) (lf 1157559255793827878) (lf 1777825) (lf 1777825)) (node (lf 3522861) (lf 8560036925811680657422) (lf 3522861) (lf 3522861)))) (node (node (node (lf 86321394720907) (lf 3285391) (lf 14094467154) (lf 86321394720907)) (node (lf 11879686289) (lf 927853684363739212) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 8043618180232095678508) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 1107963582786486286) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 878287699444989976) (lf 9076843001849941131286) (lf 47832447049751)) (node (lf 12416622761) (lf 6346391609265000529936) (lf 12416622761) (lf 12416622761)) (node (lf 103366625961301253300994070) (lf 8043735291414593568844) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9445854497302812360888) (lf 1098987169857306694) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10478164998020239958042) (lf 878304192522305566) (lf 115454224252970) (lf 10478164998020239958042)) (node (lf 516145) (lf 9297870667660967264284) (lf 516145) (lf 516145)) (node (lf 8389369947) (lf 14094180434) (lf 8389369947) (lf 8389369947)) (node (lf 3375377) (lf 127552744914994) (lf 3375377) (lf 3375377))) (node (node (lf 10920940896786848227366) (lf 900815593925050414) (lf 9076707920249398837318) (lf 10920940896786848227366)) (node (lf 128107668906181) (lf 9371765731446508404766) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621357445551554600) (lf 141303082745906) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3350935) (lf 1107993270003089422) (lf 3350935) (lf 3350935)))) (node (node (node (lf 43433863553039) (lf 3424633) (lf 127557442535506) (lf 43433863553039)) (node (lf 12617973941) (lf 1080977171206242382) (lf 12617973941) (lf 12617973941)) (node (lf 16174948557) (lf 9371909854331165917228) (lf 16174948557) (lf 16174948557)) (node (lf 136905641074869) (lf 82472499298326) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 963870386419859607) (lf 918823944382414872) (lf 945840589646479386) (lf 963870386419859607)) (node (lf 12685107355) (lf 6641530511643681980440) (lf 12685107355) (lf 12685107355)) (node (lf 135804116066455) (lf 13154656392) (lf 135804116066455) (lf 135804116066455)) (node (lf 139654218858682) (lf 891790800940744718) (lf 139654218858682) (lf 139654218858682))) (node (node (lf 86440483642843358226989070) (lf 1144021518340046878) (lf 1098989367538040874) (lf 86440483642843358226989070)) (node (lf 1548473) (lf 7600896313666168111132) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 909809593067249686) (lf 8523604047) (lf 8523604047)) (node (lf 3195163) (lf 1098989369148997706) (lf 3195163) (lf 3195163))) (node (node (lf 58827831877675) (lf 918841538447507508) (lf 58827831877675) (lf 58827831877675)) (node (lf 1486246157188972619) (lf 8855419026968287068190) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 68727060930605) (lf 1157536168196784198) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490121) (lf 10066673686) (lf 3490121) (lf 3490121)))) (node (node (node (lf 927828394321764490) (lf 3408255) (lf 747680004871340054) (lf 927828394321764490)) (node (lf 34638307581975) (lf 1117010366271782998) (lf 34638307581975) (lf 34638307581975)) (node (lf 8929206034056162730178) (lf 9371846808334429126708) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140204444672243) (lf 91268592320550) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 972878685320454280) (lf 756694358065217564) (lf 8707908122574102265882) (lf 972878685320454280)) (node (lf 12685107357) (lf 8043492068447412797464) (lf 12685107357) (lf 12685107357)) (node (lf 5973286937) (lf 108861046964257) (lf 5973286937) (lf 5973286937)) (node (lf 14093889002893308837950) (lf 15570403432) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 8191210140627843104910) (lf 963862690173468712) (lf 1044943972181000242) (lf 8191210140627843104910)) (node (lf 954875284611965122) (lf 8855419025868775440412) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 778321) (lf 91262820859937) (lf 778321) (lf 778321)) (node (lf 3260709) (lf 127552879132686) (lf 3260709) (lf 3260709))) (node (node (lf 129754989961356) (lf 954863187500105782) (lf 129754989961356) (lf 129754989961356)) (node (lf 130305886871693) (lf 7822320299542938452008) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114734799) (lf 1157554860700041298) (lf 17114734799) (lf 17114734799)) (node (lf 3227987) (lf 127553684439066) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 92369178460297) (lf 3539297) (lf 16375513130) (lf 92369178460297)) (node (lf 7583703087) (lf 927851485340483656) (lf 7583703087) (lf 7583703087)) (node (lf 14027448463) (lf 7527082324569524437036) (lf 14027448463) (lf 14027448463)) (node (lf 16175145169) (lf 134149814943860) (lf 16175145169) (lf 16175145169))) (node (node (lf 7674566190327676371080) (lf 900809545336029200) (lf 1098960780235522070) (lf 7674566190327676371080)) (node (lf 3825655833) (lf 6420151563962208682000) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 8043681238323460374586) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 127552476479538) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 102815008776331) (lf 1134996726765027356) (lf 8707755006783841157158) (lf 102815008776331)) (node (lf 12819325111) (lf 6420178592157042720796) (lf 12819325111) (lf 12819325111)) (node (lf 12765570287955625000986) (lf 10805788698) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3318163) (lf 13154484266) (lf 3318163) (lf 3318163))) (node (node (lf 161631296618535) (lf 954870334929666092) (lf 1062960575888064586) (lf 161631296618535)) (node (lf 1477237858288402505) (lf 6641611579735509680158) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 2900074) (lf 141300532297770) (lf 2900074) (lf 2900074)) (node (lf 3227955) (lf 909805195020812302) (lf 3227955) (lf 3227955)))) (node (node (node (lf 95118293082253) (lf 3457393) (lf 16510386294) (lf 95118293082253)) (node (lf 16174686353) (lf 963882483530252364) (lf 16174686353) (lf 16174686353)) (node (lf 5436465169) (lf 7896107278036934131756) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 1114154) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 87421443301523) (lf 878294296514854936) (lf 7305658335394219212826) (lf 87421443301523)) (node (lf 16711622825) (lf 7822131135164449013776) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415315) (lf 9150666042126304673878) (lf 135804250415315) (lf 135804250415315)) (node (lf 17114833139) (lf 1098989368880562250) (lf 17114833139) (lf 17114833139))) (node (node (lf 87971467575436) (lf 918841536971112478) (lf 108864805060650) (lf 87971467575436)) (node (lf 499761) (lf 6862963500321660567580) (lf 499761) (lf 499761)) (node (lf 6241820701) (lf 16375619700) (lf 6241820701) (lf 6241820701)) (node (lf 3490065) (lf 111063828889674) (lf 3490065) (lf 3490065))) (node (node (lf 128105521160359) (lf 954858789453594670) (lf 9076743949046417866822) (lf 128105521160359)) (node (lf 128107668906121) (lf 7822257243650597011486) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789159081) (lf 108864805060641) (lf 132506789159081) (lf 132506789159081)) (node (lf 3473729) (lf 8707754993589701623822) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1216014783430656015) (lf 3539321) (lf 129757942218856) (lf 1216014783430656015)) (node (lf 16376103093) (lf 1144027565989544014) (lf 16376103093) (lf 16376103093)) (node (lf 16174948497) (lf 8043618181331607306286) (lf 16174948497) (lf 16174948497)) (node (lf 1117027414004367540) (lf 1098960781578240022) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1261056276323049494) (lf 954852741401444376) (lf 1107970178647736346) (lf 1261056276323049494)) (node (lf 4094124085) (lf 7600761203478323494936) (lf 4094124085) (lf 4094124085)) (node (lf 9076770979996205891734) (lf 127552476479521) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020102025498824900668) (lf 1062927586781134862) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 86441664369572614550765582) (lf 878300894658461736) (lf 1108000964973576234) (lf 86441664369572614550765582)) (node (lf 1515697) (lf 8855274910680699322396) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 1157559254720086038) (lf 14967070927) (lf 14967070927)) (node (lf 3326235) (lf 1108000966450266194) (lf 3326235) (lf 3326235))) (node (node (lf 1342130966965370923) (lf 963869287243235380) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 927853687049044106) (lf 9372026940224896368670) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13429788193594314407980) (lf 1062958370958917665) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3293515) (lf 111060741341206) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1187857) (lf 3539327) (lf 7748380190965030502422) (lf 1187857)) (node (lf 101717107859607) (lf 1144031966183538774) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929206034056095482002) (lf 9371900851529957670964) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775308983) (lf 1044926382142717990) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 50031738724379) (lf 819744752848519196) (lf 9076897047244492931098) (lf 50031738724379)) (node (lf 16980091061) (lf 9371702677753190219800) (lf 16980091061) (lf 16980091061)) (node (lf 16711885015) (lf 141301338177618) (lf 16711885015) (lf 16711885015)) (node (lf 2089183) (lf 1107967981101432854) (lf 2089183) (lf 2089183))) (node (node (lf 270365) (lf 1116985077504344104) (lf 1044946171204288562) (lf 270365)) (node (lf 1630279) (lf 9372026939125384740892) (lf 1630279) (lf 1630279)) (node (lf 761889) (lf 891803990382395425) (lf 761889) (lf 761889)) (node (lf 3309863) (lf 5682272792713718054926) (lf 3309863) (lf 3309863))) (node (node (lf 26941189349391) (lf 1116992774085738550) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886822541) (lf 7600977385056530694184) (lf 130305886822541) (lf 130305886822541)) (node (lf 17047617742) (lf 1157559260491448428) (lf 17047617742) (lf 17047617742)) (node (lf 3375445) (lf 11140415526) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 900812294652559497) (lf 3260771) (lf 13556596786) (lf 900812294652559497)) (node (lf 3288670225) (lf 963880284506996808) (lf 3288670225) (lf 3288670225)) (node (lf 14966972619) (lf 9371756731943835041836) (lf 14966972619) (lf 14966972619)) (node (lf 132507057856689) (lf 747675612596191246) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403111059) (lf 927831143100301328) (lf 1044942875756658710) (lf 10403111059)) (node (lf 8120639541) (lf 6420169578360718196752) (lf 8120639541) (lf 8120639541)) (node (lf 65426915254295) (lf 8855419042361449857082) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775456473) (lf 115461875368018) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8043492070650799079562) (lf 774708756708950046) (lf 8560235097389424853030) (lf 8043492070650799079562)) (node (lf 12819292335) (lf 7379409283991684235292) (lf 12819292335) (lf 12819292335)) (node (lf 14967070923) (lf 344097) (lf 14967070923) (lf 14967070923)) (node (lf 3482023) (lf 127552744914986) (lf 3482023) (lf 3482023))) (node (node (lf 819750800968704162) (lf 1080958479508570156) (lf 1098993770953605202) (lf 819750800968704162)) (node (lf 110514274869385) (lf 6715425577628246376478) (lf 110514274869385) (lf 110514274869385)) (node (lf 16241934498) (lf 141303082745898) (lf 16241934498) (lf 16241934498)) (node (lf 3375413) (lf 891790796242960398) (lf 3375413) (lf 3375413)))) (node (node (node (lf 774704907479523466) (lf 3178869) (lf 129755660517446) (lf 774704907479523466)) (node (lf 168228903354419) (lf 1117004868713644108) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965257) (lf 8043699245025388494892) (lf 7583965257) (lf 7583965257)) (node (lf 1675407239156768820) (lf 13557104714) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 118208171548823) (lf 878297595049787416) (lf 84665751126042) (lf 118208171548823)) (node (lf 33539064487979) (lf 9371765723749927010320) (lf 33539064487979) (lf 33539064487979)) (node (lf 135804250415255) (lf 9372063014101892137072) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980533435) (lf 1099005861554978920) (lf 16980533435) (lf 16980533435))) (node (node (lf 1302559) (lf 963859941058854942) (lf 129755526299690) (lf 1302559)) (node (lf 1056825) (lf 8043564128240474112028) (lf 1056825) (lf 1056825)) (node (lf 1826911) (lf 17248993398) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 909835985775837254) (lf 3293463) (lf 3293463))) (node (node (lf 828759099802173576) (lf 1135002774548742190) (lf 8560235117180634153034) (lf 828759099802173576)) (node (lf 8560262138234951729288) (lf 9150422816960100646942) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131957033337000) (lf 115461875572818) (lf 131957033337000) (lf 131957033337000)) (node (lf 3211591) (lf 9076707889463073259534) (lf 3211591) (lf 3211591)))) (node (node (node (lf 113809185431691) (lf 3391869) (lf 135255768875116) (lf 113809185431691)) (node (lf 65424767508531) (lf 1080980469741125716) (lf 65424767508531) (lf 65424767508531)) (node (lf 1522266157846528083) (lf 7896026217641687826484) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827109511255) (lf 84671522553882) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 101715094462601) (lf 1080953530968047640) (lf 7453376403172240179226) (lf 101715094462601)) (node (lf 4094074925) (lf 9150287705672744402968) (lf 4094074925) (lf 4094074925)) (node (lf 5973401685) (lf 1319052) (lf 5973401685) (lf 5973401685)) (node (lf 16980549869) (lf 10335911962) (lf 16980549869) (lf 16980549869))) (node (node (lf 105014032031887) (lf 878304193193394216) (lf 111063828348978) (lf 105014032031887)) (node (lf 2105521) (lf 8043681221830785957916) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 891797393312587802) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 82472901722126) (lf 3490077) (lf 3490077))) (node (node (lf 4094009387) (lf 1116991674574110772) (lf 4094009387) (lf 4094009387)) (node (lf 59928820162635) (lf 8043591156435308150824) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091565) (lf 1157540566511796298) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490125) (lf 135249997512726) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10035389090458612408334) (lf 878287698908119056) (lf 82466727870486) (lf 10035389090458612408334)) (node (lf 135802505322663) (lf 1117024659922944112) (lf 135802505322663) (lf 135802505322663)) (node (lf 1531274456747122770) (lf 9371927873127721943092) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1144050661371822262) (lf 13154451498) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1270064576834289691) (lf 900827138327379996) (lf 891803990382493734) (lf 1270064576834289691)) (node (lf 9298010295745849426076) (lf 8855211858086892765208) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564368537) (lf 747686058359308302) (lf 14564368537) (lf 14564368537)) (node (lf 17114783935) (lf 891797398010511386) (lf 17114783935) (lf 17114783935))) (node (node (lf 1319069) (lf 783720904101576748) (lf 1108000964973576242) (lf 1319069)) (node (lf 179226167279687) (lf 7600815249972386922526) (lf 179226167279687) (lf 179226167279687)) (node (lf 663585) (lf 945847192018108454) (lf 663585) (lf 663585)) (node (lf 3522857) (lf 7305586271203111387150) (lf 3522857) (lf 3522857))) (node (node (lf 97318524477583) (lf 900822190994817082) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062962225558880396) (lf 9371864816135868874792) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17047339182) (lf 78074721927182) (lf 17047339182) (lf 17047339182)) (node (lf 3424599) (lf 111061815083046) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 1335443) (lf 3318163) (lf 409642) (lf 1335443)) (node (lf 11745419407) (lf 981891933633462330) (lf 11745419407) (lf 11745419407)) (node (lf 52232104501263) (lf 8043744278822639026216) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577380161132188991536) (lf 9396355122) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 97316511015049) (lf 878296495001272336) (lf 1107967979624415254) (lf 97316511015049)) (node (lf 1107989974287310998) (lf 1144050655733727352) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 134704470319301) (lf 9371846809433940754486) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393833) (lf 129751499767850) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 102814874558611) (lf 954870333855924252) (lf 891820489499525158) (lf 102814874558611)) (node (lf 8523341883) (lf 9371756720948718764056) (lf 8523341883) (lf 8523341883)) (node (lf 1794139) (lf 891790796242821134) (lf 1794139) (lf 1794139)) (node (lf 1056881) (lf 1107970180124688410) (lf 1056881) (lf 1056881))) (node (node (lf 368681) (lf 878301994438541356) (lf 945864786552963142) (lf 368681)) (node (lf 117661167575234) (lf 7527046288075924013086) (lf 117661167575234) (lf 117661167575234)) (node (lf 1826977) (lf 1062940778772611105) (lf 1826977) (lf 1826977)) (node (lf 3309867) (lf 747675606824828942) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13624270987) (lf 3506539) (lf 16509747250) (lf 13624270987)) (node (lf 11879702673) (lf 1135017070347386952) (lf 11879702673) (lf 11879702673)) (node (lf 13893165199) (lf 9371765739143089799212) (lf 13893165199) (lf 13893165199)) (node (lf 2007283) (lf 1044913188003184654) (lf 2007283) (lf 2007283))) (node (node (lf 30238650343447) (lf 1134996725959720976) (lf 9076689879462610255894) (lf 30238650343447)) (node (lf 12416639145) (lf 7895909104260166680592) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907527) (lf 8855355999663247949896) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905641107641) (lf 945864782526431302) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1286173) (lf 878300893987373086) (lf 13153746986) (lf 1286173)) (node (lf 17114325151) (lf 8043492070646436053020) (lf 17114325151) (lf 17114325151)) (node (lf 999919527894007962) (lf 13288874054) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244303) (lf 108861046964274) (lf 3244303) (lf 3244303))) (node (node (lf 3288670247) (lf 810743601377476654) (lf 8560199086184591867974) (lf 3288670247)) (node (lf 128106595147913) (lf 8043591150937750011934) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 111055640870945) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391803) (lf 945863683417456654) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1171471) (lf 3309943) (lf 129755928952906) (lf 1171471)) (node (lf 4094074931) (lf 954876381639639118) (lf 4094074931) (lf 4094074931)) (node (lf 16174948559) (lf 9371900847131911159852) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576181) (lf 16509894774) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 819742003801809042) (lf 878304192119652376) (lf 1098962979258712090) (lf 819742003801809042)) (node (lf 11584834534455804051498) (lf 6198808653873847435288) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 135804116164759) (lf 134151224172660) (lf 135804116164759) (lf 135804116164759)) (node (lf 139654890143930) (lf 78074721157134) (lf 139654890143930) (lf 139654890143930))) (node (node (lf 52228882915343) (lf 1116982328389730334) (lf 1098987168514752554) (lf 52228882915343)) (node (lf 1564849) (lf 9371765730346996776988) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 107762206908438) (lf 6376054863) (lf 6376054863)) (node (lf 3473689) (lf 945866981818122314) (lf 3473689) (lf 3473689))) (node (node (lf 1044936280432255112) (lf 900818892459933748) (lf 9076843034835289964626) (lf 1044936280432255112)) (node (lf 1486237360290627659) (lf 8043708244528061857822) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1630362445917274154) (lf 135253084520481) (lf 1630362445917274154) (lf 1630362445917274154)) (node (lf 3408201) (lf 9076897040647423164430) (lf 3408201) (lf 3408201)))) (node (node (node (lf 113810124955787) (lf 3539325) (lf 7305604289999667413014) (lf 113810124955787)) (node (lf 30239992635415) (lf 1144030866671910996) (lf 30239992635415) (lf 30239992635415)) (node (lf 133605092925651) (lf 9297996781644673400884) (lf 133605092925651) (lf 133605092925651)) (node (lf 1684415537923153974) (lf 1044919785072951322) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 972865490711134344) (lf 1144021517937393688) (lf 8707809043382299934746) (lf 972865490711134344)) (node (lf 8389107741) (lf 6420178589958019465240) (lf 8389107741) (lf 8389107741)) (node (lf 8120901717) (lf 13154484257) (lf 8120901717) (lf 8120901717)) (node (lf 2089087) (lf 13288702022) (lf 2089087) (lf 2089087))) (node (node (lf 7010483411371519295630) (lf 927833893154439208) (lf 135253084520498) (lf 7010483411371519295630)) (node (lf 1663171) (lf 8043735265026314502172) (lf 1663171) (lf 1663171)) (node (lf 9371950412022486253726) (lf 1157560354500165658) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3490079) (lf 108861181181966) (lf 3490079) (lf 3490079))) (node (node (lf 103365905588364) (lf 900819991971561526) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912724082829) (lf 9371765736944066543656) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957301805228) (lf 1157559258209747018) (lf 131957301805228) (lf 131957301805228)) (node (lf 3490127) (lf 108861986488346) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 110511187435657) (lf 3473761) (lf 14093533226) (lf 110511187435657)) (node (lf 3288719405) (lf 1144016570873266234) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 9372062974519473537064) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177961) (lf 115458117271634) (lf 16175177961) (lf 16175177961))) (node (node (lf 114908697043081) (lf 819744752043212816) (lf 945838390623223830) (lf 114908697043081)) (node (lf 1515577) (lf 5829855753602429288464) (lf 1515577) (lf 1515577)) (node (lf 134154915848402) (lf 9372026953419035902006) (lf 134154915848402) (lf 134154915848402)) (node (lf 66528440295481) (lf 108860778528818) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 120409073885339) (lf 981891931620196380) (lf 1098986072358944806) (lf 120409073885339)) (node (lf 4228243487) (lf 9372026936926361485336) (lf 4228243487) (lf 4228243487)) (node (lf 52232909905947) (lf 1062938032275816462) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105585) (lf 1098969577939697702) (lf 2105585) (lf 2105585))) (node (node (lf 1368103) (lf 918828892922937388) (lf 1107994373138595910) (lf 1368103)) (node (lf 57730333745223) (lf 8043555122140730982430) (lf 57730333745223) (lf 57730333745223)) (node (lf 2105553) (lf 10804936746) (lf 2105553) (lf 2105553)) (node (lf 3522863) (lf 78068681359374) (lf 3522863) (lf 3522863)))) (node (node (node (lf 95117487743115) (lf 3375473) (lf 15570862184) (lf 95117487743115)) (node (lf 16174686381) (lf 954875282128011340) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 9371783753541599313964) (lf 5436465229) (lf 5436465229)) (node (lf 1990867) (lf 10067443734) (lf 1990867) (lf 1990867))) (node (node (lf 1252030385236410391) (lf 734173610880778264) (lf 9076897045045469675542) (lf 1252030385236410391)) (node (lf 12416622745) (lf 6420178585559972954128) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215151126) (lf 9298113888429124780108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812229816) (lf 1107994369112064070) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10478164998020239958042) (lf 900809546275553310) (lf 127550328553514) (lf 10478164998020239958042)) (node (lf 516129) (lf 9371657643955939688476) (lf 516129) (lf 516129)) (node (lf 6241869853) (lf 17248698450) (lf 6241869853) (lf 6241869853)) (node (lf 3408145) (lf 129751768203314) (lf 3408145) (lf 3408145))) (node (node (lf 97318121824393) (lf 900827139535339566) (lf 8560235114981610897478) (lf 97318121824393)) (node (lf 119310502109321) (lf 7379535385880762466334) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621361843598065704) (lf 141303619682354) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3375425) (lf 7453376396575170412558) (lf 3375425) (lf 3375425)))) (node (node (node (lf 43433863667727) (lf 3449251) (lf 129756465823826) (lf 43433863667727)) (node (lf 134153036562613) (lf 1117005968225271886) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027432081) (lf 9371927868729675431980) (lf 14027432081) (lf 14027432081)) (node (lf 139104664330421) (lf 107762206965782) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 963870386419851410) (lf 918841536568459288) (lf 1044919782925025306) (lf 963870386419851410)) (node (lf 12819325083) (lf 6862891440528599253016) (lf 12819325083) (lf 12819325083)) (node (lf 9076798002144061571270) (lf 17248583816) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 909805199450259470) (lf 2072701) (lf 2072701))) (node (node (lf 86441664234464075638292494) (lf 774711505823563816) (lf 1107996566926999594) (lf 86441664234464075638292494)) (node (lf 1548465) (lf 7822257242551085383708) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 1157536164975558678) (lf 6375989279) (lf 6375989279)) (node (lf 3244315) (lf 1107996568403755082) (lf 3244315) (lf 3244315))) (node (node (lf 1342104577880981547) (lf 927840490224205876) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 120410416455883) (lf 9150566932148176764958) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722466349) (lf 945864784204152902) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539273) (lf 10066739222) (lf 3539273) (lf 3539273)))) (node (node (node (lf 927837190414786698) (lf 3441023) (lf 882796796496363542) (lf 927837190414786698)) (node (lf 65425170161703) (lf 1135024764781297750) (lf 65425170161703) (lf 65425170161703)) (node (lf 8043744303020015894674) (lf 7896125296833490157620) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775538359) (lf 107763280707622) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1269787) (lf 774708756574732316) (lf 9003056027753991962650) (lf 1269787)) (node (lf 16980091067) (lf 6715371531134182948888) (lf 16980091067) (lf 16980091067)) (node (lf 8120901657) (lf 108862456823878) (lf 8120901657) (lf 8120901657)) (node (lf 2089207) (lf 15838838892) (lf 2089207) (lf 2089207))) (node (node (lf 8191210140627843072142) (lf 963877533915988008) (lf 1062958370958917682) (lf 8191210140627843072142)) (node (lf 112163609419970) (lf 9150566931048665137180) (lf 112163609419970) (lf 112163609419970)) (node (lf 778273) (lf 107763279904801) (lf 778273) (lf 778273)) (node (lf 3211559) (lf 129751902421006) (lf 3211559) (lf 3211559))) (node (node (lf 1062952877965025420) (lf 963870386754863158) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306155323589) (lf 7896107275837910876200) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114734767) (lf 1157560358258262098) (lf 17114734767) (lf 17114734767)) (node (lf 3277139) (lf 129752707727386) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 109961364504713) (lf 3162467) (lf 16509747242) (lf 109961364504713)) (node (lf 3288703017) (lf 954873083104755784) (lf 3288703017) (lf 3288703017)) (node (lf 122609439695047) (lf 7822230229749414133804) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175145137) (lf 135249326571638) (lf 16175145137) (lf 16175145137))) (node (node (lf 7674638256168252850316) (lf 900827137522073616) (lf 1107967979624480790) (lf 7674638256168252850316)) (node (lf 8120639543) (lf 6641512492847125954576) (lf 8120639543) (lf 8120639543)) (node (lf 65426915254355) (lf 8043699252721969889338) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775554793) (lf 135249057988658) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 120407194820747) (lf 1135014318951071772) (lf 9076689888258703278118) (lf 120407194820747)) (node (lf 12819325103) (lf 6641539521041959993372) (lf 12819325103) (lf 12819325103)) (node (lf 12765570287955624935450) (lf 11140382753) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3350935) (lf 108861046964266) (lf 3350935) (lf 3350935))) (node (node (lf 161631833489447) (lf 963864889196724268) (lf 1098989372907094090) (lf 161631833489447)) (node (lf 114912455614661) (lf 6862972508620426952734) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990851) (lf 141300800765994) (lf 1990851) (lf 1990851)) (node (lf 3277107) (lf 1044913185855193102) (lf 3277107) (lf 3277107)))) (node (node (node (lf 112710479126669) (lf 3482023) (lf 111063962566726) (lf 112710479126669)) (node (lf 8855234388183685070992) (lf 981896879892283468) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436448841) (lf 8043681230626878980140) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 1114162) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 100615582834835) (lf 774708756306296856) (lf 7748380193164053757978) (lf 100615582834835)) (node (lf 16711622809) (lf 7895918111459421437968) (lf 16711622809) (lf 16711622809)) (node (lf 119311441748119) (lf 9372026971011221946454) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114833115) (lf 1107996568135319626) (lf 17114833115) (lf 17114833115))) (node (node (lf 103364831715482) (lf 927831144039825438) (lf 111063828348970) (lf 103364831715482)) (node (lf 499745) (lf 8043555121041219354652) (lf 499745) (lf 499745)) (node (lf 8389369933) (lf 17248977012) (lf 8389369933) (lf 8389369933)) (node (lf 3522833) (lf 115461875400786) (lf 3522833) (lf 3522833))) (node (node (lf 128104447402121) (lf 963865988708352046) (lf 9076843028238220197958) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 7896044219945569435678) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 141300533329990) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506497) (lf 9002902898769591320590) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1216014783430770703) (lf 3187075) (lf 134155988795496) (lf 1216014783430770703)) (node (lf 134153036562613) (lf 963886879429279828) (lf 134153036562613) (lf 134153036562613)) (node (lf 8855378520966094717072) (lf 9372026949020989390894) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1135041812513849524) (lf 1107967980832997398) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10330573028833030774806) (lf 954870333587488792) (lf 891820488694218778) (lf 10330573028833030774806)) (node (lf 4094124077) (lf 7822122132363240767512) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061472918) (lf 141303082975340) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020102025498824769596) (lf 1098956383800164366) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 87421577519247) (lf 819747502097350696) (lf 1108013059601661994) (lf 87421577519247)) (node (lf 1515681) (lf 9150422815860589019164) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 1157560354231730198) (lf 17114587355) (lf 17114587355)) (node (lf 3375389) (lf 1108013061078171752) (lf 3375389) (lf 3375389))) (node (node (lf 1417261) (lf 963877534721294388) (lf 1417261) (lf 1417261)) (node (lf 981896882577490058) (lf 7527055300772736909352) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13429734148749316948012) (lf 1157554859894734918) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3342667) (lf 115458787917846) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1225005489071464462) (lf 734170311808974864) (lf 8707610882799672016918) (lf 1225005489071464462)) (node (lf 135802102669479) (lf 1080983768276009050) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 8043744285419708792884) (lf 1744981) (lf 1744981)) (node (lf 135805995245751) (lf 1098969577671262246) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 50031738740763) (lf 837759151358033948) (lf 91262820892710) (lf 50031738740763)) (node (lf 12684992669) (lf 7379472332187444281368) (lf 12684992669) (lf 12684992669)) (node (lf 14564384921) (lf 129751768203297) (lf 14564384921) (lf 14564384921)) (node (lf 2089151) (lf 84671790923802) (lf 2089151) (lf 2089151))) (node (node (lf 270361) (lf 1134999476013858856) (lf 1062960569982206002) (lf 270361)) (node (lf 47834058006599) (lf 6420223629252828135454) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056857) (lf 909818389160312865) (lf 1056857) (lf 1056857)) (node (lf 3326247) (lf 675618012249899022) (lf 3326247) (lf 3326247))) (node (node (lf 34637770743847) (lf 1135007172595253302) (lf 34637770743847) (lf 34637770743847)) (node (lf 1062963875027697860) (lf 7822338313941447966760) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17047617710) (lf 1108015261510713452) (lf 17047617710) (lf 17047617710)) (node (lf 3391829) (lf 11140481062) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 9597722763) (lf 3309923) (lf 14093533234) (lf 9597722763)) (node (lf 7583703081) (lf 981894680869027912) (lf 7583703081) (lf 7583703081)) (node (lf 122609439694991) (lf 7379517379178834346028) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507057660081) (lf 78074452721678) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161207443) (lf 963859940119330832) (lf 1062957274266173462) (lf 14161207443)) (node (lf 3825541145) (lf 6862891436130552741904) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907539) (lf 9150566947541339553850) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775456441) (lf 127556503273576) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8043618172539944263826) (lf 878296495940796446) (lf 9076743931454231822374) (lf 8043618172539944263826)) (node (lf 12819292319) (lf 7526983236581629083676) (lf 12819292319) (lf 12819292319)) (node (lf 14967070875) (lf 2105386) (lf 14967070875) (lf 14967070875)) (node (lf 3514795) (lf 129751768203306) (lf 3514795) (lf 3514795))) (node (node (lf 95668787273890) (lf 1116987276527599660) (lf 1108000970208362578) (lf 95668787273890)) (node (lf 128107132035271) (lf 6862999530218191224862) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 141303619682346) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 1044913185855258638) (lf 3424565) (lf 3424565)))) (node (node (node (lf 918820095555379338) (lf 3277173) (lf 134153707094086) (lf 918820095555379338)) (node (lf 168229171789875) (lf 1135019267223158860) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436416017) (lf 9371864818334892130348) (lf 5436416017) (lf 5436416017)) (node (lf 1675405039931916340) (lf 14093975634) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 118209782161559) (lf 810737553325326360) (lf 107762474631194) (lf 118209782161559)) (node (lf 33539064487963) (lf 8043618164838932889616) (lf 33539064487963) (lf 33539064487963)) (node (lf 122609976631495) (lf 9372081028500401651824) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980336827) (lf 1108013060809736296) (lf 16980336827) (lf 16980336827))) (node (node (lf 17044242358287) (lf 963877533244899358) (lf 134153572876330) (lf 17044242358287)) (node (lf 401441) (lf 6862999529118679597084) (lf 401441) (lf 401441)) (node (lf 6376087639) (lf 747680004065992726) (lf 6376087639) (lf 6376087639)) (node (lf 3326231) (lf 1044943974597197894) (lf 3326231) (lf 3326231))) (node (node (lf 1044936280432255142) (lf 1144009973803499566) (lf 8707809069770579001418) (lf 1044936280432255142)) (node (lf 8560262142083443769480) (lf 9297996769550045495326) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136355079848104) (lf 115461875310674) (lf 136355079848104) (lf 136355079848104)) (node (lf 3260743) (lf 8560235084195285319694) (lf 3260743) (lf 3260743)))) (node (node (node (lf 96217938927759) (lf 3416479) (lf 135256305746036) (lf 96217938927759)) (node (lf 65424767508519) (lf 1117009266760155220) (lf 65424767508519) (lf 65424767508519)) (node (lf 185823237144659) (lf 9371765743541136310324) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827109511223) (lf 107762475401242) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 119307280507017) (lf 1116982327987077144) (lf 8707755000186771390490) (lf 119307280507017)) (node (lf 4094074909) (lf 9297861658262689251352) (lf 4094074909) (lf 4094074909)) (node (lf 5973401673) (lf 2105484) (lf 5973401673) (lf 5973401673)) (node (lf 16980549821) (lf 11141218342) (lf 16980549821) (lf 16980549821))) (node (node (lf 122606218076303) (lf 900812295390167080) (lf 115461874925618) (lf 122606218076303)) (node (lf 2105505) (lf 7822338307344378200092) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 1157533966220705818) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 91268994875406) (lf 3359007) (lf 3359007))) (node (node (lf 7315234859) (lf 1135006073083625524) (lf 7315234859) (lf 7315234859)) (node (lf 59929625469003) (lf 9371756729744811786280) (lf 59929625469003) (lf 59929625469003)) (node (lf 132507057627309) (lf 1044946175029739594) (lf 132507057627309) (lf 132507057627309)) (node (lf 3359055) (lf 91269800181786) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1225023082331373585) (lf 734173610343907344) (lf 107762206195734) (lf 1225023082331373585)) (node (lf 135802505322647) (lf 1135039058432458864) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544308438262711230546) (lf 9372026952319524274228) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1117028513516011702) (lf 108860778528810) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 87421711769747) (lf 918823944650850332) (lf 909818389160411174) (lf 87421711769747)) (node (lf 1564735) (lf 6715425574329711493144) (lf 1564735) (lf 1564735)) (node (lf 16711885001) (lf 1157516373229092878) (lf 16711885001) (lf 16711885001)) (node (lf 2105473) (lf 945840593539055642) (lf 2105473) (lf 2105473))) (node (node (lf 1319065) (lf 878297596391964716) (lf 1108013059601662002) (lf 1319065)) (node (lf 179226167328839) (lf 7895963155152276619294) (lf 179226167328839) (lf 179226167328839)) (node (lf 106390194915959185433296928) (lf 1044926379994693665) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3162411) (lf 7748308128972945932302) (lf 3162411) (lf 3162411))) (node (node (lf 11879702695) (lf 918836589504331834) (lf 11879702695) (lf 11879702695)) (node (lf 1062963875027648652) (lf 7896134297435675148328) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1974385) (lf 1147016) (lf 1974385) (lf 1974385)) (node (lf 3391835) (lf 115459861659686) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p38881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f9c0088abca5e33714384870f191e1c2c649836b1912172c66b83b11be14b8e220807e9b8b1c243868c910e1e1c2c2c585e325c6371427384eb1916321c1b5848ca5df0884220860ca5db0b8436d4dc5a5c61c3c38585e30bca1c241af8353246e37145a3803b027537166e285c90e121c34648870f191e1c2c64986ff0b160d7c1ac853b05ce1b6c975885d06720a84151871917ce2c2441880ed0c1a004c21e8c86a46f1c243868c910e16324c2c586310c6648da975c2e70a761a5436d884b25d3217c42e52e781da2c22972c58f06be0d7401c809aa5c71c244fc89fb25bb18bc2ce4dc58e1227e44fd8dc525ba18a42ce52e186d60eda96ec70b0e1e0d642f292790e121c34648870b1926317c69bc6351a6d3716384870f191e1c3464885a1190e1c2c96e85e31b8a0dac385870919261c346488c8b0c6634da6e2c35906a6095c6e252df8e421d2a6e2c7090e1a32443858c9318be18d46e252dda5be162c246870d0e160d641a992dca5bf1c3c38585e30e12323c3868c910b42321c1ac835306d64b761268658a5b7496c42552d98142002a3bbc62f0eed30360d58c0ca5af009409252d58e1e1c2c2f147778e161c2436285230e211c563bb871506f94b4e050802500154b460eb91d8a59f1c242b08592822b0c6408a816ca59b16cc3594b39a59a0b6c16b8b38a59b2cd41728b58a5974a5c3d952c986ca0e22963d29502614b1678a81f91e114b0e1a5858502d9042e1a69288820f042c083800aa5830084020528f8afe4a3c24052bf8e121c3c2fb52bd82fa0bb418a8360a50b0b7494252bb863a4a62955d2ab0a4d473e1aa8345239d4ae6313859ca56f0d0c126412189f2123a08fc1210002047a675c363088a15549538593079e13e41b946238e1e11443114ce999d233ac1b052b58b0a161c1b052b386d60fe2958c70f0c454abe1e7842a8f631ec41a051d98b2a47640e852ad83f20652953c445254e164a955c62f08e10dc61b18370a5074a0c1a052a9830606f20d1c18303454a9e1cc842aa54b11142c952a385e60932950c26720094a7e010803ca53b18ac33d529b8e42205294cc19b0505303e3808705181d4a5e38d884ca52b15fc3ac885f10154a46294853f25214a4e0be803b02714a4626e845b0afe11f4947c80b251b217c3fb48118e3e20442bf48698afe2024391886924bd4a2e2c0842aa51305f409b47dd90261f72943c2910cc64a161a0925f25071ebc940c86b10d149fe1e785268e73216439c527d89fe1ac23a7c8430e9d16de2db86b28f3f213c3cf527b8c56167293cc2f1049d49de178822b06c103960bf80e482cf05ec0b34d9188060dea6c7cd911b1e0d8293ac6f70bed35ae6b48d6b06c143e687d82c521f149ce18a82d0a4e31d44937c82d0f0949b62e281d0a4d717142e09012a4d3170c0e940eb82fe03aa933c3630b3949963e987eca4c71bbc341472790d61e92389c7270e261dc40ca526186ca0e0a376c7010a9a1bb292fc7010dd94976381853b068204c43d8925b90be1d6292cc7070c16495e1a08835106e1ed292ac7030e0e17523fdc86b0ff5494e43587de9053215c41451f383f247cc0e85251a44a0652927c8190b2949363b9873b905a1cea3e0c8070f81492620091fc996b1c3c3868cb48f131f0c0ea87178e2e1e2291ec5c524770f348fcd1f903a948e68f7837aa4371c5c3bb4dd18eee0dfc38ac7170f851c460c7870f0e1a1c2c38485850e2a18ac36286c7243617d433d867d0a0e0aec2938401092a096420c92390482488c3c98dd10e221ef41bf52399b5649046d2474d8e9a1c9642c87248e2b1c3c38487150be9486620192389a5f48640cc471586961c2c38483530e2a48ea694c70f0e1a16e42dd838b034a0dec0ca87c1100e1dd238ac401247a141c92483670a4210641e78d290e2a37bc69787110f7a0dec6e4c38b06de3722697c7eb08c211dc1b98dc88e2b1c3c38482690bee07c40cc87750e2a1f041bf84a11a5d49261a5870b0e1216141a992490a4d492e91f837e996b16942d38cb4a47b1c2c3848353069648f46d592498c5e491616886c6a47b36cc923923d08b2161428392450a4d491e38787090be9491620084191b4a490e250924186fe118c91fc7bd10b21faa91ec70b0e120d4c1a5923b85a21b2291cc5c123f91f4e42187d2a46f123c645523586ce0fac1b9523384d2128491152318c6a18cc917c23f24421182916c8070fe148a69148594a45716542309229903a1fbe41687eea44f0e6c2dc52258b2a1dbc42c8818a447118c12092218fe2201c3cc521f8356065a90ec269240f16549038240a4371c343848359069619ec33e84c7050548663b787110f26090290bd1d10f2548563c987110ede065a909c81d0b29484642b876aa41f482c906d2070b29482e124823ea3af475c3e952098b2a08fc903c81d240b20b43cb5203a3b6074a900c5c523ff0f6c8fa51fda3be0f328fdd1f7079947e63c391f7900e1f528fad1df079547ce3c087110ede06528efd1df0fa547c612c8198a3df47943e844c38e1a1c24261867aa3db007c040806ea3d709c40cb51e9803e002a8f3c81923cb21643de51e38b2a47640ea51e190861e0a8efc71323bb206c2ca51db8b2a47663c191d79086206a8eac19923a71e048e8c8590edd473e0c1820aa39b10f410f85a50c15) (ReplayFast.packedGroup 6 0xe7400c471b81ea03c45e94677873a005a05cc175017111a6430835f8e361fe423f413789ce05d415180b981b61d6409640b583ce1792019ccdf0e161c243878cbf0e1a32f405a8b0f02ee13bc151803310ba00cc384870f01722f5405a8b0f02ee2a04541835f06a604dc0778021020e11a40058ca510b60424182872319761d7c2a2815088d31c2c384870f197e1c3465e884d18fe18d41708a8115061bfc010800b021232ec29686d680671c2c384870f0e1a213405c8bd5016a2c3c1ac834b014a02a40538cb700660a1c33b865308d12dd60bb853b1b192b0e0bb8cf893f71c3438584870c5219423a4c09d0e8b0084005471f868203643d980c3909e1d1205cc7490e1e1c245408a8306b20d2c06180b9050e04be060800a81731d24384870f15022a0c00587090e1e0d2c2c2835f018602e4140816b01de196c3868cbd016a2c3c15184ef02ee1c2c65f86ff0e3e2dd4234853b05ce18c409792db0d21030e384870d018619f43128468818700cc3a487090e1e2a0454180c3001521765ba853b1b1a1d6406b47198f660d02061c7090e1a1c3c65e858b0b0a0d7c1a587190cc232dc06184d3014205aa3a4c35f003e314a38cc7090e1e02d4587858b0b0a1c6404e80a11aae134c69b471f86be0d4c07f81368e331c24386870f197a02d458782a309de1c2c65f86ff06be0d4c23481370c622dd4388c6910a760b9c42587190e3d02e6384870f017202d458780a50e1a32f415184ef02ee1c4438c874301b11c4638587090e1e32fc1a980b915062a04388800b013a0d7c09b8b7505ce14ec23486310dfe1c7e42e86d68e231c3c385870906be0d741a5801f00421c4410592c318ae2f540248ac3006200bc4fd85eb187e36743a48d8888d31c2c384870f197e1c3465e835906a6094467f40b98e121c3c05a8b0f15022a0c1ac83530e3e2eb4388800b19120944387870d0e161c242c5858506b20d2c05c82830ca200cc0558cb708d232442694c898e1e1c34385870918fe350c38587090e1e32fc3868cbd0c6a32226a1c65301731c3c384858b0b0a0d641a586250c520a2c26980b89a6f02ac65b4cff9a6e31fa388c01f00421c4467f4bad8e3e1c2438780b5161e16141af83590696011c0b78bad17a9303621385fa8e931c3c384835d0696011c0fc820b18ad1c7e384870d0e1e32f405a8b0f054613bc0bb870b197e1bfc1ac835301b21d2438f8853181a167c9798694981b1c243878d4306ba0d646a981bf181937be9658340975b029c14180328f4705dc06d807f0d031d144278730817332dc0558032816b4bb45d680a50e1e1c243858cbf0e1a32f437f80b525e202e405b809f013a2f545ba8cb700661a042708661052e0c2c6b38def1b6603cc07892310d221c4442a82730e421e8a5d6c70f0e122a04541835f06a60d2c005801f00422eb49618b7517aa4bd497b870b0e121c3c65f82e70a7605d437f812f0eba1c7c43286d68f4321ac3d052f781e20b4465252f58e121c3c3858cbf0e1a32f41ac835325e718c431a825118fd4bc61af835325da027409b4bad86be0d4c5d652ed86be0d642c580e8a52b4a5409752e790a64b964098748a5c7009c00552d58e1e1c2410385f6a46f02fc0754d8d85ce04c26aac63525d932266d78d8d06b20d2c6aa82831911475e69888089b8b15fc399c745109e203238ec71d0e65201639088049a6321ac3af4cf981b61d640984cd78cd632ce3c98cb190b22102649c45f244208f2648c70d0e1219f2629c021258531466eb8ded094237e261fc70f0e161c2461f8cbf0b9e314a61fc70f0e12172c2e88c5093f74b54384870f19621c2c6598c910b9a27ec61f4c91a5aa34ca647c3b106dd322e387870d036e16ea644c2670065321e390873697cf479c2ca4bad804204da5a3c26124b12c2640b8594957b16548eb83c88eb31d6442f8742906b1c7441a49fb86ba0d4c0f447cb90a21df641b87ca83df1c843be403383de1c3438780330b7121361ac8353049907be384870f191e1c346488033190e1684698414b813a002a019c7090e1a32443878c8f06ba0d64426859f0b462f9c0e387090e1e323c3868c91109a168c5f3870b19261bfc979801300222c2455e8177088200cc64485cb00fe1cd438f88390c1100ce384870f191e1c34648884d0b462f9c0088abd00262c2497a92f300661c2c3848c931b8a1c3c647835d06a633e42e681ef184d00ce384870f191e11043868c9109de05dc3858c9313f227ec37f835f06a601fc39787310e661c6438d871d0eb221743a287b5101e03640a58b47007600cc09b8c27001602842e682e5246e1b520a5c0a50e161c2464986ff0b0a0d7c1a5853b05ce15fc0978341029603bc0b58bac909b3714384870f191e1c2c649858f19ae17342e58c271912322c42692f107fe00e401d8abd168e05e4110853b05ce4b8c39787190eb204c2645c7090e1a32442c5835f06b20a8c97a92e6909b1c243868c911916139c3858c930c661c3c6478cd70b9632242e68c271b8a1bfc1ae83530d2a213438d873125f24b9455e822125ed4be6384870d1922322c273870b192618cc37f8695109a1c6c398870f191e335c2e58c890b9a309c6e2835d06a64bcc97bc1ef25c700e455e8df182f24b8a66bcdc519ae37c41d88dc2a5eb0a841518be700262c22979c21f0442)) (q (ReplayFast.packedGroup 6 0x1b5638186d480ff05e403f46078e0e181a302c7070c091836383860c81b705dc06d40d582ee0352069c17701a503660bb80d88daf1c0c36b46db8e061b6a369c7030da51b6638186d88c131c1c304478f8f761e3a3c6c7bb0f191f9e40988028f9b204c3f347ad90261f323b3c8130ecd1e6e3d6879a8eab1eb43aa473f8f5a1cfa3a9c8070ea51cf6403873c8fcb20dc3f247db906e1f6a3fec84f0ff91fe642787f88f93213c3e447ff90be1ffa3ecc85f0fb11e9e42f87a6904720b441f4751905a1d4240fc8431055205642c8822901f215c41e45c7904e171a2cac81f0b2915fe40a857e901b203c2bf480b901a15fa404c80b0afd1ede404857e86831edc1a047b58f6a0d02435c36323d1053e0b9814e82a305cc0a8415382e6054a0a6c173029901f60bc807c82ab05cc0aa48418abe4a9240ec555255d206e386927c90330604918481782fe32921e9c36707a520161708cba80f705e403d47f78a5e20123f8c70725dd04560bd81148fbf112c959409b8302026a04ac181012902660c0809886df0d8c1b740978302025a09ac17d026904e60be813887ab0d9c1ea416f82f605ba0b5c17b02d50dce1b1837288e30da4238446f86d211ba236c36908d91f562e283ca8f8f1c1c8e6436d86c60db21c3c365070d0e161b2838488e70da4239447586d211d21e8c36707a10f661b383d881db05fc07640e782fe039a074c17f01d1067e0c1819e87af0d9c1eb46e58e161b92359c70d0d6506860c181a0833b060c0ce46b18e1a1ac2357c70d0d5d1ab638686ac8d571c34355416982f605a20b6c17b02d90ef60c083bc8f8b0d8c64747bd82fe34da3dcc2f725251ece1c883c887070d942fc83830bfe0e2c2d447a59afe360c0d683410f661dee427877a8f2f090493781d28edf1b3c365439187be1e921c4c1f103be16549038819103e206c40e82bb057a0b041628859100e210c41688410faa1fc44158797047a0914124876b0712125424f84a1092e12946c191130ede3e341c892c903ea142420087a507910e4623083cb266214c40fa87a48713165440d88431056207c40387f10faa206442c8841057607c40ef876b092a127c2508497094a1dbc1c885070a124cec38486e70dea199c382838903ea1e942eb83c90f5717fc20085f88f4b0f7468b879d868215fc94d87b8871333f47c58365070e0e249538f888723165440f88070fe21f5440c8859104607c41e583cd265e0f7420087f710be06243e383910b5a1e0e2ff85f88edf011c99885070ede4cdc838476fa5ae4cdc85a47238e464cfc80e476b8cd6118c373850726751c8e99f9023203e1c8c0ef91d88e4707dc0fc81df0b2a206440f881b102e2164403884310ae1ef43b7882310821f543f887830ed6074c391825f0322063481082d50f8a118c286851305921eac3d287bb10d621d43ce824b0d0e16ac33287070dd51f1624f84a1092e19842d785ab087a0e443e2886b0fbe1e9420582c90a260f32391c1f903e2487c0cb8f9f034a3a548b08f2d003e02040378723003210048b6838b06f51ebe3d78340a68b0d043dd87b8a68706ac981534184820754937d26f0f2d4cfe1349334a67b007c0408040a6771b2436785d5267317fc2fb533786ca4cda96bc09d02ae4b5a99bc42707114cd62ca8819103a2164416876f0f2e065c999c18904794cc61e58463079a4cbc217849f0942102c92987f4a65f0f2c231846107be125c2405301804a4c02996c09f050d4cae28391fca3df47bc1e64ca38e161c24651532988ca1942993c70b0e121494992c62b0d8932e631c8cb8a647141c15d9222a64309240c6531f8e1a1c2433e867b04b2125497e5315a62a0062395c8070e554c76255837ea6371a1c33453198e161c2429086c4a62f0dfc33487bf108b20b44225313a626368298ac1a524a14c4e6cc84a11b294c468f28780a61f077c0e9530d8a0e118a42ec40110b94c2e231840124954c2612c9206a60f12849148462a60b201c3f88462a60748940cb530182ae01ca97fc40107994bf66e88198904320842ca52fb892a0dfa6c4cd891bf209a46d652d1a5a2179297cc5c515794bce2e292f2a5ef170c90152f583f24762979c3db15794bc6025804d1735479e2ca91e706f54bb61fa85e298ff05d414f80da8e97036c1c98c7f0e954b6e10c87a28c8b19142ce52cb8aba133a1dec455046a02621ddc3bb0b120ef2957c443255d4b0e22585928c171c1c30552a582fe02f40b7523188a6025a8ebc2150c11355e38582b10c961aba09dc17d0275354e17386d89a8734c43a04d37817e0aa46524cff8b060fea67cc4f30ab64a9266fc43707c532fe2bf91d702a920160ba82d901ea04b23b4c8050ed132f60ba82e3026132ee38185330c721b6a65bc24920351cce15184ef01af15fc39980d687a7008c1e94ca589ee03a2651c62b0d8d1c5638a819699231c3c3869226898718b42614c8987d6008c01f47378e6e31fe3dd87ce98af11043d14c5381421d1261fc53515852f5641c873590261cd203dc221088201ea5e9c53b1b1a2d6c36d4bc1830616725d6c177054613bc06b92e70d292dce29d82e70db604b45adc8650ebb204c3ae4b0f8c4a1672541c39d00351c6e38d8b7316b603dc597471b8e362f040798ca290bb07c42fd47218e421da2426c5a305421d7e92b860c8e47) (q (ReplayFast.packedGroup 6 0x2ffa95dc26b26712ffe0ef8bfe9c2b0ec41b84d4b84ba16ac0ef83db1a9612549a384a123ba2c248f0921103a207c470a52af84e202ca943c39d06e14756151879ca1af0e5c1c24e5187360e12652cca50791352e9578cfc8bb3077c2ec4bff8b2a47748fb91e1103e175a3c1c27103311dbe3b38340892f100409e807284bb097424b876e8ed71d9c3d4450d83f2066224fd1d503a1125e0ef924f0b2a47748f28cb123ee48b48f0881f03a6074415d81f103f2175c24b8391093e1dac3c18bff257614325ffc7a5070a1b9c213866b04d23e6a3c1c1f107161e0c1be850da1ae3e9484c92d70a1a4c023c1c1f10f4a0e9c373866b04d23a323b5c1df0b2a47dc8ee91e1103e175c1ed922d250e077c9278cb10b2a48b48ee881f23c2074c15d81d103e2127c8fb85d723ca0e2c1cd83ad0ed610041bc93488ed707c422c865b0bfa17e437392cb0b6a19ac0c8935717fd127e138876a892f077c2eb83dd07be07440fc81d30576495424a84a1092e129424f87831ca2352c1c34e519f4a36d484c87b724a6102c1e685070a264b5c86b4d4b892a4b241d384271c451e0e0ef85d707b60dbc9a381df03a207e40f881d3057649541d683b107524d2492387830bfa0f7c1ee86f51a9616643608e5126b6398428982c5079a368c205935d8fca20329add2d7013a35547664d4ba68e499c0038d4b0b254d261d483b10576077c1e08401079a141c289933b0dea10ac72892d71cc14d1e1cd83868edf4d249a3876ea6b32f9c301935586e211dc67e534d97ce0df23b7c1df0ede493c2ca91dd23ca48b48f0881f26b20dfc883476fa6aa077c2ca91dd245a478440f934d08021e0c1ed83c30ede0db29acc4010f064d5e1e18462a6ab493c8f2838b06fa3fea9a3d349268e09729a9d34d0b294d1e2ca922d08be11dc9a383711ff14d461b884f10b254d3e27a86aea69b47dc91683c907b64a1e943836ca6971e9c3d8534984ba12847fd8495070e4d1e1d3839b1cdd4ce6124823ca6630aa4064532f8d9a048c38492ff82fa164a12ec4590b920f04391825ca5df0e2c23b8370a5d70e2c94383708bb3176496dc50707954b360fc81d0a58f19a43328701061a18ee31d86eaa577118c1e1837e8edf11dc22e45d983a6176415d876ea56711841ed92af88ee0dca31fc6870c7d352e0bf817b0192352a952d1d924b933f667e8594a5370dbc1b9838b08ee4a661be923fa47e117a949c15700d54a1e23b845ea4fb068c0cf815d24ef0a9c14351d9859a476292ec6270d9a1b2c37b86df06c148c62008abca43f113c04c51d9859e0d828ebc6b50b39473617d813a9b071bd42fa484b90964ba436b4d5b8c7e339e40787908d1f0dc4301c38b06f916ae2d58d828c03111c11992b08b5716ac2d6c1df239916ae584921103be47748f081d303a20c0c0f8881f24aa16548fb924f1962205424a84a1092e127c67385ad0306068c0cf8259034a16ac343860122e2354c8ad4601858a18046a990d68b57199c2d586e726711806162932121c116b60c183872592067c1c58401034a16bc2d683cd031a1a1c34786030c02144c28482d523ae356c3ce51d79aa60e747344ce78942339c70ac183033e06940c69029196e354c81f4ce7893e125c24a82bb24aa060c32d83870f4a4b240d1819f07161b9c37b840104b206941538667079a0f242d6818d0d0e1a3c28483dd0c060b541438c8f1c2a339c3ce4e159aa60e7470a51cda49e16548ee8cb1245a478440f81d303a20aec0f8876b222709640d14d8383be47748f081d103e2074c15d8b092422207c2ca922d249e32c46c19113034609643b584a122d9444e15d9113033b096411c819d034a0632889d03b09421daa6c1c1df23ba47840e881f103a60aec40f859523ee493c65887a503461b9c12c866b092a360c81750b587220f3424a8f9f88024b227c6c513070a0e1c2008495079a49941c84f8b8a260e4493287d48f57081c0cf45d783a20f242eb81f10f553cb62898391058a1fb491191e104b207546c6c1f103451e0e0e885d703e21e0a6c1c387073a39026bfc2c50f2d355601083630015354e1b192b89a6f1a1c68bd24f196219a231dc81110e516a6343863b0b9616a267ed22d08bd052e012814a99bf0f2465dc38b194b0f6c1b74c8f86ca1d2263fc513058a0f34120879b0fad1ece373866484bb09747fb47a5a6761a362fe850d8a0e4bfa1c8c51308c5097612e90008713100c1bf43838c1220d4406425d83be47641c4825d04ca077c0f8924f0b2a47745848815196247dc91691e1103e48440e99255057608e415e818d04221e941c184630a0e143434683910cc91a36373933a872349542d1868d0722175a1c1c4a1092e127c3308ffb092a0e0c20087b28713077c1e0838923b130fe18692868e9713b43a5484d843e21325e9c175258d2eb621f92da8e231c0c388473382ee1cca5b9c17517a5217e38192ea90b30a9c95d485782ea4972427c4e9187d04de29a8136908705d45b9483f89d231fa41ec70723ad20de3828bac905b14c466f482b8e06354a413c7051aa9204e0ba8d8c900f1c349664803855a49da3ddc2a7253116de38685b68d2b1c1434a46938e0a1a4a096c175025904a60ba8128825705d4095413182ea04c2375c7010dd51ba638086e880ef05e403b407982f201e2348c7050d21) (ReplayFast.packedGroup 6 0x17641ed87c506de0ea41d68dff1b163e2476942bd84ba11f439185d70c5e167c0ef8c911ade441c8ee924f23c21f4c40f8cb103a607442ec82bb03e20c0c1ee8f0919c635c43fc933b0d96125437386cf0cca19ac2ea8297042a496415e90fa9ae3077c8ee91e103a207c42838e591cdd338e0508faa994b0f6c1b94c919b02476c8ef862f03be17240e981d10bb20aec0f883db06de0ea41d685950f82329492387a50dea164c6c58ce28baf167c0ef91dd0b2a47843e9881f0f82074492a81f1192235ec6dd91870bae3a741ef83dd1e6e47b420083cd06fe0dec26f853f072a1df44064c9183be32448ee91e10fa6207c2eb83db0f8a4cfc7494c9183be47748f087d3103e175c1ed87c51ce51c8e23e87231ae2077c8ee91e103a207e40f881d30576493c65885950f82207c3e9862f0bb20f6c6488f0f0a0e148c1e6840121f23bee7c191ed1df60b147924f839f060b147cd510b88a213e41db50f983be074c85bce5f058a3a323d2c7a50d8d3efe7df84709e1f477440f91e10c5e077c0e881f103a60aec9278cb10b2a1f0499d86cb0dce1b3c2ea85ff1e1d3efe24a866b04d23a3479291ed1f353c3e31781f106d217e42008f0f1f3f1254335826906fe456a6fec47308da027c24a866b04e209a48444c918eee07c42e48c910a0e0f3420085f906de148c317862308a20d3c1ad82351f120ebc24184f308e24a24000803f00de37f2648c1f10c5e172499d86cb0d9e17542ff8c9099df06ac7084c918dce18bc365877703e217e42008c9119de1254335826906fe406a677c62f0ff211b4000809f0906121c372834f069a0d4417d82f9037e03a49678043003610546fe4c9188020e2c6488445092a13cc1bc8ed31b1633ba7c4c5190b253b4e31786cd192215742c94d7183be11f48ee91e103a207c40e982bb249e32c42ca87c1103e1f4c391862f0bb235c488591071e1239bc72c850707864cec365931d0dce1b3c83785d5013e1fe424a86650b420de272cd1dd0fa60f3490c840123da3e226b8d1dd0fa64784317881f0bb20f6c6b8836e9b170d6c1a8817d030207a40224d718c5e477440f91e10fa6077c0e981d103e20aec2ca87c10b92329492385f90bfa17fc31184510dea17541ad82350d9e1b2c28385230b260ebc24184f31ce239642389219058a00040378f86994b0e2c20083cd0a0e324424a83791ff5324631783691e1d1c8e12e85c907821c8c7ff47a58d9e17ec2ff85d488fb362c23e825d194a3e7c8ed84c50c5e077c2e481d303a20aec0f88c9123ba493c3e9881f196217643d283db0dce19ac138826921121f147264c91857612fc2598d71070a10446488ed29f5743e48594c91897e12cc3178c9106e2119424386cb0dca0d442c94d71897e12cc1c0839f0736491c6b885929f3f476c0ef81d303a20aec0f891dd249e1f4c40f8cb10f4a1b9c33286851f3e0e147d3c5ed0b713e7e1cd83a71d393c2e1cd836e994b476c6c5847d194a0e14279924703be17240e881f10bf217f431184510dea0d6c2c94d8190522c22652d1db084e10442ad83810802329425984c50c5e077c0e982bb03a2477c1e685070d9a1b2c38486e70d9e47749278b09103e32c490885d50cd619946c081f904e209a47bc4d819e16168c6c085929e17063411c8ff6994b077c0e8825d1af647743e98ca49b17077c9648387088a362c9a38f0a9b170e1c964847d080247743e983cd0a0e077c8f081d103e2074c15d924f1962207c1b2933b0dce19946c5862f1e1f1fe4003859c9b17109c2118401079a141c15d844504ba17241e08d7b07323c3c6c586871f7e07e488e4f0f8576000c00385990e46440499782c5216d11f60ef849508fa4d1c9648387088a3c2e1d183a723b6074421184271da607e47114ed39ae235cc2c94d7ba21207e47d3447d892a47743e9847d1f3e0f222d4c48706e511f61e0825d092a47743e992c908020f34283838703be47840e98b09101e493c40a881f0b9211f42d480070ff21c8c85b82c5220116a620083cd03be495424a8ed307160d9496e83dd04ba17241e08723223a35ec94885a89da7077c0e982bb03a209746c5c401079a141c0f8836503be0f043d28423084e1c246c581f91da63eac1ce8e2a9da7189c6a986cb1da63e9a6c5cf0b1b164a9c8874f0b8c4e354c36591091da7191423647f98c5e11d223ec3c104ba12548ee87d3259210041e68507070e11140ef91e103a60aec2e4847d0006001c2cc812508ea158c391932f0732442223ec3c104ba12548ee87d3259210041e6853f03be47840e981d106060f7c07785150ffe21b437588010ffa1fe42838387071607c415d8b09101e493c40a881f0b921e9421184271e1e1c2437b92c51da616a426e847c9da73b4c0fc8f0aa58b4c04647816e9e1f0f0412e849523ba1f4c9648401079a14fc2838387088a077c8f081d103e2074c15d924f1962207c1ba85c90f4a108c21387090dee4b5c0b793011e1e354c9628ecaa603047c0be8021024a4a9c050872322114b5e24a80a5013a12b426d84e10cce0964067817b0b253c3e78781f91dad2ffe041803c8b5b499423045aba61a1b2212ec25d0b562ffc96b85ac836306c40cf52ffa5fe047296bc495094212942ca91f72052060c964838708020e9c1e685131c9e38246478e5e9a971cac3c34bff9a96)))) (q (q (ReplayFast.packedGroup 6 0xf524fdc1e900791b462e08abc89871b443ce40338e1e1c2401985f48327100c8f34033986227ec261819319521704019859f0b1e1614200842b191a0f6c91c4c8d803e02d42c7858b06ba0d4c1b783bf010207a40204c318326491c200870f0e1217dc0f88cce93f7064c92384010e1e1c2467289fb0bed130e0c98ca90066163c05a83f70b16167c1db8c31191a364c2e0870b09853236387870b194d30c605a835d06a632346184ca9816a34ca618c1e91861329e2e785d119553236387870b194e1734654485d894233f2261c70923ba47843e981d3267621720c9d3650066365c05a8de50b86479c6e64033816a1c3c384858f0b0a0e2c01984c30bee17d40f8840108564b5403181931bca365c6bc85c3262a33420c9c0b50e1a162c2c283590696333c65a862f0c56064c2678c51050a36246464cb58e1a1c2c384858b0b0a0d741ac835306961b1436391f905a2364c6b5852306c64c7c267931314da16720c9c5c10b1616141ae835906a60d2c317862b249e16ac26791d12626363c6d08d6b196a064a667c5ab1b2931ee2d58d9c89870e2c38787090bee0e1c24a9247080207c463d84c3198a365c6cc85c107164d4c6c94cc58b8616ac2628ddc98f718bc560c3651782174a261c38b016a37941c284011b3a130c4fdc1f10b57171438587091042165438b91f703aa4cec1e644c58e161c2441092130e2e1fbc0ea933b08c5130e05a8de50ba60e2c6ce85c5070e12543858709034609646d684c31bda481c90982bb0fde16aa261c3590696130c26282868ba71c3c38485d30be91bfe18986ea8ba71c3c384835d0696109c1efc20b0bed076e32d925e8067076c283870b0e124c940ed85070b4200cc387870b0e121b2415d83df0b2e189c2e98c7b0dfe37a46e485f507b648c237fc6870cbe481c6d743df8e16076c28392d083b702d40ed83df1bc9174e05a86270c5637d43438df887bf02d46ce92011b85076e2d0803309d60e2c387870b0dfe163c2c5858506ba0d641a9834b18f627ec5848595105247dc2e985d507b610dc1b78cc51b26076c6dc83df19d20f34200854d0afe321c1c28ccf1b6e486403f8d0301022b026dcc38b07b64dba4fdcc7b071627ec1ed85d106de364c6dc88210b2a1c5c8fb885c98f717042e18d9693f747d42d0838b016a163c9b883f706e211dc63d8de713f6484c9b38ddc98f711dc38687090c621a1c31a8de90c5619ec24a8c7b1bba48a422e4c7b8e1e0d641a9846504a231ea9b8c38b26df0dbc6dc529582ea0b8c94a536d82a21c842bf4dc3871602d41b78dc290bb1c3c38481d110ba0f3291dc26925f947e62e2870b0e1248ea1e4d1f907914dae0d58194a4771b143638507057648ea9b4c58f0b0a4b5421553678fde1182984c5c526814b4638486c4816b4c2496880b51b254d962009246a5a34afc0f885c525a14d8e2e291e2a6134d8c984463f88ee18fa984d3091b714d8e984870f0e16178c1fa8cf0a6c34cfc304535fa47e0dfa993c70f0e120d741a5820b084217d2651c3530696328c99382d0a63318bc98c535b8e1e1c2420c85f4a6b303040b55357a5d220229a4c7f1268f2f5403d51fba3f61e1a976d20d0479205692788150b5d48e691c83c8816b1c3c38592ed01694cfe41a8870a677141c997c2bb0d9102d6387870b06ba0d4c05a52d18e1e1c2c968531d80460fb41ea53098e1e1c2c1ae83530bca178c1f681e6a6030aac35852d78b0213f427b92aa9a0b0c8c0b64d039a0634142c952d38c5e148c0508472a58b0e2c2de52af863a4a9e1548284a22707c4889510783e20724883527589420dfa92ad2e90f61477e252845ea3b707c412c9340a23b09a40cb510f86320b42883d309034543e629180a10ff1435e1388f78a16f0ba416850b5a5620d3c3724c5386d2314a7dfc36925a533d629186cc8f9b1f341a04cf399ea33cc1b04fab840a49d27cfc6270c9e1b2a0c9c26903253e2e134823c9f0711349584f0f89fa03a2784d1dd0b2a1f4c3e085d89df721143b94ed389424d62301cf8b07220f6c3f5836f23ca180a739c4a5255d3966250837c9bfb111c1c24d8ba5061baa6c0c111001535c68ee85950fa648b41e4845f080212549304d6f8a2647742ca87d3245a42d2671c5f919bf08d40374af7858a4d0240fc62f03060da42ce42bd8822435a0cec19d0c5e0da45e082bc8f4b1b3436282ef0dc91c8e0db801a8d1f0aac357425d813e3f620cec2bd04ba06722ecc4030bb1067681681df23ba2c2490991e1242248140e981d103e21a3c80f8249033a08f2347c1831aa64142332c46d092a1a3a146c9ef05130a341a282888bb3337c1bd45d785761b3223ec48706e10f761348e4c857b097423e87230bae0af48ee91e10fa6207c33291dd0fa6207c0ef91e103a607440f981f903e20aec9278cb10b2a1f0431785d907ba1e9457b85070a460f342008efb216d2bde0f8862f06d2167c2e4865b26761b2c37386f70d9e17542ff860b0bf220e420092e50f5a3e7c3fc8007013e4ae414684930dca136c27c84fd05f20e5457b8c1f052a036a3d2c1df23ba47840e881f903e2074c15d924f1962207c3e9862f19c6141c2918519079a10043d286e70dee3efc000809f02d601cc7c14ce38c5e4cec3738dfc992316f42dc8777856a1aba332c1df03a60aec31785c90eee) (ReplayFast.packedGroup 6 0x1b229dac64d16cd4ece367858d06ae1bbc35786270d954ec640593af8ffa12ba9d6c18102f62acc1108bbaa75705ec0be8bbd01e62d5a69ec17b02fa34f29d4c18102f62acc2208435177617b45d953a782f605f40bf8acf01e62baa9d2cb6f01e22f3a9d1c0f10a762f42576c17b02fa05fc57680f115b54e862c8835b0b664ac29cfc07d0e3a1ed23b7c0a7052a1dbc0aa4d3d9a7a2efa9cec3eb18620f5c985835d06dd27ee1ad835102fa06044fd539b82ea05e40b98a9b001e2c7266ac55309a1332e27e80ec8e9b33540d58cca839b05d40bc8173039a072c07c874d00a14e661248db0a72f041409c5395818a157c0b55393803602629c8c2b10c9a1aca9c7c22d01354e36244834aa7170fa41eb530f8b864c3a9c4c28124614e1e1c3844525914e1607384f709fa11b29c1c2f104994e0609f80aea6ff0be411181e6a6fb18ac366537b87ae110c1ec53798c4e1b743655377873a0e1a6eec4430c5e1fe46ee8472a6eb120c1b853739b1e15541eb5371873616f29b7c6ef0be94da60c0817b083601b29b3c0c30e314d962a8831302a54d6e17386d6a6a71a5c2df52bd88924af29a8c2ad054a06826a7c5531a9d07b61d3838483d707ac1a781eca677006c00a84f308a60d2a997c225045216ea340c2210882182a26cc2a309de0364340807c89ab13642c084d4a64f13cc267531f80920c3c0aa531985461a4298ac56502dd4c4e27c84f1070d4c2e013841b07a937f63118dfd25614bfe22a8018a5ab10841ea427b84f6068a968c4a308bd4b0e193856502d94afe31a9094a57b089c0318096a54b1b2436686270dc949962fa85fd24bb08a49585247a0da02748585241870a4b248f3c55323cd34162af8d04a4734d5c36b47558eaa1f5a918c207034548a600680ec904b19f434184f50d6516be34388250b5d480629087f8a3f306dc0cf51e789e613128ecc3cd24ca118a6d6cdad26013e26176810f251137e61cc834a9beb0c7c0628ded8abe05ba6f4c5630aca17f26f3c22b05d609526f2c4a3248120963e088249bc3157c0b4473f81660dfc39f87c29bbb13c46ebc55b06953736377867a8c0317dc2fe8601033d372629083d69b870c642ac811902d536e600f8081267a00fc6dbc2f7251136ce2fa80630bed36be3478dad8cde16726d5c6750d1d36562e68d949b5313d43584da5813e131c31684708b6f0ad42db4da189c603626cfc30105221ec26ced2e90db1366e29d85d1025a2d6c36c4d99817603a26cbc29d0c6a1a426cac21b0c11364e038806f0abe031418f802502d5363e1f483d49b13140c15b80ec9b0b08d404d4d6789e614040654d658a0603a26afd2b90dc9347e07687c5092533e626692c899d7140c35946478c8e167265cc3ad0b7d328e1fa836e98f7183c2dc864b0bc931463078803064a17d2401c60f0bf11c3e021803f045a02620dac1b50e1b09dc0d0403380664a92385c03324b91c2601993508b2700cc97f458b80663e222c2c03323b1131601992c286c300cc67c435d806633aa1acc03310050d4e01992bc869700cc2c9425580660d82129c255069a094a05ac4a106f100ce92384010b0a00cc98c858b19464d6c26783531a3e189c05a870b0e120d2c6eb8dad18a237d41bf92410f7e141c997870c86970d2c2e183530066328c8ee91e10e1e1c242fb81f1248e10049ad834b0e16075415d86c90a0e0d646d292431b650d66019870b0e121c3c2fb81f106a6328c8ee91e10696075415d86c90a4a4d6c16284c51ace12846af435380664c641a580b50e1e1c2c3848ded1b56170c8ee91e10bee07c40ea82bb058a1b242928d6486970d2c63d8d94869700cc6c4850706a60d2c38587090d920b4401483d908020aec68f86271b3e0d641ae8d8f263236646c28da10b1616141ba84a1099e1c343df837e8e1b1c3438592050fde08fc22f86371971362601993191b32361463d93131b2a4c2c9234d85994600ca6bccce517a134f60798b589a3f00cc1b3870f0e1217dc2ce8183264d31ee9ad8032981b25dc4b985cd129d174e2a8831310d100ce2e98c7b0066347c0ce8c0d1a7935ce94086ea9ad72d845e280f1192d358e0508523023906762e0819c97072c4c5c780f51705353e23285269a97166436281190d8d34ce04080169a532034681c71d00fd33c6096807b19d31c743ad4cd183e24d0263dc0b50ba61c3c3849247080217dc0f88c7a998b182c2d5c83510a1163e3058bd500f900ce2c780330ba61c3c38492470bee07c4200818f0e1e1c341ae83590b5616ec2dc8d29037a0ec46db45ab8b56366a2c7c58f0b0a491c2158cd125aa3312668d24700664da46c24cc58e1e1c342dc85bb06ba0d640de83b11ae5323e25582710e29322e133823c95834a2401f45d38ba62b040198de119163342560c70f0e1217dc56085d31b2e07c405a8de50b86060c38787090bea10046068de90c5e37746d48cc5094a20846a7871703aa0b146b18c8f19e130363158ac08ba7174c60681f11af237340198de126ca34a2606c0b51bca1c3c3868709181a37340198d971bc2170c2dc838b0bf610048f34c0d99d21c3c3848c0c99d30d741a5820b257d339665080f116e1333e2e191dc8e6f1cdc1c94cb5a40a08f2655c13d03e201ca654c1d51a96015a653cbb7175202ac5754c8d8046002a618c02307d6)) (q (ReplayFast.packedGroup 6 0x2cec5ae93a70d124eac277817b02fa01c458d852f02e20e04345c57f0546144696f80da87032d7434493ab02f601c4495892d0a7e14442a08bb7176617b45dd868b07021bbc42b438182f60e0420c8baf0b42377a42bc58d0b0e0d4426784d70c5e027c365864508e51a2e2cf807102f62d749d38689275613bc151817d163614bc495892d247234f4173884b0c6218d43458b9e8d132cec0bd8071125624b45ae817d11f2215c344853f0a862edc6fb871a967705ec038892b125a0d443818d5f177d215e0bd8071125605f458d892d16ba4e9c2c6835709d2138c2768bb5176e2ebc6fb871b11ee4eb459d86b10d664e4433a8649173e2ea469e82e105360c3442b4b3b91ee4eb40bd8bbb11f20604559859f00fe1cd441c860a91ef16441ad88f691f305ec0c08ab30b220d6c220843f17762ebc47bc5b125611a265ae817b02fa01c458d852f02e22044404857f10ca496c96f8b5d02f605f40388b1b0a5e4e9c1a886890c621b945ba8d3c8d170d5c1a882568d1305ec0be8b1b06a24d6c5df86e50c962e7c261c29b01b505061a892a480e305f40388b5d01e623e447b92390d9101c60a0818102fa2d740798a9f11f223dc2a2858d06ae05ec0b88b5116aa17bc2f6923916762d340388b591a7a084c02484351a1e1c0c37792b91a261abc68893ab0d121a2c2614b5182fa2d7407988f911ee16341ab8b5116e24eac3778cc296e306040be80f3153e2cec024844104421c1c2a293a702e213bc5ac814496a305045ae818102fa03cc54f84410e0e23e447b8545274e05c42f98b4d00962d645b893ab277a37dc5a18b51014e138c65f4b7189de2dc25acc17d11f223dc1a8852d0a522d645a786458c8a1b925b8c18102fa2a7c22082210e0e05c40a2c57f190e01f20a0c18102fa2d740798a9f11f223dc9d3817b065a0c4c0a28141061e0c2c38d8b3b168617bc9de8b552756110426c4b5d82f605f45ae8bb91be232745b88b8186260c3c38d85ef18a92dc60be8b5d16a605ec5dc8a07140a37c464e923919ca0b9c29d817f16162dc464f84ef05462e040c08abf02e24e8438d85510dd621cc43a8811268a10d41098c99993217c462a53a183022afc0bd8bb902e217bc2f68c551932084c2a784350f391bfe2a886fe9097212c34a523986a2357a6f8c17f16ba2c2c5b88c9f170205f45a98181157e05ec5dc817106a2052467286e5140a281c95c4bcf84420d0439a92e500f604fc06c414984420a8c1738bcf0292051c1a0873500f52f3e173853b0882088427782a30f3a15fc0a28c8700f52dc65c08b5d140a281c0bf8b0b02fa2d4c0c08abf02f62ee42c6835702e20d449dd8b71053e0a5414d8beb190a31949d093bd193a1c6c2208551179e1b9435785b719ca196c64a853b09da174a5e7c17f161605f45a9817b177205c4318864d0c96326c672853509d248e25c0cb5d140a281c0bd8bb902fa0d443818d5f19c92dc65ae93c127762dc40bf8b0b02fa2d4c0c08abf02f62ee42c6835702e20d043d8873525ca2f3c9748c9527662fac41f8c9b17021acc2d88df119394ece5ae93c127762dc40c08abf27424ecc2208c9ca7832814503817b177205f4189830b0e364ef464253bb82fa2d745a9817b17720d4416f82e718ca4f0467253b382fe2c2c0be8b5302f62ee42c6817106821ec497292e9179e32542db8b81193614d4274879d028603625e7d2e509da036a5c0c6310c92339429d86d696e3060455f821d04422fac9d08c9c96bb06040bd817102fa2bb45ae80f105b2250c55c894116e215ac2bb857109d2138c27684ef17922f2c5e18bcf18ae37dc38d92f1276e4d1410e822117024ecc5e653b78b1a05ec14f829b17022e9c32685b6a5e316341ab817b10ea219c92f865b0d5e18c432493ba9bef16341ab867119874ae43574c5782f625044a1817d06020c1c5d593bd0e352dc60bd8b5d01e2060455c82d915da05f46fb8b81043a0a7c5b8871b1986315c5e64cc3830205ec55c81710bda17bc5e38071173610d4978830319864e7a5b8caed053e06040bd80f115720b640b88701060e2dc26fbc17b16ba03c44a081811572250c576817102fa0d446fb93b706560a54151829b17562f3c5d393a1179a11049de871b277e196c33a8bcb0a92497c439881127464f0632586e4a77f05ec078818115720b642c683571aae1ac434793a317a2167c31886d710c620d434053bd8b1a19cc95c868ea76f2d74078817b02fa4edc1818301060e2e6c5d5871b03361bbc1ab834905094ede5ae80f1030205ec55c8351276e084c1108b9b179a17bc95253bb8dae2f429dcc0c301b54ede0b88b5d01e237dc16c87190186036c57653b38b220d6c2da92b09bef05ec3838705179a4e845e74b71843a2dbe9b380da96bb0d440be8b5d16e21b94313890f121a16725aec17b02fa2c9c182818115522bb436782db27662dbc3648b5d0b3e37dc1098221167a17bc5b64df789de0a8c381817d06ae05c41a8934510aa1a54318863504a22d025aec2a30e0605f40c08aa902e216441ad92b116da0884220934506821cd492c88670d9e2d7436a86871bee18ac3654b5d82fa0d6c2c892b116da16845ae818115521104277870302f62c9c0b885cb1ad64edc2bf814700f54ede2c6817d0b2214cc5b3836b07ee0ffc1db802308320f629d9c6cf2766) (q (ReplayFast.packedGroup 6 0x2ebc195817b0ad22d4c16d870302922c9c182817f15b60604554890d121e05c4202456b82fa00745d7832b02f615a45a982db0e060524593830502fe2b6c0c08aa9121a243c0b8804b080b1dbc5a293bd17520a8c9cf43e18e3a01f2195c32b175d0cce336859c865705f400e8b5305b61c0c0a4817b164e0c140bf8adb121a243c5b880710b9216341ab81710db2216c432886725024d1414a82a305362d145d48b41277a1c6c2a8925f1022196c27493b50d5d05260be801d16a605ec593830502fe2b6c0c08aa9121a243c5b880710b9216340b8857b0ae610ec2208d6b16da177c2ed8baf16721b644339345053e0a541518b33168a2ea42d98dac803b2dc403885c902f6007457680f1066615ac0a4832b18ae2ea427783e1175e4e8c41593b910c10f865b8801d15da03c4199856b0292315c5d484ef02f605f4183871b06062e6c161818115720b6403885c902e217bc5b684410ae22e0c2f08bc50a721a2441c87350fba204403e83e1080a17cc5e34689830205ec55c8577888223e22b8c44103c21a243c5456b830205ec5b8801d01e201c40be87070e062db45e885db0bba01146604333830205ec5b8801d01e22ae4109822117362db42f7818102f62dc400e80f1157208845b6807102fa08645c185dd0d9105260bd8b71003a03c44a0894305b22bb40b8817d029215ac2b884e309d213bc2768bcb17922ea45e18df7276e1c6c9a292f0829305ec5b8801d01e225044a18aed00e217240be8149052a0a8c14d8bab17522e9c9de871b04a22ebc9d1882b10ca216c94083330a922f2c33a8bb7277e2db2199c18102f62dc400e80f1157205c4408844124be2db432d8bb684a316349be8d5682932dc400e82d915da05c45b7401d80e24de40bf8b0b003a2ea427787050aee0ccc0c08abf02f62ee45028a0716e205c40be8251193a05245e78ca106261d6e8eb871a84a305ec5dc8b7102fa2e0400e8ba90e0a15dc1288333030201c42e4817102fa1d749a2875b10ce33ec02285db175e14ec36d475d82fe2c2c00e8ba909de1c14128833303022afc0bd8bb916e201c42e4817102fa08641098c2d18aa23dc2ef85ef175e325c38d853b0db610ec2a89356803b15dc128833303022afc0bf8b7100e217242c6835702e24f045df8cc70d66167c3af8c9d100e16c400e8cd88aef0944199817f161601c42e4833d05460a6c5d48c650aee192c5b98bae8aef05fc58582a317520a545a18a05140e16346d7425182fe2c2c5028a070b1a18c4128829505462d0c6d78ba884a3060455f8251185a0864199817f16162dc40b88b750aee15c42778cbd17521d749e0834096eb18c40c08abf04a230b40bf8b0b140a281c5b8858d02f605f45d68c9516ea14e429a8d6b19360dac96e848a96eb05fc5858333158509463188181157e16341ab835111ee2ebc3ad821d04422fac64e8807175218d4128475b91ee2ebc0c08abf02f62ee40388cc3193a177c64b843b0eb61c7403e8049009632623adc8f7175e05fc585875b16e909461288c6499871c0c0c08abf02fe2c2c0bd8bb916e201c42e4858d06ae05c40a4844117521acc2cf8c9f8fe21a2441c48f7866601c42ee85e1193a325c29c88f70eb604c247bc181157e110411080710b9223da199c07106660cd417182df05ce30b46328ca10bba32740c08abf088205fc58580710b92163403f87a30e6a13a4277883919362ea4306859f27211d7e11084410ebd2f360be818115522d4c5b880710432088459b85dd16d92efe9bc807096db05ec0be8b6d01e22f325dbc58d06ae1ac4307807097532dc45d48c9e975f2dc40bd817d1af12ea60bd817d27492d0e5b8817b02fa32145d480f316852dc60bd817d023e34525aec02307ad2d66250929a96a3176c2fa4b3b8c1e167458e86b50bc52c8e377937c963b183c2fb4b1788420f6247cc2210c1123de41a860887070884220838290af13bc8ea468b80460fb41eb4647a3c2333a322cce900fd01c60be817b023e01c468a438184d24bb20a0c4a1247501c60a08b5d00e203dc07a864702fa05ec1c08b2902fa05ec47588e906a21a2c2968529165a1914591468b8d1605f40c0817b15361104110870702e234a2345c17d02f623ac0bf8ac511d2138c2778b251bee2caa323c17d16ba01c407a80f702f623ac47483510d160b6c16a8b2d162e191c372468b80e22d7407b80f502f605f42a1871b0a822c842f98b15060605fc56288eb11d214fc5928df716560a8c0c08a9b07022ca422082210e0e05c41a086898e6a01fa1c0cb5d00e203d407b817b02fa0e042a185410e3617b4590438196ba01c407b80f50d120e040bd817d11d623a42c8835b256248e459682db0a5a1c0c2cf81711022202c43287c90dae1a2c1ca8b1c8d1718c40bd817d11d623a491c8b2d06ae0d4447b8b2b0c6a095c58b468982f605fc0be8ac509da13bc58e88f716550e06038817b16ba03dc07a817d11d623a491c8b2d05b61c0c0c08a9b02fe2b140b8856d086a10fc5908b1d0bda17c447b871b162a2cac18382130546362a038cb5d030205ec0b8817d06a24e9c038892d16362acc4958b3b0d124eac15183810ada110421a8bbb176617b42f88d5f0e362e5c69e831104260b9c6c5438196ba4e9c34493ab09de05c40bd817d00e22c6c2978b3b07021c6c2a1868a8703) (ReplayFast.packedGroup 6 0x5ec0be88e911d614b48eb8b2c84a305ec0be8b710286007406b80f502fe03dc56284ef03022a6c38280710b92094441d832b17060b5c10c81470ae614b42958b2d163e176c3048b28828f219c2e4817b02e205f42bf86d9028e2cb2195c17d030205ec54d8171065615fc21d8441163e177c594432b82f605f4195425182862dc400e80d701ea05ec0bf817d01ee2b14151818115361c14038817104ae2e0c128832b8a5a14ac59685e1163d09465b8817d02f6007406b80f702e2050c38280f503022a6c0bf8ac50546095c5c184ef00e217241288b2d057f17741c18b2884af0b5c10c934484a3050c5b8801d01ae03d40bd817f02fa03dc56282a309de060454d870500e217240b882db0db24d144328221043220445948b830876177c58f41db82862dc400e80d701ea05ec0bf817d01ee2b1415184ef03022a6c38280710b9205c42a1830703b62cb429682db0db221944338811268a10ec2208219163e2ca42ef8b8283b7035c183801d0a86050c5b880f502f605fc0be80f7158a0a8c0c08a9b0e0a01c40b881db0a562c7c2ed85e116522e0c11082d71b15076e0388b71003a035c07a80f7028e0c1c2a1814302f605fc0be8ac5054613bc382835702e20d243db857f25024b7c92f865b0cbe2c6406c80a5050d051e0be818102f62a6c21d8441163e176c59440d780e24de406b414581b61204946874281af01c45b8801d01ae051c079817d0a562d2c2948b4f03022a7c0a28b55088208840a193a7054613bc2e481db027e0364681874683b706040be8a9f088208842c6807d0e6a20e43f885a109260dac5a440d7830205f400e8b71028e03cc54f814516aa1104110854502864e9c15184ef0e0a05c406b414582fa00745b8814701e615140a193a709de1c140388171028a076c2bf8811190e219412b82511669095e0a2817d0b920d5c1a885dd1a7a209c12b4251830205f454f821900fd076e00e8b71028e03cc0be8181153e050c9d382a30e0a01c40bd843b086a2d2c5a685df166a17b410c871b0626076a0a2c17d0a5a14ac69e85db1695035e06b814483b706040be8a9f0b9205c42b9843b1696177c2ed8b391a7a4d1443386d8828f05ec0c08ab316e201c40be8147275a08641098b83172e177c5d8843b0bde076a0a3c01d02f605f458d852f03022acc0a18b71274e0a8c38280710b9205c40a3871b03b610ec220843517622eec5d985df0bb617c45c18d3d172e0b8c36c831124a9076e5b8801d02f605f438d8543163614bc0a193a70e0a16342c38357069205fc9be86cd0c5e1ccc052828709a6329a0a3c01d02f605f458d852f02862dc49d382a309de1c140a38171275214442bf414782f62dc400e93a7028601c42e4856d0a822ecc2f68bbb02f6060455982a309de23e4288883a828701c49bc8b71003a050c07a817b01e62ef4496892b0b1a0d5c93d86ae828700745b880710b9216341ab818102fa051c5df86b30286076c9d38a9f057e0944220843f16aa16c45a44251830205f454f8b31043a094403e42bf830205f454f8b31053e05ec58d83570b1a1acc2cf85c9027e183c5aa87f110724b94069425784ae2cfa128c18102fa2a7c598821d06ae1634359859f0e621cd43e488390c1a2d542d88b4909da0e520edc3570b1a00745df86b30b3e2dc4038817b02fa03dc58881db0c1e2ca20edc17b02fa2dc400e80f703022a6c10e80710b92076a0a1cb71003a051c1ab858d177e1acc2cf80710b92050c15f818102fa2a7c1288b54857f0d5c2c6801d177e1acc2cf8b7100e217240c0817b02fa03dc54d8b2904a308840edc441193d051e0bd817d275603dc59541438b1a0d5c0be814702862d5a0a3c01d16e216341ab817b02fa03dc5958143977e201a00ecb710b1a0d5c0c0817d003a243c4868b531552050c10e822116662db40a38ba9100e16cc58786b0828f00740a1817d03022aa410e8b3304262cf419c817b164e05fc56d834909de051c06c80a5014e1eec5a24147803a050c5e68baf02fa06045548219166e01c45b88b5304422db42ef8b610a6e0cd42e48d9d0e85035e09f814701ad050e0be801d16a62dc40a182bf1a41050e0bd817d16e200740ed8143164e06045548049167a012c5b285f30e361c040a3813f16a60c140bf8adb0b1a0d5c0b8814917520cac3d787192502030c92f80d90cb613a4357864916cd052627782a30e3d050e038858d06ae050c0a48ba926f21aba0a4c17d03020074554814902f62c9c0bf8adb06ae0d2426c80a5014e0a1c5a2414382fa060400e8aa9029201f439692810e6a2d4c0bd8b27060a05fc56d8b710cb609445d484d9014e02a40a18b4516d6497c33c871a84a3076c0be801d16a605ec5938305121a243c0b8832b080a0d0416a8b4106660942202c17d003a24344878b7102f61c043ad432b82fe05f400e8adb121a243c14a829b168a2d049de825083b705240be801d16a62dc40bd8b27060a0604554832b0ad2101438d856b00fa1cb42b8928103b515c60be801d16a62ebc16d870302f62c9c182817f15b601c42e4858d06ae05c4397873525d20d0436a82a30c621abc5d4456b803a05f40bd8b2703022aa40258b6500922cf45b884050e3605245a980710b9217c437f936116d910160be817b003a2c9c0c08aa90ad62d9420280490be62cf2202c01d02fa))))) (q (q (q (ReplayFast.packedGroup 6 0xb1498a53178dba195a98ac2691bf14c36293801c8b5b144c2d68b38a617002497dc00724f54bc63fd84b0a5cf13ec24652df845a2ee2968c0811cad4a566f78690a3af09ac8eb4bab9756093293bc24925d9498e82980a11fe535fe2e181df1afd495632882f5049938be717809d1c6148fe312923ea497497c920c1550e431c8443a523f8d2e195291cc6970cf5487e0f683a7036e067c2f885bca42f123432a520f884e07b2901c427040e17e28f7c2b11b5137de41087171bed475e834826721753cb62e282c50a263cb424a92c90802210c889923ca3ab09c481351078526095a3e5c6930f960e4a7f6c3f306953f660ef81d09f93346c1a047d58a4a1a2a3aac7d50eaa03f2672cce504810ce619c80189f770d1c0f44f9983f24daa7bbc4c908464b227bac52507ad364e2e08f7499374cdc213820724621eac7bb8c9b1b253dde99b8427040e48c43d58d9300220e127bac5c32019211e916884687cf0f641f383d6897312e41d283869bbf082c2fc457b863a082a20dd30b083615ec6ef4df983f234ba6fbc2c518ca441c0ea4df189720e1a6efd24107b1375e2e08cfc9b9b149c3664daf863205aa6d5d01f013e3f3a6d0c40323de0e226cfc7db101936767e6809f201d366e7e8809f205936667e5809f1ffd097612e904c9b0b1b248434d799f9a02747f04d039a063f2a5cbc5c5172d051627482450289125e0f884969ad7128c1c84d659fda0284826407180e24b9c06c4d5fa086027c7ea4d57a08602847f44d3da09e02847f74d1f9a7a347c04f8fc89a7b03bc0508d1e9a533fa404e8fd4998704fc6614d1f9fae02747f54d139dd6027c76d4d118ac605aa687c40125f5219600a881900351f9e3f388649a0702747ef4cfba5be219a67ccedb013a3b72675c7c7035a07bc41d4ce984924052673c823242e3172672c0fd0ea61e6266cc4f909fa34ca667c687095609ac98b4cc7895609ac39f4cc3895602ca660c52507b1329e152824c994340248188c9f1fc92f3e2008bce961712841348b0b032d327e2e181df058a480a585cb0b0ee931760d58c5c993b068c153819e993708c45f54c998b862e5a64bd24d1ce5325604080149917020401e4c87814a028a63fcfcf013a3f8a632c2c503a53176133819698af1f0c3f98aec98ab0b644274c3f897a1a22616cfd9013a3fb25f5c19f03460a9c0e34335810234cc19a801897a3089c12a4bcf83e247b25e6c4a306fd2f2e251924b25a12f26191816a978f128c1be4bc581ca03a42808018978713c42464bbfa51200f25dec22f046a01021f3c41707cd2eee01e921f00852ee617881e897570bcc1788bab069e0bcc178809900792ede278849296630ba41274b2d965a17045984bb39f16488422f4bb184fa08140d14baf836e023c1d98018975b0bbc1684bab8086113c01e4ba9862a09521f3c3e706952e9e0d19277033d2e766db804097370bb49444b97858a483a5c1c3d926f6375a5c0c31703452dd619085fc96e716042494b718b12124a5b6c6ef0d892dae0d981a096cb0c8c2fe4b5786ee3df25aacc5d173a02a457f4b538a6e20425a5cb4b174a029c5824b4f9ef23ddc1628f74969b0aa40744b4b815a02ac5744b49892611c25a2c22701312d065a08f70968704cc12a41e383ca078c12a4b4184923d8a320cce70c812cfe28982c5245d2cf6377867c9673144c1e54a07899a281c67c4b3788322cd61ec924107a92c9e0d58b26966713ec3554b318b8a3e62596cfbb0b863e52593c271032e3bec98d4b1f84923e2a58cc023081a0f9c1ea4b0b8f8248b4576c37f08024c341ec4abf8a4237246ee83d8953f0e9c1c348238492322a3b6c8230ed9281e2f98682921f08a4105485782ee215a3b7c1770edd24363808c3e91f313a40a2414982ee05223afc1790ebd23de27e8d1e8ba705cc2e9484d8a724a522c9c0210b25210e2e28c7e8e9705dc3a5482b8e0a21320edc30103b5035e14980d684af05e412b480780464e723eec2d51b3d1eee1cb8df88e17007438547b185ce2dca195c44306550b0e11082c28f430fa49b9478d853636823c5c2e51b351d76381884280e313bc03841c38a764d6a0e0c1c306aa07023adc3ad26e91cce27793188e370aa46cc46c98c56498a344c62b1b9919b629d882a8b6f0ad4403457f863e4e522bdc02726d115ce19393148ae313fc2db456b856e33aa288c4f51b5510d622a8d84880b0adc6b24383894248fa19cc00b002e027419ac2b301d10cce2248096865b183c2dd432b888a0dba194c34706aa0a0a161c44100fa2f5447c42bf83fe068a139c4ab06f90946111820a83c305dc14d87b083b70b5414887b4828f089418e819b0415050e1aa834f0499035e18884e30156198c0c880d904e61e843a0407185461a4a00ec17b02fa01c42e48b71003a035c07a80f703b61c6c0a185690ada15045908147165a0b6c36c8863106a05f40c0817b153617b447c8b28828f05ec0be8b7103b61c6c00e80d701ee03d447488eb23ad050e0bd817d16e2076c38d8143003a035c07a817f01ee2b14277818115361c1403885c902e209441948303162a0cac0a38b2d0db2219440884410bde2ca20a3c07102861c145b8801d01ae03d407b817b02fe05f456284ef04a20ca40ed871b0656051c3c682c3065a060454d85c902e2078415f8b828657) (ReplayFast.packedGroup 6 0x236c45c88e311a617a42e883c31bc509d668e81070296502c016803502ee0a94153827501fe17ac48f800b117222d40c288c0923f473c4634275811a0c7c68e817702ce030413a857b0bd617eca0788c7916e22f60e488ba8bf722e40e488bc8bd72314463800a8297041c18f8d1d02ee05c40bc9411002a2a4c1538147152a072454c810306a64b0c0b682330213158c2fd410782ee04240b98179151e052c01a8ae501022b8c45888af020e505c575414b82e605dc08488b1115e2b8c68e85eb0fce2b9409d82ed05e62bac57481c915ce50640a3814b10b11f9e17b81e68bd705e40b9817702122a3c68e822d044e2b9457381c915d62b8c0b98177021222c4457810688df0c745e8410d889e0fe2084c923239a0434007892315c61f9c08487bd055205cc27e80e9027602dc1a782f728422e345c98b85004a025c96c8333089e2e442f58b8924c22e1c2e583771ba904263f3810d001e248c57183710f7a0aa40b9813b06860bdc48e891f021211bc4964aad845a079a496c173171a2e3c6f58b8a8fcf0aa4951810d001e003449187bd1a3a05cc55682ed125a2e845d28b9f03922e5495e8ba324c21f9a556c923027524b61768173125a06145bc492d839206140b98b7b16ee2dfc95e926116fa1f9e1bb8cec821b248c3de82a915c605e40b98ab7125a2abc09d82f705f60bcc08684fd01d205cc0bc8ab1155a220443f814b028e0614555410d82e605e45588abb110221fc0778575066e2ad431c810915722acc3f386d682130434084800a956715d42b7845b0a2924b64918d1d02f205cc09d82f705da2ab40e48ab292472b8c15487bd176a351468e817902e6248c43f88810e92041c5e28ab310b20724557492395c60aa43de8bb51a8a04cc68e817102e6003c046803706a6095418e8b99125a07244914b9982e6347401082a91b0e2e6427e80e9016e1d24a0f81c91241361e23b932c9a8b00840bc8173155a247448f8b8d001e00dc3a48c53001604247878b8f17160db46f54bb595c600843de82a902f205cc01d803510fe220455b874901d2140427e836d1ba635146dd84a3070e36d2571cd8715c605dc0bc8173026a0204547806b176a0aa405b885917892ed60bc817310fe2204005493b927624e40054931925e24c40054b99976a07245cc4d8795c6007c09a4ae395c6361c0068db71a3a04d4016808d282a5074a11c3432511508648e891f0015507e495892d001550760f882a906a605c40b9825505e650740e48b79030a2e7aa0ec2a902e6247448f800b016e4feaa0acd87026a00dc0168ae3001e36dc154817325120bcca0a891d123e002c05b8f0f265950569448ae31b0e003409a8037011a00b40078173068650545bb818517295056154820b03064cb427e80e9016e002ca04c36f06d21232996c36d1a4511be237846d0c5a4cb26c3c17902e6361ca048ab29b0f36dc68e817302f22ab40e48aaf028e2aac94482f3030a2ac2686cd8703f23432571c17702f205cc5478ae305ee00d409c4ae382f205cc0bb8a8f1a3a05c4572940915d607245738147063a089c571941d04aa0bcca0a541d82e605dc57282a52829506e17682d0a82f34740bb8173282e072457354179a3a506c0bc817302ee2a3c1139416a83705cc0bb82f705da0bcc5728aeb15d20724573814728330614571541782ee05c40b98147063a082c571825526a250560c28ae8a827025c11385faa81f0204a075411802a0a9ca03540f863e04bc0b3540d889e00dc1fd53fb833e0a0a96cc45527f537ae22d8dba9ba70da496c4d519ba635442518deaa80f0bdc12a822b280d502e081940985da49caa03c22d002948de1549236a80b0c3c0a94ba9854a2ea25aac6dd26f21b1c2ab852684f7081413d4b4b96962d52a01c5570695500626a84d309e60e12688c06b1a2201ba9ffc2d505321eba9fec34f25114fee11a8096a7f318a42394273847a1e4c8f28272a7ef0c741148254a7eb13fc35553f381da031a9f8c629090e11c29f7c4f10aa60d2a9efd3df06e14fb62df93eb8b7208cc95453e98d4e140c06580c927cf0c7c142537ba6f64b3c1ec4ca78ca619fc1798ca6a7cb0ba412653e3a3ce0d841ec53e18aba1b329efc37323ce11ca9eec25313814f6e15682b10b7d4f664e389cf06ee27523b6c1831fe918f63b6863ca7af0fac1b753d5937225f42e689bc8edf0c2c3b7490d8a9224321f3c02307cd23e629a88f88ebf1c1c3af45d38e02174a9e9c36725b91ec638187b0a7a3060c6294f7580523dd2660c02919814f3e0408018a79b0d948f453cb8102007c99b842700da47b42af8bc8a7930d9c93d4dfd846637f29e3c2eb05a14f1636e86c4a787000c2ce53c188324b229dec36527794efe1b393bd83064ae29ddc1b703414ee60118b36a76f0d9495c5309858a4c229dac18324f54ece2ad86828837009c20d52e383060d9c97153ad8306002a9d5c6dd0bd11436134850ca753183c2dc535f8dba1792962c40126bd0dee8f291d106f64b140ca4cb3996619a29d3c72705954e961c586850b7d4e8e278867ea74309f410181a2a73f0e2c5e3539d8942117a9cac16300d94e4636e85e2a6fb183c2de52c5834a4b129bac3ed0bd14dce1538284a6d3006c00b8231037d4d8613584a51925326e64d860f24054d6e004800725714c662e28d6ea62b)) (q (ReplayFast.packedGroup 6 0x2dc07c81ad0202063c32d828881f323a447580f882034a5c0ba81730af20cec07fc693080a2caa057c7c9252e00b40ba8173005e05e454d800d162201449cd8047055215f42bc833b065e15bc060865b24be21c43f2840b06ee2c9405786750d262caa060c0bf0726167c2d38b2b0a064c0205fc2a906ee2c9405f881680a300bc0168d1d02ea05e40b9805101822a6c9cd800d25b22c4459485a501fe2c8495e8b1502021dec41987c682030cfc19d81ad03f2336a07fc5a502e605d42be8579067e0cec07f8b2f0f8e0c84154883910761eb40f78393035a0ddc0c78b25017e19e414540ff8b4a021e2be833f065e15bc305933f0dd501460178051010e0c7c05d856302dd021e017802d02ea05e40b98a9b11d64e6c474800d1622021c07cc59f0b4e2cac2818dac810f05d40168173005e05e454d800d011a003c9cd805108023474043818f0af62c540fc8d0b0b7a183c68685c31a021f149eb83db157a3422043c17502e62c4419f833b035a1de43bd9281106605d40b98b11065e15bc3e38b290bda1bac597405180a205d40b9802d005e021c3de8b24815f167c2d38b2b0cea36a2028c495259200bc016817502e603049cd8b2106ee341c68e802f02f200b40b981751536003407f88e911d6096402887290e761d4405787491aba368c16280f8815f05dc0b980af1a9103fe0f881f9033e35d2060c02f010f0c7c05d827502dd00be016817702ea05e40b98ac5151a0c7c0438df515b200bc0b7857302ce160c2ac856315b62b5406080ff159200e456983d30786353408092c91b9504060bb81751156128c6298dda81ff05dc016817502e62b14043831f005e059c68e8df515b215cc0b785830ac603040108179151a02342ac8adb01de2b842c08575067e0cec197856f03ae010c07f8acb0416063c96486eb10da21bc3ff877b0a2a116c56b8147158e006c0d6859f25c103fe0bb8175115605cc56288ad0392360456740c182ea05dc0bc8a8d25b2504a017c02d010e05d40bb8173158a37d456c831f115605e454688ad0182002c07f8ac9045a00bc04b83331032160c2278ad524c22b440b68ad306ee00a408b8dcb07862b6a07fc17702ea00b445588ad02e62b140608d1d010e002c0bc8a8d01fe114c08092d9012e089c56581c9159e04542b28108820305d40bb8179005a2a3407f8011115622b40b98ac501823474043800b063e09643a48031004605b456985590ac62b6c56a83c31a1235840808da7058a07349a0410183e207e40cf8d7681ff05dc0ba802d115622b40b98ac5018234740438df515b2002c0bc8a8d15a2006c11881471596072456781150b0615642b1809715b62b54930803100460ddc56983c31b95021e0ba8177005a22ac0bc8a8d02e62b144568059025e05d40bb802d02f22a340b98ac500be2b2c68e80ff15920724567831f010e05c4080825505de370c02c88ab115a0a1c005811102d61594992410182ea05dc0168179151a05cc562805f1596347407f8ac903922b3c02c88ab115a0d346c0927281ff05d40bb8179005a2a3404080ff069a052a07fc17502ee00b40b98ac5063e05e4546808702e209541788acd05f22b7c04085790aea0cdc197856f050e196c0f585c90db2216c4309281252e497c6cb8ae10ce62b72016c107005a040407f8134820304cc0168107063e34740bb817102020a941798255281621e4116892d027121e668e810728160c7c1798171054a0954099817702f2501c00a822511790406099817702f2221c43c8101152e2a4c0c28a908203040449182ed11a521e6080892305da21e44438133020e34740bb817903362a5445e410192460bb41a78887026600b4083831f1a3a05dc0bc891f028e040248fc133005a219243cc02d020e0c7c48f8a8f10f204e40ab828290f32a3c4438133020e34740bb817905da234c43c8877117a019400548d3910e04cc08388d31a392a5602c88c6951f221c099802d020e0c7c68e817702f2248c1a782ed0af6040645e80970b0605b408088c69247041c48f8887026600b418f8d1d02ee05c4491813904aa24b608085eb0bf6089c1128014923f221c099802d020e34741aa834d054e219448f8923820604e248fc01511a7017c02c8177118f17ac2fdc5fb118e002a45eca951526072454c4887826600b4083831f02e20bdca03814b86aa079a099c107063e05c415480bb050604cc17b8255035e088c9fd4133820e0c7c15480bb0296234c0168283020205c40998179117a221c9d648db835a07bc42a48bd805a473468e802d020e052c46988bd0202236c18f82a90176222c00548db86ce0d8c2f285e9089a0fe2469c02d026922f60ef8cf69127017c9fd4133801a02ec154831f026611bc9fd413381760aa418f834f27f61c6c02f8589012d00b6083831f02e200b415480bb111604cc040808d1686059a445c183050504ce083802d029602ec154831f1a3a05c40bc88bd02d605bc081813323d2224c12a8bc50456089444381c9111522f6083802d04eb02ec2c08b4c829702ec18f80ff0e3616040b5402d820e0c7c0bb8179005a020400f8879002a21dc00580c101fe05ac2b1885923d900b6083831f1a3a05dc0b8814b006a00b40468037281609d412a813305f6059c0b680c10ab2158c2f583d311a6503c9d688b70af622f2469c177119e) (q (ReplayFast.packedGroup 6 0x3a52403c44307520dba3ffc629090e00723f1c36925b917ee1f8846a8bd717ec2f58837141517ee3f185fb039220dc4cf47e3917620dc4dd401d803a11c23e7cdd103291f26222845126dd1eee5088a130b391eb658c834a8f430ba412a401d803a4f7a237c01d08dd030600e80c08f1f00749fb4779803a4dea3a8c01d17051cde00e94028e5300749f74723803a2ea238ac01d27c51c4e00e94068e1300747f6468f803a2cd21f3c01d07cd19de00e8abe8b2700749dc4591803a2cda0f1c01d03c5163600e938c8b1700744034587803a4cea2c2c01d23cd15e600e8ddc8adf00746f344c5803a1eea019c01d006511ae00e870888cf00742c5440b803a16121efc01d09890d8600e836086bb00741ae4397803a4b3a1acc01d06b10d2e00e834a84ab007412a435b872e0d5e1f2836e820f39cc6558782816f4eec39180b7020d0d260138b1684eb00e49c74181804e1e820bfc2a901d905f62e283cc82cf223c0c88888803b060466e8d2502fa322413a83f5003a00044fd401d86923374692817d0302322413a8363003a16342c3817f199219dc9d6801700420dac0b392ab276a135a1a4ccc91a4a0d5c0c0835b02fe00541a481be87a70d8c93d4275830205f413a43c98b8a0f221dcc02725a90e4e9758e5886a317042d64349830205fc1d88016831b06ac0c6433b8dba194a0bdd1d303a90076690801d013e0da41ab817b069205fc06380c9098e0a140c183510676119c2ce4351803a0da404f817f02f6031c06483570692131c142846b17810cee317847285170fa41b741cd8e26015200ec01d2616102c00e817b02fe031c14080c904b2125468c8393199100760e6840b06ea16342c3817b02fe133c06682590d1e02741458d2d0b1a123c2c3833b04820aec692801d24fe0dca19dc35106921e64916833b0a0e0f7a145cd2d08160dd40bf817b0b1a161c26780cd0d1e02740008259039a0a2c1ec850706760f4c1dc428b88160dd4145868e87bf0b4400e43b9830205f412083b90f323224916833b1b790f4e3f9879b047a33a41628d1487730d5c1a8835b069209043cc922d19e60cee23184a11a7507362058375039a027434781cd013a0cec1e98cd2867705ec0bf809d018e032424a82590b2615e20e6c3b90ade05fc0bd81cd018e07be1b192fa839b0ee40e680031aa507362b7862706a216441ad834903de073419d92b10dde1b74922433b8ade0a041dc840b06ea05ec1a8835b069205fc34b8d5306761cdc06482d104160e2c24a8679003a17f440e837308ee4a6469641cd830205ec0e685f100d507be1ef81cd084207ba1efc56f05020d6c1a486ef07bd15be1dc840b06ea15bc39443b988160dd438a83b90d1d1cee2d18836877305fc2c8858d08160dd41dc83b70302005c66643b98e2a05ec0bf80c7050205fc0bd87150192125406382590d2e102c1ba858d06a216441a481ef05a24f2400e85070e6e0ee41e98393244635641628d688e6f0d5c0c0835b02fe005c95485be8e2b102c1ba871506761ca62c6858706ae05ec1a4817f099e0a140664715a77e0a2a19dc00706751a3e2c6858702f605fc26780c88b270014001927a8af305ec0be811b264604722b7c1831aa5102e2058d26899b0e6c1b8440b830205fc692867719910f4e0bd817f018e032412c8281092a13346be8dcf072706040bf8015002e06941c5871486774f24145433383f24942197c11d05a10a2e04f828a83df161c1a8834903dd0a2e2c38351069202740f74275851634941b1803f0006008413a859c851706040be8001007d09d62c3862f0a4e059a0e8d1fb03a107ee0de85bc83df0b4498641cd830205ec03641718c562db20b3c58d0b0e05ec1a88591069200742c982d082970acc40b4133821203a2097c4ff0d1d045e0138072822b1ac46d4811189f611c2084c4f709fa11c2083c4fd16990406118809a81f305cc053829526ce034a060c4f1069502be1a292b680cf0c7c065816880cb032c0b5405d86de123202cc4eb0b4e1cdc03e4051878614ac404802f8ffe145a016c02f0552017418f80bb050600bc02e80bb063e0144154802d001a224a016c02f00ba02ec1548bc5005a00bc02e80bb055205e40ba831f11160144057805900163c3c552819b00de158c0b58fbf02261ef45548aa708b634aa02cc18f005e017405d831f00a2011c154802d0afa0cfc197856f02ea05e40328067004a016454e93fb154615fc553801315420ddc20581fb0f1e1fa2057c87d001a017c0cf405d80a200bc016817502f205cc54d88eb11d2003402e805b00161eac05740bf86ee0e4a057c0b7063a0aa4141405d82ea00b40b9802f02f22a6c0068b1100a20204474939b11d634742be8579067e0cec2b78b15015e1f8c07c80c10cb604043d580bf1642017400580b70511040647488eb008e0aa41c987cf03de06b40c7840b1642017400580b705160d0c18a8aad1636072458940ff86ee102a060c17302ea00b40178051273605e454d88e911d615f42bc833b01822c8402e800b072a02dc3d6885301fd030605787e3005a05d40b9802f00a24e6c023857d0ade02fc20540af82e605d4016802f00a24e6c0bc8a9b001a2c442be857906764a5c3e48101164202bc0608b2f0cb619cc59585a70d2504063bd817502e623a4475817915360cfc19d805d0016) (ReplayFast.packedGroup 6 0x60c59288f111ea24244558b2b832202ac7e54b2591f22c8645f8ae5830a22da570c969116623e44764adf8abe292e06384d4943f0d3450f844b09fe0d2c15593f50dca1bc434185db0ab617d250fc6430c564fd2414cc010a622fe23bfc2c10aa21dfa3ebc183054e2c923c4c233030613dc159834b0c2a06fa3c2c18326e51dfe162872582a2175e390925e8bab152c2a88a72898318dc14e869082cb05942aa85830b020e5c2b1855b000e13042ea80ce898313047ee45d58b32001c0c1828901920aa414283150d99146e18a92a6898305942c18581072e155480b85d50a36175c260842322e5175e0fc84231f71146e2ea8183014a0a242cc800702ca156c2aa84750b0616041cb90170a36099c26089ef03f2128c7e0451b8baa166400381650ab6155423a85830b020e5c200901715be3e8c28d917d03f20aec3c48bcc8bab10a40b2c599000e060c02a8165259217542eb85590aca058c0af847505121c9413389ef13e21dfc871851323691dfe133901715be128c87582c519a217f2392c0550bae058c0b28ae08baf059402a800300e62b9c572818302ca000c02a807315ce0a240f885d5008e14f480b8adf04ce24a49a08305058a054c3b3887324be1bd44fc45d580aa000c2eb85d5057617fc0368f3101023a5a2ffc5990ab2159436645d7800607c46f480728bab0594964917300aa405c56f800703aa1e048e881950332069412c8e970baa425c0b180ce8bab405c56f81d50f0247942c085830b32001c2ea917d08ce11d22eacbc707164f3c798416580aa405c56f85990006154c2af855d00e607c40b284c10a360aec0ea86c50f021dfc2fa86cf23a220a42ff936b22fe183c8c081df0ba9146e2cc86cc8983405c56f859904ce175c9a04165800601542af807303e201b4113855d0aa6405c56f85990d9a1b1415d831705de075495a87810f0e1e148e8922d240a3f748f8855f092a001c26080c701ba0abc15b8eb91d2e166422f823f08ee23aa02ac599030601542a9855d0e4a01540b0c55d0bf90156595901700aa4b247dc81f922e616040c191cf02ca0a24853826713de05842ac8929015203a44614161a2e6405c56f859926820aec37a86cc80ab16640038b2b03e21f5c0b281611f5a100c02a8a4908ea146c25190a08faf060c2cc85530aba1c962fa822904160c5c36641619656473c0f88599000e05842018a4900aa11d4525851b0a26128c0b28b2f20d105960c18ae90aca059448785f48a37405c56f917d0a362ba409e815b19520b14875451ba2fa060c1448b212155015620181f10a7a405c56f81830a0e155c2ac923d02fa29545738937060a1f443eb870124be0a2439291d10e2e21d44f58055032a441c9664161a02e16640038fa302c23f04571848708ea3f1c28d8b971f0905867d1818302c2156457482891f02099c25189ee82c33e8c595901715be0f0459a8a4b14d20ddc2518a1f02c23e0259ad1cf0b32144c7c28b2f8dea1b3420582290be92cae37a85fc962b16640038b1496530aa4592c32105092c8613389ea963713c425b92d302d52c66112820a962f1adc2f14b1589f213cc2384b138a32119c1ef86110bc61adc2fa4b11870e0e142ad8aeb88220d2a56fc5c5202d0dd61fa837282c30e2c200840302c20dd4574849526990dd609e816302b62b7c7c24161880610041ba8459264e2ba40b08fad15d60d2c1d58e2c95d70ebc7164ae9800e060c06480cf15ce0aa45ba828495cf001c0c180c9255e033a0b0c459027a05840ab852715be436c57384f906960eac7354ae7800e060c1b983db08960d2c27f8d67050a0d3415282d115ce0fd47838513058a1d52573c5990caa1b943654ae5800601b49688ef495c7166400384710aa611ca25fc599000e12fc964855508e92b8609e90870b8a425c2cc80070ab2057c23a906921562b7e28982c501fa1d4c2ca4add887614dc03e86d925d21cba56dc45b1b7e4a4256cc1830382000c00682b301be06fc1a5822b0886010256bc5df007207aa56aca8514c218dc4ef4ad38b32094c157925487cf112c1db83e707ed2b46225844d0b712b3e0c181c10a020acc9f54acd92e625d42d0895e959708ac95443e788960d2c20b83e70b0a4b22564c0170b322ee40f482f90ca621844ef4ac7949e0ddc511406780ce05b2562c0070006057c28f811c957f000c0f582eb007e08b40f44abd89d20a8c319885e95770bac0f34ab9a0ae09248104ab785f2177455ac22f03d1183621c860c9567408c124905a881310bc1e18408956309244e24aaf80260702554c1f927a92a9e2e2920c954b184c2fc4aa38006322a550cb5b03852a760ef8f1495373cbc1628f1e953306ac4254a97809223c254acf0303be3bda549c01325512a4654881ea86bf14fc22d84dd06be202a548c5e3045e079a547c54100a310bc0284a8d800600fc96f80429427163412949fb922a174447f492d863242da491c1831fb6400c1339024923f16640c1828905060c8433d48eb8caa2182469ce751d7e09a474a474d8b3e060c016874c917b0a842d18692915b4b249c385550695224e00293c282ff032406784fd02fd221e0ab80c8872712843c9879923ca48b41c9487da46a30c423b92c4836706bc0d9825490f30bec94448719cc63acc7408eb519323a42430ce370492391240ecebd0492)))) (q (q (ReplayFast.packedGroup 6 0x202c00d85b113e6087c21981ad0ef620cc305416382ce098c354834b0d3e0ad415582b706aa058c00d85b11717360c1a548c7800e000c46348cd800e031c2af80ca82c7001c0c180991cda2d0c7248163018d059e13186a906961a7c28580d70306000c15a82b105560adc00a81671cda202c4e08b8b1686473c9ca8e4882cf098c354834b0b32000c1a6834502ce23340364b8f83062d0c1388e9682cf142c15591cf02ce0aac28591cf16420adc15a801501ae0ac45c789c11352013471582491c412e3e4308b8a964327ac0c889b289932c8446143bf8d560efc26492c895fb21cc3b3936484c70adc15a8b7f0a160ac45c38b8f138e098c22a844f13b616f41b78afc84c70adc15882b516fe2e1c45f8b8f138e13b44e782ab13821624216850b01ae0a3c4468b8b043a473c0238b7b00fa1aac516872d0e621cd432d9281018620e406c87c704c6276c37685ef13c12e3e15b82b1056a2dfc5c388bf055627042c4842d0a16035c003845308a222344ed821d1716163c2fa859f0d5619c406589d5171b02ac50a4b8b911a273c0c18003134e01bc0c8804d1c39163e8e780470b1d2dfe00a845300352dee30a85bc96eb27cc9a4888e943f18542fc480b9cda092473b47418c2a17d2285c0d7056a287c5bf86ab16ea2dec15a8b7512ce287c06b8b7f0d560adc45981770562254c1558957000e000c147834b0a7a2e142d889730e0e10cc5c480cb12da188c2718b6d01b2198c3a080c312f234c440585570aca0f644b8891b1716142c1858150971315742fa4b85803621825bacb7f143e0ac415a895301ae0aac15b8b8516e92dfe15882b512a6035c15582b709ea13fc00d8b7e970b162422284470b7a1aaa50fc2b1056a254c15b80d705561a8450f8b7508922e0a50fc6a1056a0adc5c28b890036114c1a586f10d422e1415b82b51712006c229834b12ce1a7c158895311660aac4ab80d70b32000c34184cb0abe154c48d83d912e2029c5c583c312c6287c3624b8ba15209248464b8985620ad44a98b8781ae21825c2c2b50562254c06b82b7170700544304b7f9166001c065862316fb39341248e5496f7167c21686150bf225cc64891cf08a6011c44182210b1d2de61348b77a11612848474b75869616641cb93b31166255c003834b072e158c2ad8979018e0f9c4b6866316db425c12490ae969b258c4b980030082253c2f385cf1c252d0e13582671cf128560c18a151ca5234e0c188d3142b06ac72446a5942a114c44e469b93e2276411c8a0481af035c34d86a5056a0aac59a89571c6e2d0c5a64b5b964a0d2a5a6c1831c652d0e1348e4691a7060c4694b37835639ba59ac183165f39040d58e32964b15743624afd8b4a3a7a541c2df02512066479881913a128b60c18e6d03563a524dec0f120c923e64a8818512f923362ac856502be23e23efc26704d23f7236dc55f099d188e4ab80ab12d912fe4c88377132d1096212837712ce12360c28990884b25b40c2899687cf0f9c4f780a712790f9e05480ab1251072e11c8fce824f23ec48483771201035e34d86a50d4e18c40038183056a0ac415582b7051e0d341aa80150036114c1a5853d024e192406b81cb076e0dac2438adf01960f9c212848d14de23844bb80ab09c604c406c81910e8226f469891cf00be011c4a4830b02a9123600d8015069a0d5417084bf091a23344688537085e1b6c2e485cb0ba2188c0f48afc897f29245198537085e12fc36dc6db10c61f6c1f144bf869a0d542e485cb0ba2188c0f48c4a891b05dc0c1828f069a0d5405584e3026203643a180c325d2123429b853b12c623fc0c8813b136202048e7448d8e06202c36d85c90c46123451684331475123621784391499109646189e913ee27bc4f581770a6e10bc38182e109c6202497486db0b92172c2e8862303d230921f3c5990aaa158436241e180c6473a0e5c01b002a114c1a584bf1506123206bc01b002a114c1a5828f138222fc4a989df03960edc0f089a702c24b244ea856101ae27820b0c55b02c10786229834d06aa473c031808108364cdc0f387df0aba17a493241cb8e0622fc0bb89c10a7a001c0c1836b073a121c4e58adf0a6e032c4ea80ab09c603640618131101606442178439134e273c2f889da826341c483d84a120e9049e35382b7056a005434d86a50b32060c15882ab051e0d341aa865707ce0dcc2128081239e04c409381e11382269c4a988f3032200d43b690fb1302072c0e4920883c3005459288c303c2255a592cae1206a09a480c4b219166064445d4ae183063fe2093c003024e010c36e81e8903322fc62a89c483c3060c0bb84e901b64b940f082dd10322b140c882471fed07860c18185103208440f08ac5930a00d447a481992fa00d447841e183220c247e44131802a060c4f689d112d2235451789b5042206441848131120a00d4590413185be14e40988d1b24b60782212c6a5056e0ad400d801508a61a9c15582b10d360f9c1b983b7069616641a68355068a206409d842525922b142a9855d11f30b4436643e78c620a3c1a6835507ce079c09d8ae111f22744590c185132523e659088f911de061447943e78b32195c00d801508a60d2c318828f007200dc04091cf164a1b741f34b25800e2b8c00d8183073a2b8456f80cb164a26d44f688d51656295a592c0070196) (ReplayFast.packedGroup 6 0x35cc9ff457d8e0215f4375887310ea4d14107882915e72bcc295853118052bce5fd852917ed20a63808811180210dc5fa85f117ad15f6183830d17c115d62a4870115e61bac439857510522f745ed852b086e20422bac1770aea15f46108afe9053085c2a48af30dd621d4380934505ae20a45804af3860e0c3462c48298a921c04375886f10ea030c9a280d905ae02ac62c463b8e0218ec10b818518ee31bc5828c630a8614ac21b8177060e0b5c3ce463b8e022f945fc882915e6301c186843702ee18ea57dcafb18d606145f74afb8e02152457d8c5b18c22f64581830d05ae085c0bb8d8a95f706145f48be317da308c5f84af995f2309c60e8c4f189a30bc623823908b6457a57ccaf9183e30cc6098c351852308c61b4af98e022be457d8c411876312460c81770a6210dc2a18dc509852be657c8c1498431524380830d0cc6371c4344c15987230f46108c2b182a308e22d8663047245f257cc5490e0210dc6cb8c2315f2310c186866302ee14ac4344d97886e348c41685311b3d192e158864b049d3326189925e95432a8466445fb8b0a154c2fd4d8f89e613d49d44d878b0616242684d83889a0d2a6c0c627262d35f631393c4881f121c9fc41818302009c2c6840f1b1d0afe15f81a326a21bb2322c2190c892e765ce803e9aef050c3914d75888a114c0364807870e0e144038d2495d7108c5754d69870e4e1c6b3834a968b11245a24d61a6de17f4114857a95ef099c57b46fd8dfa09f44124d5d8b8a17047434d59858a48f20c9c5c50325353610286010642068a139c26b04e5011602285e9258221e26a4c3bd0132113c2f34bff803e2ffa6a2c5c5240d34ee2c4928a8bb31f048fb85d8806306dc0184d2d85aa08e43ee87a705911d6628084fd0b120dc41fc446988d21b5a391c2e90e4504b616f878d0eb204b2695c55508860d2a693c4ff0d5d34962ad846a99172a7c70a81ed09e2156c403834a816f008c33b405b89f64e8a018c19f06c60ec470a87c5016e006422793ad00b600c46454d2187ea1f1268dcea31cfa3a6c0ce8ea09a330d0c1a7820a9a2b049408e82ed02752d160318b44902b1a1c40a4d0d854a0a141a1824e84f3035c13c867e8d831b041a584510be9342e86e80231df9342600d801508a60eda683c11d1726048a680c34f06aa093a67bc249236533ce29286ef0f491b4620186d099db02240364ce9a5924e1c1cb4b91864e2e425cfc549173d2df62a48b7c99bb34c40a84cbd84660a9c12a46458c8a32f266dc6ef0bed03fe21880fe975318dc5d44cd380c215ca46dc5a311b622f2668c551009e492a666c2b30379332629d82e7025932b629a812a99570c2c2a7815499530a5427680d89917089c04b4c898fbe0efc7e548938bc64dfc2f345919126164262ac4f30695314e18a856e8edf10fc276876e98974d1c3404c25a3ca0e22600c54d086220425e8c1750a764d5c3364bc789ca4a3a5e0c5b110352ed61d6837097530a7434a4ba58c921aca31dc5430c752e8e34e834a974310841fd4b9f8cba497a5b3c6490d5d2d86024821300f914be2978b6716be14a45b04b678a5614c45b3452f8a6a14e42978cac8983139c2604b9988b614fc9d8465984861a1423b86370cb240ca5cac2b70a0603aa5c9c31902dd2e462b2816a84eb113c13a4b8b86de00649eb8ca328192e1e28182b70d5d2df6331925e887310e430440ff8a8e03fa5a5c17709de20425a1c671269d2b9678b88cd83be3d02405c0a901b11dee21f876f85361e8a376c2e9062e0952354c60f0be9163e6c7938b06ba0a2a2b0cbe71cb10f76224810086bf14b40bb863906bd058e0c1813120da41e412489d481af0f742c080d70556058c2b085990ab61a0c35582b7119a158c15a82b10b1e005400d81e10b6217da2c7c1830b1e06b44058b4b1c91163e46189c107ce2df21eec16307ba142e27f844506950f7615882ab07ba270415b80d7056a2e121eec1630a16035c15a82b1056e0f741a5842d089211142238b7f0b7a218444689db0b1e16944e3458f843a060c73a858f0322269a34fc8bf11ba23242d2881c87bb142c00382b505560adc35084f509fe1aa4065801b04c6234a1dfc26b2541098e0c18b431459058e285800703060aac15b826302c60f7434f8a2d077e0d2c35084f51686032c50a43bf82c6142c34f8a2d07ba098c06b818305620aac15b8581119a0efc50a838504ce202c73888bf27b2029c2af89248d3f0f740b182630a16035c15a82b1056e0d341aa8015003613fc9fa834b0cb614f437d85fd239e017c023808103ce1dec34f88d114aa264449b870105ba085c3b7469f851e2b943768177014e1a7a376c8e5116e22bc380830d0dda0b7410b817325052b96023834b0a7a0a3c5728177170e1a7e4a5891d0e020c3434f4b87861605543b180c301a51dee45f89cf13c2249418686ed014e49021eec2b70556230c0bb82b11382058c131850b01ae0ad41ee8015003613fc9fa834b0cb627ac147834d06aa1bec2fe89f9239e017c38080811252079c18989850d3f1bb416e821725050f7615582b1170e27020b1c26301ae0ad415882ab056e1aa434f834b119a058c1ee85b1003606b443089c087bb098c3548b8a835b2e3c1ee8e5682cf087c10b899c82c7167c28580d703060ad415882ab056e0a3c0b189c113d6)) (q (ReplayFast.packedGroup 6 0x140c27f801b1c7106861a5853d0e3e0d8c1b4827f040a0d941db80a906ce1c6c32581cb0dea1afc0d086dd24ba4ac49328de9041a0d5411a855b0d62196c0e286fd0b2e1a9c2ee898d0f7625844d788971456287416e829902f210ec26e879c8bbb139435085dd086e10fc44d46a78a6214a451c46a192f606144d245dd8e021ba42e9887311020aae0bc8810838b27244e989cd13c6249c27284370a62174a0d0c0a90d7e0d2c37a853d0e3e0d8c1b4827f040a0d941db83670e36192c0e586ab0d66196c15581c51392274c4e689e31386348c27284370a6206820e2c363038a1bf435e8d2309ca2594579897b12b210dc0d0c30d10d102a6054834b0d421c7c1b180a9040a0d941db81a10e4200620d0c0a903421ac438f86a70bba096433983630b2e0d9c74d8e7d0b8a481c1628e5f0a3e1b322eec71f06c602a410285dc83431c7c1b180a9040a0aac0d0902e8d431c7c1b180a9040a0d942b586b31a120aac2eec1a11d3d09fe324848a840b0ad411985b715f21ac4371820504fe068a0e5c22f0bba4ac20d0c0a906961c7c0d085970dea1b342aa85fc83431c7c054864b0bde0d2c0d0836306ca1e7c15b8d09116a1a8459b81ca916b0da4004836515bd1e7e2cb86830aa62c8a390c2350f3d1a9e1b18e8c84ff0aac11986e304fa2be2054c72104fe02a438f850309ea2304353879f03420024065822f0452072c0c28987117225fc595899883970024065896f12ba22d44ac80ab03951bf64ca818512d51a9e35386fd0e3d2306460827e8e4309fc0548721118308cc3cf48b1863e0492390c71f0a06192c27f86a709ea006c35086fd8dfa067c114831d0dc51bf627a800927d20a22350c8c112aa275c00483630196270c0d080ab166e394a13fc0a90c961c7c00484ff0a0613d41b186ad056a0aac00d80cb170a275c46089c30156393a0e2c3630d7a2582054c71f09fe140c27d84f50d321a8437790b50bb60da41b385810b2e1b3429380ef104a196c26d800906ca1b843c785fd1a76184c023888704aa0bfc18f80a902e605dc458414f89b6160432d83690b2e0d941b3823304aa1bbc36482ff063a0c5437e827f063e17f436681c51a76149c016804701de02a6054814f14ea152c4a6414f8ada15a42e98549127d02a600480050e42232c0548a591276299c0a788d6919700240028a1d126228ac0a788ca815314c41b1843710d229d44a688e70152351c65f48698e0221a2390ca35119e24d4522814f81523324390814e8e3f01dc325c2f50c951c6e2ed83f68e3305cc57f46fb91f2061448e89a3132215d61878cd080ef15d40c180d706822adc03b87190df6140c38d46fb81ae1bea38cc0d70e321bee35886fb06951c660c180d70682001c27a84fb09fe092c4a9871f0d324fa435c828912b6188c0e589568497034427f801b166901de2ba818301ae0d04125807701a21c6427d84ff0d320dc400d871f121b2cdc74f471f86e22b6c4a947198b32092c38f868301a2060c06b80070d660d2c3cf82290e320ca23cfc6dd25611c7e06b84f50d660d2c2ad85531afa499203bc57504961c7c281856b080a0d2c26580768e3f15d40c180d706822adc38dc8bf116e06144594341846606fa03bc59904961a0c32d8ab701ae1a64324834b0a7a0d04052827f0dc608d41148077111a27544e889e1117e269c26e871b0622249498f8cd10ec6273c3fe8555095e116c4ec40778dc608a41198ab700ee268c2ebc18512f101de3718233156e23e438086e3046a0834052834b0a7a2adc188871f0e3603b401680770532175c942891d263e221203bc233046a08343cf888312361d94024871d00ed1b8e95886e304a91e7e11a823311064c7c48d471f800e0d2c38ccde901910d0606b8183080a222c19488bf11ca22dc17f831d063e06fc38082dd117622bc459820f02e6497c14c928284972adc06b8599000e060c15b8afb1b521ac43568bc1022a136c9f4863105122c0c2f8824b11b222fc46188e5116e22ec33182dd041e34e4486424b83060a2455b8177049627b44c98a5713a229944da82dd041e2432125c17703060a241c38ab7068229cc4cb89ef13aa26dc16e8295041e1c64644879f04950d060bb818305122adc38f80ab130a26a44e089f905ba083c188829b0e020d0497284c28e3f05dc0c1828902622c1c4c289a9138227e416e820f06220a6c380871e960f1f7c7e74b0583060a2451489e71192286c05586631fb92c0e36e926495eb10c4380854d15e9130e27484c296030d3c09d4aff886e14c45e347198e020c4438c4af18e02362a276c4e509da2bc257dc64916650ade28182b70d612be615a81be8f3b1c0418885490f392bd629884e5101a1f6c4164aef83563a122bad27b0ae92b6e80c824920651af655c81ab03423fe235ac45b0c874144124901e8c773c642bec1df1e9515d62ba86ad0c8616722bac355051e0adc15882b505564ac42e485db0bba167432193f50d56136c27a84fb0d7a0db435a862f0d762be42ba857d0c7631a45ef8c6d18e231f462f8c7518f20b5c1808217086e14ac29f845b1b7e1e7231dc18517fa302c6028bf3181210dc56d457d82ee2c1c0c28af48aeb2bec31d85750afa2bbc33193991bf52bbe0bb818515dd15f616e85490e0215f410b890d105232146408c83086e4a42414c701060e) (q (ReplayFast.packedGroup 6 0x1b1436393ab11ae175447188cf09be29bc4cb85d123160e3c8d048e3948628fc18986ff10da21cc97487670386054447f80ef2835233e4678f891195235e1c5836f123a252449e894b1266174426f85491b820ac2467c43702e617542e989a31512174415848cb8a6e14e448a48c19266290c4b189cb131e05cc2ea8313053222e610b8af091631c1c3828a7c9137060c486489782ea1ec45308a2514a228fc57a8a88910f0c9418b86c6909f156418c811902d9202636585570d8d1e860b9817915551be618a828484fb151c974827c8d7b013c0aa4575827a12541f380ad118511a648c88f10aea240219ec58907f10afe2a8924a85631c0c21b853710124ba4369427d82f2137c35e40cd8dba189c3288d8105624e0c31386dd0ca2360415885c90c624eac2f2844d04fa0d9c002836506c600241b486f9057e1e8444b85ed0aca0c9c23486cb07f20d2c29384db0a0613fc0778887020a033401e86131a92095401682d311362a845138a6314a629c4471884f0a6a151c218833d17a5226e4838917121623f448187030a661b4c2a3843126ad11a615f827d06ce0da444b83270dba179431386511b020ac423448978dba189c3638d7d0ab2046429347a1857e1b7431387a10d8e370c6be47a1857e09f400286dd0bca189c3288d81056217b45c885730f42102c1148cde8f430afc5c880ef0c4e1b7432893ab0bca113413e836506d21be431886cb020a1e845388aa112151e866c082bf0c4e1b74328857327561794226827d06ce0d8c1fc8b910d9604143d0929f00be068c2b2834b01021a641b2889b11951e8615886dd0c4e225c18f88b10d8d0afe31386dd0ca24eac2f2844d04fa0d941b486f90012360415887a1057e225c3638321116319cc143489785d20c543c78cbd27f51e8636e8627019e032428187a10d8e184c39147a18ce6183c98046f989ea1bb46be867125951bb62a9834a857f360431386dd0ca20ac49d585e504fa1bb437c82be8ddb0da436e86270f42225c36386ed116a184c20546ed800a01cc03682270dd9225e226836706c60fe41b48009000a17b42ab86c300da149c01b811a8f4300146be93790bda0ba418d807300da089c12a46f986d20d9426a84f519aa19c46be42bf8dba179437c860f0dba179431386511b020ac43d088b1057e068c2f786c68f43189c36e865127561794226827d06ca0d8c1db88970f4122c636e83410bc90ede27f83b6912f006400d92d90a061c223d0c27d06c600141b393ab0dba179422686270ca236041588bab07f11be636e86270ca2360415886f90b021bd434186b08df31b742f286270ca23604158861d118235f49bc86f90f410efe252827113dd09f613e8d810dba189c45886c684fb09f49d586dd0bca113431386511b020ac444b855706961a8c28184ff09ea1a649ad859d0bda1bdc309837103064b2414281bf27d2006c44d896d13de28b41df88d29137226c25184a5231d226e72b84a12131225e36e85e50562225a13ec6dd0bca189c3288d810562226c313859d030609f436e86511b020ac445c88cb892a189c9ad847127561b742f2844d0ca23604158855706961a8c28184ff0682006c1b88e9c916b155493f48b18ca20ba445a427da7561b742f2844d0c4e19446c082b1116209f41a588c18aae22e69f286c684fb1b7431386510c62136c27a827d0b3922d6158824c91630ac444dcd7d112f4de418d846985d2184c12a427d94ae29bc4cb82e50a6611a213bc27d04ee0952320c2c50492190490548819dfa3d0c7938f4119323c5a434c3e9051613e41b9480784923bc2402cd25070d18b631684748fff0abc787479f8b4a33aa3cec01f010234423aec39b0b7213ec266471f8dba0fea350c39b100d19be0368bc900dd0ad600087fe8537077c93641c5864637b20cdcfd305363f720a7c2b5029e1a8427a871f0d5a19bc0e2819b0d911c8643787fd0961033606680cb013a05b2337c23315f1071615a86ad0466071415a835e838b19bc0e2471f84664ac40a786a109f6360237ec06102dd1ba63748c1b05ae319a374c2e505c20b6c60846e38dc6311416e8c728dc70b941708c168d7b10fc40446ab86ee012c7dc46a786ee4262350c233056a16dc358862503890d7e0d181be853712847eb427f898633ec40240b9840a0b7c586829b0171081631c875c8397072c10285330a6a2d8a102c1cb16be14ec65741cb8a6214dc29c8b68838b16740c181be829f08cc95882b501520d9c2cb83690396177c10286570ad61ab4359857104fe160426d84f5038a0d7c293814f0a870b34363435f801200141af82f725120d4c458825486bf196c0048363000a172429786a10d4e348c2a18a7514562a2c4f18a4514f6239c381843706bd150e00480050a861aac92f886910da4ba435e8805144e10dc52046bd939210dc4e646ab85fe0c1c189856f283d1a9e0048005143228c4533893b086e174a2a1c5430aa2250a350c31f0ade06fc091828102d5177602f8d0484ff0ad433985ef03460d02102c23303964ac42ef84fb06ca0d8c8859408839708cc95880a90bd20ad40e383db06c6165c1b381cb0cae15ac2b88017021a34cc1b1836506ce3d9481590292012100c97c41cb86d20d8c97341c58b2e209435640a981520bbc0e282b504662be412a8315170107160d0871f06c6) (ReplayFast.packedGroup 6 0x1c0c180c9115e0a241f390ae805b001c49e84dd1296003c0c180030d7e507c183802d128e19745cf886f252e030c260892505d60324457828907ce0a8c06c42eb88ee2b4a016c94b000e000c35f941f0b3211dc238893d001e060c06b802d0cc624a4144828515ce03241a1834712422e1c15b86dd03d224740e48d89201e128423b8a9f1c2a44d2016c64b124a001c00186bf283e166423b8471127a003c01680cf125208e484b917d07ce128c457917305570adc54f8b94805b252c49e8549000e000c35f941f060e497c43984dd0e02003c0c182890192140c1558ae8801f166400380030cb61a0c94e80d7005a192c00782eb127a252c49285490e020dac49c84dd076e1afca0f830724be21bc43980c30556140c26188ae85571554695834b126610b42248531055621fa1dbc4dd129615242cc86cd12820bbc18a82d10a52116c44580ef0a2a02949d7880086d7003c016929d000e192427d836b0c5a123a1b5c4fb0c921554695850b06960dbc5b842eb801e00b494e80d70b321a0c32d859b000e0dac18e888b014a03242818469076e0bac2aa8d2b069610342588a65255603bc2e844b1800e032428180d70c9223dc5d242eb8cb61664341929d01ae00b4007836b000e0c7444580c90a0611a41db80a50d9a18b417782d101de17441754469863a222c0528599085a0d2c2aa86cd05de0b44237878f01de1744540844111510ede2cc8683253a035c1b5831d111602940b9802d0cb60edc36682ef05a21e3c07785d114e629e454084dd0a521c1c5cc43b7800e166423b8471253a1a0c06b836b063a222c0648503014a17540b9800f005a196c35f85551a560d2c223840d0a4e03bc2e885d314e6283c540853109ba0c14383936c86d7003c94e802d01ae1664341800706d60d0c1a786df05de222c36680c90aaa140c2b5838f06950dae007802d253a02a666d844701521a5c30786e485d72994324848e8077178401d81ea801f4a7401680d70b321a0c00786cd05de17f43c7936e801f1664341800f063a17f2043c9a712a20edc10f821713722adc4be400f805a1afc94e864b01ae1664341865b0306222c052800f010e1754175851f06d50ede4d593ff12a10dae32d89e1123225e417d936f156e1e3c37d42eb810e00b494e85990d060dac48c82fb05d50dae2ea85990d06035c44580a50cb617441898cc901de21cc3b38155008e051c43c8468810f4a74016864b01ae1664341865b000e000ca0f893d129623a449283070a920bec92f82552502021c48d82eb997a4dba043c20d0e020c1c9ff81790e9a021c43f82351289003e2cc8683253a035c445802d0d7e196c05282eb000e032494e85990d06060c0018d89001e16da175c2eb14e6252c5078a551452152c18280f106ee137c0a884b10ffa1d8a175c2eb0ad20dac4fe83b7125d15a649e8a03076f03c42e8436b800e000c26f836b283e24dc18383770e42497a1b5c4df0ba23324078886f14021ff41bb84b0805b4a7406b85990d06196c00386c70d8a0c5444580a50192140c0168d2b2592175c087836b05d615a41db8a2514de252452884df06ee1c84664456991d22424175812711f6332426f8720821f043ca0d42eb8ad20baa1dbc5d70b321b1494e80070d06035c363831511160324281802d1a564b2432d853b06d60edc175c56d0a9215341758a1a876f4a742cc86c70d8a1a0c18a800701ae222c0648503005a34ac964836b0a7605d42eb8701014a196c0c183b70a3f0c4c66488730ece05540238d60876f24f449b8617125d0dae69580d70b32112c1ef851f05a20ba42d886b3076e0dac32b45b18b624dba2ebc5990d8a4a74003868301ae1b1c18a888b0192140c0168d2b014a196c539894b151229542a581730e061c9416893c7069e0ba417689a313c2246429d861714522a4c2eb461789be0ddc21886168e4b1c0c6958a550a3e043c1ef834b123228a4216853b09be0ddc30bd2f10f6d174e4998a430ba3175418987248ae3173c2e88a7e89cb25cc1cac99d030a276a175ca49126e295426f85d2805b4a7406b85990d8e1a0c18a800711160324281802d1b4a0bac47b86b2871f185447342eb8b321b1c34183150d8a148c168834f253a001c06b888b0192140c2338183247206fc6c487c925fe239a016d29d0b321b1c341831501ae222c05286c505d600b41ca85e9000e0324281818300060e3c91c84e50ae20b441a788e72562111c22a85b780da35822b8c51f06961f2402e44e58b3235dc32b438f81ae166436386c505d6140c359848f16620e3c1a788e70c2a16c41a58a17131628944e3855505da23ec2e88639112d0e3e28180d70d66095430b850301ae1acc16882550a3e0e3c1a585bd086f0ecc6c4439581ae16643dd8933131e28fc2ea82e511c618c42b88b3111810e3e28180d70d6606e46c4402d87160dbc94e80d70b321b1c3628683062a0bac003888b0192140c1c786b3119e095439182d311ce16dc30a88c10696119c29e848b09ca0d4c281843701ae1acc2cf88cb1b1200b41ca877d11f21c0440648f992f2268c0c289e089cb139426f8a5691cf060c66d936f0416155446bc4150695233e30b85bd044a336a1c7d29d01ae166436386c50d060c54175888b014a196c91c838e85d74f1c175810f1522078c55f438f8c620e2c1c3836f0b32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45ec87c84710212119c7978bbf011e05fa285c9a30cba267a260c5990d8e128400381830a062e1c3258b670dba11c48bd81e9225a44040ef85c3134626244be898103e620a4981442589563f3a211c28d010e00b400785990306108c1448425070e4b24258845d01ae0c44693850b05561b1436e84170aea424c846819d20f912c632e866113f11176543866313e910960c1828921160edc2ba89f90cba10144fa4423801e166400380cf01920aa41b586cd0986406a146c087001e1664003828d08462b9c06780c9136e0aa41b586c70d9a280c261912903921172211ca7303060a244f7865f076e29b41c392c90846142a1dbc183211609c487e4311870e13fc456428d805a29cc18980870baa003c2cc8007051a480418883b7014a2b9c06780c9136e0aa41b586c70d9a280c283842508bb0bac4cb442585ae0724163912d0f52490c3b386bc876f29cc0c1828913de197c53680d70d5e0edc3188a730cbe29b400392010b32029c83e908f084a11dc324864d0d8e1b1453789d50576141c292845d20ca1fb43a791e1031603ec93487b0884b001c900908f20fa033484981df0b86265c2b081eb07164f5c844431183060c442cc800709610a365398087005a003c2cc8007051a1094258c0c909fa037c2818ad311d62752212c18306230a244f7865f14da13ec28184ff11b20dc40539088851b021c0078183084a0a34573828913de0c440c190d71f0d0c460168a73084a0a3437f88730ece003c57383130baa1664258908d20fa05442e28da101de141c18886cc8963003c0c1828d15ce0a244f78425239e00b405383b781d22362146c42514e6021c01685d5001e0edc18981831f0e1bfc439876702aa0294138828c876f003c0168087136e1664003804f0092292444f84490696155436286cd08ea0edc2fb8a7303060a244f7865f14da035c3588bc116ce2c74260837107ed1096043800f09620d2c2128429149114561568b30884b003c04384b1069629cc0c18003080201cc036856715ce089c233828913de197c53680d70d5e1ac43548425178236ca212c0d70696060c50d84c107ee33fc1b88081007219340de842513a913060c1836f211243ec1df915e8963000c1ef840100da11546d943df800635d40c18a4906fe110c22487c306de01ac90d81f115ce42243c190fa810f003c0439026847b11542fa4087805a003c0038087047a12c41db82bb000e166423885d503060a2426089f913da27bc2ba8cc910e61d9c1ef93650a2a128c22d89f1098645246fc91168a2b060c8aa8df9223d0f7e2ea8183051227e4664886d24b60c4c4f784c113da0aec003859908e205cc2cd80ef202e04fc1ef911f1f8234bc0f881f30bfa0914210842913824aac174928913e203cc47a43df8576116c12089f10f321afc3a989f701f614cc409423d801e001c043802d047a096406783df140602b47ee43df84723f7405380ad11b227542028ad2847b08f4007904b001e021c1ef44c3870e140445643df83060f7c0b2900487bf391c81a837306e20ebc1ef423d847a16643668087005a003c292818309860b144f28a0f05120c4c0528ae70a364012261cf07246a436a11ec00f202d021e01685d5001e166400384b109861b1c11e80cf13f227bc664887310ea4a043b3901713ca14542ba87ff13820b54189870102e60b149b280471e1e0a3c15991cf268a07d404345158efe421a11ec59909861b3428386c7096211dc016800f000e060c14480a515ce032415484fd050a2d9c17f8343068e08f428a90170a370b1450789ab03f20afa28ac6cf03061db41628641224a1b7489181e903be262211ec5d50ba205445398a870ec6138494b87fd047a12ba261c00f000e130c1dbc3b7019d130e15d84b1005a003c26084b1001e060c144802d13de15d43ff89c109864012122c245048e2bc2261c2410f2647440c48196898317540c1828913f233244398767062641ec84385d102aa03bc02381f9062226a2258c00f000e0964067849b83063222188c183062e34641684307868a0932016c00f129600b449c831109620c1c0c18289191224a2183c2bb127a060c1448929061a2df443986630e0215240038db1212e44cc1f388af09fa13048b984a309360c1c87c92010ff2119c86a91790a0e1afc216875516a62522260c183220a4e1c964834b02ca105c8bc44b1927a252c007818306220a24494830d16fa21d4331802d12721c042cc800700061b1ca0f84b107ce22bc3ff892505aa0a4411c8db1220a44cc9a2820d03b2069c48e891b156e33340068945044221fa258c0070006507c0c182891252425c11c892508d3193c1294311805a24e44a5893d0a92003c2cc80070006029457380cf0192248412c82a909fa0c441b586c70d9a507c5b38507128e19742708b9f10de4a5c3fe84af047a44cc0e4891d05d72adc2fb423d88c21fcc3cd823d053a0924348402d929624f40078599000e060c23b847105d600b4366894108b60c1c14483b7a6620daa183c93d000e060c06789290cc645f488f826721550bae4a5893d001e166400386c712920bac06b836b019e24a433183070c6218e45988924860f11dc2cc830727ca195a1b5c1830df10bae4a48477127a166400381830ca2251c319865d05d60c1c28d80ce860f460c0c19125051242bc133892885d7) (ReplayFast.packedGroup 6 0x9c48c14087940624f40038183000629a409280f721aa419413890b0805b003c35c8a6f005a03cc0f983e711b2054406b82af010d0546016800f0d7229bc07981f307ce23643188b3113aa18e47878a5681e706e449e800f06361b0c53480f30a8a1ae4537852d02a229b406b888b13de0c2c9f289d505c20a440bf4151837200b449e800f06361b0c53480f30a8a1ae4537852d02a227bc1f3830b052e236410b817f05a60b8412689d482ff1c0c0b981830dae216c4338d31268a054c106804703ea05fa10bc70302e6060c15782b313aa25b417086d710b6219c698934502a6084410b8047136e09444cb41b9805a003c18d86c314d21ae4537852d03061db40dc824714da096c4f7832905060a9c391828f055225b44ea88d905c213bc54c425b8eda166412c826704e219fc899424781ae222c122c3e7080a23620dcc76d005a24f4007831b0d8629a407986b914de166431881f313de0f9c133827111b242f489982cd0cfe1bc406b8503172a15ac12a834b076606e431085bc83e7060c14483290ce61c8c043ca6d0c6a2752016c93d001e0c6c3618a6901e61ae453780070b3211d415d8003005a420c83e9063023a07cc318808683e716640c1908503e627bc1448673194d07ce83e876d04b209a46c240f381de03cc16882ed121100b6007893d02a227bc0168fce82a3060c099c6ef051100b618586c314d21ae418d802d0266096c0a8825313aa1bbc5b641518a8a29bc29682bb0c6207cc4ea82e905a203bc0a8823f0ec21e5497491e10dae1b4c172926883e718c4537870302e616640c1824305c2194c36b80d710b6219c698934502aa08340f9804702ff095468c89b68267060c377907a805b0c2c00385990d8611d435c8a6f0576060c1349075005a41e4043c249241627543cc8b31245a035c22f863314d900b60c180070b321b0c23a907514d2151435c8a6f0a5a0aec0018631005a090c17086570ca61b5c23b84fb10b6117c67487791a621fac8389073184a0552016c23f0f321e5491691e108be4c3c23b80cd20ed003e007828d026600b40c18289191227ba016c087005a04cc5398313051a17540078007014a033c06482a906d6159c5014087805a04cc5398313010e0a342ea800f000e060c3b6826913de0a2405280c905520dac1428a03068605fc4ea82d5059603bc0789289121105fe0c182a9256e0a12099c087051a00b42ea800f0b32001c0c1842302660a240528ae701920aa41b582850d8e1b3417f8343068e05fc1558b870c961b740f484c1048a26ac4d382d5059603bc078928911e109160528245138a260416b82cb01de03c494488f2848b0294122824713120b2c07780f1251223ba122c173041e0912260c0a50baa283c4d189e105ba0b2c07780f125122462155c0070192130c05285d509ba0aac12684c105aa0b2c0779288859705443b582ca85571374003800302360aac07889190cba244a26eca0f0cba282a155d0c10942430a0bfc183001e04cc003828901920aa4142834706860bfc2cc836b0d8e2b9c2118087005a05cc87c847102122d9c0bf87050cba283c4df82ab0c9e1b7426081e925120b5414e89a31232083c078847fa74e1eba155c00f030604cc14480070a9105fe00780070b3211c4099818305120324154836b0d8e04245b386cd08ce0a141a18423005a282c155817f0dc90aae00390f927e24a2448980f1217d04ce146808708461db4134802d001e166400380cf0962117406b847f09f62d9c362831109360aac09985751f99126e25084a5210111fe2cc800708e227b415584a1094a116c840831113e10aae84184ab0aea0aac8a24423851a021c01685d5001e060c2118289096211742b4849b0626198c2aa86310ada1afc32489f113da137422d85291ae61fd423f456d83060a24258845d0936198c2b682430aaa18c406b85990d8a195c4fb84fb01d23e242ba88c311ea070c67d878c8adb198c258845d01ae4f944e0449b83060a2424d89f88ad3021c007818308460a24258845d0b321b3418886c7005a001c2aa864908e210140c182890aea066a2aac0d703060a245c386af1a4e15d427d850b86e23f42211c28d010e00b42ea800f0b32001c0c180a515ce033c06482a906d60a1436382ff06860d1c21186dd03d2142c2aa85690c96159c4e245698aaa05cc2b389ab1312083c16e86ff15e221cc14c876712b64c7c954800d1121159e16281510ece21cc3754555941e26fc0e489a28a17142c28f865d141e07244df451f941607244dd44238306003c00380cf01920aa4142834705fe0dac57380a5051a021c01685d502e62e1c68684c1084606f42aa87010cba282c4dd8975058a147a2aac173141e26fc5438979058a1c1428fc21119ba4ffa211c087001e001c0648b87019e060c68684c105520a141a1859906d61b1c37286cd09860a34211864309421096124903e8847001c06480df0a3d0a36043828d08461284212901e8983278432e89dc884b001c0078087051a108c21280cf030613042a4c0c905520a141a1859906d61b1c37286cd0212147e233817f8b32001c064810908e22d240bf83ab0a370fbc1b744c1801e00b40b985d5010e0a34211842515ce001c06480cf04b20aa41b58183050a0d0c1a384c10b321b3436384a10dba07a42859007000e03242cc800303be)) (q (ReplayFast.packedGroup 6 0x18442f141ad8886111c2f1415583060a24001892913ca05544f585f3089226a4447806b00922d3a0aac929060a060c0aa8b4f009e0a320aac9290a96000c0238d7502aa279c3b184df06ee1ff425641518cb6060c144805b270e00b400780030262090c4948151035a128424d81f513d60a440368073089e1154042889315ca07ac4c2429183063df40fc828d809626a4447832504c3089c10541f583060a2400185f3089226a403581f91ef906b60c181310512000c84190a5035a279c1bb89eb0be611244d4806b03f23dfa0d6c929000635d42298445035a3dfa0a8c92900b64e1c0168003077e12ac8a2918702a20dbc6ba8453088a3ec40d6c88f009627aa0a8c3e507de46940ce91b080b700b42cc800703060544067805b03ea0e1c0d68503021213f433f83710262091c0cd83bf0956461a0cdc599000e04240cd42478b32140c33f838709fa0dc485084fd06e2463c27e83710b32001c08484a3233d04c60988247222e128c88f41ad835a003a123c4a509564442121c26904e22dda0fac05b001e14040d641d9830604c45bc8fdc80b7003c02d81d9070e0e8c67441d983b2003c0a8805b022a167c016817f000e033c12185bf048e098427081f484c3091c0ec805b048616e40078151022a00b40bf8007019e060c148828d04c241c2148c1d900b6090c2dc800f02a200b40bf8007019e0984845428d84d2429c130c5ed158d07d60d281830cc20a5c84b908720f6429c3498261109234c403888af1192152c1bb815503ea07360fc81cc848f054446181d913ea00b412189e700b616e4007859f048e17b44f5424785460ddc218874a84870764007815100b604542cf802d02fe001c067821704861adc36185570696136c27c8bb5048e230c4fa89ed13ee279415182db0a66097e319884a848f060c098908904d24282122d09504d242ba121c02d02a205fc007805b022a001c0678217030604c47ee8b7704d227c437a834b09f22ed44f6845b21350766007815100b60454016817f000e033c0d481ad8dea0d2a0d4c599000e13fc27d838708e2066a08ac5990de22e8c33f405b805a05440bf8007019e003c2cc81a9022a1bc41a5805b09fe142a08ac0d702fe001c06785990306206c08a8387026206b40dcc18326d106b60c181c1142a06b44ab41a9805a05440bf8007019e16640c1867f035206e40e0895712ea198472b41b98b32054433f802d02fe001c067800f030607643b68d3f20f641b40dc8387026241c487c92010ff21264253906120e6141c35b86c3058a17140ce91f5141a2e5c15889fc83b316640a8867f005a05fc00380cf03b23f720fac155263e012c45d85f311a107660d48151005a05fc00380cf001e07d410b824316ee09a449488c313ea255c2a584e30546202c0088d4303b1090e1d28ce8842f001c3fc8b1508cd07d60a8802d02fe001c067800f03060e1c00d8017046206fc1568fcf000609a449488c313ea279c4e08249106e16844f985ef0bda26a403989eb009e2d5a0ecc9290306000c447931f13520c942f9822500da082a0d4c59902a219fc016817f000e033c0d28a15003606e400380cf02fe166433f81ab035242b484882691252230c4fa84e310164b9442986950c6209249ee41b9800e0544067802d001e060c0dc8ce9069604c42ab87f88373060c1d28b15026105fe2ba83e7115d054600780070306054415480c90265054600783210b32001c0c18283050a032437886730696140427e80df15a62b3c32a814d8b7e052659a886112a500b60078007005a044606781830642032415480f38dde0a12043c5bf08a216ea016c00f0dde05240168a03000e060c001828913de03cc536817f010e08e44ea8111058a0544951811a82231db41349086810f00b40798a6d001e021c35b817f140629bc16d87030622141c0c1828913de052449e830502e6425c83e906d2116097c0a680ef01e224240dc81111a621ebc10681d9034e265c4b687b905ee07a40df85b30bc506e60c1804703f226dc19285f30416089c524804b113d04460c19097051227bc49e8599000e3de46558a4924860f7c1cb8111211d0536283830520ca0b2429287a9211a1d9c2e28da1029905fe0c182890489021e0c1828913de280c49e8007000629a4092808703ea06e2079c183051227bc0a4802d140624f40078007000605fc07986b714d2049404381f581ee475a079c68503060a244f78a030b3229bc0fa89d50ca608e431a80f283eb29bc49e8183051227bc05388d90d0a280c2cc800700061ffc9518a570ca2046c484863301e2475c869417f829200b4501893d001e001c00181b90d6e07d40bf92a3023626f4484417f94de1a142cc817f13a907d60c1828913de280c49e8007000608e44ea92a30236242407881508373060c14489ef140624f4003800314d2049404380f702a341841349068829324f40168a03060a003c2cc8355069a035c536815111b206e44ea82a5055a27bc1f3867f12da07cc0a482d905ae0b6c484899714de079c01a8ab7002a16ec46941f38422087c4db85ef14d5052638281488373003c0c181330486054446c80d714da00b4501800f0b3227bc1f3867f0472021c35b8a6f02ff194c95f415181ae29b40168a03001e16640c182a9055e27bc33f89d50472021c35b8a6f0ca618d484a80f3a206) (q (ReplayFast.packedGroup 6 0x26ec221844504ae288c1378975045606fa137c22103220a4c3cf4265830617cc1058251044a25d412b844b14462b1c00c85a51d51095e4cf8a3d2582179c127c5cf044f2b9410fcf5909423d42108c183089209842fc40e98b121ac40c182850b3203a42d185a10422198410f8acd037e08ac112898b028617e44e38443065628442f392170b9e2aca10fc183088a112c2fc820b04a208944a792c10bce258c2e78f588423060c4ab8aaf13cd03a62c486b11162060c142842d01d2223c0bc8681106620d494b82110bf2110c222836f13d2087c14e82a11382255c0a181be843f138434a86930c62122c4f68531101a129c8c4421189c2060c1058d1904a208944c2895705421a54318824f030a2702074c4e103060a5c3308fc52242455c34981f910a220d4340860b1112083410540139162001c00785730196060c4f78a6d14d60a5c074896d038206fc1158013001a083411289970286286c44f89b713aa16840bc868106120b7492b40e9852e29ac21685a3043e182c07485f9136e11140c8879f143503a641892e91076003c96183270306082c1288227132e227c0748a0301fb0c0412b40e9801e1ae40818a6f1212173433640cf8b121ac40678183001e0c9c1429387027a011c20a808b037e0954169829103e217bc02f80e9056222c4160821113ea29f445280fd189605e410f8293085a000c2d28a2308960f541f087b50602099413781830eda4d8c87f40fd949e060c0018c4b0b4a288c22583d5147a06ac3b69105223642ec2e283c3058a075493880fc842310b4165821105562932165c2a10306223c45186610b46087c6f99121168e45fa108c42d0422112c16582ab14410b2e10e837700b1084600183d504220aac51d421182f2151c2708583085a0b2416586b70a4e116416c866113e608444fb42d989c24ec425785370ff629fc42488bc85970aac53b42c1916210b44ab897512ce25cc44184e10cc2151c0bc82c10896258c108897705921adc4b842c9881214ac9ae42c192be2b341bb91b681d3011c2c486b1270e003c87c8157056203a40ec895681d3162450a80e916fd0ac6536896d14d6227c155c5a318950a4620a800300de11542fc408b882a000c04540cf8b06003c19393870b12000c052816b0ae6105466080cf0d6207cc12a808b8402022c03741f3801e43e40778183064e0a141a782d3059a06fc0d389ef140629b44b6825b052e0c0438281f3052209c413582c91ada4d2a148c183051a445c88d91210b8a169c9a6428d84ce06ac8bf41a7814a060c098826d202e0a3413389f513ca255c38284e105420b040d581a70d2635446f7428da2e6128c8be426d814a0efc2558243235e06ac4ab40cf882a003c2c180a502d6060c14285890b3e185450f805f0402095408886af0c6200cc36f8105019e05fe535889f14de1a04484883125d2070a088c615030616ec2dc83b30379033e87c93870306029409882d3081618542cf80ef0b12003c00186af0c6200cc36f8105005a112c1d985e3007e2e540f582fd0c9a072c06786d710b6218c3938835022227cc340888e822302ac133826d05922312067c9f701562382016c1830b7a06f42028016801f060c01680cf0222003c14682891fba10140bf42638306000c11281bd19da082a108c5370e0e172c9ab86d882ab0554490804d10fd0556027804b111105464af86a712cd03ae06b81830b660d0202dc45508a20062007c00f0dde016a056c377009a389202dc2ab02aa0444067805b270e1624016800f03060a240bf8211056603ac009800d02a202b44f3888f04c6111c35589ea84c7279c4fa81830b7227cc0df85a1044a44847e2915703f226a20a8c151030624a44a3892f052e098c2dc89450b420b2c8904263885a060c2238341126e167c1bb87ca8423060c14480870522098c1588929128e0a5c27082d91242064410888db224225142d38451125d0b6614b8183064a082c2f7820d128a168c46d82cb84ce45fa158c183015a27d427082b1059626a4192820b0be617bc11389eb13e6223c2d1804b18950b2e0f882cb05a6024e37b82550c32024c2fc844500310b2e108830f05421c140b9842d0f6a4d1438e885516c222f4447845513e50ac60b98355069a0abc8e789c1056226a2131c18305120a44043858901d60d541a682af239e098c0b980ad135227d44e082b1861e0ac40c28984856310b40f381e90b920fcc30885e313e61ae441582d513c9098e13189288557055408880cf00b64e1c2c4802d001e060c0018d7503ea1a2420a82010bde0a2480b806d02fe0224227808501d6224c1a681e9056202b4497893705562472158c9eb13ce2614155c37711990a464ab80ad12350a36377800e83eb000c035844900e505560078111019e1bbc7ee4111801e001c088415189c2137c51140fb8e0627744e88925138e18cc38c40cf801e001c0c1865b01f6033c59480c881f7196c02d9387085a00b40078599000e060c144815108b243e490087f908e2141c35b86c301f605fc25584a9093a05540fa83b7219624a44f280f111e907d6135892913ee279438188f501e22f44860819d21b90556944834d1e1d03ee32d842d030605540fa876d20e241cc8308d4120da126425385c5033a16541628753141a2f4407d41f584d241f4846819d212607d41f7908883eb) (ReplayFast.packedGroup 6 0x178c35b8475146e14fc4088529091e28ba10ec8390e6a20bc92980d7085a110c2258ad10bf2473c023821d05260b1c4b6429383060a4a10ec21d00f909f641892e910721cd4113800f064e03a40268013069a10b410c827d088617e48e7804700f90b1e4b380ff12bd0b0608186ca84fb075c0018a3b0082179c3728a3f0b9a0b9433686d911fe14b49cb8a3680b3089c007832701d20134009834d06aa016453586810aee16842e48a1b03d21b9422589970ae228ca02cc227001e0c9c2c180e9009a004c1a683550b12138413e8059058207a40f385c90e1215dc51d42c1933a263c340844b0b42262a02cc34d085a086402c86810aee36542d085c90dca28fc2258a2480b3035c21681831476110c2258ad10bf2293451091cf06ee011c02c897305270acc00b81c084fb089c00980d71162003c19380e9009a0d341aa842d0306000c1ed827d0582075c10c82930082179c43186e50e3a15c403e85771e3e3c3402381f9041626e2160c3db069a0d5415585770b9617240f486e513410aae1a68355133a29dc58b81e885270f6c00181d70082179c37285710aee3c7c53f81dd0a6e1b6213ec3db02f210b429f852b101a1f6c13e81d70bce1b942b883e284fb09f42e481e90dca0a364ce85cb134109f6295842d07c5089e00980d71162003c193858301d201341a683550b1210b444f88a3114a1384113888503d2079c2e487090bc6226435b88a10a7e14ac13e8839087220f4302833f111216848e785f30d4a011c164427d81ae229427088b1085a20445a5833710ee0aa415980870596220a113c0d7114a228c1a6842d03ae086c11388a70dca17242f386090886112c41785f9113a225492991cf008e03fa113c5cd05ca365441892e90daa18d4129888c81d31154149404d80260d340079387000603a4223844d08a217bc3088ab500820dbc03792c321f2070c10f8997149226dc0268a9d1da9087e00183d5043e262c4c8897d097e01347dc8fb51f2606747d7421f86de2b9454e821e8387227c442889d112a05fe1bb8ae481d318c400980d7051e0d341aa9387085a1664003817f0d6e1b7423a81e901d2227c45188a5110a138410d80fd0b46220c15382b3111e032c43b81858156076207eccc50d2903a6009817f0dba001c2cc86b708ea1ae406b86310b1203a42dd85b9055a0ea490b40e980260d341aa81e9000e166423a80d7001e0c9c9c381c301d20a9415782ad01962dfc2b98047022103a61a6835503d2070c0bc80d711620a3c0078185051a138413e80e913e628244ce89db0cc20b541808219252903a60e1828f01ae0a342708179116210b411080e90cc21a444288855106a182c2bb85a1044e260407e89c4844f08840bc822713120b541809344844f089c2e789ff089627f2074c0d71162160c003818313e2255c15981c100ca005c0778445089603a454789e8851b22c44fa8a7d1416267c11389dc84fb09b41ca4185869a0d540f482a709ca060c14480a505520a9c1a6835503d2035c147822104fa09b44ee8185133d09b627085a304da1a5213ecb7f01ae0d54216818312ea22cc5a684d90886011c6ef426d8b561a020e1c17901ae22c42168a6b1406265c11082d70386275411389ef054e06144b6422785ae08840bc83010472076c3ee88350f4e15dc0ef82c68387035c536828f054a0ab44f7896d0602168c92c417f8026035c2c1800f064e4e1c2cc80070ca60a9415782ad01962dfc03280870ae643e4023802d0562044600380cb00f225d44ab88b30cc202ac7ee4079830604c450a826d051a27d415589f2805b001c065889f111e220c5c688768027160c0078327000e060c14280130c2a0a4c14e8631005a4b0c0328047082a022c12a81110dbe0b042cf9387085a112c0bf87b905e60bb40e18c4b00f229ac5268a210e5a494c07f41c38bca227c44788a3114e22744488895110a22341bb85cd047245ba0bfc17f044e228c43d88a7113a225438381750a76070c2a384df26ad089e625891114fe2934510853b03861c0c13e402d801e004c19386150526060c113844308962b442fc85bd044a082c0ab802c844f003c009829d064e18541498003044e0b6412a86df05ee178c01f81ea85b3088c1158a1f088a2dea113c00f00260a74193861505264b041138105160200ca160c43708ad033e4f48a3b13fe033c4e54227801e004c14e8631064e099411342a18c2a16ec2dc8225088a287a14ec6150b121abc64885bb0222111411285f8844f000c02186150bce43e4077800f0526167c9c3817f049e2a8447789fb044d0a4e224821104df017c2fc4265800e000c35c86b70245093e2f38a7f147e093c4d0419193be272c4c0878b11e503a64f58a4d1402273c067c70700bb0c0469640138306003c19382850b12001c06785730196004c22a8451068200640764013800e060c0078327050a033c2b980cb258643e407785890d624e1c21688b10026084407489f314fa228c14b866109c205e402e85f3041609445268225133a151c4b981911442112c51d8a8f109a29dc0828910832313841bb85a70f9501762c486b114fa060c2fc89b9088a288402e89730322169c890405d888611141b78a7d0b12160c2cc8183037e2b640a1805d242e276c52e82578c6e3bc2074c2110b121ac40c1828501d227d445282650bf2)))) (q (q (ReplayFast.packedGroup 6 0x2024961834b09b60f9c958859f0b7e0ed427c8861088b277447989df0dd2274412fc53504bd108e06b828f120a298452f853b0c6a212a1f3c5f900be00541f1c861075b000c01e898113b6277c2e68e128323035c3448013001e035c109821f0696330407782a502ca0d341aa81e9068a16640c180030512055c10585fd04ca17e432992b10b7e0ed41d68bbb07ee0f840c8421f8b32060c2b2815b0cf60a22109c34d06aa0d1400785990306108c0b280d705720d341aa81e9068a004c007800700060d2c03282131982087c1f184f90036026c0218a1307ed0f8e00380cb068a003c0b7821f00be0194109816501ae0ae42cc82530ca209942fe421f801e0d1400380650426330496480cb02de004c1a580d702ca0d341aa81e9000600f400a806f07f6087c27c83730b3219fc1dd85bb0bde0f9a10fc34d06aa07a40098cc1000600f41fd92c9043e0132109c165000e032c1a2800f02de018400a8003069a0d540f4803d008e004c1a580d70572166412983e30232194427c858d0bda16fc1ff802d043e084c4b143e381ae001c0658345001e05bc0308003069a0d540f4803d00ca166433f826507cd05961a2800f000e0a9c065816507c6158c37e43e3869a0d5400783450b32060c1f184238ab2159436682d107df057c1058de887c74b241a6835503d2000c0078013000e0ab40b283e300860a9c065859901ae19fc1a28183069601940b784db21f2330404083f70382167c5da83ad08ee16343728423086e2acc1f784250c86364c42e43ef83063f3c1f7876d033a43fa1f7c2a7077e09c41f7912c886f060c4ea89c1048604c2211ce8b10c24b244c093d903be46e21f7c2ad054e035c14789f5130a270447a89f70c6a077c42f43e386aa026c04b81bb00be018495885f882cb001c15682a70196166406b867f069a0d540f483450026003c001803d02ca158c0b78ba107c60f9e1878ef282cb000c1a6835503d200f41a28013001e05941fd83d9198214740b5416580060d341aa81e9007a166406b867f0026003c0c183d507c6046418786e51e223d3c32a81650b1a3cea1f1c599172203bc13281910ca60f864038ee287bf0134190ccef1c05004e190845508a2004c00b844d06230dbc71c40138642004c00783e107c60f7c55b8615089a000c22a80410b32060c1a0856b00b619ec188830f1c2d0f7e1f183e1064218641ef845108aa11342238013270e003c2cc80030d8e1b1418c840b1662043c6e18741007e02ec2b588810d060c3c9ec8f3104923d6a1f1c3e106421864001844d088e0f5400985830b361664003818307c61b1c362840b0e824aac1a0805b19950f8e1f083210c32004c00786df088e2d9412a43e187be0c842288455089a111c00993870b32060c0018355069a035c15482b303d219ec18780870082013478881ab1ead04661a683450b321b1c362811905a10f7e308832180260c84007417f82fe23421dbc33710f10e962cc856f04561b1c17c825487470d0c7dd4395851a3b8219fd289066f166408281030d990c860c180030bee17d420a832308861114224820b04a2010411285bd00320b94708836f0637060c59b42e5888a112400c82e48623060c18f92a6861f0c3c22e8a6c861f12c4539865f13dd0bfe17f8a7d0b4a288a17fc5a30b4e2882009c6ef00250b9e221804102750b962218b4c82ff2364464817f116d09f64ba88831166258c4b884ef04f90b8600380030bd50b6e0c181c10bce384c59789730b9e253a165c21d15650b1e31a8aa081eb26744c288ef131222144c0899b0e0e0884180817501ea34b2155c5e7000600f40038123152a0aac2be82c10a26077c7a842c1946e281453b85cf15350aae78c8f131e36144c34d428d83be3bba13ec179151d09e64b9895712b6254c38381da808b0fcc0f18044849f0dcc44d42278b320414160421f834a00641b78e08843b15c4146421983d60874528421391da25dc4a782e7043215c456e407f80fe088410989b8824f23bc0938ae4843b29bc4d0817f144901ee2cc8278809b25b44a7896702fe257a009c00f064e4e1c0018013069a035c074804d088e113422886150bde184455a829300de010402d92c3038643e410f8a6d143625b42d38e10809b003c19380e90026035c1aa8183009a01ec023820b0bf211142dc829300322cd44ba407b8026035c0268a7d044e0d341aa807b133e07a42e482c280f7004c06b804d14fa089c007832701d2016451e827d08962b443408a2305261f1c56640598b9e0b0a026c22702f2004c06b88b1001e0c9c074834d06aa162421680070006016441c88350e6a08741ed82c7008e105422b82db009a138487c87f916261adc0f480410272232c170404d8026089c02c88390e6a0874163804705b6003c148841507b620d40bc80d711620c9c074804d069a0d549c38589085a000c165824f008201ec0eb8a4d0556151c164424f87b605e444981e70dca093c29b82e1901a151c03d8a4c85b701ec53542cb89c2139c2478a56858f08741ed805910664a5c007832701d2013400980d706aa16240c192c3041643e42fc84450b720dbc149848b00320b1c59a84e112d90b1e2dc8253166a254c5668ba912d1087602c8839044e05e400980d71162003c19380e9009a0d341aa8589085a1664003827d043a263c51981e909c2) (ReplayFast.packedGroup 6 0xfd412b826f965e254a12bc183165e25d412b8968817302b4009800f01ae02fc15c821f069613e403d834d06aa079c1ba80d7017e0ae40c180b9040b1a24144416783063fe40d58861076a2ae205cc00f01ae02fc1aa83450306055c10580b90b76059c4ee895313b6269c2d190091ff207e47d441678b7604b60c190091ff22ae45a081ab03f2254205cc00f014a02b400980d7017e0ae410f834b09f2136c077807b0b922adc2ef8227039604cc0968a5713aa02e44844133917e2354455820511c104b606b828f01b21d0c974925b025a23cc65689d0825b04b44898827122902b687c807b01ae0d341aa8013001e001c099815b01960d2c1528505067602b40f38ca3092102b606b807b000e04cc06582a50676004c007815b06aa02fc0ab9393068a060c10580a50b7e006c1c3816704de0c6c4b6895f12ce2544056888286370cec18d886113ba169c4e340518a8e1c14028431b870e3aa440e93d884df004c007842b0bda3dd42ed811882cf0d2c26d8355068a060c10580d70b7e006c2e4828f07ce059c34f80d90e8e20d42fc842b0516139418d86068267060c137813307c50f9e2df801b12a62b3440e433b8b320cea1f1c00f01ae02fc2df801b01de01ec15c82530c621b741138b3511da2a844bb426f81ae02fc03d800f0b32060c08c867b0dba0a2412982b8817f43e403d80d7068a003c00382a7055a032c05f8119061e1b74184848f024212442c0836f02de176c2dc829300c209ba184c0070196166433f82450612237c45f88d503ee230a184c30913ea27044f6863720bd0c260c180ab160e41ea122c0070196084a05fc007054e032c2cc80d70cfe0ab487c807b0026003c2b2857306964cdc05f84f9019a042e0858191042729b44f78a5713aa07de31b8922832306144fa89c113da18dc81f8fdb0956417a088c4211981042e00380cb0b3219fc0c188d911be22fc46a88c3026218dc33091bb2396128c12240bf801e166406b82a70cfe001c0658573266e011c156807b051e0d340c193a903820a4c699806100be2ab405f88d911be232445b88bf11a2230c45d87050cc20ddc07f82dd0612083c6ec87cc817f0d3406b800f0aca1664153867f00f64ea41498007019615cc0c181c11a662ab402f806100260d2c26d9337008e0ab487c828f02ee02fc098825f13ea279c4c289a9138227ac382837701fe0b7410787e9268a07dc80b849b228902fe0bb82ad054e035c1478a6d13de27544cb89b70e0a0b74184820f16dd01ee06b834d06aa0d14009800f000e000c0f4807b017e4ac434481110aca17bc2f6810b06960a9c2da84db019601942b980ef21f204140818cc100de50340c8817705b6097c10942db93ea27c44f48705151e27aa12fd2c90309064600380cb2592236446488d11186231c1bb825b2101044600783b70231042e00980d706aa02fc95885bf042e1a2403d834d001e166400381830aca17bc2f6834b2592136c27c8cb9021603bc082822719821b941fb8655054a032c088819104372364264813083234b240bb8191042729b45348a4902ca28ca0c8c177030604c4590818513ea27c44f481658e0a2a3a088c0070196059205fc07b069a003c05f86e5044e4a2205fc07b069a0d140078007017e0a9c0888337221e17fc03241118b32035c1568655000e0a9c065834d0026003c0c185650ae60d2c27c813b0b7234cc0e040bf8c6201ec1a6835503d2035c009800f0b32001c05f82a50cfe032c94490f9066e040c2b2857306964cdc26d811102cb22cc4ab896d0c460762088c0d711620a3c0b3807914da23644f78a03132e034c34a817705ae0c046f74079800e032c2b98047266e166433f85bb01fa334c00a8079005903f602393370b3219fc2dd85f900be0054088802c81a729b42d18a6a817f035c2dd863100f60d341aa81e90b32194c32a80d302ca006c0c882ff02ce035c1478213043603f434a8a6b1442293442884310efa02fa10dc4e109d6286a109d2c914da2b1c75440fd81fa12344e740fd851e10cc07e419181ae0a3c4598967129e25d44b98acd0866086c27780fc82cb004c00784f9069615941db40d38b32035c32a834d06aa07a4009800f0ac60d2c2c684db09f20b6c27280d31166253c4a9895f1106086c3bd40d3803616ec44d407b869a0d540f480d70026003c2cc800302ca084c15281910ac60d2c03d81190dca19542c684f900360b6c01e8e0880f7064410982a502ca004c007807b0bda158c1a583e309f20d3437284db06aa07a406b828f01a626044ee88f312a6277c4e889db05c6168c12f40d381ae16ec1a686e506aa07a4147818315663034597801500c2334c96180a501de0f9c069874324b62a0c4898911122a18d439d43e791ba22dc2e688e087c70d34372835503d2035c00d85bf25620f8c16dc061272501ee009800f0322158c1a58213054a05941a6835503d2035c1a285990006194c32a826509f205ac0b6801b00f6018401e842104db384c7028e0d033a385a0c8c213054a05941a6835503d2035c14783450026003c2cc80032592064488783e70c62194c32a85ff069605b42c684f9003616fc95884e508b61adc1ec85f907ee017c02082db0386013451e826d1465116e06b85bf24c90f9e007834d0322443c10982a502ca0d540f480d7051e004c2cc86e50232)) (q (ReplayFast.packedGroup 6 0x1d5c92980ff13de29bc52b89d50c72248a07fc25f13d603fc4f3417f9212097c47a416789fe13ec1b885030006078c19e85e301d6006c04d85ef00dd042e00980550696038427d800f024e013413282cd02160bf40b1c0cd04a5049e17d82268217330400980550696038427f84fb06e20fdc166804d259203bc001826500860bf410c812704a618c4550404d802601541a580e109fe13ec1b885030306003c05d815d00a2055c1418cc10b320cdc3418d4b0c96042c17c86df05de1b8435683f7009a16cc2fa404da592000c021817f0036013414f88611031042e0098055069613fc27d837100a209540a88bff067a042c36e85e70c3a1ab2085c15109fe140c37286a30372042a0a8c003045a088c037410b830607049648bff07bd03860c1800f0176057402881570506330487c80ef002601541a584db01c2042c0a88337034e09545ff8d4b0e3e058c536890914e629244cb81671465069e2cc86df0a85054608580e10c6216640c1800f01760574028815705064b2487c801300aa0d2c26d815f0816095401982d30dbe0414329865109fa13e40a881bf037a167c63d85b91a6605fc09382190bde14ec07e82a310950546009805501c2166400780bb02ba01440c18157050619fc0af82550dbe19442c6834b09f213f466092c9003616fc0f98a1502a225b2085c0e10b32003c05d815d00a2057c12a82f905e2194a070c05101c2042c2fa81758b322adc117840b0d8d042e0c1800f017605740288157050603841878337002601541a584db021629b44f7890914e629244cb8705052e05d4186854d05c6497c4378875252e4d14349820d0b3e069c932410b8176003c070805102ba042c0af81a78b32102c12a81918dc21b1a085c00f01c20cdc2cc8183017605740288157050619fc66092c921f203bc00980550696000c0b183f707f62ffc551803d08160954954805f05a632e40d3810a82c74b240c185990cfe04c418784db0006010c0b189f513d627e447a898513d2059e382854d085e2132070c25301c1058e77a82671e61042e2cc867f2592042c4f289a9130a0724843849b2105042e96485990cfe076207ec5990cfe060c53689f51376282c4cf81310392090c12d908681c3038405d8055001e060c028815702be004c1a585f900be03f428085b9037e2f1207ec0bb001e01540ae818300a2055c14185f900be057c02392c921f2004c1a580e509f216e40df80fd056103962cc867f0215038600780510176057402a85990306055c141867f01c2089c0af840b04aa0bf496490f900260d2c2f78163256207ac8f68acb0b7e039427c810a82c7003c02880bb02ba01542cc818302ae0a0c33f80e1044e057c205825505fa000c2f7806f15ae330496490f900260d2c40181e3068207cc21a816302ce132400d84f9032209120b3c50106de3f420afc0030402338a070c26505f609543728201154902ee00980550696003c070857302be02ec056415f801e03842b9832700a2001c0c180f30195056e2948b9881c7254c6068ab281c316640c180e11ac21a0a070c00f002601541a5805100f602b45b2816e815b4b242cc80070196359c28184fd01be0dc45678ad30b7e195459a896d12a6257c4b38377084a406203dc18327cd0156028800f0b32001c0c180030b02158c2ac85650bfe4b241ec84750d8a0c6417782d102064ad40af815b041a0a0c3418055061e1abc32586dd086e10142fa8bc1046a2adc582803d03861dbc0bf40558bea000c11a8ab7007a060c78880551e9d0146009800f03060d141aa805100f602b428080e0815b01ec0288355068a004c0078183015a059c07180e082cf035c15985bf166902b603d805106aa0d14009800f030602b4070c3ef069502b6159896d0552255c06b89750cc20384123407b80a20d341a28013001e443c2ff834b01c205aa028c0d700a2003c1a28007069a443c2ff8065054e02b400d807b054a0cec05fc5bf10c227744a989c7138a28b42d38e85058a399a056c07b00a2003c1a2834d221e17fc0b680130b32085c05681190d9a149c1dc88b516a102b6028834d001e0d14003910f0bfe01941528013069613e494480d700f60cec15384db02da0d541969337015a1adc1a48257077602fc00a805f0102079c8048ab9138a26040e489a6817f0a3c1a683550776005402f808103ce0fe4570852f201206ac4638953129e23b416e8ac281730b7c56140ad801e0d14028834d221e17fc03d800700ca0a9c06b82a500260d2c27c9289042e0cec2e485990d96149c4348ae1017206ac05640b99166254c4b4827f12ed02b627c80d702ce277445f89df13a22af4479405180f6004c00780ad00a21b74066811909f215941a5405184a602b405f80ef00f6035c1aa83450026003c0c182b9043e0d2c27c80b904ae01444c081372012040c4e281c9134e0814105405180f60c6c00980bf015a003c06b82b9043e0d2c05c825701de0dd419b8105076a179c2f684db1a46059c4ba896d12e2258c0288966876b00dc5c143758636004c03d80bf015a003c06b82b9043e0d2c05c82570306000c01e8375040b055c102437586aa0d140c1820b1a920ed4096431b802602fc056800f01ae0ae410f834b017213e4077834d02760f8409bc9dd117e26044e888f305c604da12bc4f901ae060c65c8373075e) (q (ReplayFast.packedGroup 6 0x19406f842100c22b3c96b803d0b7e1b143ac8b350bda17a407140a9805a003c0548319175902a61298387001e0144344807b00f200b40098055069602a428280fd01be2b3c05f40a980f200b400980550696003c2cc800709fa1244065836f172222d43664079805a004c02a834b00a2003c2cc8007000611c40848b15090a11dc27d868900f6032c0328b911b5e0d0c19185f7061e1b1c94486e5156e176c3678043275206e47458f071e6219047ad4077884a32dc8b8406983064aa40e082330b7101360dc825303822184137403b8b32003c0168b9100aa36bc366816900260d2c2cd80072626106c955402d8306003c0348337064e014402681570506011c03b82f704aa08ac116820d044e2adc01d810301de004c02a834b00f2140c27f84fb0c961c4c08585bd019e00b421d807d0e3a093c13c40798306003c0348337064e0144026815705061b24023807705ee0954115822d041a089c01d8ab7020643e407785bb27062f14389810b005a033c21d807d0e3a09e403c8a1513de034c5c78e74809b003c034822700ee00ec7ba8337064e013400980550696014400381830ae634ec0798d6880d301dc0098055069601440078599000e02a403484ff09f24e0c32a80ab0d1201ec06583090ae60c3a055c01300aa0d2c03484f909fe014403b80a92706003c0ab933702fd01a6007804d070e02a40098055069602ac27d80bb02ce01a4030805101fe01ec03b90f90b32030c13285ed01c24e0c32940e1802e2b2c93c83e700f221844ea40c382ea17da05dc051001e001c0c1815901c2032a055c387015201dc026801300aa0d2c028800f0b32001c0c18505015605640ab80cb04a210ac1428f750a4a1bbc34c8cdb0bbe1e92055c05100ee02a49c1801300aa0d2c2828387009a003c2cc818302ce05740308283002e2b2c0558683022a1a6443088bf0496254a055c07700a202a4026800f070e059c03080171596004c02a834b0a0a02ac35685bd0bda05d2055c07700a202a4026800f070e059c03080171596060c0ae8283008e4e0c00980550696141407785990d46195c016826505f22c1412a843f041a01f4397873124b6030c0558b2f150623b2055c8bf13a223cc41f8952815301dc0289383002601541a58501070e140c03b90f9001e04c427e85990a0619542808371030605640ab80df04a22b3c2df8b35025a254a03bc04d21f2004c02a834b001e166405d8157033610ac29280770a06140427e80df159e2b4c2df8655166a25a44b689530d6a25c203bc0030156001c02a800f0176055c009804d033610ac2928123059a0564052834b09b601442cd818301960a1432d868902e202a427f84fb0d3a1a643258077028e11bc00b84e502161c1c43089d5138e27444ec888d087e056a0cdc00f017605640098055069601440038183070e35a427f80e18d120a1205dc0ab21f203bc0098055069601442cc80bb070e4c4c1cc850109fe247c0c2865501c204dc1848643094a3f420c2c599030902ee055801300aa0d2c02885990176140427f84f902fe061692a825282ff060c028800f02ce057414190f90b32195407240bb8306014400780ab02ce057414186c901560134007816700c2004c02a834b00a201ec05d84fb000600f40c1817f19123b8a0bfc8f5130a279c4f6888f087e14d43224167809a01540098007000610ac2928d068177003c05d805100f60c3c0b380ab000600f400b8e168177059c00980550696141400780510156013400183270ae6334c01e8017022217b405d85b904aa07cc7004167a1f2004c02a834b0a0604c607e80ff80a216640c1929d0de60a0c33f40fd802601541a584fd0b32140c569865500a2003c0c1807b01c204c4123817f033503862cc8655042502ae02690f9002601541a58051001e16640c183370206089c093832704aa083405585030a0213f4126838706e2195437285c901c20a0c0b78cd30cfe011c03480fd0bda2b840b3817f048e27bc50d8a6b1a46168407f417f886e0efc3214167802601541a5850109fa142a070c15708561f5409d40ab801e0cdc081810501c2004c02a834b015613e427f800f066e0c9c028812704aa08340818105009a43e407785990306055c0308069050619fc99b85ed01fa22c4085817f02ce23620bfc2a302fe06144cb8a03136e0b5c18081c908fd05fe4f7898513ca26a44f989f1111e27b416b83030a7e14a4220885682cf166433f88c3118e096c0ec410b82f2042a055c00f066e0c9c028812704aa089c0818105009a004c02a834b01c2055c03080170176141432580aa8177060c27d85ed0b72070405d40ab802601541a58505027634cc2f68183001e0c9c028828300c2011c12a820d002601541a580bb0382167c08a86a30dca17245ba80ab269203fc085c17710ed02ae53588dd015606a207fc7070c0e4d2441a888d03b62242070c051001e001c2b98b2300f6032a05dc06100d208da026c051001e02ec0ae804d02be0952026c04d002601541a580e109fe13ec1b8800f017605740288cc100060d3c09382650216059c1fb81eb007e017c2fc834f00a202ec00980550696038427f850302163304007815d009a049c132816703d634cc954800309f60dc41fb803f00be4e0c169818302ae0a0c02392c921f203bc95881150436166432b817f0252) (ReplayFast.packedGroup 6 0x21e4056c08700aa005c007855f0b32060c11380ad09e20d2c07f865301ae2e6c36392c30ce2022c35881bd16f503fe11380fe81fb13c407e40ff801e13c42cc81351736124c36585fb06dd02b600b800f0b32060c32b928917360d3c1a686c7037a02b2043c055002e0134007855f0b32000c043803f007a03fc08c81210cae045411785df089a07a47c1834b069a13d456585be822b0394106822b02290486007859909e20d2c1f8844d16e22f0c329846501ae1b1456586710b7a1ac208cc003010e00f401f8055009a003c2af8ab705f217840f4820d0456088c08a80c1088617e208ac5bd002e060c59788b312ae25cc4af888309da0a5421e87a281ff000c043803d007e015407f86cf0c9617840a18ac881ff003c2af80ff01520424278870902862ee2084c599021103fe007855f0b3224b436386cb258603fc1a5872909ea0426328825281ff0fcc2218151177103f62328d4f06ae122a03cc5bd00f219c48f740e5802e060c07285b901c603ce0e082b881cb060c06b84f503f61aca071c017030601a42df806681570d2c22181ad00de4e4405540e1830638c471b8e35165e0b144ad40d3801e1b7406693ab0bca13c46c140ad968602fa043c055010d02ae06b80170d6602ac55b8acb0b7902ae00b8861130102a600784f50abe094c325864d1a964b4c3388b11099d021e00b8dfe80e3099c134807080f7060c00b85b90382255c4af88b311062b344b987f11cea3a5441c826725ca32a203cc183002e16e40e08079159a384203cc5b9002e0142037c183002e16e40e085e32722179c37081e71a02019e59783e680ab003c2af836109e60d2c228844b015a015444985f880ab003c1b0855f09e60d2c22885f9001e157c279834b015a07ac02a806f02ae056405e80ab0306082c15082250b0e019a037c0e1015202b4007855f09e60d2c22880ab00f2015405e800306c2112c1ea804d0b3201ec88786cb0d9a4b0c023806f11264dfc37280f50caa2a5431d82ab0582121c54e80d280f7157c279834b089611441b0818300060d0c1a7834d02da01ec03792a91126021c0f5806681c302b4067c135024e04ea054c0ad015601e4007855f09e60d2c225859901521adc32980cb06e63b92065c465024102b600780030abe13cc1a5844b08a200fc05685e3076e000c007855f09e60d2c2258041015a11442f185c9015622c402a80bd021610b41b083270d6e032c0b68047019e038c1618a7d11ba29340708a3a81c7042c4528877113a2264070c4ef0a820b22069c0d3058622741e1889881a729341e18a3a819f22841618a7681970c9c0c18157018b09442fc40bb842a088444440ad8006003c2af84f30696112c020803f05ee11441b080ba81570154001800f06c2157c279834b08960f5422880ab007e010417b80ad017707a411185f8815b035c007855f0b324e440f1934f16860c640ac84c71b9902ae06b800f0abe13cc1a5844b08a202ac9c886b307660ea471c40ab801e0d842af84f3069611442fa80d7001e000c1b0855f09e60d2c22583d50ce21ac41d9826c8153003c2af84f3069611441b085f480f3003c02a80bd00060d842af84f30696112c1ea84510b32060c03c80d70c96178c9c180410286093417486c70ce209b403dc4f30696161c1d981be80f3003c2af84f30696112c22880792722094a03cc079001e157c279834b08960d84001807b00820e8c5dc815102d901ee03c800f00060d842af84f30696112c1ea84510b3217d4193825300f619446a790b71f3d01ee0f5800f0abe13cc1a5836108a217d4129936f0b32001c32786b708e6061436d82ad07420e7c033407980aa055c0ac800f06c2157c279834b08a2060c0a18dde80ab003c2af805506c20d1c0af816e80cf060c5978395129d019654e8e1280ab003c2af84f30696112c22883610006015426b84d307420e7c032806f0cde0c8c07785230bea019c35c82cd0206102c2f1803f01ae07a403c83ad00f60874709407b947a23fc1638a3e80f3035c458818303820abc59a827d12cd019e007855f09a64b4c2918183038201342cc800700061b2c0918afb024e0954073846905710196007855f0b3205a42b98b9319e90156007855f00a90136007855f03060314144804d00ab13cc3e4834a809b003c2bf80c503060a2433c8337063e0a0c15482a50abe0a9c2c38119069a19d407783291bea001c00185bf00260d2c01684d10cee148c969803b0676121c0f4804d00860154223805105c901560748003008616fc0288967181e09f2028c18306410136001844f007a0ff201dcb710a361b92016c4130709004e2df859909e219540a4400f8306003c009805100aa0d2c01d850309fe00b418f82850d3a1a64026402d80f200b402a800f0b32001c03380cb172236bc05584211b9900ee00780510d1201ec03c801300aa0d2c003806504a602a428084f91ace00ec0724065801e0144344807b00f200b400980550696166400380ad00ca1b7c887824d0caa13f403380cb08422e446e640658b32001c328865309fa09341a180648153003c028868900f600b40098055069602a4056c0ad01572e445b2816a815301e40168055001e166405480ab0d8e1b2c96184210a4d02ae0548253001e0144344807b005a004c02a834b0b3616640038003063236bc5cd93c702da))))) (q (q (q (ReplayFast.packedGroup 6 0x1540018525020a34ec25d8cd300e207142fb8ab70e36010a02ac05f008a003c2af859900060184077805508920d2c27884f509ee025406780bd01321c3c13a81430caa218409b40cf801e157c022805f00aa112404a834b00c20cdc01b8cd316ba12ec69d40bd801e157c022805f00aa112404a808d017a0d2c27b858709ea13c40308599000e000c683812309760bbc205842b055a1a2c32a86e4817b003c2af804500be01542248095069601841b08d250306000c6a58cd30be612ec21585ed07ae1a2c01c90091ff240c49ea81f91ec902a650b8a5d0dc6274452f85a1084502561a584f7012901560308045001e157c02a8d4b064e02a4074834a815b087451740a9808a017c03080551a960c9c041800f000e000c2af82271a0e02f405285990d9603bc2c484db09e213d42798371021217e41de92d9046a161c20581bb051e4ac42e4813302ee03643a192e924b61f6404d80390396045409588fb105a23fa04dc109015a026c37181291209026e8048cad03ba23cc48a89130c6e1b5202ac00307b20184022800f0abe026c1328055089e00dc1a580c1021a13cc1b8405580be026c2b980a5008a0c9c041800f10821ae403080ef009a157c0548455077a08d455b834b0182161c008836d00aa136c27a84bd034a06ec156828f02064ac42e48ae1019e22ec46f88c5116e22fc10787051a460172067c5990caa000c1ec817701b21d0c97287d910a6033c08a90190492271c41689ca819f033c1349024819f47147e391590e66171428f91f28153026c02f8045064e020c2fc409b808a017c2cc86cd0632020c2fe4095812e025411885868107060c130406180be003c2af859902da4b0c18c86cc80bf0114007855f0006018402f80a90b1213cc23580e701061adc1ec809b0e3617e204dc00f0152026c27b84f31a66020c27a84f10b32033c2df80f300d219541a681199b1e1b9208aca2f148e296c0b28a5e819f0114030800301ce020c35b83d90d72003c05484f709e6026c699855f0b1211ac27a84db03060704067897512ce22cc4ad896312e21c140bb83c3151e45741629136819f003c05484f709e6026c6998b348107003c05484f10b3213d432884f709e6026c6998253010601a40a64083801e02a4278859909ea1944129808309ee13cc04d8d330abe039c193858908d6136c022805f009a060c1a6828f057207042cf80cf014a055c94482d1088a402480c824905c1033e00780a9008a157c07383271636018437794008107003c05484f109ea011404d808309ee13cc69980e7064e01340c18109019e09540f482b91b1e0702067c00f015213dc27a84f1013604242798d33069a01a4009409b801e157c05484f70b12011402f804d01364e3c55681eb045a161c1a68d8f06bd026e00780a909e2166427a809b0ca2157c07384f30b1211ac02280610006045412980cf05fa402436183d9021a17a41468993133e19644c04115801e02a427884f50136157c279858908d613dc26d804d030604540849019023222dc4c289a1133e23bc4c082950c6a3fe413487108233003c05484f109e6157c2c4846b01ce0c9c27a809b09ee4024022805f00c2000c14685e50bd208d421a810d04aa161c0dd83d90d861bbc2cc86510a3e3bb477886871de502b60568980822b089c09c409b801e157c05484f30b1211ac04d901881ff0be4556409b8136003c05484f509e2061407f4103918605dc16d40ff81360114030800301ce1adc1ec86b9001e157c0548327163613cc2c4846b09ee13d4278805f009a033c34d82651722029425e85f9086a06e4570859f020609a44fa88c3138227b431b88368137011400780a909e6157c2c4846b00c2000c07386b707b21ae41938b1b09ee136c02f804d06aa0d3404d8aad0b0e0ab40678ae104ca40645c8869b014a12f480488c701aa1d0c92d80ff04d2040e7f9904b0a26414a07fc8f50fee2792073c04500c2017c2fe40ad916e268413f899281530114007855f0696114c22780890621021e0c181c106de166490b814880ab001c00182550816049c0914045801e015402280bd0296003c27b801901cd01c66a5800f0abe16645c88daf0d8d011602a800f0abe1664043804505e602b403880d709ea02a4325834b125a1b1c19392c301160952056c2f32512094c327822680e3011404382f3060e011404382f3067e01541b88017008a021c179800f0abe001c00180710cee2c6c969834b027205ac0b68da5052210542f784570e12346a038c055001e157c0388b110dde133a038c05506e2005c02280f3015a01c474640f3a7b64fb2038c087008a0bcc02a804d049a060c00b81c109b616241aa828f25622cd4459895712ea2b340388e74815b058c022407b83063b1476482691db101160438055002e0134007855f0b32060c05682fb01fe0cdc1938103019e4b4c08586550dca1724022834b1b1e070415c82550c262cd403d4045802e011407982b90b720a4a085c4f50ce22c4436d4103810e02b417d8055001e157c0608103007503ce0c1861f0c3603cc12a4103801e021c07f855f015a030419b832702060bec02a804d0dba192409d80ef05f6005c085818300060464020844d15a222c40e082b904aa083408a4119802e042c0c18ab703d222c42dc820d04560456597895712a601744ad40ff810e) (ReplayFast.packedGroup 6 0xd2c265881680bf013401f8051011e003c02f85b909ea02ee1a580718ab62e2202fc04d007e0144007808f156e019c1a584f50b7e06ec27881090b32195401c80351b1e0e8c1d285ed00be273c49289cb13be153c07d405f86de2b6a028c04d007e00e4188403f806a000c03881f100d6003c02884f309ee005c2c0858908d613d402f85bf017602f4043803f00aa388a05ece8503f2389a05dc00f00a213dc279801700be13d42df8035000601c40f8806b030639d470e8055010e00fe007805109e613d427b801700be16fc2c4804d0b32000c55b822f256217b42ef86c50d8e3e2401f408785fe2b32038c00f00a213cc27b801709ea00d4001805f017602f4038808705fe17c403680aa817b003c02884f709e6005c02f84f50b7e16042c4846b1d3d02ee007805109e613d427b801700be16fc01a8003080201b40558155010e389a055c5990306094444386f701272adc2fa4087935a26ec2d3895080e3259c4a885f11599017e27984f5030607045658d8f0b720d3455a4051809a075c01a800f092a16640c1800300a21b3c55b82f900be01f404381f10446094419281e918a20c5c36e840106c2156c3668b110b7a16e428387ad034a1a1404987cf015602448948071228d02ae8d5807122d1024e0c1876d0122446403890fe812317140e84087801e17e42fb8cdb06c20e5c648844305b24e440f4407f937222244d880bb0c1a2f5403f4071849218f4990405f80a22adc01a800f0306000c02f822b037e0d14149836100e1017e02882f9156e013401a81830006017c03e82510bf217dc022839708862b0203ec06d0852235a02fc05f00a22adc0078599068a1bdc1d185f70bea1b742f08317063a0d842ad86b30d9a19f400c8b11099e1194127405f80a20be455b803503061e8444189730442017c11181e90b921b742f0896308720b0c41a804704a2473c2bd831724f209e202fc9730882088401a891b12a2012403e872d250234c402f86b90d6e256c4b8854501ee501202fc6ff12f10146026800300ce0d2c028844d177a00fc17b861103d10146033834b009a00d40c1800300a20e8c02f844300e301b406240618b321b1408786c680bf00d4001804d00ce014401f82f703d2088c115835507460d2c0078007030617e42fb8cdb0822024c142805da7e6135a028c7090bc5013601a85990306000c0f5804d0bbe1784033805d00a20d2c0d6806d0bf2221c128405180ba01340f585e100be177c00784f109ea042400784f7002e13d4028405d955a0184178805c80bf003c279805e80df11ac1fc4067801e16642a98b2480c307ac02685e10b3208b42278abb10120d2a028c33b00a1017e0078599089616145ad4051830616e40e0805107cd01760f5804d0bbe003c0c184f109ea13dc27980cd0b7201740e0806680bb06e400b834d155901360f580350b32000c0268ab7045e2a4455d87e706860d3417886c70bde017496c85ed00e501762cc86c70d962024001805d0bda0f5202ec035000601ac003811b001e060c2938d4f019a2d0c02e82850c22183c1a5835f09ee13cc43280be80bb12d4263834b102e114430d801700d20382026c1eb001e224c026855b0bf101560aa8937113a01244d9404d83d6178c07f800f009a0d2c27a84f709e601ba026c1eb2722178c17c81e71a0208ac1068347006a224c00180ff00d617240eb842d0b1201349e3813900aa017c0308071010e017443f88a3111a05cc18287070179017601a81550b92003c0bc805d060a012447889a7137226cc16f829906c21d7c2d289ac80bb00d40078945124a24dc38383610156017491b8928810f02440bc8087128a24844928707060602f614c82d524ae1822048c87f01e221ea043c0f1152d01c64958891009226aa030c347278e386c6808e211c3e38ac1628ab080bf246c441895112c625cc4a9895b11da012416a80f10a7233c202ac00f00320d842fc404d83d6178c17c81e706aa224c0618045806a001c00186b90d6e049201ac061008a003c2af805f006a025422983850b124b6402a804d0a464dbc267404da5b217742fc403580be0154022800f0abe000c05e834b089e00d40218105284605b201ac061008a003c02f8071008a00d4030800f0abe02f41a58453070a024402a804d0b32148c26884cf02b2021c35b82f90cfa035c12a4087801e02f42af80450696114c02a8523011e11542278d4b0bc6042c54685b9010d02f6030805500be0114026800f0abe1664001858909b613c427a84f709e60dc405e80ef0a46041406c80a502b2020c06780430e1e08b42c3835901ce09940e585f901d21724958859f0206035446f88bf0cb22352081c74325ca496c429812b11e6244c5d4890481d3072c09980d50e86496c3ec812b11f623fc416890481cf011402f808300c217f2067c599001e013402f806109ea015405e852301b2011401c80ce81b3157ca0085730cf9033e02a80bd020a003c27b84f109e60dc40308cc10b120fdc06682530b9203bc27a84db014a033c38d813301aa026e3a192e924b6026a067c04500be02f40ac808300c217e205ec00f00c2017c02280718bba4b0c2fe406180be01544278045001e157c2cc800308920d2c04a80611bc217740b692c3096e0d0c3639289116a0bac0214061801e157c022805f089202541b08d250696)) (q (ReplayFast.packedGroup 6 0x7403780bf09e6030c27a808b0b121454235803d012e010c2fb83bd0bfa13c426d85990306026c12a81bf05de363c065c6c5079e0fda04dc039069a0a3c0dd82d1256203bc2e485db0266026c06d403d89e613d42c48599000e060c001803d002e01a40e082a71b1e031c33e83ff015102fe001834b018a02fc03fc18300fd031620a823d00f9030e00e8013006a003c0c1800309ee0acc026922900fa01bc3c485f700ff0c5c58c406f801e156c06c80cb018901360098039006a003c2ae86f70dde01fc1a5401d801e013402884f309ee13d42cc86cd0d8e001c00180350236017c00980390186022c03780b9018e02a4071801d0a4d038e01a800f0b32001c0018677079e00fa05cc183054e1e140df8343023101be00784f309ee13d42c480130072000c61f84b501d2216429382a70bfa10841e792a90086025400b40518b321b3402f8013006a003c0c1834b01fa0d0c1a7834d01fe0e3c0df401d800e166400e80030b1212cc25a84b700a202a4037871b1b6600f2054c0030086060c14482531dc6322440389c080a316240c1842b0bfa17d468c91cf02320d02026c007006a017c00981a50072003c24a81830dee1bbc3c2807f0696136c27884f509ee13cc1b880c704a6022c071804d0b7203940e08075017210042f9805102062b840e6900880a30d341298371000e000c08d879d084204342f386e500a202a205cc1830026003c02f803500721bdc377807f069613d4279804d0b72070427b800709e2022c129878501ca031c071837109b6000c08d8599280217e433b847304161adc69985e501520434028c0b9043a0b2c7f7892511e603c44e2404d801e017c01a803900261bdc377807f069613c427a84f3000e1e1427b80c704a6022c0718003023612540c185ed0bde5004039867700a2040c049804c82073db47b98f5f1ee22c9c7ae4051800601cc27984f106e206ec6c7809907ee0142071c6ef0dee017c0098039001e1664003818304aa06fc17e85b90d6e17b423994008117094c1aa82310466038a03fc003085a03fc1a783550c32022c1128231168617e401e83610886179c372807f1d820e5402440ff8b121e140038183000603ec15980c701ce2c4426b40fb83060a740df401384a6004a076c7030e0a2a12073c36109e6023c1a5806d08a2377a070c04701de037601780cf9266290c02ccafd0dfd004e01c8035001e060c009836109e601642c1853d0aa61574033805f01b201c42fe86e5062e08a435485db04aa0b4410581a1051e03bc023802f019e272a017c02f01ba054c3b287670fca21cc3758a55081229e2017c937128214ac20483c3005e1f8206ec17306620c4c1858a55150e29e44fc842f05920aa427788e4819f24cc4c78a4312c605cc16e831311710166007801309e60d8401c80350306000c1a5808f085a112c6ba84510f92179c2fa85f90dee34648e786e5050a4d3c02c82cb1266263c4f48a3d147628fc4b1817306160b742e6882a80b324944c0888d13b6273c4e5804b00b100ee31c8ad4802700d400780cf00260d3c01d80dd0c2608d4372801900ce0d2c23584f710c2029a06ec03b019e00d40078071069611ac27b8b85014d00ee0098355068e033c01a80070b06162406a93f301c1004e007801309ee00ec1a1834d01b20d2c07680d58032016c04482108077003c00984f70076095437b80dd0696156c06a40dd8dee03f418b80bf8bee111c2fe403b819e004c073800f09ee2c4401a8599000e000c1a280d701ba03a407d834b099e02fc249803b08ca0dbc36583f11a2a0b4205fd2d305a202fa07ec0390b321b1c37286110bea110c2f340fb8b7e02940c1855b0aba17f459a820b12ae246c4ba8979008e0c3432f82be81cf003c27b8b110b32039c1a280d701d2135c26a855300ce031457191cd16e62e2c9c240e98b322cf2062c035001e001c00185530189039e00780e104aa156c2ae80d580be032e18b85fc8027032c06780d504aa003c01a80d9000e031c00980e1801e1664588834b09ae2dec377882481b3019c177805e80c30bec03040d581ae0ae2065c0cf001e1bdc065801b0bea17dc5a280e481971bdc1a28343019e003c2cc80cb0cfa209427a861526fa0d2c372806681970d14007934f0195033e00787bd003614440a640cb80360532062c32f00bd030e06580fd0e5102f60c1836f1ff2406432180b90fbe092449489e7244634d42a28afe814f001c0638925138222fc0538fd08173094c4e589e903ee28f203fd3d5017201fa024c91d0092221205cc9ad137616844dc40aba39a17a2009c4f704a613d42c3801281270314491408f89e6114c1a5405f801e16642a993e080a3000c021807300aa3b2476b8ec71daa3264761403f89ea13dc33e80c7280100e6007803f00720d842798453069615740498066809b24a44f5804f135100e6026803f007208b4007836f00a2023c02f80bd015606e400d834d055a07a405c833b176d02e600380350156014400d805f03720a9c063803f055a0a3c0268039011e02f40eb800f092a16640c1865501860d2c26d80b912462cf4062cc89204e40847e78b271fed02e656289e91186270429c80b881871664003855b0aba2b8c1c2867d15bd02ae026803f00a2023c040800f09ee0d2c2ad806701562adc2fc40bd801e035c27a8da90372) (q (ReplayFast.packedGroup 6 0xbc9ed824c805f11ac0178587055a06e2017c18300060704017807324ba021c75d8183038201440ef8e84805f060c0e083bd006e021c7cb81df1f8500b627985810b1211ac27b84f50306000c036801701e6070400e8055006e38a40ef8e1e803b473c1264019802600e401a8003003a00b400c802f00764eac01e845500b61144020836f00ca24744c8804b110900f6017802d008e003c1a5805f02c2060c01f403b805e00640168047003a004c01a800f0306000c22686ed06961d442ae806700be35f438d926500760ef401f8054807738541d886490b7d00be00780bb003200b4023801d002600e401a800f0b32060c001858301a600bc9b785f5239e346437b820b04220a1401d844b008200f45bf83a107660adc993813b1ac6050c168865508ca0e5407a403d8032160c009936f0076112c01c8003005a011c2fa86f7042201041ea80d304d900ee0c180190b064dbc0168047006a00bc8e785f50dee0a1400e800f000e0e1406a805c803300740098039001e0d842ad834b01a6110c1b784470b7a112400c80510032000c020836f00c900b600e80130072003c001802d06c2156c1a580d30892111c2218041003216f41b78415007900b60098035001e060c001802d007611341a586ed0aba017c03781610ea235f418b940d045201f4105403b805a007401a800f000601c49b785f506961bdc225844f01aa16f403e8063010e389a016c01d002600e401a800f00064eac01d815f00fa0124038936f0bea0d2c047842d005a0224042836f0b7a133c026806300d21adc0228061131e24cc51b89ff01ee2a52034c013001e166499486ca80c7035c6d44061802600e401a8599000e1c2c365847301ae193c45884e500c2173c79c4061923a26444c5899b133e05cc2a784eb059101361b7801300724eac35c804d043a3ce2028c89b129d01362de836f1136258a024c003006a00ec039820900fa057c00784550bde0d2c29e855300be0364168825501de035c06e403b803a003c0c1803b0696017c0388161007f0c5c487403b802600e49d58003030600fc9b785f50bf21bdc8e78083050a0104763803b00f6261201fc00300b6114422a861506de010401ecec7006e00ee0ef8ed4806f060c4a78b371c4d00be2fc845500a900760d2800f003a00bc200855b0696112422384430bee07c41b0803900060104007849503062c441b78ee70f9e3fe2017c01d002600d400780030bfa17d411280eb00760d2c29e855300be03640378d7d00fe0c5c168825524ca011c03e80ef037600bc0808037019d00ee2fa85fd0306000c0628741239e0d0200ec035001e001c0c180030aba1bdc37787d70696007411285f30416098c6ba802d0566031c26b401d801e15741a58183003a17e450f845108aa0a4c1a0401d806a003c2ae834b03ea004c01c80d30dde1f5c0018449088601041ca898512fa012403d40138026003c0c1801d0076018401f804d09ea00f461f80e90dca0ca41538d8f037d0136026803b002600d405f8050809b00fc01d8013001e156c03884cb0bfa03ac42c80e8807f007401d8061002600d40078183007e013402880bf0a7a156c2a9806700e217f43728233062e082c30785db037e0384168406186860182026c00f09e613dc01d8013030600f43728d8f038201342fa81b9002e07842fb404d8026003c01e86e51b1e172427984f709e2136c01f803b006a125411985db01720dc400380c7009a24a44fa89e713f227b44f485510e0a365a026c183012500f601d801d0b321b147c486c6807700740098039006a003c24a80070306000c2ae86f70dde1f5c01f803b06aa0d3415982ad01fe031c1a580e709e211ac944804525a64024053940109aa17b42f984270b721794570810315522aca01dc00f0dde00fc01e80130fae1bdc2ae801d007200d42cc8007009a13c427b84f3018e01a4129808b037209542dc8d8f05a60bec2f685ef0d9603b4a00852300c600ec81290151fe2416c4918d7e807700ec56a863313b9018e4c9893913da23544da830b041e03e2026c003069603ec30c834f044a08c417385f8807f035c9a7403d8dee007417682d10d72004c28a810f05761bbc3eb800f0aba00e401a84950b32001c0c18003007a0d5415980ff018e0d2c07384f108d611cc69180a7280213542f685910bca0fdc55980bd015900f6377800f0aba004c2cc80070816089411882330bf20d84034801709ee0d2c588844325960dbc5db8472803b004c01a800f0b32001c0c18003003a030c01e855d0dee1bbc361804d0fae047427884f509e6031c168847301160d34a008fa7037d00f600e8013006a003c03780bf09ea025c18b803d054e02a43c2403d812e003c01a803900260074061806f017e13cc2c4846b007a0c5c041806309ea022c2cc8007000600fc33b8d6305a20d349548d33021a026a04bc00f006a004c00e806f017e13d40618599000e000c2fe8097084e032c1a2834d054e0b44063867d1ac61352065c5fd012e108400780350072004c00e80c300de02fc279858908d600f427a808b255234cc086809b06d60c54054cc3f1115026e2cc8007018e19f405440978bfa003c01a803900260074061806f017e13cc2c4846b007a13d404585990306000c04b804301360d0c1a281bf1b1e1b94065409b8072000c009800f006a) (ReplayFast.packedGroup 6 0x404498a9058829307e401a413982723b9c0329028827304e4773414787d62d7428e80bb27ad050e0d585c3017904e609a9028826f077c070413587d630c45ae835d06dd02fe05f9170822b183c4498114817f46ec8a393151f6d02e605c80be8267121c94340a9a5e60dba028d11323c501067f281271fca01447f48133026a02a486490e321aa0104879810f21ea09242e291dd25da478412c8d8d053501062e28363015e43d41248e6b0b2a4bb42ec82591f0a068c5b58f070102007c10183f503c60102054cfe10b8a02a209acfe5007638c2099cfe502123faa098c1fd0361026e00c920301361eaa043c8210e2e021c0e9412fa776476c8fc412da45611dc8ff8372825747448f286ef032e065412c81f10d92343c2fe40fb86c603ea094c37109120cd2028cfe5024e0142001c0030e89049e00183d28247000c9e6412180064f4a08cc003279104560018b3a8217000c19c4105800647a2080c0031f7d03f60018d5481f7000c58740f980061d2207ac00310d5002e001800a81db1714377860f0d522c7420081f106f61e043e881d500960f32028c0511fbd02a67698fe68113000c2ce4055a6e2489c3ae877680a33fcc0448fe51fd2043c07a8fe91fca0224028810f01f603e402a81ab01520134076838b19463be2054c4a1218e171405440fb9fca3fa4044810f007603e40d58e691cb6171408a80ad102903e68628aa701f901460448fe501f2014408340f581f603d40d5804d1fc503d687680f5219d03ee87790f101f6434a028c62f21ca43a402890cc81f3000c6a98fe481133fcc7f28fe902160224082810f01f2385423b8119020217040719205163e3b4c8654101a1be434425081008233438487884a11bad041664580f99fde067472d408988b20d8c05780f9020a0ec470a8d2108ee04641348f05009a09240d28c9326c2022425090668233348477c41059cd2397458f82690f264744658810481f3322c1cd8e691cba03e402641158b8a20843cd8b1f1df1042e7f481091cca042c873810f21d2038c9028b1f2199043e0018d5282170ec46518efe821318bc083c00324cd04160cc819703e2069458e832d0dce1a143334103878a4c12080c2491765015686090e12196171402a40ff8f362c7a07ac26901ea038a07ed0cf163e43ba07dc2690b824d0a07cc1a526f903d6902933881e7128c078c3f52535037e9be812f0659022600d80df011103b62d78e5881d72084909924f243621148f281970cd20df40d293a481d30a049dd40e7a7521aa434287b281cb0d2c57583a1070901a6001806881c7170490940bb875e02ea070c5c325e9037627e84f9002d023631783ff07f6121c24187790f49005604681af0029036e7768ee31dbe339c77840d98aa6315206bc7df23aa2c1a06ac26701a737440cb40cf83be3cba065c4a50002479439c91d106fe100408340c780462e72031c3d1081a018a062c0230b1d030e00187e2817f121c314846c817b077c8f940bb87560d2a05cc2b50b521c5423e40af80064ae2056c38b194502a667e92ef0ac1029e24380cc813716d46fe407fa3a201fa04bc27123d63bec33540938832025c04981ed1c71025e20c85930b22026c1e8809707d23b9204bc419070a164404d83d10896025c93286f50989026e20c8385278213cc28e86c0812f10641c2844b0b260ffa04ad1271f3607e487d409388323942047c39b0031022e1f4886906e606042474089891e0dc2043c18b241102162508388810706ac199407f8b86493a03ec4a118ad01ee25180b280f3000c93d407185d249ca037c02500e501b60d9819e80d30d9c6464067a46a4f5c61884f9083e0d2a032c3eb0771018e20e834a80c30e646f8405f834632745f58347050d017634384a504d632cc95d405ba0a202847f8405584920e02026c2690099014613481ab009b485499c404b8576141c591404980064eda022c6530cae13ec980403f89f21cda01ec31f26b100ee9bb839d057a34941c240398c5633ca01bc701180100d62e18fd8805f16cc0a7402d8c4a48e200ec2a718a50066213838480271a5c312865105ea48fa007c2c50475001e6c387288007060c2cc800f092a004c00c858109e213d427b84f30caa0074200800303e2050c05781850be617c410582ad27b60a9433e8087084e161c75f8e751d2a48ec754400380261664007801909ea13c432886df0caa000c156824c8007001c0168019001e13dc2c0801d09ea166400984f10caa194401c80d309e6162423580030b22109c2fb83f7008a21e4021809500f100b600c800f007213d427985bf0b02166400984f10caa034c2c481432561001e007801909ea13cc2df801d002600e42c080d309ee162401a8007000600b4958823500d634ec33b802f01d2292a017c355068e003c00c84f503060ca461f8284805b003c00c84f50b32004c27886550ca213dc01a8007030617dc66d86f70d6e4fe426a80c7054a0a1200ec0130b32003c00c84f509e2194436f86550072160406984f7006a00b40178047003a00dc2c383bd0bf100de00e800f006a00e400c80130b02034c27a859909e2195432886df005a0ab411882550dee17f200ec00f0032004c27a859909e2195432886df005e011c00e402f801e00d401c80190026160406984f50b3213c432a86510dbe00b4279858909ee)))) (q (q (ReplayFast.packedGroup 6 0x2405c407f817e457a02bc151205201fc02b8ea680ff002471d807900fd0546747915b22d63c9c3e28e151a420f6c23b835122dd053e81586a1206d05367ae8f6318ba3db20a4cf711eda339c7ae40f183f21714162817b26d50386808900919ce043c80a4035895609c439f402b818600d47b580350056386202ac4a100aa0e42015c0e1006a008c078802a828f3dbc0798f5c81e33d94078814381fe3d82078c3631d9e3e541628087165a03c403c84a11f790446645812700fd03fe2e282c5010d038601a8f62805700d407780e101fe008c7b38f6100563dbc0ce81271ee503fe7d293191f21038601a80231ed102f609f8cc680af322c81c4035806a38fc02b8035004640b482180bd080603840fc85c5058a07541e4878107b647443e2936b209903de1b18107015e3484315915101c648140a840bd804600d402b902d20860d8c80781f90b8a4c5416281d50f0247449b58079236a322c8e34057806a02f40119043201e07e404880c70b8a07e42018056818f1dd43c380c72559038601a900e818f061c93640578e56015c07b91e2817b00d40778023018e3a4c01180e1201e40e42e28c8b0056413405e904e81c346948a58c8b005646f40a191be818f063c8c891391af6171404ac14f24a100d601a80c70a26024420192430046025409390168123100c0fc809081b709a48228fd518ba493466140c7804600d404a80cf018e4c54093904a819f008c80e40c78046403204ac0952056100c289900903f2356204ac18f22ba449c04a84030a260246048817d030e1f448e892ac810700ec71b407f8a261f1470a83db08ee16b423085c100aa3d1469091b880ab1fcc3cd87eb23a244740c48f8a8093170499a403580fe008c01a805506ca01240878079019e031c2e280830299031e06d80c71d15036e0638aef009a3a22063c0ef018d033e98c80ef1cf6031e01580c68093015428980490c561bbc80c900903f217141629309247a020c57b82590802427450385fc809302dc0679141227606ac0268049227d033e2e29315019d0156814812700aa402c2e29315010646da02ad16d01b644a201ac07f006a0d9405780bf020e3c2c64584cd0c560f6c23b80550b5a183c6ae40bf86ca02e60578079016e02e473e93151d4502e62898a9f028e12542e28463227e450407f87f2816f4c648934035a052041c087862b017e02dc124803508ee385473f93151d5d00d62898b3f08c2488401a40b79e4e44a474791731a4206748b7407f804603841b28079004602e4070902b021e03bc806815300fe4c548e28c99238501fe8bb807f016d03868c28149228502e60778023017205541b280af01c20444645887081c301e40704155a30a0526093814882a738f4015c363073a002c651802a829346b498a9168828f0e9c7c6411182223c2c64583f51c19044679e8d211d4903868ae93152331036e2e28082819f020c8d140c7a4d635ba060c39d194502e68a18e81191644da05bd1751f3244aa04cc365001500d68949147163e4522013c62716a9008e0118111004602640118027017243640328efe8047030401a80b7004e02840118dc907d63f92060c0b9004e00d40608f7507d640b2060c13521b102f60d580bc806b02e40638cc11eea14940608ed10172031c06d80cf0a4a33047ba80c106ce07e479b83e91ea200d43c091d10a1a01e47aa40db8a4a33047ba80c11e35033e2928cc11eea3cac060c0a10af102e606780db004e03840888f7507d6330420087d500460f040c781490182054c05c84a304ce37945e581470e7e151429481f9280a1da428b4153a11202548b18bcd262200d2060d07f224e128c13380d50182315a0a4c36701f1038606780db1eea0fac049902881b7033c06d806501c105061ae93d681c3033c09a80db804e3f92067c0cf0222031a067c0db018e33047ba84011dca0fa477080cf06ce01e40708ed502a63b62070c1f902820562067cec9019e0384797414784ce128c97e40db81263b940138edd1eea0fa47a08ae51e2e038476640d3813a002a063c0271db9019e2e18595245a1f042508aec804f019c01380998a420d2203ec2710956034a013c07d004e40b40a38e3e80fb009c011813906ce0264032807c8133009c01180ef0132009c011813906ce01f680c808d00fa2c2c13480c18f364cca033c027004603bc033809987d630c419580c7028e1c3c9fe809880cf019c80483671eca4c5404640b98172191c84f40b9a13e05247bd4067804e4064618832b00ce009c09a9018811b01e481a4027818205547728027031e023477585210cee02e406d8d12811b3bac0468dfe82ab04e40608ee106ce01e47718ef306920b142839232822b01e482c40c19d82030477081f91dda4dac3b8877323c248140fc8ee3058a073c0c5823e80c7147403140c186ce04547638ecb00f23b2476c82691afe030476a41159dc204540aa836700f205740ad808d8c5e1f140468e1482bb3d5498a8f2a82ab0d9c08a80791dc204e40aa815b9c0e4c5470b41558f8a0ec41f48155262a056609b8f5882ab3cc479784a10b864d5208acee106ce3c9498a80791e7503061b383e9022902361f283e90a420304000808c818314842079201018215743d241538b863b4a0a8d12d22aa2c7c8a94139812604e20a7c18725e905368108f6d0297) (q (ReplayFast.packedGroup 6 0x1dd437f873d245a21b4058845f08c64a3427485290901015662e80c12605006600c80170256015404c808c80ab04ac06983630032013400b802300aa03fc043804081ab01e48ab40d380320134011902b205e026480440c181aa040c3ba4099835603ca047c1051e9101560828f1c803304ac04780750356006480c85c5002e03d402a80eb1e61023e80c8017010b03d47894075809a408202ac5c51da5006602a8075002e048c00b8dff073a006203ac0d3002d01560718016809b02640268075002e008c0738055010a03fc02080a1013a03b2042c05501ce013477080c301ee3a0a02ac0e70132013403a8017004601542e280ff008202141339334810b00240008cf91c5e020470a83b119b2042a02ac0e7011e02640268075002e008c02a8041013a021406e8ee080ab015406040e78132013403a802301b6010404e8fd12012099c2e2933481b703fc804408f80ea005c01180db0082027407386a1011e037477340e7802e052c71c40db8186005c026809901ce036c0739187241e3a72073c0e70d42044471d40e781fe44d49078e7c813301d400b8099013e039c80c40998132407a073c75b1dc6039c71b40ed9dd638fc06ec0811c2a0ec406e833481cf0ec419a40db8d4240e205cc0cb0fd635aa04cd0190132013403a90070b8a3b4c05c4099a0321a8480d404d80ea0024011804d0132030c03c91c0813301340678075004602646ab900d058a3ba406d921c8133013401180c32321013603a80090046039c0678099002e008c02686a1206e0e4c58f9048809b09a432d9197226e092402692ed034a3cd474d85c3192a46545c3832c81334d6c03ac0c300e9021672584a32536381404283f51aba18ac04c8e8a811f023c71d4087804a00d203ac017026e009401a9019002e008c816902b2012038c2e280870132477415d903501da47843e981df24da07c403a40eda06203b481a414ba41e40a2071c0e3205105267788b971dc504fe5cb8f52826f008c020812b012a005c07f808c8257008c053801681c7048c77240d3a052031e07a8ee6814f40ac07a8ee8812b005c80c80f51dc5023680480f51dc102160838e7c8107450407a8f22802f008c00b8041010602340428f69013a3d842e29225029902160468023002e0104041809d01423b047b58f5d1ed238647b280851c2a128c0a384771bad023601180170082020c05080c702560234816901f01a6008c00b80410106031c095808d0142403a046c09d027e025405380e3011a04dc823413f813a401c0708fcc8257031c01180170082020c050812b205a355c71f86a10f8a348481c83db0da2413a095c09d0256025435080a701c740dc09b80e28257027409590090d42403480584031f9a099c2518bcd01aa1efc0c48cb48257406480e8e370d421f14690901b07b61b4481140c78046005c0208083013a031c76d8ee31dd23bb413381ab260603c62e28ee0818f3b943508023018e3b9a041c023002e010404180f101fa3d92079c5c5010e4944584930304720724908818c81e3020c76040d386c6029c07c9043208a3f54969848719ce4122041c0d30046005c0208083004603f4063cee1018e3ba2071d04701e63f52041c0e30046005c02080f1014e020a078c0a71dd103ae095924e81c7034c0118017008203f477040838042020a06dc5c301863ac469091be818f07e42e285d9018d034e0119009012b02542e2902a814f171404ac1f901290266250826901d5021670c8c8b1ecd020e04c903680eb1bbc3468b2280af0d8c06940538b8a00aa01ac363001500ae5f38084802f008c015800900ae00d422c862f013e020c07180db002e05347b281490eea029c2d484870f8247dc7b783db0cca170496d40178012100c0a580f11b3a099c09f80bd18ba1dd43e0872b0e7a36440299381071601d4068801700f2391a0a5c4030012097405e811481b73da406d80e780f2412a071c009203a3d8c8108dab080606ac03e80b2817f40bc81d803b1c8102467ea9037208a38f48158ce70266412201ac0570056008c05f8083006a050c01a80090806024407180f11b3a099c09f8c5d017a1dd43e0872b0e7a36440299381071601d4068801700f23ae2071c4030012097405e80e28123144c02a8091018300240604035806a3dac80c80b90942180c7c740358012100c01a84030a26490c05c40838106008c0158057017e00ac02b80e7029603fc0d5814e82973ecc7d4803b1c4d020e011802b00ae02fc041814b035603c40a7c00900f24d6c80b804d2029052e00480790295012602490548107406c041901881cf3e747cd803b1c41038e03c91c6818301e480b40bfa03a02be004904500f206ac825935b009a4122046cee92056030471e407f992e47aa02bc0c30056008c02b807f011a3dac0a18009015e01e47d140af8a261284921839108021fac3f791e519620df41c580e701c63e82046cf6900ff03bc03f808d017e321c00480af20a22e5c6ce40bf811a100c00480359b5604fc01a807922f9023620180090a26490c04680792432391c7798d2120b90236004808c81730024059c079204d01fe8218009203a40ac05780792092412c1c98b1e80af015c70c8f6719163d9202bc02b0046053c00480570d4201fc05c8e9d1b362a7c09f8267092a02cc0578739233a1e4c41140b98d42) (ReplayFast.packedGroup 6 0x449a013c02722c603d479740278f56081c0ce802f004e1bbc30081b71d1900be07a81271e61009e0ce9166803f4574005c0f51e51001e971800b000e010406380ab2462096403a401d8c4e009c36e801d00e2336c3298611005d001e00392e3004a081c91887ab193a03b4071808e800f002c9718007008248c412c80430156171416280b30f2e007c4664043a28635fc8d4400780164b8c012820724621eac64e80dd0c564e849c48cdb0dde08cc65e86010816041c9da861516461b1c1fb800705f60be417a804300ee2b944c140dda06e00de01b900a818f03748c240ab818e44d2041d18b033a463a01bd03d033a4102005d2e3001600dc055804101fe020c31593a1020e081c9c48cdb0c1e184c5f5879d1e29020e02080ff201203fc103923104b2144c04184a1002e118c37387eb0fda17f48f287d308020de465d83c68157002c05580ed8c564e8410392310f56336c3778c9d0c2632f420581908157009400592e3040e48c43d580e3193a023e03582310816035408d806f00be021c040810d0fce02aa037cb1d0c1e47e435b85e504ea178a01bc00b25c6081c3d58c9d00de00dc31593a12712336c083860f0c26071c3ce8f34806f01043d5923104b2172400e808f229a34748a782492672128497687931926171c8f28cb108f611e41bf8e59006e19aa047d23104b2081c16282410f2632c4073808f232e464c0759198811f0d8c07a808f1e9a03ac7a740e7963a47e437380e71d6d007631380270dba007403885e50c1e0112037c7ab2462081c005806f0c564e8466d86ef197a0326370854280df4b8c076400ba5c6081c005862b0dde18048fc81071c71002e9188259040e002c020806f01fe03248fc86010dce020c00bc4a1002e19aa064cd5d0a264c1c745406f801601049188259040e01bc8fc86010dce032489b80e19afe0b148e182410942335a064d23104b203d478c8d7f1e9501be005804124620964740800d9afe3aca005c7ab2462081c64e802501c601ac03782310802035428380ed001647e40068d4d174e0324935849523b1002e103800b01c103b60718207193a009491887ab00d608c406a850700de1004921904a81d7128498d40e3840e038a073c4a10cd50396250885d25da18dc68b40e382ae49f205bc23f245e1e6423b91f7016d00f623b939f06e100b60ef92f68027081c91883490842045c0898de90079001e009800700590386012806f00d60f740cf4013a74204c40da801304a9037607a8f3c8017007c005405f8f56081c0128beb00be08c4949400b80160d8c71c40d7a4fa01ba06ac12506a6047203fc4a107d201fa060c47b08f20e34422850f258d022e000808b0b1d01fe1458373071611dc1c1837c80c3025406080611eee01fa05bcca50795025605b83c1012a391a05bc0c1016e17141e080b9812a38d205bc0b707820254927859524261ce49169205017204b428985091c5e09ac25292bb23be4bb40a280b081730f0404a8e350782025407f80b90081032e0ce903481830f0405fc0951c7102e607e8dfe816f0f0404a80c31c7d026e64d809a815f00ec04a9018812f17141ce836f06e211dc1ed8d70812b00ec0078ff9012a12e47bb80e4812b025c04a8041243e3b941b2800301f240bc9ad90351fa2017481940958076025481540a79ab608fa04ac03b012902962e285c122a1025e061902c812b025405b800f1ff23cb48044095818602548af93bd012d02660ce9138812f46745cb9138812b003c8844091a3f238da046d1611a6e459203fc2bd069501d61628d4480b317146fb405180a2481a02acd93208d013601d8e3c809301a477240478b82171489e403584aa07fc0364019a2ce0674893400788ca001a00bc8470721003e011804d001e411400780590032013400b904d06d201d482680a104ba40bc7768e4104ce36e41fa8048801f006400b8023001e410c01a80a1014d00d60118017009a006402c800f014e410c317809f1abe02448158ee91c7a339c62e90490eea36e424381290f820fc433283af08cd003e02c8019002e003c080804701de06ac68f809d19ce38fc8168eeb20a204a41c5839d2072323c07d9052801f003c03f80230082005c1b48055011a00d408282b50291003e03f80230082016400c8017001e02646ce400f813e18bc6738c5d0eea1f040078e3520123b8480a8133090e04a480580bb0a321992007c5c5001d01fe02c80190132403a007c26718ba1dc43b991e1240a31940c5800e80fb0b140204059a00e02540048059014a006402680170046406480e90210b8a06ac80f80a11dc638dc6dc83f52046077c03c93cb01ae409c80d849f179e01f203ac1051dd9016600c8dab012901560828ee4808f3bac07a902c803302bc06e807504ce02fc25180190356015200cc0af01ba01d405f8019009a005c04b807f04ce011c06580590f264cca04bc0ff0172025a05fc0dd00ea02bc0268267017e06ac98185c501c102ce28982c52612210c24b8ce4812f002406a407f8012045203ac0dd003202cc03a4059894a025c02c807e8167002406080b281bb038c0d580dd015e006407380991af1039e07f814e81c703740578019009a30b407f901081bb02bc00c9019200e31fc069c5c5019f144c09640af819e0064011804d015d03060d58271094a47ac04b807f164e))) (q (ReplayFast.packedGroup 6 0xfac7778ee11de63bac2e18006802b006400180311dca01a400a8ca10d160fb498e85070d7610049ba85e303ca17c4036827b006e42846f2919e806f490c86c80bd1b3500c600c8003006200dc01e801f007100f601880690073043c01c803d1bee3c1a01ed213249e37dc3f7884523ca3bfc7808ce11e0a4e7472c927509421a1c23d8479071a101c96340399a3a3c6c7918ef71e3a3c84983885d0942484c2b08687018100de00180390116007c01b403980d200dc779807f1dd500de77085c31ddd00be2e29006803b011c89b85c32329006670c881f1c72007400c8003005e328c1c581931c6900be1b18e0f00f238140298e16803b00640938e431c6a06747234019803200740138e3c803b0064001810f003a00bc7588eb3024e170c7698eb6805f00a47ba803907d6383c70980671c2d009e014858e803b3a047ba83eb1c09006671b8e31003238d407f8e3c803338d464f8e391bfe0314721401586ce0222006c093015d000e00680032035003600a80030782003200ac003012602bc7484003805e007400c800326b6005401380a12071009e02082c50086014200ace3b206e40a422c80151dce328c1fa83af004d00560048079006d000e022803d00320074001862700922ebc0db80150b8a04bc15d804d019a1b749bc86c7007e1cdc35185be809b171409782bb036e2ebc01880830d2e2c8c9a980d90d110056017801d206d000e022803d003200bc00e8049006206dc9dd91f904b207c48c293090082000c2cb8015009a037c37780c904ed01368c6918b267249bc14d4015a3f24cbc00a8b8701d21012024c01d1c75011601e802f003a00640228049009a4f4407e9186809b01640204049808a00bc00e91a50212461201acbb1019206cc3868034808b00748148019003a00bc01e804901fe0112024d185234e0d8c02491a9276a0fd48d6837308ee043c8d5824900ba1a1c85180a701f201f2024c10f23563264022c0fd0081010e2e2881f234900be017801d007a007c814403d803a3b9a017c01d005e01a40878f32805f00740178069007a00c4799403d80d20074799801d00d200641e08367275a00a4685802906ce0b147a1824924161e444078f3f11024ed41f48f450c7e0dca017c019003a3a64017803d1c160fac7ba8e60807b3264756403387d23dd2017ce0b018a3aaa013c48f06e5007600e8093017d007604980610099006600c91290032449c00c803b1cf5006600e80192015007e0008c3107d605041eb4019a01200ec00c800106b61a3c20b84c51009007600e80b92015007680580490b163b8200cc0611d01004e40f8004801b02bc71b400581360012003c4a119fa493c2ca847723ca48b41b884630716001a002c00d203e0034002923100264d6c12c8019228a469467b85c525d90066002800900f24d6c91882590026003400c91552296454c12492ed1b3a02941399139015a3c6a00cc005001a002403c935b246209640098019003a0b146a29042803b002403c935b0026081c020809d01ae2e9c2008fab0c1e347c931805b199e359200cc0111afe46fc5cb91c88023498c6ab819d1a790036002800d2036401c9188259001201e49ad82070022007c2e28019019e007200cc0d30032458a00fc01320390046004801300f21eac1038001008202740718ba701ae01ac7d58401003e183c02f8011203a02a480c401f840e02446a6400d800a003480587ab034a48c412c935b0026000400f8041058a35fc0598241235246148d5879124223cf499083f503ae4cf4752401f8026002403c801f01b90036004807926b648c412c8013001a009c0178041201a405c25083910fe61e6c99c9014805f002403c8207000202740718ba700d63eac307805f01023b82013d35b001201e48099017202a364c072400d801201e49ad923104b2004c103800d003e010416280ff04821e4c65880e7208a4124075904a803f1eac9188259001201e49ad8013040e000404e80e3174e035c03583431f560b3c200860f00be0204008801f08ee04ec013811e801b48c412c800900f2004c103802f008203fc070800d0dce47e4300402f8f5648c412c800900f24d6c0098207013a2e9c06b83431f561bdc1678d4d080216d4017902b019640c2017c37108ee4a94013c50708c21fb43f987d30f3605f499c9048803f0dc477240179672144c959400b8946165467e87c10079001e05a850708020f62002c0070016001c0028027227100161038007000a1bbc093801f25c6005a00fc60123f23a72002d2e3000e48c412c801f0b8a00bc8cf819d2336001493b919c805f03d40878087027e010200fc01f2321009e07a8f1a803f03d47a3400b9e5603d48af4007a5c6001c00f80170016009c8ad40178f5648c4103862b2742336c37780ed197a17f437084290a4e1b12005c0050016449c103915d246209642e280170082007600e91670942023200bc5c5040e32743d59231004a038c03580730462100499580d4801748c412c8207010e0104005912b226244cc28984a1002e118c37387eb163a32c498d912e801703d400585c51e51002e07a80870082002c28993071e6100762899249100500161038c9d0f5648c431380890dba007400280ed01c601ac0398231081600cc363806f0bda01149c1935e804f03d4793401f800e4b8c00f8027010a) (q (ReplayFast.packedGroup 5 0x445a00dc003001e3fe2006c0012052003471c4001802e004c13380210332065c00e81a503e2004c00a84a3002e099c00087c10e7a0df45e6807b01620e2c200813d009e0344039801b1c4500868e880208033004c0058014802f003c00a8459000a43dc00b90fd002a11640078005004a005422c800521f6025c7364017801e005422c800521f6002c00940158186003c0028ffe8027003c00980151b31004e0078013002a3fd2009c0150026027404f800f002e42cc92380230116006485c4023802602740204017801e00540118ffd005e005c3c3802a802f00548fb922d002e3fe2015c2c50a26003c00a802b1ff2062c016402f801e00547fb4023801e00547fc800f002a004c04f808b200200540078c9f1fed0056009809f0009004e7e880c3001e004c00a80051ff9005600a8023000a41da011c023000a41aa011d30b033a001483d40158186005405140138046004c76d40238046000c837401f803e4012012c0931ff900460088e6e802b049c0018033001e3ff400a8095004a3fea00ac0030066003c012801521f9009600780248053030c7ff40258186000c09380331ffa043c8018029000e48147af80250062002c0174031a202447c95d805720e900be0778d03010d001e0038f08805b001c05b4017800e005a015c00718c900a600392128017001c0054027800e4c0a010c007249d007e0038ed2803b1654003c00f00063fd42e28ffd003e3fd42e18007221a170c00e8119224500762e18093222a128443e8f0c800f3fe401083e9003e0d9c0038b59003900860498ffa803f04847ff401d80f239e200ccc9f1fbd00560578e6c8027019400f40038026000a008c3c1015d00160028002800f0a2c43483e900c602ea001c003000e3d8a001c0071eca00441e08003002a4f4402080070285000e0088007000600541e08f6b0286010401080571eba051c2e0800a802b001c7604011800e3b0409a8f68800f001c80c8003000e00440178f088023001c77181352039001e40f801d0032001c00880152056009c06d8040804f1bbc3158034802b000c0088027205a40242e28014804f001c008902a803b000c00380112056009c00e8403201240c48fe804b0059009e8158027233602648cf4027803a005601590348023001c0018363002a00441fa93b5004e3c242e2900f16b2405a013c3f506c64ed48258b59208500460018007002a049c008926b1e1100460018055201a37dc02080fd0022002c694401586c6001c00193b5002a03c477440159e123d1c2ca85d91da63d3a003c81f06ce4ed400180150052001c8169009206a3b943ea80672061001e0148f75004e) (ReplayFast.packedGroup 3 0x780031ff200a40028ffd1fea000400480971c65001609c80019dbe00147af800700023ff2004c00f001500060008068800b03d4000c00900060004012800100060024008800500060004004801703de02547fe858b1e2100160008009002a005c22c865b000a0254012400180120004005c01508b200147fd40098012005c0098267004d0026006818f0002002459781ab007640ea000c00300160064000400b80323fe2004d30b0012000c0078015003e006a004c00f0006002400d86a11ce1002600d80150026002c00d8e1508ee1a840078003002e0054009800926b6400c124936100f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38881 : (runProg 6 (evenMask 217) (s38881,get4 s38881 0) p38881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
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
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h18 h50 h51 h57 h67 h74 h82 h85 h89 h110 h114 h115 h119 h125
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u18 (R u2 (R u1 Z38 1) 2) 18)
  have u6 := (R u18 (R u2 (R u1 Z41 1) 2) 18)
  have u10 := (R u18 (R u2 (R u1 Z43 1) 2) 18)
  have u34 := (R u18 (R u2 (R u1 Z45 1) 2) 18)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u125 (R u119 (R u113 Z2718 113) 119) 125)
  have u55 := (R u119 Z2787 119)
  have u61 := (R u125 Z3105 125)
  have good : Claims4 f s38881 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3737,(R (R Z7222 u10 10) u74 74),(R u65 Z28 65)⟩,⟨(R u119 Z1184 119),Z4522,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1977,Z5397,Z1977,Z1977⟩,⟨Z2852,(R (R Z6715 u4 4) u6 6),Z2852,Z2852⟩⟩,⟨⟨Z380,Z3984,(R Z7334 u85 85),Z380⟩,⟨Z1406,Z4718,Z1406,Z1406⟩,⟨(R (R Z2162 u10 10) u34 34),Z5654,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R Z3050 u115 115),(R (R Z6821 u4 4) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z646,Z4158,(R Z7581 u89 89),Z646⟩,⟨(R u32 Z1573 32),Z4980,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),(R Z6129 u34 34),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6940 u6 6),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4318,(R Z7725 u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1796,Z5203,Z1796,Z1796⟩,⟨(R u112 Z2473 112),Z6426,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3519,Z7066,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3774,(R (R (R Z7242 u10 10) u74 74) u89 89),(R u65 Z225 65)⟩,⟨(R u32 Z1221 32),Z4574,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2019 119),Z5445,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2885,(R (R Z6737 u4 4) u89 89),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z450 65),Z4030,(R Z7360 u34 34),(R u65 Z450 65)⟩,⟨(R u32 Z1431 32),Z4758,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2203,Z5745,Z2203,Z2203⟩,⟨Z3088,(R (R Z6843 u4 4) u34 34),Z3088,Z3088⟩⟩,⟨⟨Z668,Z4198,Z7621,Z668⟩,⟨(R u96 Z1605 96),Z5065,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u125 Z2338 125),(R (R (R Z6190 u10 10) u74 74) u89 89),(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3339,(R (R Z6979 u6 6) u85 85),Z3339,Z3339⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4362,(R Z7754 u34 34),(R (R Z986 u67 67) u115 115)⟩,⟨Z1851,Z5237,Z1851,Z1851⟩,⟨Z2645,(R Z6488 u85 85),Z2645,Z2645⟩,⟨Z3572,(R Z7123 u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3852,(R (R Z7263 u10 10) u74 74),(R Z296 u66 66)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4616,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2050 48),Z5488,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z6758 u4 4) u10 10) u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z550,Z4072,(R Z7425 u85 85),Z550⟩,⟨Z1477,Z4899,Z1477,Z1477⟩,⟨Z2228,(R Z5879 u6 6),Z2228,Z2228⟩,⟨(R u125 Z3143 125),(R (R (R Z6884 u6 6) u10 10) u74 74),(R u125 Z3143 125),(R u125 Z3143 125)⟩⟩,⟨⟨Z736,Z4234,(R (R Z7650 u34 34) u85 85),Z736⟩,⟨(R u32 Z1642 32),Z5122,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),Z6243,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3432,(R Z7004 u6 6),Z3432,Z3432⟩⟩,⟨⟨(R Z1038 u82 82),Z4422,Z7801,(R Z1038 u82 82)⟩,⟨Z1871,Z5267,Z1871,Z1871⟩,⟨(R u49 Z2687 49),(R Z6549 u34 34),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3649,Z7156,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z335,Z3876,Z7294,Z335⟩,⟨Z1371,Z4666,Z1371,Z1371⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5598,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3009,(R Z6784 u4 4),Z3009,Z3009⟩⟩,⟨⟨Z601,Z4114,Z7458,Z601⟩,⟨(R u32 Z1532 32),Z4920,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2248 48),(R Z6041 u6 6),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u125 Z3193 125),(R (R (R (R Z6905 u6 6) u10 10) u74 74) u85 85),(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨Z767,Z4276,(R (R Z7691 u34 34) u89 89),Z767⟩,⟨(R u96 Z1658 96),Z5160,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2435 112),Z6317,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3462,(R (R (R Z7041 u10 10) u74 74) u85 85),Z3462,Z3462⟩⟩,⟨⟨(R Z1119 u6 6),Z4466,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R Z1948 u6 6),Z5352,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2780,Z6608,Z2780,Z2780⟩,⟨Z3682,(R (R (R Z7190 u10 10) u74 74) u85 85),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3758,(R (R (R (R Z7228 u10 10) u34 34) u74 74) u85 85),(R u65 Z32 65)⟩,⟨(R u119 Z1194 119),Z4538,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z2001 u55 55),Z5407,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2864 u55 55),(R (R (R Z6721 u4 4) u6 6) u34 34),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z386,Z3994,(R (R Z7343 u34 34) u89 89),Z386⟩,⟨(R Z1410 u89 89),Z4730,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2176,Z5679,Z2176,Z2176⟩,⟨Z3055,(R (R Z6826 u4 4) u85 85),Z3055,Z3055⟩⟩,⟨⟨Z651,Z4166,(R Z7590 u34 34),Z651⟩,⟨(R u32 Z1577 32),Z5001,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2300,Z6137,Z2300,Z2300⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6961 u6 6) u34 34),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u18 (R u2 Z897 2) 18),Z4326,(R Z7735 u34 34),(R u18 (R u2 Z897 2) 18)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5214,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2481 112),Z6432,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3525,(R Z7097 u34 34),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3810,(R (R (R Z7248 u10 10) u34 34) u74 74),(R u65 Z238 65)⟩,⟨(R u96 Z1236 96),Z4586,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2023 119),Z5454,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2927 113),(R Z6743 u4 4),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z519,Z4046,Z7374,Z519⟩,⟨(R u96 Z1445 96),Z4763,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2208,Z5759,Z2208,Z2208⟩,⟨Z3098,(R Z6850 u4 4),Z3098,Z3098⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z4206,(R (R Z7634 u85 85) u89 89),(R (R Z692 u6 6) u10 10)⟩,⟨(R u32 Z1627 32),Z5069,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2349 48),(R (R Z6200 u10 10) u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3386,(R (R Z6984 u6 6) u89 89),Z3386,Z3386⟩⟩,⟨⟨(R u18 Z991 18),Z4374,Z7771,(R u18 Z991 18)⟩,⟨Z1856,Z5247,Z1856,Z1856⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6504 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3595,(R Z7131 u34 34),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z308,Z3858,(R (R Z7269 u10 10) u74 74),Z308⟩,⟨(R u18 Z1316 18),Z4626,(R u18 Z1316 18),(R u18 Z1316 18)⟩,⟨(R u112 Z2065 112),Z5494,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2984,(R Z6766 u4 4),Z2984,Z2984⟩⟩,⟨⟨(R Z560 u67 67),Z4082,(R Z7432 u85 85),(R Z560 u67 67)⟩,⟨(R Z1489 u61 61),Z4906,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2232,(R (R (R Z5962 u4 4) u10 10) u74 74),Z2232,Z2232⟩,⟨(R u125 (R Z3155 u117 117) 125),(R (R Z6890 u6 6) u89 89),(R u125 (R Z3155 u117 117) 125),(R u125 (R Z3155 u117 117) 125)⟩⟩,⟨⟨Z740,Z4246,(R Z7658 u85 85),Z740⟩,⟨(R u96 Z1646 96),Z5138,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),Z6257,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3437,(R Z7010 u6 6),Z3437,Z3437⟩⟩,⟨⟨Z1044,Z4432,Z7824,Z1044⟩,⟨(R (R Z1894 u5 5) u33 33),Z5293,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2734,(R Z6564 u34 34),Z2734,Z2734⟩,⟨Z3654,(R (R Z7173 u10 10) u74 74),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z346,Z3880,Z7305,Z346⟩,⟨Z1375,Z4674,Z1375,Z1375⟩,⟨Z2113,Z5607,Z2113,Z2113⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6790 u4 4),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4122,Z7471,(R Z614 u74 74)⟩,⟨(R u96 Z1546 96),Z4924,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2255 48),(R (R Z6062 u6 6) u34 34),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3232 u55 55) u61 61),(R (R (R Z6909 u6 6) u10 10) u74 74),(R (R Z3232 u55 55) u61 61),(R (R Z3232 u55 55) u61 61)⟩⟩,⟨⟨Z772,Z4286,(R Z7697 u89 89),Z772⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5176,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2456 48),(R Z6402 u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3467,(R (R Z7045 u10 10) u74 74),Z3467,Z3467⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4478,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1956,Z5363,Z1956,Z1956⟩,⟨(R (R Z2785 u114 114) u117 117),Z6624,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3688,(R (R Z7194 u10 10) u74 74),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3762,(R (R (R Z7232 u10 10) u74 74) u85 85),Z186⟩,⟨(R u32 Z1206 32),Z4554,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2009 119),Z5432,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2869 119),(R (R Z6725 u4 4) u6 6),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z395,Z4006,(R Z7347 u89 89),Z395⟩,⟨(R u32 Z1414 32),Z4735,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2187 u74 74) u110 110),Z5706,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3075,(R (R Z6831 u4 4) u89 89),Z3075,Z3075⟩⟩,⟨⟨Z656,Z4174,Z7598,Z656⟩,⟨(R u32 Z1581 32),Z5057,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2310,Z6158,Z2310,Z2310⟩,⟨Z3320,(R Z6969 u6 6),Z3320,Z3320⟩⟩,⟨⟨Z941,Z4338,(R Z7741 u34 34),Z941⟩,⟨(R (R Z1840 u4 4) u34 34),Z5218,(R (R Z1840 u4 4) u34 34),(R (R Z1840 u4 4) u34 34)⟩,⟨(R u112 Z2485 112),(R (R Z6452 u85 85) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3553,(R (R Z7108 u34 34) u85 85),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z277,Z3827,(R (R (R Z7252 u10 10) u34 34) u74 74),Z277⟩,⟨(R u96 Z1244 96),Z4596,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2035 48),Z5464,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2946,(R (R (R Z6749 u4 4) u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4056,(R Z7412 u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z4771,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2214,Z5813,Z2214,Z2214⟩,⟨Z3103,(R Z6856 u4 4),Z3103,Z3103⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4216,(R (R Z7640 u85 85) u89 89),(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1631 32),Z5077,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2359 48),(R (R Z6212 u10 10) u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3394,(R (R Z6990 u6 6) u89 89),Z3394,Z3394⟩⟩,⟨⟨Z1022,Z4386,Z7777,Z1022⟩,⟨Z1860,Z5259,Z1860,Z1860⟩,⟨Z2671,(R Z6525 u89 89),Z2671,Z2671⟩,⟨Z3615,Z7138,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3862,(R (R Z7275 u10 10) u74 74),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4642,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2073 112),Z5505,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2993 u114 114),(R Z6770 u4 4),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z565,Z4090,(R Z7439 u89 89),Z565⟩,⟨(R (R Z1513 u85 85) u89 89),Z4911,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2237,(R Z6000 u4 4),Z2237,Z2237⟩,⟨Z3176,(R Z6894 u6 6),Z3176,Z3176⟩⟩,⟨⟨Z747,Z4258,(R Z7668 u85 85),Z747⟩,⟨(R u96 Z1650 96),Z5142,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),Z6269,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3446,(R Z7017 u6 6),Z3446,Z3446⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4442,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1918 u117 117),Z5305,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2754,Z6576,Z2754,Z2754⟩,⟨Z3663,(R (R (R Z7178 u10 10) u34 34) u74 74),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3884,Z7323,(R Z351 u67 67)⟩,⟨Z1380,Z4688,Z1380,Z1380⟩,⟨Z2133,Z5624,Z2133,Z2133⟩,⟨Z3031,(R Z6809 u4 4),Z3031,Z3031⟩⟩,⟨⟨Z621,Z4134,Z7480,Z621⟩,⟨(R u96 Z1556 96),Z4945,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2269 112),(R Z6072 u6 6),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u125 Z3249 125),(R (R (R Z6914 u6 6) u10 10) u74 74),(R u125 Z3249 125),(R u125 Z3249 125)⟩⟩,⟨⟨Z777,Z4294,(R Z7702 u89 89),Z777⟩,⟨(R (R Z1762 u66 66) u114 114),Z5185,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2461 48),(R Z6410 u34 34),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3501,(R (R Z7050 u10 10) u74 74),Z3501,Z3501⟩⟩,⟨⟨Z1148,Z4494,Z1148,Z1148⟩,⟨Z1963,Z5377,Z1963,Z1963⟩,⟨(R u119 Z2823 119),Z6656,(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3704,(R (R Z7199 u10 10) u74 74),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3767,(R (R (R (R Z7238 u10 10) u34 34) u74 74) u89 89),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1215 32),Z4564,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2015 119),Z5437,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2876 119),(R (R (R Z6731 u4 4) u10 10) u74 74),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z404,Z4014,(R Z7353 u34 34),Z404⟩,⟨(R u32 Z1424 32),Z4740,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2197,Z5727,Z2197,Z2197⟩,⟨Z3081,(R (R Z6839 u4 4) u34 34),Z3081,Z3081⟩⟩,⟨⟨Z660,Z4186,Z7609,Z660⟩,⟨(R u96 Z1601 96),Z5061,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u125 Z2333 125),(R (R Z6182 u10 10) u74 74),(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨Z3331,(R (R Z6974 u6 6) u85 85),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4348,(R Z7746 u34 34),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1846,Z5228,Z1846,Z1846⟩,⟨(R u113 Z2519 113),(R Z6468 u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3560,(R Z7113 u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z289,Z3831,(R (R Z7258 u10 10) u74 74),Z289⟩,⟨Z1255,Z4604,Z1255,Z1255⟩,⟨(R u48 Z2044 48),Z5474,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,(R (R (R (R Z6754 u4 4) u10 10) u34 34) u74 74),Z2965,Z2965⟩⟩,⟨⟨Z542,Z4064,Z7418,Z542⟩,⟨Z1463,Z4779,Z1463,Z1463⟩,⟨Z2223,Z5860,Z2223,Z2223⟩,⟨(R u125 Z3135 125),(R Z6867 u4 4),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨(R Z721 u110 110),Z4226,(R (R Z7645 u34 34) u85 85),(R Z721 u110 110)⟩,⟨(R u32 Z1636 32),Z5100,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2363 48),(R (R Z6225 u10 10) u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3424,(R (R Z6996 u6 6) u34 34),Z3424,Z3424⟩⟩,⟨⟨Z1034,Z4406,Z7789,Z1034⟩,⟨Z1866,Z5263,Z1866,Z1866⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6540 u34 34),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3619,Z7143,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z328,Z3868,(R (R Z7281 u10 10) u74 74),Z328⟩,⟨Z1360,Z4652,Z1360,Z1360⟩,⟨Z2083,Z5587,Z2083,Z2083⟩,⟨(R Z2998 u114 114),(R Z6780 u4 4),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z590 u4 4),Z4098,(R Z7446 u34 34),(R Z590 u4 4)⟩,⟨(R u32 Z1522 32),Z4915,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2241,(R Z6018 u4 4),Z2241,Z2241⟩,⟨(R Z3182 u61 61),(R Z6899 u6 6),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z762,Z4268,(R Z7685 u85 85),Z762⟩,⟨(R u96 Z1654 96),Z5146,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),Z6298,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3452,(R Z7029 u6 6),Z3452,Z3452⟩⟩,⟨⟨(R u18 Z1096 18),Z4450,(R u18 Z1096 18),(R u18 Z1096 18)⟩,⟨(R Z1923 u117 117),Z5342,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2759 u50 50),Z6593,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3672,(R (R Z7182 u10 10) u74 74),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u6 6),Z3976,Z7329,(R (R Z375 u4 4) u6 6)⟩,⟨Z1396,Z4706,Z1396,Z1396⟩,⟨Z2139,Z5642,Z2139,Z2139⟩,⟨Z3044,(R Z6816 u4 4),Z3044,Z3044⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4148,(R (R Z7568 u34 34) u85 85),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z4959,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2279 112),(R Z6084 u6 6),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u125 Z3253 125),(R (R Z6935 u6 6) u89 89),(R u125 Z3253 125),(R u125 Z3253 125)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4310,(R Z7710 u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5197,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2467 48),Z6420,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3508,(R Z7057 u89 89),Z3508,Z3508⟩⟩,⟨⟨Z1160,Z4510,Z1160,Z1160⟩,⟨(R Z1972 u110 110),Z5384,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z6684,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,⟨Z3710,(R (R (R Z7217 u10 10) u34 34) u74 74),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3739,(R (R Z7224 u10 10) u74 74),(R u65 Z29 65)⟩,⟨Z1191,Z4530,Z1191,Z1191⟩,⟨Z1990,Z5398,Z1990,Z1990⟩,⟨Z2853,(R (R Z6718 u4 4) u6 6),Z2853,Z2853⟩⟩,⟨⟨Z382,Z3986,(R Z7336 u85 85),Z382⟩,⟨(R Z1407 u89 89),Z4720,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2164,Z5656,Z2164,Z2164⟩,⟨(R Z3051 u115 115),(R (R Z6822 u4 4) u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z647,Z4160,(R Z7585 u89 89),Z647⟩,⟨(R u32 Z1574 32),Z4981,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),(R Z6130 u34 34),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6941 u6 6),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4320,(R Z7730 u89 89),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1812 u115 115),Z5211,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2474 112),Z6427,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3521,(R Z7072 u34 34),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3794,(R (R (R Z7243 u10 10) u74 74) u89 89),(R u65 Z227 65)⟩,⟨(R u96 Z1229 96),Z4578,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2020 119),Z5447,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2892,(R (R Z6738 u4 4) u34 34),Z2892,Z2892⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4034,Z7362,(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1432 32),Z4760,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2204,Z5746,Z2204,Z2204⟩,⟨Z3092,(R (R Z6846 u4 4) u34 34),Z3092,Z3092⟩⟩,⟨⟨Z669,Z4200,Z7625,Z669⟩,⟨(R u96 Z1606 96),Z5066,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u125 Z2340 125),(R (R (R Z6193 u10 10) u34 34) u74 74),(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3341,(R (R Z6980 u6 6) u85 85),Z3341,Z3341⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4366,(R Z7757 u34 34),(R (R Z988 u67 67) u115 115)⟩,⟨Z1852,Z5239,Z1852,Z1852⟩,⟨Z2646,(R Z6497 u89 89),Z2646,Z2646⟩,⟨Z3579,(R Z7126 u89 89),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3854,(R (R Z7265 u10 10) u74 74),(R Z298 u66 66)⟩,⟨Z1307,Z4618,Z1307,Z1307⟩,⟨(R u112 Z2058 112),Z5489,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2973,(R (R (R Z6759 u4 4) u10 10) u74 74),Z2973,Z2973⟩⟩,⟨⟨Z551,Z4074,(R Z7427 u85 85),Z551⟩,⟨Z1480,Z4900,Z1480,Z1480⟩,⟨Z2229,Z5883,Z2229,Z2229⟩,⟨(R u125 Z3147 125),(R Z6886 u6 6),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z737,Z4236,(R Z7652 u85 85),Z737⟩,⟨(R u96 Z1643 96),Z5127,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),Z6244,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3433,(R Z7006 u6 6),Z3433,Z3433⟩⟩,⟨⟨(R Z1039 u82 82),Z4424,Z7810,(R Z1039 u82 82)⟩,⟨Z1873,Z5272,Z1873,Z1873⟩,⟨(R u49 Z2688 49),(R Z6552 u34 34),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3651,Z7158,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z336,Z3877,(R Z7295 u85 85),Z336⟩,⟨Z1372,Z4668,Z1372,Z1372⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5602,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3018,(R Z6785 u4 4),Z3018,Z3018⟩⟩,⟨⟨Z611,Z4116,Z7459,Z611⟩,⟨(R u32 Z1533 32),Z4921,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2249 48),(R Z6050 u6 6),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3202,(R (R (R (R Z6906 u6 6) u10 10) u74 74) u89 89),Z3202,Z3202⟩⟩,⟨⟨Z768,Z4278,(R (R Z7692 u34 34) u89 89),Z768⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5163,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2436 112),Z6320,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3463,(R (R (R Z7042 u10 10) u74 74) u89 89),Z3463,Z3463⟩⟩,⟨⟨Z1137,Z4468,Z1137,Z1137⟩,⟨(R (R Z1950 u6 6) u34 34),Z5353,(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,⟨(R (R Z2781 u114 114) u117 117),Z6609,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3683,(R (R (R Z7191 u10 10) u74 74) u89 89),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3759,(R (R (R Z7229 u10 10) u74 74) u85 85),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z1195 u85 85),Z4542,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2002 u55 55),Z5411,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2865 u55 55),(R (R Z6722 u4 4) u6 6),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z389,Z3996,(R Z7344 u89 89),Z389⟩,⟨Z1411,Z4732,Z1411,Z1411⟩,⟨(R Z2183 u110 110),Z5692,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3056,(R (R Z6827 u4 4) u85 85),Z3056,Z3056⟩⟩,⟨⟨Z652,Z4168,(R Z7591 u34 34),Z652⟩,⟨(R u32 Z1578 32),Z5007,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2304,Z6145,Z2304,Z2304⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6965 u6 6),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u18 (R u2 Z900 2) 18),Z4330,(R Z7736 u34 34),(R u18 (R u2 Z900 2) 18)⟩,⟨Z1818,Z5215,Z1818,Z1818⟩,⟨(R u112 Z2482 112),Z6438,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3533,Z7098,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3813,(R (R (R Z7249 u10 10) u34 34) u74 74),(R Z244 u85 85)⟩,⟨(R u96 Z1238 96),Z4588,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2025,Z5455,Z2025,Z2025⟩,⟨(R u125 (R u113 Z2930 113) 125),(R Z6745 u4 4),(R u125 (R u113 Z2930 113) 125),(R u125 (R u113 Z2930 113) 125)⟩⟩,⟨⟨Z522,Z4050,Z7381,Z522⟩,⟨(R u96 Z1446 96),Z4768,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2209,Z5784,Z2209,Z2209⟩,⟨Z3099,(R Z6851 u4 4),Z3099,Z3099⟩⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z4210,(R (R Z7635 u85 85) u89 89),(R (R Z693 u6 6) u10 10)⟩,⟨(R u32 Z1628 32),Z5070,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2350 48),(R (R Z6205 u10 10) u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3388,(R (R Z6985 u6 6) u89 89),Z3388,Z3388⟩⟩,⟨⟨(R u18 Z993 18),Z4378,Z7773,(R u18 Z993 18)⟩,⟨Z1857,Z5253,Z1857,Z1857⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6508 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3596,(R Z7134 u34 34),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z309,Z3859,(R (R Z7270 u10 10) u74 74),Z309⟩,⟨(R Z1330 u10 10),Z4630,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2067 112),Z5495,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2985,(R (R Z6767 u4 4) u85 85),Z2985,Z2985⟩⟩,⟨⟨(R Z562 u67 67),Z4084,(R Z7435 u89 89),(R Z562 u67 67)⟩,⟨(R Z1490 u61 61),Z4907,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨Z2234,(R Z5977 u4 4),Z2234,Z2234⟩,⟨(R u125 (R Z3156 u117 117) 125),(R (R Z6891 u6 6) u34 34),(R u125 (R Z3156 u117 117) 125),(R u125 (R Z3156 u117 117) 125)⟩⟩,⟨⟨Z743,Z4250,(R Z7660 u85 85),Z743⟩,⟨(R u96 Z1647 96),Z5139,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),Z6258,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3439,(R Z7011 u6 6),Z3439,Z3439⟩⟩,⟨⟨Z1046,Z4434,Z7830,Z1046⟩,⟨(R (R Z1896 u5 5) u33 33),Z5298,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2748,Z6569,Z2748,Z2748⟩,⟨Z3656,(R (R Z7175 u10 10) u74 74),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3881,(R Z7320 u85 85),(R Z347 u67 67)⟩,⟨Z1376,Z4678,Z1376,Z1376⟩,⟨Z2121,Z5611,Z2121,Z2121⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6791 u4 4),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z616,Z4124,Z7472,Z616⟩,⟨(R u96 Z1547 96),Z4926,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2259 48),(R (R Z6064 u6 6) u34 34),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3235 u55 55) u61 61),(R (R (R Z6910 u6 6) u10 10) u74 74),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨Z773,Z4288,(R Z7698 u89 89),Z773⟩,⟨Z1749,Z5178,Z1749,Z1749⟩,⟨(R u48 Z2457 48),(R Z6404 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3488,(R (R Z7046 u10 10) u74 74),Z3488,Z3488⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4482,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1957,Z5368,Z1957,Z1957⟩,⟨(R Z2786 u114 114),Z6629,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3699,(R (R Z7195 u10 10) u74 74),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3763,(R (R (R Z7233 u10 10) u74 74) u85 85),Z187⟩,⟨(R u32 Z1209 32),Z4556,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2010,Z5433,Z2010,Z2010⟩,⟨(R u119 Z2870 119),(R (R Z6726 u4 4) u6 6),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z398,Z4008,(R Z7348 u89 89),Z398⟩,⟨(R u32 Z1418 32),Z4736,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R Z2188 u74 74) u110 110),Z5707,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3077,(R (R Z6832 u4 4) u89 89),Z3077,Z3077⟩⟩,⟨⟨Z657,Z4178,Z7599,Z657⟩,⟨(R u32 Z1582 32),Z5058,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2313,Z6162,Z2313,Z2313⟩,⟨Z3322,(R (R (R Z6971 u6 6) u85 85) u89 89),Z3322,Z3322⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4342,(R Z7742 u34 34),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1843 u4 4),Z5220,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R (R Z6456 u34 34) u85 85),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3555,(R Z7109 u85 85),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z282,Z3828,(R (R (R Z7254 u10 10) u34 34) u74 74),Z282⟩,⟨(R u96 Z1245 96),Z4598,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),Z5466,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2958,(R (R (R Z6751 u4 4) u10 10) u74 74),Z2958,Z2958⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4058,(R Z7413 u34 34),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),Z4773,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2217,Z5816,Z2217,Z2217⟩,⟨Z3104,(R Z6858 u4 4),Z3104,Z3104⟩⟩,⟨⟨Z705,Z4218,(R (R Z7641 u85 85) u89 89),Z705⟩,⟨(R u32 Z1632 32),Z5083,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2360 48),(R (R Z6216 u10 10) u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3395,(R (R Z6992 u6 6) u34 34),Z3395,Z3395⟩⟩,⟨⟨Z1023,Z4390,Z7779,Z1023⟩,⟨Z1863,Z5260,Z1863,Z1863⟩,⟨Z2672,(R Z6528 u89 89),Z2672,Z2672⟩,⟨Z3616,Z7139,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3863,(R (R Z7276 u10 10) u74 74),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4644,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2074 112),Z5508,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2994 u114 114),(R Z6773 u4 4),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z4092,(R Z7441 u89 89),(R (R Z586 u4 4) u10 10)⟩,⟨Z1519,Z4912,Z1519,Z1519⟩,⟨Z2238,(R Z6002 u4 4),Z2238,Z2238⟩,⟨(R Z3179 u61 61),(R Z6895 u6 6),(R Z3179 u61 61),(R Z3179 u61 61)⟩⟩,⟨⟨Z748,Z4262,(R Z7670 u85 85),Z748⟩,⟨(R u96 Z1651 96),Z5143,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),Z6272,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3447,(R Z7019 u6 6),Z3447,Z3447⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4444,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1919,Z5306,Z1919,Z1919⟩,⟨(R Z2755 u50 50),Z6577,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3665,(R (R Z7179 u10 10) u74 74),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z3885,Z7324,(R Z352 u67 67)⟩,⟨Z1385,Z4690,Z1385,Z1385⟩,⟨Z2134,Z5636,Z2134,Z2134⟩,⟨Z3032,(R Z6811 u4 4),Z3032,Z3032⟩⟩,⟨⟨Z622,Z4138,Z7481,Z622⟩,⟨(R u96 Z1557 96),Z4946,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2273 112),(R Z6074 u6 6),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u125 Z3250 125),(R (R (R Z6915 u6 6) u10 10) u74 74),(R u125 Z3250 125),(R u125 Z3250 125)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4298,(R Z7703 u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5186,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2462 48),(R Z6412 u34 34),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3503,(R (R Z7051 u10 10) u74 74),Z3503,Z3503⟩⟩,⟨⟨Z1149,Z4498,Z1149,Z1149⟩,⟨Z1966,Z5381,Z1966,Z1966⟩,⟨(R u119 Z2833 119),Z6665,(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3706,(R (R Z7200 u10 10) u74 74),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3769,(R (R (R Z7239 u10 10) u74 74) u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1216 32),Z4566,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2016,Z5441,Z2016,Z2016⟩,⟨Z2878,(R Z6733 u4 4),Z2878,Z2878⟩⟩,⟨⟨Z405,Z4016,(R Z7355 u34 34),Z405⟩,⟨(R u32 Z1425 32),Z4751,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2198,Z5733,Z2198,Z2198⟩,⟨Z3082,(R (R Z6840 u4 4) u34 34),Z3082,Z3082⟩⟩,⟨⟨Z665,Z4190,Z7610,Z665⟩,⟨(R u96 Z1602 96),Z5062,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2334,(R (R Z6183 u10 10) u74 74),Z2334,Z2334⟩,⟨Z3333,(R (R Z6975 u6 6) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z967,Z4350,(R Z7749 u34 34),Z967⟩,⟨Z1847,Z5230,Z1847,Z1847⟩,⟨(R u113 Z2520 113),(R Z6472 u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3561,(R (R Z7118 u34 34) u89 89),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z293,Z3832,(R (R Z7259 u10 10) u74 74),Z293⟩,⟨(R (R Z1275 u9 9) u17 17),Z4606,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2045 48),Z5475,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z6755 u4 4) u10 10) u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z544,Z4066,Z7421,Z544⟩,⟨Z1466,Z4782,Z1466,Z1466⟩,⟨Z2224,Z5865,Z2224,Z2224⟩,⟨(R u125 Z3137 125),(R Z6869 u4 4),(R u125 Z3137 125),(R u125 Z3137 125)⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4228,(R (R Z7646 u34 34) u85 85),(R (R Z723 u74 74) u110 110)⟩,⟨(R u32 Z1637 32),Z5104,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2364 48),(R (R Z6226 u10 10) u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3427,(R (R Z6999 u6 6) u34 34),Z3427,Z3427⟩⟩,⟨⟨Z1035,Z4410,Z7794,Z1035⟩,⟨Z1867,Z5264,Z1867,Z1867⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6541 u34 34),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3620,Z7147,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z329,Z3873,(R (R Z7284 u10 10) u74 74),Z329⟩,⟨Z1362,Z4654,Z1362,Z1362⟩,⟨Z2084,Z5588,Z2084,Z2084⟩,⟨Z2999,(R (R Z6781 u4 4) u85 85),Z2999,Z2999⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z4104,(R Z7451 u34 34),(R (R Z591 u4 4) u10 10)⟩,⟨(R u32 Z1523 32),Z4916,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2242,(R Z6029 u6 6),Z2242,Z2242⟩,⟨Z3184,(R (R (R Z6901 u6 6) u10 10) u74 74),Z3184,Z3184⟩⟩,⟨⟨Z763,Z4270,(R (R Z7688 u34 34) u89 89),Z763⟩,⟨(R u96 Z1655 96),Z5147,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),(R Z6309 u34 34),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3455,(R Z7034 u6 6),Z3455,Z3455⟩⟩,⟨⟨Z1099,Z4454,Z1099,Z1099⟩,⟨Z1924,Z5343,Z1924,Z1924⟩,⟨Z2774,Z6601,Z2774,Z2774⟩,⟨Z3675,(R (R Z7185 u10 10) u74 74),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z377 u6 6),Z3978,Z7330,(R Z377 u6 6)⟩,⟨Z1403,Z4708,Z1403,Z1403⟩,⟨Z2142,Z5643,Z2142,Z2142⟩,⟨(R Z3046 u115 115),(R (R (R Z6818 u4 4) u85 85) u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4150,(R (R Z7578 u34 34) u89 89),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),Z4960,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2280 112),(R Z6090 u6 6),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u119 Z3254 119),(R (R Z6936 u6 6) u34 34),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4312,(R Z7713 u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5198,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2468 48),Z6421,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3510,(R Z7058 u34 34),Z3510,Z3510⟩⟩,⟨⟨(R Z1173 u55 55),Z4512,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z1974 u110 110),Z5385,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z6701,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,⟨Z3716,(R (R Z7218 u10 10) u74 74),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3741,(R (R Z7225 u10 10) u74 74),(R u65 Z30 65)⟩,⟨(R u119 Z1192 119),Z4534,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1992,Z5402,Z1992,Z1992⟩,⟨(R Z2861 u55 55),(R (R (R Z6719 u4 4) u6 6) u85 85),(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z383,Z3990,(R Z7340 u85 85),Z383⟩,⟨(R Z1408 u89 89),Z4722,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2165,Z5658,Z2165,Z2165⟩,⟨Z3052,(R (R Z6823 u4 4) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z648,Z4162,(R Z7586 u89 89),Z648⟩,⟨(R u32 Z1575 32),Z4985,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2292,(R Z6132 u34 34),Z2292,Z2292⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6943 u6 6),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u18 Z894 18),Z4322,(R Z7733 u34 34),(R u18 Z894 18)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5212,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2475 112),Z6428,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3522,Z7080,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3799,(R (R (R Z7245 u10 10) u74 74) u89 89),(R u65 Z231 65)⟩,⟨(R u96 Z1232 96),Z4582,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2021,Z5450,Z2021,Z2021⟩,⟨(R u113 Z2921 113),(R Z6739 u4 4),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4038,Z7363,Z512⟩,⟨(R u96 Z1440 96),Z4761,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2205,Z5749,Z2205,Z2205⟩,⟨Z3093,(R Z6848 u4 4),Z3093,Z3093⟩⟩,⟨⟨Z670,Z4202,Z7630,Z670⟩,⟨(R u96 Z1607 96),Z5067,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u125 Z2341 125),(R (R (R Z6194 u10 10) u34 34) u74 74),(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3384,(R (R (R Z6982 u6 6) u34 34) u89 89),Z3384,Z3384⟩⟩,⟨⟨Z989,Z4368,Z7769,Z989⟩,⟨Z1853,Z5241,Z1853,Z1853⟩,⟨Z2647,(R Z6500 u89 89),Z2647,Z2647⟩,⟨Z3589,(R Z7128 u34 34),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3855,(R (R Z7266 u10 10) u74 74),(R Z299 u66 66)⟩,⟨(R u18 Z1309 18),Z4620,(R u18 Z1309 18),(R u18 Z1309 18)⟩,⟨(R u112 Z2061 112),Z5492,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2978,(R (R (R Z6761 u4 4) u10 10) u74 74),Z2978,Z2978⟩⟩,⟨⟨Z557,Z4078,(R Z7428 u85 85),Z557⟩,⟨Z1483,Z4904,Z1483,Z1483⟩,⟨Z2230,(R Z5914 u34 34),Z2230,Z2230⟩,⟨(R u125 (R Z3152 u117 117) 125),(R Z6888 u6 6),(R u125 (R Z3152 u117 117) 125),(R u125 (R Z3152 u117 117) 125)⟩⟩,⟨⟨Z738,Z4238,(R Z7653 u85 85),Z738⟩,⟨(R u96 Z1644 96),Z5133,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),(R Z6253 u34 34),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3434,(R Z7007 u6 6),Z3434,Z3434⟩⟩,⟨⟨Z1040,Z4426,Z7815,Z1040⟩,⟨Z1885,Z5280,Z1885,Z1885⟩,⟨(R u49 Z2700 49),(R Z6560 u34 34),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3652,Z7161,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z340,Z3878,(R Z7296 u89 89),Z340⟩,⟨Z1373,Z4670,Z1373,Z1373⟩,⟨Z2110,Z5603,Z2110,Z2110⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6786 u4 4),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4118,Z7468,(R Z612 u74 74)⟩,⟨(R u32 Z1534 32),Z4922,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2253 48),(R (R Z6056 u6 6) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3210 u110 110),(R (R (R (R Z6907 u6 6) u10 10) u34 34) u74 74),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z769,Z4280,(R (R Z7694 u34 34) u89 89),Z769⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5167,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2437 112),Z6324,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3464,(R (R (R Z7043 u10 10) u34 34) u74 74),Z3464,Z3464⟩⟩,⟨⟨Z1141,Z4470,Z1141,Z1141⟩,⟨Z1951,Z5357,Z1951,Z1951⟩,⟨(R (R Z2782 u114 114) u117 117),Z6612,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3684,(R (R (R Z7192 u10 10) u34 34) u74 74),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3760,(R (R (R Z7230 u10 10) u74 74) u85 85),Z184⟩,⟨Z1201,Z4546,Z1201,Z1201⟩,⟨(R u119 Z2006 119),Z5414,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2866,(R (R Z6723 u4 4) u6 6),Z2866,Z2866⟩⟩,⟨⟨Z391,Z3998,(R Z7345 u89 89),Z391⟩,⟨(R Z1412 u89 89),Z4733,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R (R Z2184 u74 74) u110 110),Z5695,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3060,(R (R (R Z6829 u4 4) u34 34) u89 89),Z3060,Z3060⟩⟩,⟨⟨Z653,Z4170,(R Z7592 u34 34),Z653⟩,⟨(R u32 Z1579 32),Z5045,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2306,Z6149,Z2306,Z2306⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6966 u6 6),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R u18 (R Z905 u17 17) 18) u50 50),Z4332,(R Z7738 u34 34),(R (R u18 (R Z905 u17 17) 18) u50 50)⟩,⟨Z1824,Z5216,Z1824,Z1824⟩,⟨(R u112 Z2483 112),Z6440,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3534,Z7101,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z275,Z3823,(R (R (R Z7250 u10 10) u34 34) u74 74),Z275⟩,⟨(R u96 Z1241 96),Z4590,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2030,Z5459,Z2030,Z2030⟩,⟨(R u113 Z2933 113),(R Z6746 u4 4),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,Z4052,Z7386,Z531⟩,⟨(R u96 Z1450 96),Z4769,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2211,Z5797,Z2211,Z2211⟩,⟨Z3100,(R Z6853 u4 4),Z3100,Z3100⟩⟩,⟨⟨(R Z694 u10 10),Z4212,(R (R Z7636 u85 85) u89 89),(R Z694 u10 10)⟩,⟨(R u32 Z1629 32),Z5071,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2351 48),(R (R Z6206 u10 10) u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3392,(R (R Z6986 u6 6) u89 89),Z3392,Z3392⟩⟩,⟨⟨(R Z1014 u4 4),Z4382,Z7774,(R Z1014 u4 4)⟩,⟨Z1858,Z5257,Z1858,Z1858⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6516 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3613,(R Z7135 u34 34),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z310,Z3860,(R (R Z7272 u10 10) u74 74),Z310⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4634,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2070 112),Z5498,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2988,(R (R Z6768 u4 4) u89 89),Z2988,Z2988⟩⟩,⟨⟨(R Z563 u67 67),Z4086,(R Z7437 u89 89),(R Z563 u67 67)⟩,⟨(R u125 Z1502 125),Z4908,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨Z2235,(R (R Z5990 u4 4) u34 34),Z2235,Z2235⟩,⟨(R u125 (R Z3157 u117 117) 125),(R Z6892 u6 6),(R u125 (R Z3157 u117 117) 125),(R u125 (R Z3157 u117 117) 125)⟩⟩,⟨⟨Z745,Z4252,(R Z7664 u85 85),Z745⟩,⟨(R u96 Z1648 96),Z5140,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),Z6261,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3443,(R Z7013 u6 6),Z3443,Z3443⟩⟩,⟨⟨Z1051,Z4436,Z1051,Z1051⟩,⟨(R (R Z1897 u5 5) u33 33),Z5303,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2749,Z6572,Z2749,Z2749⟩,⟨Z3658,(R (R (R Z7176 u10 10) u74 74) u85 85),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3882,(R Z7321 u89 89),(R Z348 u67 67)⟩,⟨Z1377,Z4682,Z1377,Z1377⟩,⟨Z2130,Z5616,Z2130,Z2130⟩,⟨Z3026,(R (R Z6807 u4 4) u89 89),Z3026,Z3026⟩⟩,⟨⟨(R Z617 u74 74),Z4126,Z7474,(R Z617 u74 74)⟩,⟨(R u96 Z1548 96),Z4932,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2260 48),(R Z6065 u6 6),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3236 u55 55),(R (R (R Z6911 u6 6) u10 10) u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z774,Z4290,(R Z7699 u89 89),Z774⟩,⟨(R Z1759 u114 114),Z5183,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2458 48),(R Z6405 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3493,(R (R Z7047 u10 10) u74 74),Z3493,Z3493⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4486,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1960,Z5375,Z1960,Z1960⟩,⟨(R u119 Z2821 119),Z6636,(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3701,(R (R Z7196 u10 10) u74 74),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3764,(R (R (R Z7235 u10 10) u74 74) u85 85),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1210 32),Z4558,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2013 119),Z5434,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2872 119),(R (R Z6728 u4 4) u6 6),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z401,Z4010,(R Z7350 u89 89),Z401⟩,⟨(R u32 Z1419 32),Z4737,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2189,Z5712,Z2189,Z2189⟩,⟨Z3078,(R (R Z6833 u4 4) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z658,Z4182,Z7600,Z658⟩,⟨(R u96 Z1599 96),Z5059,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2318 u61 61),(R (R Z6174 u10 10) u74 74),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3326,(R (R (R Z6972 u6 6) u34 34) u85 85),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4344,(R Z7743 u34 34),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1844 u4 4) u34 34),Z5222,(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6460 u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3557,(R Z7110 u85 85),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z287,Z3829,(R (R (R Z7255 u10 10) u34 34) u74 74),Z287⟩,⟨(R u96 Z1247 96),Z4600,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2039 48),Z5467,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2959,(R (R (R (R Z6752 u4 4) u10 10) u74 74) u85 85),Z2959,Z2959⟩⟩,⟨⟨Z539,Z4060,Z7414,Z539⟩,⟨(R u96 Z1457 96),Z4777,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2218,Z5857,Z2218,Z2218⟩,⟨(R u125 Z3132 125),(R Z6860 u4 4),(R u125 Z3132 125),(R u125 Z3132 125)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4220,(R (R Z7643 u34 34) u85 85),(R (R Z719 u74 74) u110 110)⟩,⟨(R u32 Z1633 32),Z5091,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2361 48),(R (R Z6223 u10 10) u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3397,(R (R Z6993 u6 6) u34 34),Z3397,Z3397⟩⟩,⟨⟨Z1024,Z4394,Z7780,Z1024⟩,⟨Z1864,Z5261,Z1864,Z1864⟩,⟨Z2673,(R Z6533 u34 34),Z2673,Z2673⟩,⟨Z3617,Z7140,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3864,(R (R Z7278 u10 10) u74 74),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4646,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2076 112),Z5537,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2996 u114 114),(R Z6776 u4 4),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R (R Z587 u4 4) u10 10),Z4094,(R Z7442 u89 89),(R (R Z587 u4 4) u10 10)⟩,⟨(R u32 Z1520 32),Z4913,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2239,(R Z6005 u4 4),Z2239,Z2239⟩,⟨(R Z3180 u61 61),(R Z6896 u6 6),(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩,⟨⟨Z749,Z4264,(R Z7671 u85 85),Z749⟩,⟨(R u96 Z1652 96),Z5144,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),Z6284,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3449,(R Z7020 u6 6),Z3449,Z3449⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4446,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R Z1920 u117 117),Z5309,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2756 u50 50),Z6581,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3668,(R (R Z7180 u10 10) u74 74),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z353,Z3886,Z7325,Z353⟩,⟨Z1394,Z4692,Z1394,Z1394⟩,⟨Z2135,Z5637,Z2135,Z2135⟩,⟨Z3035,(R Z6812 u4 4),Z3035,Z3035⟩⟩,⟨⟨Z628,Z4142,Z7486,Z628⟩,⟨(R u96 Z1558 96),Z4951,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2274 112),(R Z6076 u6 6),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u125 (R u119 Z3251 119) 125),(R Z6930 u6 6),(R u125 (R u119 Z3251 119) 125),(R u125 (R u119 Z3251 119) 125)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4302,(R Z7706 u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z5189,Z1765,Z1765⟩,⟨(R u48 Z2464 48),Z6413,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3505,Z7053,Z3505,Z3505⟩⟩,⟨⟨Z1151,Z4502,Z1151,Z1151⟩,⟨Z1969,Z5382,Z1969,Z1969⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z6680,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,⟨Z3707,(R (R (R Z7215 u10 10) u74 74) u85 85),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z3771,(R (R (R Z7240 u10 10) u74 74) u89 89),(R Z193 u66 66)⟩,⟨(R u32 Z1218 32),Z4568,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2017 119),Z5442,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2879,(R Z6735 u4 4),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z443 65),Z4018,(R Z7356 u34 34),(R u65 Z443 65)⟩,⟨(R u32 Z1426 32),Z4754,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2199,Z5743,Z2199,Z2199⟩,⟨Z3086,(R (R Z6841 u4 4) u34 34),Z3086,Z3086⟩⟩,⟨⟨Z666,Z4194,Z7612,Z666⟩,⟨(R u96 Z1603 96),Z5063,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u125 Z2335 125),(R (R (R Z6185 u10 10) u74 74) u85 85),(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3335,(R (R Z6976 u6 6) u85 85),Z3335,Z3335⟩⟩,⟨⟨(R Z984 u115 115),Z4354,(R Z7751 u34 34),(R Z984 u115 115)⟩,⟨Z1848,Z5235,Z1848,Z1848⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R Z6476 u85 85),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,⟨Z3563,(R Z7119 u89 89),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3842,(R (R Z7260 u10 10) u74 74),(R Z294 u66 66)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4610,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),Z5476,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z6756 u4 4) u10 10) u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z545,Z4068,(R (R Z7423 u85 85) u89 89),Z545⟩,⟨Z1471,Z4848,Z1471,Z1471⟩,⟨Z2225,Z5870,Z2225,Z2225⟩,⟨(R u125 Z3138 125),(R Z6871 u4 4),(R u125 Z3138 125),(R u125 Z3138 125)⟩⟩,⟨⟨Z724,Z4230,(R (R Z7647 u34 34) u85 85),Z724⟩,⟨(R u32 Z1638 32),Z5110,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2401,(R (R Z6228 u10 10) u74 74),Z2401,Z2401⟩,⟨Z3428,(R Z7001 u6 6),Z3428,Z3428⟩⟩,⟨⟨(R Z1036 u82 82),Z4414,Z7797,(R Z1036 u82 82)⟩,⟨Z1868,Z5265,Z1868,Z1868⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6542 u34 34),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3644,Z7150,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z330,Z3874,(R (R Z7285 u10 10) u74 74),Z330⟩,⟨Z1364,Z4658,Z1364,Z1364⟩,⟨(R (R Z2105 u9 9) u33 33),Z5592,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3005,(R (R Z6782 u4 4) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z599,Z4106,Z7453,Z599⟩,⟨(R u32 Z1530 32),Z4918,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2243 48),(R (R (R Z6034 u6 6) u10 10) u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u125 Z3189 125),(R (R (R Z6902 u6 6) u10 10) u74 74),(R u125 Z3189 125),(R u125 Z3189 125)⟩⟩,⟨⟨Z764,Z4272,(R (R Z7689 u34 34) u89 89),Z764⟩,⟨(R u96 Z1656 96),Z5152,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),Z6313,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3456,(R (R Z7037 u10 10) u74 74),Z3456,Z3456⟩⟩,⟨⟨(R u18 Z1100 18),Z4458,(R u18 Z1100 18),(R u18 Z1100 18)⟩,⟨Z1927,Z5347,Z1927,Z1927⟩,⟨Z2775,Z6604,Z2775,Z2775⟩,⟨Z3677,(R (R Z7186 u10 10) u74 74),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z378 u4 4),Z3980,(R (R Z7332 u85 85) u89 89),(R Z378 u4 4)⟩,⟨Z1404,Z4710,Z1404,Z1404⟩,⟨(R (R Z2158 u10 10) u34 34),Z5646,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R Z3047 u115 115),(R (R (R Z6819 u4 4) u34 34) u85 85),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4152,(R Z7579 u89 89),(R (R Z644 u5 5) u9 9)⟩,⟨Z1570,Z4962,Z1570,Z1570⟩,⟨(R u112 Z2281 112),Z6118,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u119 Z3255 119),(R Z6937 u6 6),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4314,(R Z7716 u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5200,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2469 48),Z6422,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3515,Z7059,Z3515,Z3515⟩⟩,⟨⟨Z1180,Z4514,Z1180,Z1180⟩,⟨(R Z1975 u110 110),Z5389,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z6713 u4 4) u6 6),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,⟨Z3719,(R (R Z7219 u10 10) u74 74),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R (R (R (R Z7227 u10 10) u74 74) u85 85) u89 89),(R u65 Z31 65)⟩,⟨(R u119 Z1193 119),Z4536,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1995,Z5403,Z1995,Z1995⟩,⟨(R Z2862 u55 55),(R (R (R Z6720 u4 4) u6 6) u89 89),(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z385,Z3992,(R Z7341 u85 85),Z385⟩,⟨(R Z1409 u89 89),Z4726,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2170,Z5671,Z2170,Z2170⟩,⟨Z3054,(R (R Z6824 u4 4) u85 85),Z3054,Z3054⟩⟩,⟨⟨Z650,Z4164,(R Z7588 u34 34),Z650⟩,⟨(R u32 Z1576 32),Z4990,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2295,Z6133,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6944 u6 6),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u18 (R u2 Z895 2) 18),Z4324,(R Z7734 u34 34),(R u18 (R u2 Z895 2) 18)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5213,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2476 112),Z6429,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3524,(R Z7096 u89 89),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3808,(R (R (R Z7246 u10 10) u74 74) u89 89),(R u65 Z233 65)⟩,⟨(R u96 Z1235 96),Z4584,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2022 119),Z5453,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u125 (R u113 Z2924 113) 125),(R Z6742 u4 4),(R u125 (R u113 Z2924 113) 125),(R u125 (R u113 Z2924 113) 125)⟩⟩,⟨⟨Z518,Z4042,Z7368,Z518⟩,⟨(R u96 Z1444 96),Z4762,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2206,Z5757,Z2206,Z2206⟩,⟨Z3094,(R Z6849 u4 4),Z3094,Z3094⟩⟩,⟨⟨Z671,Z4204,(R (R (R Z7633 u34 34) u85 85) u89 89),Z671⟩,⟨(R u96 Z1608 96),Z5068,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2343 u110 110),(R (R Z6198 u10 10) u74 74),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3385,(R (R Z6983 u6 6) u89 89),Z3385,Z3385⟩⟩,⟨⟨(R u18 Z990 18),Z4370,Z7770,(R u18 Z990 18)⟩,⟨Z1854,Z5242,Z1854,Z1854⟩,⟨Z2648,(R Z6501 u89 89),Z2648,Z2648⟩,⟨Z3591,(R Z7130 u34 34),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z300,Z3856,(R (R Z7267 u10 10) u74 74),Z300⟩,⟨(R u18 Z1312 18),Z4622,(R u18 Z1312 18),(R u18 Z1312 18)⟩,⟨(R u112 Z2064 112),Z5493,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2979,(R (R (R Z6762 u4 4) u10 10) u74 74),Z2979,Z2979⟩⟩,⟨⟨(R Z559 u67 67),Z4080,(R Z7431 u85 85),(R Z559 u67 67)⟩,⟨(R Z1488 u61 61),Z4905,(R Z1488 u61 61),(R Z1488 u61 61)⟩,⟨Z2231,Z5943,Z2231,Z2231⟩,⟨(R u125 (R Z3153 u117 117) 125),(R (R Z6889 u6 6) u85 85),(R u125 (R Z3153 u117 117) 125),(R u125 (R Z3153 u117 117) 125)⟩⟩,⟨⟨Z739,Z4242,(R Z7657 u85 85),Z739⟩,⟨(R u96 Z1645 96),Z5137,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),(R Z6255 u34 34),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3436,(R Z7009 u6 6),Z3436,Z3436⟩⟩,⟨⟨(R Z1041 u82 82),Z4430,Z7821,(R Z1041 u82 82)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5287,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2705 u55 55) u61 61),(R Z6561 u34 34),(R (R Z2705 u55 55) u61 61),(R (R Z2705 u55 55) u61 61)⟩,⟨Z3653,Z7170,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z341,Z3879,Z7298,Z341⟩,⟨Z1374,Z4672,Z1374,Z1374⟩,⟨Z2112,Z5606,Z2112,Z2112⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6787 u4 4),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z613 u74 74),Z4120,Z7469,(R Z613 u74 74)⟩,⟨(R u32 Z1535 32),Z4923,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2254 48),(R (R Z6061 u6 6) u34 34),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3211,(R (R (R Z6908 u6 6) u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z771,Z4282,(R (R Z7695 u34 34) u89 89),Z771⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5173,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2453,Z6344,Z2453,Z2453⟩,⟨Z3465,(R (R Z7044 u10 10) u74 74),Z3465,Z3465⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4474,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1954,Z5362,Z1954,Z1954⟩,⟨(R (R Z2783 u114 114) u117 117),Z6620,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3686,(R (R Z7193 u10 10) u74 74),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3761,(R (R (R Z7231 u10 10) u74 74) u85 85),Z185⟩,⟨(R u32 Z1203 32),Z4550,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2007,Z5416,Z2007,Z2007⟩,⟨(R u119 Z2867 119),(R (R Z6724 u4 4) u6 6),(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z392,Z4002,(R Z7346 u89 89),Z392⟩,⟨Z1413,Z4734,Z1413,Z1413⟩,⟨(R (R Z2185 u74 74) u110 110),Z5704,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3061,(R (R Z6830 u4 4) u89 89),Z3061,Z3061⟩⟩,⟨⟨Z654,Z4172,(R Z7594 u34 34),Z654⟩,⟨(R u32 Z1580 32),Z5053,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2308,Z6150,Z2308,Z2308⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6968 u6 6),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z936,Z4334,(R Z7739 u34 34),Z936⟩,⟨Z1826,Z5217,Z1826,Z1826⟩,⟨(R u112 Z2484 112),(R (R Z6450 u85 85) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3543,(R (R Z7107 u85 85) u89 89),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z276,Z3826,(R (R (R Z7251 u10 10) u34 34) u74 74),Z276⟩,⟨(R u96 Z1242 96),Z4594,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),Z5463,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u125 (R u113 Z2936 113) 125),(R (R (R Z6748 u4 4) u10 10) u74 74),(R u125 (R u113 Z2936 113) 125),(R u125 (R u113 Z2936 113) 125)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4054,Z7395,(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z4770,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2212,Z5800,Z2212,Z2212⟩,⟨Z3101,(R Z6854 u4 4),Z3101,Z3101⟩⟩,⟨⟨(R Z695 u6 6),Z4214,(R (R Z7637 u85 85) u89 89),(R Z695 u6 6)⟩,⟨(R u32 Z1630 32),Z5072,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2352 48),(R (R Z6208 u10 10) u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3393,(R (R Z6987 u6 6) u89 89),Z3393,Z3393⟩⟩,⟨⟨Z1021,Z4384,Z7776,Z1021⟩,⟨Z1859,Z5258,Z1859,Z1859⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6524 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3614,Z7137,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z320,Z3861,(R (R Z7273 u10 10) u74 74),Z320⟩,⟨(R (R Z1355 u82 82) u89 89),Z4638,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2071 112),Z5502,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2991,(R (R Z6769 u4 4) u34 34),Z2991,Z2991⟩⟩,⟨⟨(R Z564 u67 67),Z4088,(R Z7438 u89 89),(R Z564 u67 67)⟩,⟨(R u125 Z1508 125),Z4910,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨Z2236,(R (R Z5992 u4 4) u34 34),Z2236,Z2236⟩,⟨Z3158,(R Z6893 u6 6),Z3158,Z3158⟩⟩,⟨⟨Z746,Z4254,(R Z7665 u85 85),Z746⟩,⟨(R u96 Z1649 96),Z5141,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),Z6264,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3445,(R Z7014 u6 6),Z3445,Z3445⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4438,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1899,Z5304,Z1899,Z1899⟩,⟨Z2750,Z6574,Z2750,Z2750⟩,⟨Z3660,(R (R (R Z7177 u10 10) u74 74) u89 89),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z3883,(R Z7322 u34 34),(R Z349 u67 67)⟩,⟨Z1378,Z4686,Z1378,Z1378⟩,⟨Z2131,Z5619,Z2131,Z2131⟩,⟨Z3029,(R (R Z6808 u4 4) u34 34),Z3029,Z3029⟩⟩,⟨⟨Z618,Z4130,Z7476,Z618⟩,⟨(R u96 Z1549 96),Z4940,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2261 48),(R Z6066 u6 6),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u125 (R u119 Z3248 119) 125),(R (R (R Z6912 u6 6) u10 10) u74 74),(R u125 (R u119 Z3248 119) 125),(R u125 (R u119 Z3248 119) 125)⟩⟩,⟨⟨Z775,Z4292,(R Z7700 u89 89),Z775⟩,⟨(R (R Z1761 u66 66) u114 114),Z5184,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2460 48),(R Z6409 u34 34),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3500,(R (R Z7048 u10 10) u74 74),Z3500,Z3500⟩⟩,⟨⟨(R Z1147 u82 82),Z4490,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1962,Z5376,Z1962,Z1962⟩,⟨(R u119 Z2822 119),Z6648,(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3703,(R (R Z7197 u10 10) u74 74),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3765,(R (R (R Z7236 u10 10) u74 74) u85 85),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1212 32),Z4562,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2014,Z5436,Z2014,Z2014⟩,⟨(R u119 Z2873 119),(R (R Z6729 u4 4) u6 6),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z403,Z4012,(R Z7351 u89 89),Z403⟩,⟨(R u32 Z1420 32),Z4738,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2192,Z5720,Z2192,Z2192⟩,⟨Z3080,(R (R Z6837 u4 4) u89 89),Z3080,Z3080⟩⟩,⟨⟨Z659,Z4184,Z7603,Z659⟩,⟨(R u96 Z1600 96),Z5060,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2319 u61 61),(R (R Z6181 u10 10) u74 74),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3328,(R (R Z6973 u6 6) u85 85),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4346,(R Z7745 u34 34),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1845,Z5224,Z1845,Z1845⟩,⟨(R u113 Z2518 113),(R Z6464 u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3559,(R Z7112 u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z288,Z3830,(R (R Z7257 u10 10) u74 74),Z288⟩,⟨Z1250,Z4602,Z1250,Z1250⟩,⟨(R u48 Z2041 48),Z5468,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2962,(R (R (R (R Z6753 u4 4) u10 10) u74 74) u89 89),Z2962,Z2962⟩⟩,⟨⟨Z541,Z4062,Z7416,Z541⟩,⟨(R u96 Z1458 96),Z4778,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2219,Z5859,Z2219,Z2219⟩,⟨(R u125 Z3134 125),(R Z6861 u4 4),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4222,(R (R Z7644 u34 34) u85 85),(R (R Z720 u74 74) u110 110)⟩,⟨(R u32 Z1634 32),Z5097,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2362 48),(R (R Z6224 u10 10) u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3399,(R (R Z6994 u6 6) u34 34),Z3399,Z3399⟩⟩,⟨⟨Z1025,Z4398,Z7785,Z1025⟩,⟨Z1865,Z5262,Z1865,Z1865⟩,⟨Z2674,(R Z6536 u34 34),Z2674,Z2674⟩,⟨Z3618,Z7142,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3866,(R (R Z7280 u10 10) u74 74),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1359 u74 74) u82 82),Z4650,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2079,Z5583,Z2079,Z2079⟩,⟨(R Z2997 u114 114),(R Z6777 u4 4),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z588 u10 10),Z4096,(R Z7444 u34 34),(R Z588 u10 10)⟩,⟨(R u32 Z1521 32),Z4914,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2240,(R Z6012 u4 4),Z2240,Z2240⟩,⟨(R Z3181 u61 61),(R Z6898 u6 6),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z761,Z4266,(R Z7676 u85 85),Z761⟩,⟨(R u96 Z1653 96),Z5145,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2430 112),Z6288,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3451,(R Z7025 u6 6),Z3451,Z3451⟩⟩,⟨⟨Z1095,Z4448,Z1095,Z1095⟩,⟨(R Z1922 u117 117),Z5331,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2757 u50 50),Z6584,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3670,(R (R Z7181 u10 10) u74 74),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u6 6),Z3974,Z7327,(R (R Z374 u4 4) u6 6)⟩,⟨Z1395,Z4694,Z1395,Z1395⟩,⟨Z2136,Z5638,Z2136,Z2136⟩,⟨Z3041,(R Z6815 u4 4),Z3041,Z3041⟩⟩,⟨⟨Z634,Z4146,(R (R Z7567 u85 85) u89 89),Z634⟩,⟨(R u96 Z1559 96),Z4956,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2275 112),(R Z6081 u6 6),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u125 (R u119 Z3252 119) 125),(R (R Z6934 u6 6) u85 85),(R u125 (R u119 Z3252 119) 125),(R u125 (R u119 Z3252 119) 125)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4306,(R Z7707 u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z5194,Z1770,Z1770⟩,⟨(R u48 Z2466 48),Z6417,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3506,(R Z7056 u85 85),Z3506,Z3506⟩⟩,⟨⟨Z1159,Z4506,Z1159,Z1159⟩,⟨(R Z1971 u110 110),Z5383,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z6682,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,⟨Z3708,(R (R (R Z7216 u10 10) u74 74) u89 89),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z3773,(R (R (R Z7241 u10 10) u74 74) u89 89),(R u65 Z221 65)⟩,⟨(R u32 Z1219 32),Z4570,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2018,Z5444,Z2018,Z2018⟩,⟨Z2882,(R (R Z6736 u4 4) u85 85),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z447 65),Z4026,(R Z7357 u34 34),(R u65 Z447 65)⟩,⟨(R u32 Z1430 32),Z4757,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2201,Z5744,Z2201,Z2201⟩,⟨Z3087,(R (R Z6842 u4 4) u34 34),Z3087,Z3087⟩⟩,⟨⟨Z667,Z4196,Z7616,Z667⟩,⟨(R u96 Z1604 96),Z5064,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u125 Z2337 125),(R (R (R Z6188 u10 10) u74 74) u85 85),(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3337,(R (R Z6977 u6 6) u85 85),Z3337,Z3337⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4358,(R Z7752 u34 34),(R (R Z985 u67 67) u115 115)⟩,⟨Z1850,Z5236,Z1850,Z1850⟩,⟨Z2628,(R Z6484 u85 85),Z2628,Z2628⟩,⟨Z3566,(R Z7122 u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3847,(R (R Z7262 u10 10) u74 74),(R Z295 u66 66)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4614,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z5480,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z6757 u4 4) u10 10) u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z548,Z4070,(R (R Z7424 u34 34) u85 85),Z548⟩,⟨Z1472,Z4854,Z1472,Z1472⟩,⟨Z2226,Z5871,Z2226,Z2226⟩,⟨(R u125 Z3141 125),(R Z6872 u4 4),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z735,Z4232,(R (R Z7649 u34 34) u85 85),Z735⟩,⟨(R u32 Z1639 32),Z5116,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2402 48),Z6241,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3430,(R Z7003 u6 6),Z3430,Z3430⟩⟩,⟨⟨(R Z1037 u82 82),Z4418,Z7798,(R Z1037 u82 82)⟩,⟨Z1869,Z5266,Z1869,Z1869⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6543 u34 34),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3647,Z7152,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z334,Z3875,(R (R Z7290 u10 10) u74 74),Z334⟩,⟨Z1369,Z4662,Z1369,Z1369⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5597,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3006,(R (R Z6783 u4 4) u34 34),Z3006,Z3006⟩⟩,⟨⟨Z600,Z4110,Z7456,Z600⟩,⟨(R u32 Z1531 32),Z4919,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2247 48),(R (R (R Z6036 u6 6) u10 10) u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u125 Z3191 125),(R (R (R Z6904 u6 6) u10 10) u74 74),(R u125 Z3191 125),(R u125 Z3191 125)⟩⟩,⟨⟨Z765,Z4274,(R (R Z7690 u34 34) u89 89),Z765⟩,⟨(R u96 Z1657 96),Z5158,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),Z6316,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3460,(R (R Z7040 u10 10) u74 74),Z3460,Z3460⟩⟩,⟨⟨(R u18 Z1102 18),Z4462,(R u18 Z1102 18),(R u18 Z1102 18)⟩,⟨Z1932,Z5351,Z1932,Z1932⟩,⟨Z2776,Z6606,Z2776,Z2776⟩,⟨Z3680,(R (R Z7189 u10 10) u74 74),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),Z3982,(R (R Z7333 u34 34) u85 85),(R (R Z379 u4 4) u6 6)⟩,⟨Z1405,Z4714,Z1405,Z1405⟩,⟨(R Z2159 u10 10),Z5649,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3049 u115 115),(R (R Z6820 u4 4) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z645,Z4154,(R Z7580 u89 89),Z645⟩,⟨Z1572,Z4979,Z1572,Z1572⟩,⟨(R u112 Z2285 112),Z6120,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3264,(R Z6939 u6 6),Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4316,(R Z7721 u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5202,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z6425,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3517,Z7061,Z3517,Z3517⟩⟩,⟨⟨(R u119 Z1181 119),Z4518,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1976 u110 110),Z5391,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2840,(R (R (R (R Z6714 u4 4) u6 6) u10 10) u74 74),Z2840,Z2840⟩,⟨Z3735,(R (R Z7220 u10 10) u74 74),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38881 ok38881)
