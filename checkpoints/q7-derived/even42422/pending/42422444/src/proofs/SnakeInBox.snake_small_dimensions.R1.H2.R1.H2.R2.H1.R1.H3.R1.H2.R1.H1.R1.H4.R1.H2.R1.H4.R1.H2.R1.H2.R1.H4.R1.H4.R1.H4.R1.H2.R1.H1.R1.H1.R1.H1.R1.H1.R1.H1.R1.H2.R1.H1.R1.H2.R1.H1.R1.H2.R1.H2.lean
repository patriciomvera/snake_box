import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s29545 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1144006675268616232) (lf 286731) (lf 286731)) (node (lf 3288703017) (lf 1157509776025010188) (lf 3288703017) (lf 3288703017)) (node (lf 1522263958689046594) (lf 891790799464349710) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 17114816735) (lf 1099008059235991602) (lf 17114816735) (lf 17114816735))) (node (node (lf 113811198713999) (lf 963883580894396494) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639449) (lf 17248878696) (lf 3825639449) (lf 3825639449)) (node (lf 1126021967331803290) (lf 134148338384916) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3440925)) (node (node (lf 14698127515) (lf 9371783744745506291740) (lf 14698127515) (lf 14698127515)) (node (lf 17114325175) (lf 9224065665972369047560) (lf 17114325175) (lf 17114325175)) (node (lf 16846266603) (lf 134150754304026) (lf 16846266603) (lf 16846266603)) (lf 3342675)) (node (node (lf 26940786663461) (lf 9371909858729212428340) (lf 26940786663461) (lf 26940786663461)) (node (lf 113813212455051) (lf 7453232280287582666764) (lf 113813212455051) (lf 113813212455051)) (node (lf 1135043461982863540) (lf 134151559610406) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 734170311808974864))) (node (node (node (lf 92369178460297) (lf 1144008874291871788) (lf 92369178460297) (lf 92369178460297)) (node (lf 32439284441139) (lf 141300800765972) (lf 32439284441139) (lf 32439284441139)) (node (lf 52232641470535) (lf 82471291109396) (lf 52232641470535) (lf 52232641470535)) (node (lf 3252619) (lf 137447141720146) (lf 3252619) (lf 3252619))) (node (node (lf 792713258540826760) (lf 1144034163059310682) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1531963) (lf 141300532396102) (lf 1531963) (lf 1531963)) (node (lf 6376054863) (lf 8560036930209727168534) (lf 6376054863) (lf 6376054863)) (lf 3522857)) (node (node (lf 85837127663781805736280076) (lf 9371783751342576058408) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515697) (lf 9127215112) (lf 1515697) (lf 1515697)) (node (lf 139104396091565) (lf 9224416956638909235226) (lf 139104396091565) (lf 139104396091565)) (lf 3228003)) (node (node (lf 128104984289447) (lf 9298122885732774887482) (lf 128104984289447) (lf 128104984289447)) (node (lf 15906480331) (lf 1098955282677383180) (lf 15906480331) (lf 15906480331)) (node (lf 113643749955257345633878072) (lf 13556596786) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1116982327450206224))) (node (node (node (lf 15944059559947) (lf 1080962877555081268) (lf 15944059559947) (lf 15944059559947)) (node (lf 103366442524836) (lf 141297311465494) (lf 103366442524836) (lf 103366442524836)) (node (lf 8120901719) (lf 91264968343572) (lf 8120901719) (lf 8120901719)) (lf 3326217)) (node (node (lf 152835740336151) (lf 9371765723749927010320) (lf 152835740336151) (lf 152835740336151)) (node (lf 1548349) (lf 141304022384758) (lf 1548349) (lf 1548349)) (node (lf 106390194915959185433296928) (lf 1044917583901769750) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359035)) (node (node (lf 122058542629006) (lf 8043591158634331406380) (lf 122058542629006) (lf 122058542629006)) (node (lf 1777863) (lf 9002920909869565952008) (lf 1777863) (lf 1777863)) (node (lf 139653681889454) (lf 127554355527716) (lf 139653681889454) (lf 139653681889454)) (lf 3506545)) (node (node (lf 90673421238059478307602444) (lf 9372081008709192351820) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448523) (lf 82472901722126) (lf 14027448523) (lf 14027448523)) (node (lf 140204713140443) (lf 129755928952906) (lf 140204713140443) (lf 140204713140443)) (lf 1080953530968047640))) (node (node (node (lf 918820095555379338) (lf 963872585778118714) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 65424633159703) (lf 11140382753) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905995) (lf 134148203626516) (lf 52232909905995) (lf 52232909905995)) (lf 3277077)) (node (node (lf 84626873552489231146975240) (lf 9371864807339775852568) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980091061) (lf 6051207670890045292552) (lf 16980091061) (lf 16980091061)) (node (lf 66528037642281) (lf 738675004639838234) (lf 66528037642281) (lf 66528037642281)) (lf 3293511)) (node (node (lf 99517413531813) (lf 9371864818334892130348) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 7305586270103599759372) (lf 1663051) (lf 1663051)) (node (lf 68727597867093) (lf 909817290185850916) (lf 68727597867093) (lf 68727597867093)) (lf 3539321)) (node (node (lf 34637770711055) (lf 9372063014101892137072) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965263) (lf 111060204470286) (lf 7583965263) (lf 7583965263)) (node (lf 114852675792889672121417788) (lf 16375529588) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1134992876326117404)))) (node (node (node (node (lf 1335435) (lf 837764099630121004) (lf 1335435) (lf 1335435)) (node (lf 7583703081) (lf 1157554856002420748) (lf 7583703081) (lf 7583703081)) (node (lf 64327403610195) (lf 909805197973864462) (lf 64327403610195) (lf 64327403610195)) (node (lf 1056895) (lf 9002920943954426413126) (lf 1056895) (lf 1056895))) (node (node (lf 927837190414786698) (lf 963886879429279828) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639513) (lf 966689) (lf 8120639513) (lf 8120639513)) (node (lf 8389369947) (lf 6125057705276382412822) (lf 8389369947) (lf 8389369947)) (lf 3178789)) (node (node (lf 120407060603019) (lf 8855392004271011168284) (lf 120407060603019) (lf 120407060603019)) (node (lf 516145) (lf 7305649318299359805448) (lf 516145) (lf 516145)) (node (lf 16846250187) (lf 84667898675226) (lf 16846250187) (lf 16846250187)) (lf 3391835)) (node (node (lf 26940786663433) (lf 9371900852629469298742) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053955576194228362) (lf 747674511876603916) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 69827109511255) (lf 1044926379994791974) (lf 69827109511255) (lf 69827109511255)) (lf 774708755769425936))) (node (node (node (lf 5033271307) (lf 918829992434565166) (lf 5033271307) (lf 5033271307)) (node (lf 1482805) (lf 141303619682324) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 84667898478612) (lf 47834326425623) (lf 47834326425623)) (lf 3326211)) (node (node (lf 10403111059) (lf 1144046257687216240) (lf 10403111059) (lf 10403111059)) (node (lf 67623924949019) (lf 1157562556744679498) (lf 67623924949019) (lf 67623924949019)) (node (lf 14967070927) (lf 10066739222) (lf 14967070927) (lf 14967070927)) (lf 3359023)) (node (node (lf 103364630364300) (lf 9298140890235679752232) (lf 103364630364300) (lf 103364630364300)) (node (lf 581699) (lf 127552476479496) (lf 581699) (lf 581699)) (node (lf 1135039063399415980) (lf 747687701452734500) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3178857)) (node (node (lf 128104447385737) (lf 9371927876426256826426) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027432077) (lf 9002920912068589207564) (lf 14027432077) (lf 14027432077)) (node (lf 1153058410180968632) (lf 16375513138) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 734172511369134104))) (node (node (node (lf 42334217707533) (lf 837769597188259894) (lf 42334217707533) (lf 42334217707533)) (node (lf 134153036538020) (lf 141297579606042) (lf 134153036538020) (lf 134153036538020)) (node (lf 8120901657) (lf 1125991174495322132) (lf 8120901657) (lf 8120901657)) (lf 3293453)) (node (node (lf 10268893331) (lf 9372062961325334003728) (lf 10268893331) (lf 10268893331)) (node (lf 8389107771) (lf 78074452492296) (lf 8389107771) (lf 8389107771)) (node (lf 1777873) (lf 7453376400973216923670) (lf 1777873) (lf 1777873)) (lf 3350935)) (node (node (lf 270353) (lf 9371756731943835041836) (lf 270353) (lf 270353)) (node (lf 14027382921) (lf 6051171644292049518604) (lf 14027382921) (lf 14027382921)) (node (lf 13577380161132188794928) (lf 137449960325156) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3309941)) (node (node (lf 103915460010125) (lf 9372062998708729348180) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439695047) (lf 675618017350172686) (lf 122609439695047) (lf 122609439695047)) (node (lf 140204578857179) (lf 15570108498) (lf 140204578857179) (lf 140204578857179)) (lf 756694358065217564))) (node (node (node (lf 1171471) (lf 1135009371618508858) (lf 1171471) (lf 1171471)) (node (lf 855785096552431766) (lf 141298385207334) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 50033349713947) (lf 1044943972181000212) (lf 50033349713947) (lf 50033349713947)) (lf 3277079)) (node (node (lf 119307280507017) (lf 9372026936926361485336) (lf 119307280507017) (lf 119307280507017)) (node (lf 9298010295745849426076) (lf 7305586267904576503816) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 197920146923560) (lf 9224110711864247484442) (lf 197920146923560) (lf 197920146923560)) (lf 3293515)) (node (node (lf 1368103) (lf 9298140892434703007788) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 675616917838544908) (lf 58829979623499) (lf 58829979623499)) (node (lf 1675407239156768820) (lf 90167872995364) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3277179)) (node (node (lf 11879702695) (lf 17247944737) (lf 11879702695) (lf 11879702695)) (node (lf 7583965201) (lf 134149948997646) (lf 7583965201) (lf 7583965201)) (node (lf 139105067180221) (lf 108857154650162) (lf 139105067180221) (lf 139105067180221)) (lf 783718705078321192)))) (node (node (node (node (lf 22541666230281) (lf 954857689941966892) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702673) (lf 17248141326) (lf 11879702673) (lf 11879702673)) (node (lf 64327135158293) (lf 747680004065902612) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105599) (lf 1098987168649347142) (lf 2105599) (lf 2105599))) (node (node (lf 44531361882121) (lf 981902377450422358) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711622839) (lf 17249026170) (lf 16711622839) (lf 16711622839)) (node (lf 6241820701) (lf 738672807764066326) (lf 6241820701) (lf 6241820701)) (lf 3309861)) (node (node (lf 12550627467) (lf 9371927859933582409756) (lf 12550627467) (lf 12550627467)) (node (lf 96718788214909369626001440) (lf 738665113598590984) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 68727060930637) (lf 1125984577425653786) (lf 68727060930637) (lf 68727060930637)) (lf 3408225)) (node (node (lf 57727112224777) (lf 9298276005921082507318) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162635) (lf 9395912716) (lf 59928820162635) (lf 59928820162635)) (node (lf 1684415537923154006) (lf 891803993603883046) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 837759150552727568))) (node (node (node (lf 9597722763) (lf 1135002774548742190) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 10066599958) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 747687700647411732) (lf 119311441649815) (lf 119311441649815)) (lf 3482023)) (node (node (lf 46732801155093) (lf 1144052854756982908) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001394393243) (lf 17247944786) (lf 138001394393243) (lf 138001394393243)) (node (lf 17114587351) (lf 127553416003606) (lf 17114587351) (lf 17114587351)) (lf 3162419)) (node (node (lf 14966546583) (lf 9372080988917983051816) (lf 14966546583) (lf 14966546583)) (node (lf 1736908) (lf 137448081276936) (lf 1736908) (lf 1736908)) (node (lf 17114734799) (lf 8707610890496253411364) (lf 17114734799) (lf 17114734799)) (lf 3457387)) (node (node (lf 8560081976655523119240) (lf 9372062984415078187066) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1695823) (lf 1062926485793112076) (lf 1695823) (lf 1695823)) (node (lf 2056315) (lf 13288226886) (lf 2056315) (lf 2056315)) (lf 810737553325326360))) (node (node (node (lf 95117487743115) (lf 963870386754863158) (lf 95117487743115) (lf 95117487743115)) (node (lf 34638307680295) (lf 1157554856941944858) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384921) (lf 671764) (lf 14564384921) (lf 14564384921)) (lf 3244303)) (node (node (lf 14429659287) (lf 9371702677753190219800) (lf 14429659287) (lf 14429659287)) (node (lf 4094009373) (lf 738665108095533064) (lf 4094009373) (lf 4094009373)) (node (lf 876611) (lf 909809593604456470) (lf 876611) (lf 876611)) (lf 3473729)) (node (node (lf 417827) (lf 7527109346167288709164) (lf 417827) (lf 417827)) (node (lf 1908945) (lf 9395404812) (lf 1908945) (lf 1908945)) (node (lf 16175177937) (lf 1062939679261081636) (lf 16175177937) (lf 16175177937)) (lf 3277175)) (node (node (lf 846773498580074636) (lf 9372026971011221946454) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439694991) (lf 9002704740385986658318) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372081034555501002938) (lf 16778215506) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 819744752848519196))) (node (node (node (lf 43433863536651) (lf 963882481382768716) (lf 43433863536651) (lf 43433863536651)) (node (lf 855785096552431766) (lf 17248600134) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 104576584825608357357895706) (lf 1044946171204288532) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3424537)) (node (node (lf 972878684850667656) (lf 9371702679952213475356) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228309039) (lf 675614718815289352) (lf 4228309039) (lf 4228309039)) (node (lf 16712016041) (lf 9002758790178584969242) (lf 16712016041) (lf 16712016041)) (lf 3490125)) (node (node (lf 1324087979945549858) (lf 9372062976718496792620) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 58829174300683) (lf 6125057699778824273932) (lf 58829174300683) (lf 58829174300683)) (node (lf 136905641320629) (lf 9003074047650059616292) (lf 136905641320629) (lf 136905641320629)) (lf 3473789)) (node (node (lf 11745419407) (lf 17248092168) (lf 11745419407) (lf 11745419407)) (node (lf 14027448465) (lf 78070828908558) (lf 14027448465) (lf 14027448465)) (node (lf 1153060609606975676) (lf 111056177938482) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 918826693899681832)))) (node (node (node (node (lf 1188972293469110281) (lf 1080958479508570156) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 16174686381) (lf 270356) (lf 16174686381) (lf 16174686381)) (node (lf 16376332501) (lf 909809593067159572) (lf 16376332501) (lf 16376332501)) (node (lf 3162371) (lf 1044946172144058442) (lf 3162371) (lf 3162371))) (node (node (lf 82209907429036952849055752) (lf 1144031964036055126) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416524441) (lf 141303082745906) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 91269531746326) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 1286173) (lf 6641602578033813061672) (lf 1286173) (lf 1286173)) (node (lf 2105535) (lf 747672310437429256) (lf 2105535) (lf 2105535)) (node (lf 13429788193594314408012) (lf 9224263834251578359834) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3514795)) (node (node (lf 101716168335525) (lf 8855355991966666555450) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249052440094493458444) (lf 9396207628) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 2039929) (lf 1044926380934758438) (lf 2039929) (lf 2039929)) (lf 963859940119330832))) (node (node (node (lf 13624270987) (lf 927840490224205876) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 1157533965952270358) (lf 64324987297813) (lf 64324987297813)) (node (lf 122060287959190) (lf 1062939679260966932) (lf 122060287959190) (lf 122060287959190)) (lf 3178761)) (node (node (lf 1243039680132481045) (lf 9371702673355143708688) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1126004373065261210) (lf 127551268519969) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 2089183) (lf 137449020801046) (lf 2089183) (lf 2089183)) (lf 3326259)) (node (node (lf 14966513807) (lf 7527082324569524437036) (lf 14966513807) (lf 14966513807)) (node (lf 1468220762757849154) (lf 74774709944328) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 139654084772046) (lf 11006263332) (lf 139654084772046) (lf 139654084772046)) (lf 3408241)) (node (node (lf 1417261) (lf 9150666036628746534988) (lf 1417261) (lf 1417261)) (node (lf 12322848423588720623686) (lf 78070828662798) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 69827243499579) (lf 13288521798) (lf 69827243499579) (lf 69827243499579)) (lf 927831143637172248))) (node (node (node (lf 112710479126669) (lf 1135007172595253302) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424633258007) (lf 11006910500) (lf 65424633258007) (lf 65424633258007)) (node (lf 2040025) (lf 966676) (lf 2040025) (lf 2040025)) (lf 3490065)) (node (node (lf 14429905047) (lf 9371720692151699734552) (lf 14429905047) (lf 14429905047)) (node (lf 12685107373) (lf 891787497707831304) (lf 12685107373) (lf 12685107373)) (node (lf 1925283) (lf 1062931983351250966) (lf 1925283) (lf 1925283)) (lf 3162439)) (node (node (lf 29140078370853) (lf 9297996777246626889772) (lf 29140078370853) (lf 29140078370853)) (node (lf 1908873) (lf 76973732954124) (lf 1908873) (lf 1908873)) (node (lf 9445818463007429755056) (lf 7453376408669798318116) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3424633)) (node (node (lf 1062952877763625100) (lf 9298239996915272777818) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966972559) (lf 91268994875406) (lf 14966972559) (lf 14966972559)) (node (lf 2072701) (lf 137454523727976) (lf 2072701) (lf 2072701)) (lf 963859940924637212))) (node (node (node (lf 1216014783430647818) (lf 1117004868713644108) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 3825655849) (lf 671777) (lf 3825655849) (lf 3825655849)) (node (lf 138003407790235) (lf 1062977062656868372) (lf 138003407790235) (lf 138003407790235)) (lf 3277083)) (node (node (lf 1270064574820999178) (lf 9371756723147742019612) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 1564859) (lf 7453178234893030866952) (lf 1564859) (lf 1564859)) (node (lf 7315742795) (lf 111061009776666) (lf 7315742795) (lf 7315742795)) (lf 3195219)) (node (node (lf 95668787273890) (lf 9372026949020989390894) (lf 95668787273890) (lf 95668787273890)) (node (lf 99740291179273090748661770) (lf 8707601870102859120652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104933028021) (lf 111061815083046) (lf 139104933028021) (lf 139104933028021)) (lf 3383707)) (node (node (lf 3288719405) (lf 1157559253780561928) (lf 3288719405) (lf 3288719405)) (node (lf 1974481) (lf 1125977980355887118) (lf 1974481) (lf 1974481)) (node (lf 14093889002893577470046) (lf 7919517746) (lf 14093889002893577470046) (lf 14093889002893577470046)) (lf 981877088682983464))))) (node (node (node (node (node (lf 548875) (lf 783720904101576748) (lf 548875) (lf 548875)) (node (lf 3288702993) (lf 9395511308) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157712302146) (lf 909805195557945358) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 17114816703) (lf 137447141720114) (lf 17114816703) (lf 17114816703))) (node (node (lf 11745222795) (lf 981897979403911246) (lf 11745222795) (lf 11745222795)) (node (lf 8120639541) (lf 17248911468) (lf 8120639541) (lf 8120639541)) (node (lf 137453651968154) (lf 1126034055449444372) (lf 137453651968154) (lf 137453651968154)) (lf 3473693)) (node (node (lf 102814874558611) (lf 7822338307344378200092) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564847) (lf 6125057697579801018376) (lf 1564847) (lf 1564847)) (node (lf 15906726091) (lf 10335731738) (lf 15906726091) (lf 15906726091)) (lf 3391829)) (node (node (lf 31338833174565) (lf 9372026952319524274228) (lf 31338833174565) (lf 31338833174565)) (node (lf 129206375243915) (lf 747674509460684812) (lf 129206375243915) (lf 129206375243915)) (node (lf 1117027414004367540) (lf 11141038118) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 734172510832263184))) (node (node (node (lf 1138699) (lf 810743601377476654) (lf 1138699) (lf 1138699)) (node (lf 1378131176279400482) (lf 17247649812) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 65427317907539) (lf 747682203089190932) (lf 65427317907539) (lf 65427317907539)) (node (lf 3260675) (lf 1126027458379694184) (lf 3260675) (lf 3260675))) (node (node (lf 936845489248256140) (lf 1117024659922944112) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 67624059232307) (lf 1157552660871446598) (lf 67624059232307) (lf 67624059232307)) (node (lf 8523604055) (lf 8707610882799672016918) (lf 8523604055) (lf 8523604055)) (lf 3391789)) (node (node (lf 85837127663781805736230924) (lf 9371864816135868874792) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105529) (lf 108860778528776) (lf 2105529) (lf 2105529)) (node (lf 132507057627309) (lf 9003074042152501477402) (lf 132507057627309) (lf 132507057627309)) (lf 3260771)) (node (node (lf 101716168335497) (lf 9371909862027747311674) (lf 101716168335497) (lf 101716168335497)) (node (lf 13758980237) (lf 76973733199884) (lf 13758980237) (lf 13758980237)) (node (lf 136905641238713) (lf 671794) (lf 136905641238713) (lf 136905641238713)) (lf 1134986279256350736))) (node (node (node (lf 42332338626571) (lf 1116991674574110772) (lf 42332338626571) (lf 42332338626571)) (node (lf 1098981675520925860) (lf 10335035418) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401625) (lf 1044926379994693652) (lf 5973401625) (lf 5973401625)) (lf 3178765)) (node (node (lf 152837887819799) (lf 9371864802941729341456) (lf 152837887819799) (lf 152837887819799)) (node (lf 4094124085) (lf 76974940848136) (lf 4094124085) (lf 4094124085)) (node (lf 1827033) (lf 1062931982679687190) (lf 1827033) (lf 1827033)) (lf 3391803)) (node (node (lf 122058542596238) (lf 8855247897879028072492) (lf 122058542596238) (lf 122058542596238)) (node (lf 1908935) (lf 1044909888260341768) (lf 1908935) (lf 1908935)) (node (lf 1974385) (lf 129753378816036) (lf 1974385) (lf 1974385)) (lf 3539313)) (node (node (lf 97318390243469) (lf 9372081009808703979598) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 675618014934253582) (lf 114912858300559) (lf 114912858300559)) (node (lf 140204713140411) (lf 134153975529546) (lf 140204713140411) (lf 140204713140411)) (lf 1116982327987077144))) (node (node (node (lf 918828891648401546) (lf 981886984287633466) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93696104730989123407757334) (lf 17248337958) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232909905947) (lf 7919255572) (lf 52232909905947) (lf 52232909905947)) (lf 3293461)) (node (node (lf 84628054252200188107210772) (lf 9371900836136794882072) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12684992669) (lf 6124994647185017716744) (lf 12684992669) (lf 12684992669)) (node (lf 197920146980969) (lf 7453223280784909303834) (lf 197920146980969) (lf 197920146980969)) (lf 3342663)) (node (node (lf 94569275629730) (lf 9371900847131911159852) (lf 94569275629730) (lf 94569275629730)) (node (lf 50033081294923) (lf 7453160222693544607756) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727597867061) (lf 8707773020082839044132) (lf 68727597867061) (lf 68727597867061)) (lf 3187075)) (node (node (lf 1360121175547961358) (lf 9372081028500401651824) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 5436465169) (lf 9530130446) (lf 5436465169) (lf 5436465169)) (node (lf 114852675792886373586534460) (lf 137455329034356) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1134996726765027356)))) (node (node (node (node (lf 1335443) (lf 918828887084204067) (lf 1335443) (lf 1335443)) (node (lf 7583703057) (lf 1157559254048997388) (lf 7583703057) (lf 7583703057)) (node (lf 48933972369429) (lf 1044913186795225102) (lf 48933972369429) (lf 48933972369429)) (node (lf 1056893) (lf 909835984299442246) (lf 1056893) (lf 1056893))) (node (node (lf 1187857) (lf 981901277938794580) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 1056886) (lf 12416639157) (lf 12416639157)) (node (lf 6241869853) (lf 90170020102166) (lf 6241869853) (lf 6241869853)) (lf 3195173)) (node (node (lf 120409073885339) (lf 9298113862040845713436) (lf 120409073885339) (lf 120409073885339)) (node (lf 499761) (lf 738665111182671880) (lf 499761) (lf 499761)) (node (lf 1941613) (lf 1044919782925025306) (lf 1941613) (lf 1941613)) (lf 3490139)) (node (node (lf 31338833174537) (lf 9371909859828724056118) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173263995018) (lf 9395650572) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 69827109511223) (lf 91267384360998) (lf 69827109511223) (lf 69827109511223)) (lf 783715955024183312))) (node (node (node (lf 1812062219) (lf 954858789453594670) (lf 1812062219) (lf 1812062219)) (node (lf 31339638579237) (lf 17247944724) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003799) (lf 1044919782924828692) (lf 65426781003799) (lf 65426781003799)) (lf 3350935)) (node (node (lf 10335994003) (lf 1135043456478969976) (lf 10335994003) (lf 10335994003)) (node (lf 11585104751533025091634) (lf 141302814277714) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 17114587355) (lf 108861718052886) (lf 17114587355) (lf 17114587355)) (lf 3408175)) (node (node (lf 12617752716) (lf 9371927866530652176424) (lf 12617752716) (lf 12617752716)) (node (lf 614467) (lf 129751499767816) (lf 614467) (lf 614467)) (node (lf 1080994218401956012) (lf 7305658340891777351716) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3211625)) (node (node (lf 128105521160329) (lf 9298239979323086733370) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323533) (lf 909804098462236684) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153058410180837560) (lf 966706) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 756694357796782104))) (node (node (node (lf 42334217805837) (lf 918834390481076278) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675520925860) (lf 1044919782924886042) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384981) (lf 409620) (lf 14564384981) (lf 14564384981)) (lf 3326221)) (node (node (lf 100615582834835) (lf 9372080975723843518480) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074925) (lf 7305550239107557474312) (lf 4094074925) (lf 4094074925)) (node (lf 2105561) (lf 8560181045397803286550) (lf 2105561) (lf 2105561)) (lf 3375425)) (node (node (lf 1335331) (lf 8855256905078282829868) (lf 1335331) (lf 1335331)) (node (lf 15638143175) (lf 78074720927756) (lf 15638143175) (lf 15638143175)) (node (lf 13577380161131920359472) (lf 909817289648783396) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3342709)) (node (node (lf 130304812884133) (lf 9372081013107238862932) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893198023) (lf 84671925010446) (lf 13893198023) (lf 13893198023)) (node (lf 140204578660539) (lf 15838576722) (lf 140204578660539) (lf 140204578660539)) (lf 774708756574732316))) (node (node (node (lf 25839664226315) (lf 1144016570873266234) (lf 25839664226315) (lf 25839664226315)) (node (lf 104465954168998) (lf 409633) (lf 104465954168998) (lf 104465954168998)) (node (lf 67626072694811) (lf 1098987168514752532) (lf 67626072694811) (lf 67626072694811)) (lf 3293463)) (node (node (lf 119309428007063) (lf 9298275989428408090648) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228341815) (lf 7453160220494521352200) (lf 4228341815) (lf 4228341815)) (node (lf 16712081641) (lf 91269800181786) (lf 16712081641) (lf 16712081641)) (lf 3342667)) (node (node (lf 30239724216359) (lf 9371927868729675431980) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829040082955) (lf 84671790792716) (lf 58829040082955) (lf 58829040082955)) (node (lf 1675405039931916340) (lf 1125990074984054820) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3375485)) (node (node (lf 11879702671) (lf 1157502079175065608) (lf 11879702671) (lf 11879702671)) (node (lf 14027448525) (lf 9530425358) (lf 14027448525) (lf 14027448525)) (node (lf 139104664527037) (lf 1044943972181000242) (lf 139104664527037) (lf 139104664527037)) (lf 810740302842593320)))) (node (node (node (node (lf 1188972293469110281) (lf 963864889196724268) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 16174686383) (lf 141296774594574) (lf 16174686383) (lf 16174686383)) (node (lf 12544200349672429731860) (lf 10066509844) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2105597) (lf 1044946171204354122) (lf 2105597) (lf 2105597))) (node (node (lf 82209907356971112272592904) (lf 1080981569252753494) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416622761) (lf 141300532297778) (lf 12416622761) (lf 12416622761)) (node (lf 8389369933) (lf 8560027923010472411158) (lf 8389369933) (lf 8389369933)) (lf 3326245)) (node (node (lf 14698111115) (lf 9372026939125384740892) (lf 14698111115) (lf 14698111115)) (node (lf 1564861) (lf 91268592222216) (lf 1564861) (lf 1564861)) (node (lf 68727060930605) (lf 8560181047596826542106) (lf 68727060930605) (lf 68727060930605)) (lf 3440993)) (node (node (lf 57727649128457) (lf 9372062982216054931510) (lf 57727649128457) (lf 57727649128457)) (node (lf 59929625469003) (lf 127552744914956) (lf 59929625469003) (lf 59929625469003)) (node (lf 1684415537923153974) (lf 909818389697478694) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 918823943845543952))) (node (node (node (lf 10403029131) (lf 819754099167117364) (lf 10403029131) (lf 10403029131)) (node (lf 64324987412517) (lf 10067386390) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609976533143) (lf 11006148628) (lf 122609976533143) (lf 122609976533143)) (lf 3514795)) (node (node (lf 46732801187861) (lf 1144052852273938499) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001528610971) (lf 141304022384722) (lf 138001528610971) (lf 138001528610971)) (node (lf 1827031) (lf 129752439291926) (lf 1827031) (lf 1827031)) (lf 3195187)) (node (node (lf 12819062927) (lf 6641611587432091074604) (lf 12819062927) (lf 12819062927)) (node (lf 1630279) (lf 909801896485994504) (lf 1630279) (lf 1630279)) (node (lf 17114734767) (lf 9002758795676143108132) (lf 17114734767) (lf 17114734767)) (lf 3244397)) (node (node (lf 8560118005452542083208) (lf 9372080998813587701818) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535523139655) (lf 9529622542) (lf 44535523139655) (lf 44535523139655)) (node (lf 69827377979483) (lf 127556637229126) (lf 69827377979483) (lf 69827377979483)) (lf 819744752580083736))) (node (node (node (lf 112710479093899) (lf 981884785264377910) (lf 112710479093899) (lf 112710479093899)) (node (lf 65425170161715) (lf 141297579900954) (lf 65425170161715) (lf 65425170161715)) (node (lf 1777877) (lf 15570108436) (lf 1777877) (lf 1777877)) (lf 3408145)) (node (node (lf 12282159251) (lf 6641602569237720039448) (lf 12282159251) (lf 12282159251)) (node (lf 8389107757) (lf 747672307484491784) (lf 8389107757) (lf 8389107757)) (node (lf 876579) (lf 909809596020375574) (lf 876579) (lf 876579)) (lf 3506497)) (node (node (lf 1351843) (lf 7896044227642150830124) (lf 1351843) (lf 1351843)) (node (lf 1712265) (lf 76969169551372) (lf 1712265) (lf 1712265)) (node (lf 16175177905) (lf 1098968476816916516) (lf 16175177905) (lf 16175177905)) (lf 3309943)) (node (node (lf 1062952877965025444) (lf 9298276023513268551766) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13893197967) (lf 693632415859687438) (lf 13893197967) (lf 13893197967)) (node (lf 9372081034554964132026) (lf 129757942218856) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 837759151358033948))) (node (node (node (lf 1215997189231337482) (lf 981896879892283468) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 104465886920854) (lf 13556596769) (lf 104465886920854) (lf 104465886920854)) (node (lf 138003676356811) (lf 1062960569982205972) (lf 138003676356811) (lf 138003676356811)) (lf 3473689)) (node (node (lf 118759605084296) (lf 6641602571436743295004) (lf 118759605084296) (lf 118759605084296)) (node (lf 8523341879) (lf 84671522357256) (lf 8523341879) (lf 8523341879)) (node (lf 136355549880488) (lf 747682208457998362) (lf 136355549880488) (lf 136355549880488)) (lf 3359055)) (node (node (lf 1324087980348203042) (lf 9372080991117006307372) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 58829979607051) (lf 90169349013516) (lf 58829979607051) (lf 58829979607051)) (node (lf 139104664576213) (lf 1125990074984349732) (lf 139104664576213) (lf 139104664576213)) (lf 3506557)) (node (node (lf 12819226767) (lf 1157533965012746248) (lf 12819226767) (lf 12819226767)) (node (lf 1712333) (lf 1044913185855258638) (lf 1712333) (lf 1712333)) (node (lf 1153060609606910140) (lf 111058593857586) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 927833893154439208)))) (node (node (node (node (lf 10268844169) (lf 1116987276527599660) (lf 10268844169) (lf 10268844169)) (node (lf 11879653521) (lf 2105364) (lf 11879653521) (lf 11879653521)) (node (lf 1761367) (lf 82468875190292) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 9003074068540780544074) (lf 3195139) (lf 3195139))) (node (node (lf 79724190736521) (lf 1080983768276009050) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622825) (lf 141303619682354) (lf 16711622825) (lf 16711622825)) (node (lf 6376087639) (lf 7305658333195195957270) (lf 6376087639) (lf 6376087639)) (lf 3309863)) (node (node (lf 15944730714125) (lf 9371765736944066543656) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548473) (lf 8560036922513145774088) (lf 1548473) (lf 1548473)) (node (lf 13429788191944845393964) (lf 1062934181703204890) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3539297)) (node (node (lf 92919941079177) (lf 9298077849736501100602) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249124504285802504204) (lf 137448349712396) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 66528440393833) (lf 9224416963235979001894) (lf 66528440393833) (lf 66528440393833)) (lf 981874338628845584))) (node (node (node (lf 13624369291) (lf 954862087988478004) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025198314593222676) (lf 141297311170582) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 999917878962077846) (lf 1098968476816801812) (lf 999917878962077846) (lf 999917878962077846)) (lf 3211529)) (node (node (lf 1243039680132513813) (lf 6641602564839673528336) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1126004373065261210) (lf 141302814392424) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 778333) (lf 891795194289471510) (lf 778333) (lf 778333)) (lf 3391797)) (node (node (lf 104463940632718) (lf 7600869300864496861228) (lf 104463940632718) (lf 104463940632718)) (node (lf 14430101703) (lf 7453376393276635529224) (lf 14430101703) (lf 14430101703)) (node (lf 139654084772014) (lf 108862657576996) (lf 139654084772014) (lf 139654084772014)) (lf 3441009)) (node (node (lf 33538124849165) (lf 9372026965513663807564) (lf 33538124849165) (lf 33538124849165)) (node (lf 100948774286038799349235726) (lf 1044913185855012878) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 67627146502203) (lf 137452242026566) (lf 67627146502203) (lf 67627146502203)) (lf 954852741401444376))) (node (node (node (lf 112711552868493) (lf 1144014371850010678) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307581975) (lf 17248321572) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777817) (lf 16778215444) (lf 1777817) (lf 1777817)) (lf 3522833)) (node (node (lf 963870386017198226) (lf 7600878297068635340824) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980091067) (lf 1044909887320129544) (lf 16980091067) (lf 16980091067)) (node (lf 1990819) (lf 1098960780370280470) (lf 1990819) (lf 1990819)) (lf 3211591)) (node (node (lf 1315075283132653602) (lf 9371783753541599313964) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 15638077577) (lf 6124994649384040972300) (lf 15638077577) (lf 15638077577)) (node (lf 16846332147) (lf 891802891676336164) (lf 16846332147) (lf 16846332147)) (lf 3449251)) (node (node (lf 8707709976289488437388) (lf 9298276025712291807322) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8191291231262545068174) (lf 8560036925811680657422) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727732084845) (lf 134156257230956) (lf 68727732084845) (lf 68727732084845)) (lf 981874339434151964))) (node (node (node (lf 113809185431691) (lf 1135019264605519907) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825655833) (lf 2105426) (lf 3825655833) (lf 3825655833)) (node (lf 137453853434058) (lf 1099005860212703252) (lf 137453853434058) (lf 137453853434058)) (lf 3293467)) (node (node (lf 10404369013426366930954) (lf 7896026204447548293148) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 17114325179) (lf 8559982879317617229832) (lf 17114325179) (lf 17114325179)) (node (lf 8255266891) (lf 10335436826) (lf 8255266891) (lf 8255266891)) (lf 3227987)) (node (node (lf 100066833784994) (lf 9372080992216517935150) (lf 100066833784994) (lf 100066833784994)) (node (lf 99740291233316286277107722) (lf 9002749775282748817420) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136905641074869) (lf 11140743206) (lf 136905641074869) (lf 136905641074869)) (lf 3441023)) (node (node (lf 3288719401) (lf 1157562552315494408) (lf 3288719401) (lf 3288719401)) (node (lf 1712273) (lf 7453376396575170412558) (lf 1712273) (lf 1712273)) (node (lf 115457138711704186634616894) (lf 137447141425202) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 1080956280485314600))))) (node (node (node (node (node (lf 141841429446666) (lf 810742501865848876) (lf 141841429446666) (lf 141841429446666)) (node (lf 7583703085) (lf 17248124940) (lf 7583703085) (lf 7583703085)) (node (lf 1522266157846519874) (lf 8560199055398266290190) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1153061709118423230) (lf 909835981883523142) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 13892706443) (lf 1080977171206242382) (lf 13892706443) (lf 13892706443)) (node (lf 3825541145) (lf 16375619700) (lf 3825541145) (lf 3825541145)) (node (lf 6241869909) (lf 137447141720084) (lf 6241869909) (lf 6241869909)) (lf 3490077)) (node (node (lf 120407060603027) (lf 9298077833243826683932) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325167) (lf 90169080578056) (lf 17114325167) (lf 17114325167)) (node (lf 2056427) (lf 137449289236506) (lf 2056427) (lf 2056427)) (lf 3424597)) (node (node (lf 22542605918217) (lf 9372080995515052818484) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398221003) (lf 8707610877302113878028) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1135041812513849524) (lf 137450094542886) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 756694357259911184))) (node (node (node (lf 1006739467) (lf 819750800632234030) (lf 1006739467) (lf 1006739467)) (node (lf 1378133375302656034) (lf 141302814277652) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 52232641470487) (lf 10334978068) (lf 52232641470487) (lf 52232641470487)) (lf 3293443)) (node (node (lf 936845489248256136) (lf 1135039055815114787) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 34638576115739) (lf 1157554859894734918) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523604047) (lf 747680009434742806) (lf 8523604047) (lf 8523604047)) (lf 3457325)) (node (node (lf 10537353356) (lf 9371900844932887904296) (lf 10537353356) (lf 10537353356)) (node (lf 2105521) (lf 111059801817096) (lf 2105521) (lf 2105521)) (node (lf 139104127393965) (lf 1125984577426210842) (lf 139104127393965) (lf 139104127393965)) (lf 3309923)) (node (node (lf 128105521160359) (lf 8855419042361449857082) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886871693) (lf 909804096046317580) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905641107641) (lf 15570108466) (lf 136905641107641) (lf 136905641107641)) (lf 1134996725959720976))) (node (node (node (lf 24740957921293) (lf 1135006073083625524) (lf 24740957921293) (lf 24740957921293)) (node (lf 134153036562613) (lf 17248239642) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901717) (lf 1098969576328445972) (lf 8120901717) (lf 8120901717)) (lf 3195149)) (node (node (lf 1252047979033067543) (lf 9371900831738748370960) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094124077) (lf 8707493781512778776584) (lf 4094124077) (lf 4094124077)) (node (lf 1827025) (lf 1098960780235522070) (lf 1827025) (lf 1827025)) (lf 3473723)) (node (node (lf 270365) (lf 9150395803058917769260) (lf 270365) (lf 270365)) (node (lf 1630345) (lf 9224434961141814099976) (lf 1630345) (lf 1630345)) (node (lf 62129722695761) (lf 134151425392676) (lf 62129722695761) (lf 62129722695761)) (lf 3178869)) (node (node (lf 130304007577765) (lf 9371909876321398472788) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448519) (lf 8559964868217642598414) (lf 14027448519) (lf 14027448519)) (node (lf 139105067229403) (lf 13556957258) (lf 139105067229403) (lf 139105067229403)) (lf 1134996726496591896))) (node (node (node (lf 918828892453707914) (lf 1080966176089964602) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101717107859607) (lf 141298384650278) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 909835981346619412) (lf 52232909840411) (lf 52232909840411)) (lf 3162391)) (node (node (lf 84628054252200188107210760) (lf 9371909843336049639448) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091053) (lf 82472499068936) (lf 16980091053) (lf 16980091053)) (node (lf 1621361844068098088) (lf 738675006787321882) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3195211)) (node (node (lf 98967322140834) (lf 8855401020266358947884) (lf 98967322140834) (lf 98967322140834)) (node (lf 58829174317131) (lf 8707538819708075819020) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528305913909) (lf 9224281854147646013476) (lf 66528305913909) (lf 66528305913909)) (lf 3219847)) (node (node (lf 11142112670088899641358) (lf 9372081032898448162936) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965261) (lf 127552879132686) (lf 7583965261) (lf 7583965261)) (node (lf 139105067245805) (lf 16778215542) (lf 139105067245805) (lf 139105067245805)) (lf 1144003926019784732)))) (node (node (node (node (lf 10872832138) (lf 918828892922937388) (lf 10872832138) (lf 10872832138)) (node (lf 11879702701) (lf 1157562552583929868) (lf 11879702701) (lf 11879702701)) (node (lf 64327672045651) (lf 1098956382323769358) (lf 64327672045651) (lf 64327672045651)) (node (lf 1056889) (lf 9224281872839343685702) (lf 1056889) (lf 1056889))) (node (node (lf 9346855575561) (lf 1117009266760155220) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639145) (lf 2105462) (lf 12416639145) (lf 12416639145)) (node (lf 6241820749) (lf 738672805616582678) (lf 6241820749) (lf 6241820749)) (lf 3227941)) (node (node (lf 12550627475) (lf 9371900838335818137628) (lf 12550627475) (lf 12550627475)) (node (lf 499745) (lf 8560027915313891016712) (lf 499745) (lf 499745)) (node (lf 62129722712109) (lf 1098962979258777626) (lf 62129722712109) (lf 62129722712109)) (lf 3318163)) (node (node (lf 57727112241161) (lf 9150666024534118629430) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173398212746) (lf 108861046964236) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 66528440148023) (lf 7453376409769309945894) (lf 66528440148023) (lf 66528440148023)) (lf 810737552788455440))) (node (node (node (lf 5033287691) (lf 963865988708352046) (lf 5033287691) (lf 5033287691)) (node (lf 33538661834789) (lf 141304022384660) (lf 33538661834789) (lf 33538661834789)) (node (lf 65427317907479) (lf 84670314397716) (lf 65427317907479) (lf 65427317907479)) (lf 3416479)) (node (node (lf 29139004497941) (lf 1144050655733727352) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124558541550665754) (lf 141303082745938) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 111060741341206) (lf 1827035) (lf 1827035)) (lf 3457327)) (node (node (lf 10403111055) (lf 9372026945722454507560) (lf 10403111055) (lf 10403111055)) (node (lf 680003) (lf 134149546344456) (lf 680003) (lf 680003)) (node (lf 1135037413930401964) (lf 747687703600218148) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3309929)) (node (node (lf 6789194545579406164104) (lf 9372026955618059157562) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15906480269) (lf 1062926485121810444) (lf 15906480269) (lf 15906480269)) (node (lf 1153058409375531192) (lf 16778215474) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 774708756306296856))) (node (node (node (lf 9887797121270329483274) (lf 927841589735833654) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1499191) (lf 1044919784603189274) (lf 1499191) (lf 1499191)) (node (lf 1777879) (lf 13288128532) (lf 1777879) (lf 1777879)) (lf 3162383)) (node (node (lf 118207768879251) (lf 6715317487938654404632) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074909) (lf 8559928836122088685576) (lf 4094074909) (lf 4094074909)) (node (lf 2105553) (lf 8707754997987748134934) (lf 2105553) (lf 2105553)) (lf 3408193)) (node (node (lf 303139) (lf 9150404810258172526636) (lf 303139) (lf 303139)) (node (lf 14564253833) (lf 693631310173995020) (lf 14564253833) (lf 14564253833)) (node (lf 111225898279994892218925104) (lf 90165456814116) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3211639)) (node (node (lf 130303739076749) (lf 9298140915524447191126) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813078204559) (lf 7305604285601620901902) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372081034555501134042) (lf 16375513170) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 783715955829489692))) (node (node (node (lf 43431850270731) (lf 927853684363739212) (lf 43431850270731) (lf 43431850270731)) (node (lf 104465954168982) (lf 2105394) (lf 104465954168982) (lf 104465954168982)) (node (lf 67626072629275) (lf 1126008766681628692) (lf 67626072629275) (lf 67626072629275)) (lf 3326231)) (node (node (lf 118757524684936) (lf 9372062965723380514840) (lf 118757524684936) (lf 118757524684936)) (node (lf 4228341807) (lf 8559964864919107715080) (lf 4228341807) (lf 4228341807)) (node (lf 136905372803241) (lf 7305658335394219212826) (lf 136905372803241) (lf 136905372803241)) (lf 3391821)) (node (node (lf 10846928735012546469922) (lf 9150666019036560490540) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 58829979639883) (lf 693631311784656908) (lf 58829979639883) (lf 58829979639883)) (node (lf 1675407238955171892) (lf 8707908128071660404772) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3391869)) (node (node (lf 105015105872015) (lf 141296371138568) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712335) (lf 137448483930126) (lf 1712335) (lf 1712335)) (node (lf 1153060609606975724) (lf 1098987168514752562) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 819747502097350696)))) (node (node (node (node (lf 145138219352073) (lf 981879287706239020) (lf 145138219352073) (lf 145138219352073)) (node (lf 11879686313) (lf 141297310679060) (lf 11879686313) (lf 11879686313)) (node (lf 12544308438262711230484) (lf 82466727706644) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2105593) (lf 1098989367538106442) (lf 2105593) (lf 2105593))) (node (node (lf 82209907429036952849072140) (lf 1117010366271782998) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 17247649842) (lf 12416622745) (lf 12416622745)) (node (lf 6241755165) (lf 8707601875600417259542) (lf 6241755165) (lf 6241755165)) (lf 3162407)) (node (node (lf 14698373275) (lf 9372062967922403770396) (lf 14698373275) (lf 14698373275)) (node (lf 1564857) (lf 747672308289945608) (lf 1564857) (lf 1564857)) (node (lf 62129722466349) (lf 9002902905366661087258) (lf 62129722466349) (lf 62129722466349)) (lf 3473761)) (node (node (lf 89464347826477860678565896) (lf 9372080996614564446262) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 51132458688525) (lf 129751768203276) (lf 51132458688525) (lf 51132458688525)) (node (lf 1684412239320891446) (lf 909818392113397798) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 927831143100301328))) (node (node (node (lf 13624254603) (lf 837768497676632116) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412501) (lf 17248206870) (lf 64324987412501) (lf 64324987412501)) (node (lf 122060287959238) (lf 891802890870751252) (lf 122060287959238) (lf 122060287959238)) (lf 3547567)) (node (node (lf 1243022086335823893) (lf 5756068777307456864272) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 104466222637210) (lf 1157554862176436328) (lf 104466222637210) (lf 104466222637210)) (node (lf 17114587343) (lf 134150485868566) (lf 17114587343) (lf 17114587343)) (lf 3277107)) (node (node (lf 14966546575) (lf 6715425585324827770924) (lf 14966546575) (lf 14966546575)) (node (lf 179225630400578) (lf 1044909887320375304) (lf 179225630400578) (lf 179225630400578)) (node (lf 16174932143) (lf 747687706016137252) (lf 16174932143) (lf 16174932143)) (lf 3285391)) (node (node (lf 8560118009301034123400) (lf 9298113888429124780108) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 52232104534087) (lf 78068681179150) (lf 52232104534087) (lf 52232104534087)) (node (lf 69827377979451) (lf 129755660517446) (lf 69827377979451) (lf 69827377979451)) (lf 837759151089598488))) (node (node (node (lf 112711552835723) (lf 1080963977066709046) (lf 112711552835723) (lf 112711552835723)) (node (lf 30239992635415) (lf 1157562553523453978) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885013) (lf 15838576660) (lf 16711885013) (lf 16711885013)) (lf 3440913)) (node (node (lf 14429642899) (lf 7822194189957278826520) (lf 14429642899) (lf 14429642899)) (node (lf 8389107741) (lf 9126969352) (lf 8389107741) (lf 8389107741)) (node (lf 194620672196642) (lf 1062931982679949334) (lf 194620672196642) (lf 194620672196642)) (lf 3522881)) (node (node (lf 1368227) (lf 8043618180232095678508) (lf 1368227) (lf 1368227)) (node (lf 1908953) (lf 909804095509004300) (lf 1908953) (lf 1908953)) (node (lf 16175145169) (lf 90167872733220) (lf 16175145169) (lf 16175145169)) (lf 3375481)) (node (node (lf 1062946280693858444) (lf 9372062999808240975958) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972615) (lf 90169483231246) (lf 14966972615) (lf 14966972615)) (node (lf 9298289549712696230074) (lf 134155988795496) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 918823944650850332))) (node (node (node (lf 1216014781417381898) (lf 1080976068271767587) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 1515577) (lf 13557047370) (lf 1515577) (lf 1515577)) (node (lf 122610245001371) (lf 111058593857556) (lf 122610245001371) (lf 122610245001371)) (lf 3490073)) (node (node (lf 1269787) (lf 9371720694350722990108) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 693629112761401352) (lf 8523341871) (lf 8523341871)) (node (lf 1925227) (lf 10335174682) (lf 1925227) (lf 1925227)) (lf 3457359)) (node (node (lf 100617059377319) (lf 9371783754641110941742) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291233317385855918146) (lf 738667308058443788) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 134706483601589) (lf 11140481062) (lf 134706483601589) (lf 134706483601589)) (lf 3539325)) (node (node (lf 855780697969049742) (lf 1157552656710696968) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948557) (lf 1098956382189010958) (lf 16174948557) (lf 16174948557)) (node (lf 1153060609204256956) (lf 1126010965704917042) (lf 1153060609204256956) (lf 1153060609204256956)) (lf 954855490918711336)))) (node (node (node (node (lf 11342585993) (lf 1135001672419213347) (lf 11342585993) (lf 11342585993)) (node (lf 16174686377) (lf 17247387668) (lf 16174686377) (lf 16174686377)) (node (lf 65426915254355) (lf 1062931982679457812) (lf 65426915254355) (lf 65426915254355)) (node (lf 3219847) (lf 1098989367672602698) (lf 3219847) (lf 3219847))) (node (node (lf 97316511015053) (lf 1135026961187029027) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622809) (lf 17247944754) (lf 16711622809) (lf 16711622809)) (node (lf 6376087631) (lf 7453232285785140805654) (lf 6376087631) (lf 6376087631)) (lf 3326247)) (node (node (lf 85835946946058649289785356) (lf 8043618178033072422952) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548465) (lf 747672312853348360) (lf 1548465) (lf 1548465)) (node (lf 139104396091627) (lf 1125984577425915930) (lf 139104396091627) (lf 139104396091627)) (lf 3162467)) (node (node (lf 128104447402149) (lf 9371873833230728282170) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027432139) (lf 909804095509250060) (lf 14027432139) (lf 14027432139)) (node (lf 113643749955258445950812216) (lf 1125991174495977510) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1080943082922598416))) (node (node (node (lf 909811796654784651) (lf 963869287243235380) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 134702591025317) (lf 1157552657650221078) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 90167872618516) (lf 1777753) (lf 1777753)) (lf 3260681)) (node (node (lf 1237015) (lf 9297933711458680799248) (lf 1237015) (lf 1237015)) (node (lf 137451571470490) (lf 141303082827884) (lf 137451571470490) (lf 137451571470490)) (node (lf 1056863) (lf 909809593067388950) (lf 1056863) (lf 1056863)) (lf 3424565)) (node (node (lf 122056126677134) (lf 7822230229749414133804) (lf 122056126677134) (lf 122056126677134)) (node (lf 14362984647) (lf 9002902895471056437256) (lf 14362984647) (lf 14362984647)) (node (lf 131957100495022) (lf 111061680865316) (lf 131957100495022) (lf 131957100495022)) (lf 3457393)) (node (node (lf 59926403915789) (lf 9298276018015710412876) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322848423588720623630) (lf 1098956382188765198) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 13946306041455445884986) (lf 13556662346) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 963859940656201752))) (node (node (node (lf 112711552966797) (lf 918836589504331834) (lf 112711552966797) (lf 112711552966797)) (node (lf 65425170161703) (lf 1157554857613033508) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711884953) (lf 127550328553492) (lf 16711884953) (lf 16711884953)) (lf 3178773)) (node (node (lf 1253401) (lf 7896026202248525037592) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 1098953083653881864) (lf 12685058221) (lf 12685058221)) (node (lf 16242262178) (lf 1125982378402955286) (lf 16242262178) (lf 16242262178)) (lf 3227975)) (node (node (lf 1315079681179164706) (lf 8043699245025388494892) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 15638143113) (lf 82472767504396) (lf 15638143113) (lf 15638143113)) (node (lf 16779215091) (lf 8560181053094384680996) (lf 16779215091) (lf 16779215091)) (lf 3473785)) (node (node (lf 1433647) (lf 9372063002007264231514) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 9529868302) (lf 1712209) (lf 1712209)) (node (lf 114852675792889672658419772) (lf 15838658668) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1080953531236483100))) (node (node (node (lf 11745239183) (lf 1135019267223158860) (lf 11745239183) (lf 11745239183)) (node (lf 8120639543) (lf 15570108449) (lf 8120639543) (lf 8120639543)) (node (lf 122060489179290) (lf 127551268519956) (lf 122060489179290) (lf 122060489179290)) (lf 3375389)) (node (node (lf 10537361555) (lf 9371765730346996776988) (lf 10537361555) (lf 10537361555)) (node (lf 12819292335) (lf 9002704737087451774984) (lf 12819292335) (lf 12819292335)) (node (lf 1630370142566047818) (lf 127553684439066) (lf 1630370142566047818) (lf 1630370142566047818)) (lf 3277139)) (node (node (lf 100067236438178) (lf 9371765743541136310324) (lf 100067236438178) (lf 100067236438178)) (node (lf 99740291233317385788735498) (lf 738667312621846540) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104664330421) (lf 127554489745446) (lf 139104664330421) (lf 139104664330421)) (lf 3506559)) (node (node (lf 3288719377) (lf 76974471151628) (lf 3288719377) (lf 3288719377)) (node (lf 16174948497) (lf 891790797048430606) (lf 16174948497) (lf 16174948497)) (node (lf 14093889002893577273406) (lf 1099005860212703282) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 1116985077504344104))))) (node (node (node (node (node (lf 1204363) (lf 819749701120606252) (lf 1204363) (lf 1204363)) (node (lf 3288670225) (lf 141296640081932) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 9002920913168100835342) (lf 1744981) (lf 1744981)) (node (lf 2105473) (lf 8560199086184591867974) (lf 2105473) (lf 2105473))) (node (node (lf 13892968591) (lf 1117005968225271886) (lf 13892968591) (lf 13892968591)) (node (lf 8120639529) (lf 17248977012) (lf 8120639529) (lf 8120639529)) (node (lf 6241869901) (lf 84672461881366) (lf 6241869901) (lf 6241869901)) (lf 3522845)) (node (node (lf 102814874558603) (lf 9371864809538799108124) (lf 102814874558603) (lf 102814874558603)) (node (lf 2089151) (lf 738665109035188232) (lf 2089151) (lf 2089151)) (node (lf 1925323) (lf 891797393312727066) (lf 1925323) (lf 1925323)) (lf 3359067)) (node (node (lf 57727112241189) (lf 9371864823832450269238) (lf 57727112241189) (lf 57727112241189)) (node (lf 981897982156300426) (lf 9002758782482003574796) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1135043461982617780) (lf 91264968441894) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 774698303698001936))) (node (node (node (lf 1812045835) (lf 837765199141748782) (lf 1812045835) (lf 1812045835)) (node (lf 1378133375436873762) (lf 141303082745876) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 65426781003847) (lf 891797393312530452) (lf 65426781003847) (lf 65426781003847)) (lf 3318163)) (node (node (lf 936845489248239752) (lf 1135039058432458864) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 67624193450035) (lf 141300532691014) (lf 67624193450035) (lf 67624193450035)) (node (lf 14967070935) (lf 9224119716864478986262) (lf 14967070935) (lf 14967070935)) (lf 3506477)) (node (node (lf 12617752730) (lf 9371909852132142661672) (lf 12617752730) (lf 12617752730)) (node (lf 1153025970829459632) (lf 9127477256) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 1135039063399416012) (lf 91270471270436) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3342691)) (node (node (lf 128104984289445) (lf 9150566947541339553850) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906513101) (lf 8560199054298754662412) (lf 15906513101) (lf 15906513101)) (node (lf 1153058410180968664) (lf 15838576690) (lf 1153058410180968664) (lf 1153058410180968664)) (lf 1144003925214478352))) (node (node (node (lf 42333143965709) (lf 1144013272338382900) (lf 42333143965709) (lf 42333143965709)) (node (lf 134152768102564) (lf 1157536165243994138) (lf 134152768102564) (lf 134152768102564)) (node (lf 5973385241) (lf 91267384262676) (lf 5973385241) (lf 5973385241)) (lf 3244301)) (node (node (lf 152837888065559) (lf 9372026932528314974224) (lf 152837888065559) (lf 152837888065559)) (node (lf 4094124061) (lf 6124958618387998687240) (lf 4094124061) (lf 4094124061)) (node (lf 2105567) (lf 82471291338774) (lf 2105567) (lf 2105567)) (lf 3522875)) (node (node (lf 270361) (lf 9297969755648862617644) (lf 270361) (lf 270361)) (node (lf 15638077639) (lf 1125974681821560840) (lf 15638077639) (lf 15638077639)) (node (lf 62129722695729) (lf 11006820388) (lf 62129722695729) (lf 62129722695729)) (lf 3277173)) (node (node (lf 130304007577741) (lf 9372026969911710318676) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448463) (lf 8707538820807587446798) (lf 14027448463) (lf 14027448463)) (node (lf 139105067163867) (lf 137452510462026) (lf 139105067163867) (lf 139105067163867)) (lf 1144003925751349272))) (node (node (node (lf 918828892453732493) (lf 1116994973108994106) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105015642742935) (lf 1157554857747251238) (lf 105015642742935) (lf 105015642742935)) (node (lf 67626072694859) (lf 108857154650132) (lf 67626072694859) (lf 67626072694859)) (lf 3211543)) (node (node (lf 84628054252200188107194376) (lf 9150666008041444212760) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091037) (lf 675614714251886600) (lf 16980091037) (lf 16980091037)) (node (lf 197919610052648) (lf 738675009203240986) (lf 197919610052648) (lf 197919610052648)) (lf 3244363)) (node (node (lf 98967590576290) (lf 9371909854331165917228) (lf 98967590576290) (lf 98967590576290)) (node (lf 43435877294091) (lf 9002686724887965515788) (lf 43435877294091) (lf 43435877294091)) (node (lf 68727329169461) (lf 1044925280483426340) (lf 68727329169461) (lf 68727329169461)) (lf 3244411)) (node (node (lf 97318524477583) (lf 141302814277665) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448785) (lf 129751902421006) (lf 5436448785) (lf 5436448785)) (node (lf 139105067245757) (lf 909835981346619442) (lf 139105067245757) (lf 139105067245757)) (lf 774711505823563816)))) (node (node (node (node (lf 1122313) (lf 927836092177694764) (lf 1122313) (lf 1122313)) (node (lf 11879702697) (lf 141296773791758) (lf 11879702697) (lf 11879702697)) (node (lf 51132995624981) (lf 738672804676943892) (lf 51132995624981) (lf 51132995624981)) (node (lf 1056881) (lf 1044943972181098566) (lf 1056881) (lf 1056881))) (node (node (lf 26939175837705) (lf 1135023665269669972) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639129) (lf 16778272890) (lf 12416639129) (lf 12416639129)) (node (lf 8389369941) (lf 7305649325995941199894) (lf 8389369941) (lf 8389369941)) (lf 3260709)) (node (node (lf 14698111123) (lf 9371909845535072895004) (lf 14698111123) (lf 14698111123)) (node (lf 401441) (lf 9002749773083725561864) (lf 401441) (lf 401441)) (node (lf 68726792478765) (lf 84670314594330) (lf 68726792478765) (lf 68726792478765)) (lf 3375457)) (node (node (lf 26940786647049) (lf 9372026953419035902006) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 111060070252556) (lf 1679437) (lf 1679437)) (node (lf 69826975031351) (lf 891803991187963942) (lf 69826975031351) (lf 69826975031351)) (lf 819744752043212816))) (node (node (node (lf 5033385995) (lf 981880387217866798) (lf 5033385995) (lf 5033385995)) (node (lf 64325524299827) (lf 1157516373765963798) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426780905495) (lf 1125984577425457172) (lf 65426780905495) (lf 65426780905495)) (lf 3449251)) (node (node (lf 46731190542357) (lf 1144052852273938467) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751533025091610) (lf 141303619682386) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14967038159) (lf 10067001366) (lf 14967038159) (lf 14967038159)) (lf 3506479)) (node (node (lf 12819062935) (lf 9372062974519473537064) (lf 12819062935) (lf 12819062935)) (node (lf 1745101) (lf 9127772168) (lf 1745101) (lf 1745101)) (node (lf 1135039063399170220) (lf 8560036937906308562980) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3342697)) (node (node (lf 8560118009301034123428) (lf 9298276008120105762874) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1062963875027697804) (lf 1044912087283597324) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9445854496202495295672) (lf 111063962566726) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 783715955561054232))) (node (node (node (lf 9887797121271134789642) (lf 954863187500105782) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 31339772796967) (lf 1157552657918656538) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 13556596756) (lf 16711885015) (lf 16711885015)) (lf 3211535)) (node (node (lf 12282175639) (lf 9371648634557661675544) (lf 12282175639) (lf 12282175639)) (node (lf 8389107765) (lf 639585921796259848) (lf 8389107765) (lf 8389107765)) (node (lf 140752388292816) (lf 891795197510860822) (lf 140752388292816) (lf 140752388292816)) (lf 3440961)) (node (node (lf 319523) (lf 9371765739143089799212) (lf 319523) (lf 319523)) (node (lf 15637995657) (lf 738667307118788620) (lf 15637995657) (lf 15637995657)) (node (lf 16175177961) (lf 1044925280483164196) (lf 16175177961) (lf 16175177961)) (lf 3252619)) (node (node (lf 130304812884109) (lf 9371927891819419615318) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966972619) (lf 8559982882616152113166) (lf 14966972619) (lf 14966972619)) (node (lf 9372081034555501134010) (lf 966738) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 810737553593761820))) (node (node (node (lf 43433863553039) (lf 954875282128011340) (lf 43433863553039) (lf 43433863553039)) (node (lf 101167352037526) (lf 13288128545) (lf 101167352037526) (lf 101167352037526)) (node (lf 104576584825608357357961242) (lf 111056177938452) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3408153)) (node (node (lf 118759605084310) (lf 9372080980121890029592) (lf 118759605084310) (lf 118759605084310)) (node (lf 8523341883) (lf 8707538817509052563464) (lf 8523341883) (lf 8523341883)) (node (lf 16175145129) (lf 747682206042079258) (lf 16175145129) (lf 16175145129)) (lf 3457357)) (node (node (lf 1324083581899038754) (lf 9372026947921477763116) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 50033081278475) (lf 9002704739286475030540) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104933028083) (lf 1044925281423130660) (lf 139104933028083) (lf 139104933028083)) (lf 3416479)) (node (node (lf 12819226791) (lf 9127075848) (lf 12819226791) (lf 12819226791)) (node (lf 16174948559) (lf 891790796242960398) (lf 16174948559) (lf 16174948559)) (node (lf 9445872513900345131196) (lf 108859570569266) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 837761900606865448)))) (node (node (node (node (lf 145138219417609) (lf 1080958476085461027) (lf 145138219417609) (lf 145138219417609)) (node (lf 11879686289) (lf 141298250317844) (lf 11879686289) (lf 11879686289)) (node (lf 16443449557) (lf 891795194289242132) (lf 16443449557) (lf 16443449557)) (node (lf 2105585) (lf 111058593923146) (lf 2105585) (lf 2105585))) (node (node (lf 82209907429036952849072136) (lf 1135024764781297750) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 141302814277682) (lf 16711622837) (lf 16711622837)) (node (lf 8389369885) (lf 738672810179985430) (lf 8389369885) (lf 8389369885)) (lf 3211559)) (node (node (lf 8043618171440365453450) (lf 9372080982320913285148) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564849) (lf 7305658325498614562824) (lf 1564849) (lf 1564849)) (node (lf 68726792233005) (lf 891797396534116378) (lf 68726792233005) (lf 68726792233005)) (lf 3490145)) (node (node (lf 97318121824421) (lf 8043699252721969889338) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551710733) (lf 134149814779916) (lf 59928551710733) (lf 59928551710733)) (node (lf 1684415537855774774) (lf 91267384623142) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 954852740864573456))) (node (node (node (lf 10403045515) (lf 918833290969448500) (lf 10403045515) (lf 10403045515)) (node (lf 33538661720085) (lf 141297310908438) (lf 33538661720085) (lf 33538661720085)) (node (lf 999917878962077846) (lf 90165456699412) (lf 999917878962077846) (lf 999917878962077846)) (lf 3383707)) (node (node (lf 1243039678521868309) (lf 9371648630159615164432) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 137451705696443) (lf 1157559260223012968) (lf 137451705696443) (lf 137451705696443)) (node (lf 1827023) (lf 10067296278) (lf 1827023) (lf 1827023)) (lf 3309875)) (node (node (lf 14966841499) (lf 6862999537914772619308) (lf 14966841499) (lf 14966841499)) (node (lf 179226167271490) (lf 1098953083654127624) (lf 179226167271490) (lf 179226167271490)) (node (lf 17114456239) (lf 9224119724561060380708) (lf 17114456239) (lf 17114456239)) (lf 3375473)) (node (node (lf 8560118009301034107016) (lf 9298140910026889052236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 43435743043599) (lf 891790796242714638) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727731871803) (lf 134153707094086) (lf 68727731871803) (lf 68727731871803)) (lf 918823944382414872))) (node (node (node (lf 95118293082253) (lf 1116992774085738550) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633258023) (lf 11006148641) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368537) (lf 16375513108) (lf 14564368537) (lf 14564368537)) (lf 3457297)) (node (node (lf 118209782145171) (lf 8855211858086892765208) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685107381) (lf 74770146295816) (lf 12685107381) (lf 12685107381)) (node (lf 1990891) (lf 1044917584841736214) (lf 1990891) (lf 1990891)) (lf 3547567)) (node (node (lf 1351717) (lf 8855274919476792344620) (lf 1351717) (lf 1351717)) (node (lf 1777801) (lf 1098955282677137420) (lf 1777801) (lf 1777801)) (node (lf 16175145137) (lf 1125990074983792676) (lf 16175145137) (lf 16175145137)) (lf 3408249)) (node (node (lf 1062952877965025420) (lf 9372081014206750490710) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13893165199) (lf 738668407570071566) (lf 13893165199) (lf 13893165199)) (node (lf 9372076526007534436538) (lf 15570223208) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 954852741669879836))) (node (node (node (lf 9961593105863934074890) (lf 1080976071694614604) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3825655861) (lf 17248632906) (lf 3825655861) (lf 3825655861)) (node (lf 138003676356763) (lf 127550328815636) (lf 138003676356763) (lf 138003676356763)) (lf 3244315)) (node (node (lf 50031738724379) (lf 9371729701549977747484) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325111) (lf 7305604282303086018568) (lf 12819325111) (lf 12819325111)) (node (lf 8255283307) (lf 108861986488346) (lf 8255283307) (lf 8255283307)) (lf 3162451)) (node (node (lf 819750800968704162) (lf 9371927869829187059758) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 99739700883462732043010058) (lf 8560027917512914272268) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139104933028053) (lf 108862791794726) (lf 139104933028053) (lf 139104933028053)) (lf 3359103)) (node (node (lf 1450033) (lf 1157554855733985288) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 78073244827662) (lf 14027432081) (lf 14027432081)) (node (lf 2089087) (lf 129749620506674) (lf 2089087) (lf 2089087)) (lf 963862690173468712)))) (node (node (node (node (lf 11342651529) (lf 1135001675037114412) (lf 11342651529) (lf 11342651529)) (node (lf 16174686353) (lf 141300532297748) (lf 16174686353) (lf 16174686353)) (node (lf 48934106587159) (lf 1098960780235292692) (lf 48934106587159) (lf 48934106587159)) (node (lf 3227907) (lf 134148338384978) (lf 3227907) (lf 3227907))) (node (node (lf 114910844559503) (lf 1135026963804553306) (lf 114910844559503) (lf 114910844559503)) (node (lf 9150418326558640242840) (lf 1157536168196784198) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8523604059) (lf 747680007018823702) (lf 8523604059) (lf 8523604059)) (lf 3457321)) (node (node (lf 85837127663781805736280084) (lf 9297996775047603634216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105533) (lf 9224119709167897591816) (lf 2105533) (lf 2105533)) (node (lf 139104396091597) (lf 1044919783864991770) (lf 139104396091597) (lf 139104396091597)) (lf 3195235)) (node (node (lf 97318121824393) (lf 8043744288718243676218) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306155323595) (lf 1062926485121548300) (lf 130306155323595) (lf 130306155323595)) (node (lf 113643749955258445145505848) (lf 13288128562) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1080953530431176720))) (node (node (node (lf 1155085) (lf 981883685752750132) (lf 1155085) (lf 1155085)) (node (lf 134702859460773) (lf 1157554856673509398) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973401685) (lf 11140382740) (lf 5973401685) (lf 5973401685)) (lf 3293449)) (node (node (lf 47832447000599) (lf 9371720687753653223440) (lf 47832447000599) (lf 47832447000599)) (node (lf 137451705688218) (lf 1157562559026380908) (lf 137451705688218) (lf 137451705688218)) (node (lf 778273) (lf 82468875419670) (lf 778273) (lf 778273)) (lf 3359031)) (node (node (lf 122058542629014) (lf 7896017206044386557996) (lf 122058542629014) (lf 122058542629014)) (node (lf 1712327) (lf 909801897023062024) (lf 1712327) (lf 1712327)) (node (lf 139654084542638) (lf 11006525476) (lf 139654084542638) (lf 139654084542638)) (lf 3482023)) (node (node (lf 11068532865974057410572) (lf 9372062994310682837068) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114912858300615) (lf 78073244581902) (lf 114912858300615) (lf 114912858300615)) (node (lf 140204713140467) (lf 127556905664586) (lf 140204713140467) (lf 140204713140467)) (lf 981874339165716504))) (node (node (node (lf 774704907479523466) (lf 927843788759089210) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 65425170161687) (lf 1157559255659610148) (lf 65425170161687) (lf 65425170161687)) (node (lf 1794139) (lf 129749620244500) (lf 1794139) (lf 1794139)) (lf 3195157)) (node (node (lf 13745439023113) (lf 9371765728147973521432) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058205) (lf 74774709698568) (lf 12685058205) (lf 12685058205)) (node (lf 1908841) (lf 90170288537626) (lf 1908841) (lf 1908841)) (lf 3260743)) (node (node (lf 1315079681447600162) (lf 9150503889449974857772) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1044953874766020744) (lf 675616913275142156) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 2007157) (lf 891802894092255268) (lf 2007157) (lf 2007157)) (lf 3506553)) (node (node (lf 26941189316623) (lf 9372081016405773746266) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465229) (lf 108861181181966) (lf 5436465229) (lf 5436465229)) (node (lf 114852675792889672658288700) (lf 137454792163436) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1116982328255512604))) (node (node (node (lf 13892722831) (lf 1144026466477916236) (lf 13892722831) (lf 13892722831)) (node (lf 3825639465) (lf 15570313320) (lf 3825639465) (lf 3825639465)) (node (lf 137453853434010) (lf 1099008059235991572) (lf 137453853434010) (lf 137453853434010)) (lf 3391773)) (node (node (lf 12550643867) (lf 8043618171436002656284) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 693629117324804104) (lf 1564855) (lf 1564855)) (node (lf 1941739) (lf 129752707727386) (lf 1941739) (lf 1941739)) (lf 3293523)) (node (node (lf 1384489) (lf 9371864822732938641460) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 91268860657676) (lf 120410416455883) (lf 120410416455883)) (node (lf 1135043461982863572) (lf 129753513033766) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3539327)) (node (node (lf 7583703087) (lf 141296639574028) (lf 7583703087) (lf 7583703087)) (node (lf 50033618231379) (lf 8560181040999756775438) (lf 50033618231379) (lf 50033618231379)) (node (lf 14093889002893308837950) (lf 127551268519986) (lf 14093889002893308837950) (lf 14093889002893308837950)) (lf 1134999476013858856))))))
set_option maxRecDepth 524288 in
private def p29545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18544c984cb06463c4a54dc05500191a7e3088615132626242228613132a158430b898f1e3614444c38513129e297c3038325063e16843ac862f0caa1a7c4fa8f0113f2230410585871536076c0b084f28d3f184430a89931312111430989950ac2181c2d0875d0c621a7c3ac862f0caa185c4c78f1b0a22261c289894f14be0c9418f8f1f1536076c1ac8157156e06542c3816112352a6e01f805b1182052454d4f1b94be3c6a790c2870512246c00f88de9e3f0824105891b003a230278eca5f0c22185c4c78613132a0cbc4c385111e3727dc1ac8ab49e13082c54dc3e90131297e52f86110c2a264c30b86130a4e3c2454d4f1984160fa42a64e7b859e178a54dc6170c26297c29385290c220c7c73d8a9b1e2f23f478ac05d02552a6e54d850b0c2218544c98613132a181c26583231e1e3c4e14382891236237c788c01f01e539ee30886151326184c4ca84cb0abe158473d4f0f85aa125c2d085e31e1b1d5c785c76f0ed93c26222832f13113c1e78088c1002203cc46f4f01899a0c9402d80a69df73bec4be4a9b8c2e297c3098a9b0a4e0cbc77ac6130c22265430a8ef513253bee0b0824a9537185c3098a5f0a4e14a4308898f0c2a264c270891b06460c7c197858702c2090252fca9b09ae3bec52f4a9b86460c7c7808a9b1e0b157c1224f039456166c5124a9b9e06185c3098a9a9e073c0426b850b0c2218544c98617131e184c4ca8607063e04ac47e849705aa178c3b6862d0e722a1c2bf832f0a5e261c0b083e512360824270854c9e03135c30886151326184c4ca897d0b023bfe2b18a869dfb03dc2db8a54953707341d6852e94bf184430a89930c262654191831f049625f42b18a5f145208c454d4efb8c261854191831f0482160277cc7710c621bbc1cd4ef78ec61c7277ac9890ac22a1a779c31f02553bc630884cb06460c7c054824501de28a44be80ad11bd0ae618f831902e60ae2777c32b005a0de2509c6170c2613fc29346fd880a188e00286fd0e6a188a31cc7630c711a7634e8a13066d3bb601b800c9dd708e40af4ee98c2212d4267411185f204440a04ee79d721b3a772ceb702453b0626386111d813b8e18c84c702813b86083810300193b7e01980628e1f13042ff8d6b0e1d3b7616f8edb820a049a3bbc7770ef21daa712c321062a389276cc55b09b93b5e10681d69dab114c20c4ed387da12a476184cf06fe3b4622983308ab3185c1fc85589d9f131c1934ecd8c2e1562765c37f07b53b2636683109d870fb476184ce9d673acc1884ec782c206da762c15302aa06b2761c34107b53b061ed85070a753afe2208eb69d7b18d438d4ebb82ea09a275cc62f0eb13ade260867f0ede1c42751cea3023935a63b787028e2f18cc38b84c09abf357c2148d688de3130c1ed46a78926145c0e0839b0d4e1c643784eb58d4a1cfc3b84eb38d9635ae3bc87768ccf1d943334d659ad611a46b24eb18ede1aea757c23b06221aec3b786cc9d5b11642d64eab8df619de3a786769d5314042964ea78a0214aa752c21505ba05840e846bd824608ec340875b0d793a8e34283110c661b4a750ca6d064d298e53183269d3f0bdc15a4e819d02199a74ec4f918a93a6e22d80f08d2f3a0434b46518e9e1942212c425083e1302360c7790d813a6628284dc8bff18242ff4e978ede19fa74ac60f0a963a4e188873d0e7e1b42748c7790de53a3e736816e8e3f1c7c26a4e7d8d3219a639a8668955f187419a46e18e1a1b82315c62b0d392a4e34e8339142718ac37146db865a3a12327c7650c9d05ce28286170c2214e418c85050c26184418f81731cf9189e194814f0c2e1854279817f066a05bc30ec6e10e1a1a6a0b9c3b11526053c73f83d3079629c4194817314a6284c01582238c36187436d4173865214140a786170c26184412b8e8d0c3a1acc11382230542173c2ad853b03ba05cc34d86270dc20ce42138aaf046a288a746c3290db71b6c19a4e878c46001273fc4c708f92a561968e8695272a5454e8e8b1cfe131c22f8a9308f93a2e2828e898c2e184429c4a93865a0ec41e58a931d0f109c742c339080a3a0e36d8e818eca1be273fc5050c26184418f83191cf91b9e3a786e69cfb0ad42e946198c32001272cc14f1cb139ee20c89888d2718ac3494e6b8c2e184c7354e7987460cc2201c32d0805013e013804e9c830014720815e8cbb1d8c32e4e77804e046c07d4e7584ae109c7344e738a8a138a37fc70d0dfd1c8e39184d49ce3135420187238e4639be39a86fc9cdb135434b87650e3d39ae1d085269cd30cb420282271ccf1bfc38686b69ccb095c72d4e63830e05c2726c14f04ae135472682269cc3046c05d4e5f9c5e1aca72ec2230d66187434b81709cb709545204e5984ae089a72bc72309a939563588e538ec61a22728c2330449190e3b186429c9f08d426a82251c9b1c8c35ac7350d69392e719837c9c930c7c18c82b48dd31c34374462186f61b9c310861f8c3e0012719ce330dcd391e71a86e49c8b0cac26a4e399c721a5a721c4d50e4a189631386250009390634487630c31013e08d804e9c7f00c40064e3d867238ee36d8e398c3a186e30d80049c6f1c7c71ac7650db538ce3108e318e421352717c7650d2d2a7e194832b153d38b60a78a629c572a040c38a5a9c53053c0b94e2782a2088a712c15503e9) (ReplayFast.packedGroup 6 0x18544f08ef112fe003405480d301aa01544e8858d14a629a454e817305722b0415489ac8c5f184c308861713c618544f084cb06460c7c05482450832049c4c189c70c5e158c5144ef18c22185c75b88e91de228d277dc0bf08722742778c6170c22132c2638323063209c421c8ef09dcf3b9c1884ec18c2e18442668ec10a7d3bd6338875b0ca93bc64e880bf00a93b1e1d183da9d6f39ec06486170c2222a4006897f806225fa758c5b1057626b273dc323099603ba72eceb70241396e3af87190ce92af601c800c956b185c30881f10a752a6616a812294bb158c73d49f78c2e1854309857f09ae14a24dfc32506463b1a0e0c4e1038126ee338875b0e2518c63188656931f039c4c3812293171acc3a6c7650e99262651f8a9906460c641368abd04b201524bfc0331dc525860a78e5c920f185430984db0b011a8e30b86130c221a8c48389e282cb054c0b2492391da1634472491b8c2a184c30889e50b1a275a483c51512e51a8e30b86110d45238654e8e5b14d11a8e288851712dd015e02b89890c22185c4dd861313821a8c28988c112c11a8e4c48a9900ae2974308898b12fe08c451346358c6a196a11dc32500ae18444c486131382185c4dd831f03b625842898a82838300444fa40578c2a18444df86171376015c49184e11502185430b84f300af263c01f81570c22184c4e086171376015c007801d1186052410583e90132194c31686a3047625fc0b089610a260b4c0e0423b8c22015c00f88e1003a230c30a89bf0c2627042b1823a80af184430a89bf0c262704191831f00ae157c2b1824512fd1aee266832500ce019401880a480af263c01f81570c2a18444df861313821334265832506461aec46180a50062015c4838065092e0b540b0897f05061af4056891a8d7b051435e4057899a0c94052898f1312184430989c10c2e26ec2658323063e015c4b0851313ee03cc513812711c2037c0968a3e8d77263c18f808b0d76058403380630066049a35dc61109960c8c4bf891b047718444c7831f047602b4483812700661aea556c26d00a91aee308887f01fa003211dc6150c2226fc22482830c262704167861713760fa41058149131e00fc0ab84c7063208ec35d862d0ca619bc04a80e300d22a9605e8142931f2624192831f03ae263a505c23b1d6219ba4c7c6110c2a26fc30b89bb131e13844918a671186262430989c1063e25842898a09008a282a533c4cd064a00740534a0b8256241a4fcc6170c2a0674279498f93f2262430a861706460c644c78a9909e62af40ce8a0b14cd263e30886131382262430b89bb064a0c7c4c74a5f84a23a52505c26b04ae01524fcc31f13120c9430886171376184c4e08ab5131f144c0eb89608e3b1c7426a49898c2a18444df86171376184c2978989131e3a94279892309c22a024c7c6130c2218544df89c112fe264c77f49898c26185c29781cd1312263c54389938c2e1854309858109ae149a4c7c6130c2e14bc0e6898b86460c7c12049898c2a18444df861313820c8c18f855f0ac6092c4bf49878cfe1dbc337494f8c621cf248dc0f311c123f6191831f11f3157c12548df88923c3a460c325063e074a34fc6170c2a007c279462f816202bc47c4055899a18bc00784cb11820d7c26f86110c2e263c02a898707ca184c4ca8511092618544c9860706460c7c34f803f07361bb4377862d0c621ce43b8854d0616081410485e3129e246c2af85631df5230652f86110c2e263c309899500aa261c28883e5092618bc00786151326216c303832506460d0c55a84e1123606d40be869f007e0e6c376862d0e72237c460820b0a91237e266832500fa029234fc61100aa261c317800f099a0c940538a0b118101563088617131e015448d862f001e184c4ca84cb06461a7c2898f07129d1a7e30886151326185c4c780551236138452f869f15690156317800f14be184442d84cb06460c7c02a832f1312289c07988df015e037c47e8a3f0256014c093897d8152003234fca5f0c22132c2638abd155a0d0c5528435084e262a02ac6110c2e263c30989950a26253c780862f001e18544c9860709960c8c18f832f13121584222848f00aa137c2d087570c5a1c0c20a80f311be02bc78b40558c2618444ca832f131218544c985610c2e263c317800f0a26253c52f885b064a0c8c18f81b7036a05840be858703e2075c02a805d001a23f47788ee28c5f297c30886151326185c4c78613132a0c94191869f09be138448d862f13ee06dc2898511129e261c0b0832f12fa161c2b189f88c5f184430b898f0c2a264c34f84e11236184c4ca8f1f003e007446f88c1028e0fa4317898709261444505803f0132194c31686ed0735282e3088617131e184c4ca851114be28240238f1a8c5f184430b898f0c2a264c34f84e112360074460801f11be3c8478f862f065e282c77a894f008a3c6e77988fc9e2700ec0064ef58c22185c4c786151326138448d8a5f0c260c9418f81db1dea05842c34a0b8c2618444ca8615132626242b08a5f0c2e263c192831f1412282c2898587129e05840ed462f8c22185c4c783e90c2a264c22481470c26265401f80990ca61954316862f0cfe1a8c33880e51e2623f402e894f0a260b4c0df4f13817a184c3088995098e0c6424b82d5024203d409f469f9e023c7434f4f018c22)) (q (ReplayFast.packedGroup 6 0xc64556831f064a074451b815303ae09347328a2f02f63a941dd899291c70c7c19281d100f6020c0a9800d0152238c09581d70a16157c06586150c26184430384cb098e23c402a80bf0872275c4ea890f0c6e02b427089811d4a249a478c32311d30c6413648e386460c6450e8a15155a096451548df828e0a2422480e31cb61682468c49705aa178c08f88c78ee61bce38c86848c6f0a2446f43e78c2a184449143bb8c2a184c19785868703032c30986110996131c191831908722624077826d0a22015448d89d711de035605f8a4081073924263808308fe020c3098611098e156c2e7850908f9020e04186130c22156c2e840839dc6184404289a9063e04a4041807b01aa29541c08a4708ce29221c0c6150c260f341c3838d09ae0cbc2bf40d580d2184430989b305aa125c4d4855f0666032c30380d51566177c23484630ed62aa431b83cd0de626741f083ba81ab11ac503811b144502165228a91055229b2041c6130c22245c48889010b6e2a4203dc325063e0c6406a8129070200e403d81d7056a39fc4548085118e020c1f348c78c2e18440ee853e9153184c30888a880f70e0418f80d50252185c30a861300f6135c2bf838311730cbc29743838072133419283af0d460d14053407b80720c7c09484cd07060ebc351807b1d110e0e30b86130a510e0618f80d50252133419280a3118e00f4351838107063a22351c6170c26015c29786a311711536749854c9193032c30a86111362138449048c781aa0c9418f803d03ae22fe2818e6a87cf184447b86130c2225ec4bb8efd12e903562668325063e0f9c01b80a30256035402b8a1311731844192831f1412075c45c88b7009622fa45cc047009223d206ac03b099a0c9401b80a307ce03d419784cd075e0c7c095855f0c2a184c30884cb098e0c8c18c858713ee15fc75283450686156c079847b056e035445c89e51392232449788ed092e0b5422380af00220a1435348b98646132c07980cb0c26184430388d108920a2446388cb11d222e2468c0cb0c26184430388e311a223bc222828711d3138478748c78196184c30881c11256249449889210b6e02bc51640d581961854308891511e222dc0e088ce8197185c308831f01aa032c0958912915314042e947038a5e1a8c50446cd948e0e5c50046a7828a039c4c3811e8cff0744294423b863e0c6415b40cb819602f430886170996131c191831904da10e402a89d1017e03bc47440cd9e1a1672065c6130c22185c4f182d5092e18544f0860706460c7c065862d0eda033411d850b14ba178c47c898284770354502823b0c22185c06a831f064a03340ed896f037a296a11dc6110c2e0334065862d0eda184c4f182d5092e18544f0860714ba178c47e8982819b032c316876d0c26184430b89e305aa125c30a89e10c0e0c8c18f80cd0a1629742f18f051305033606680cb0c5a1c0c30986110c2e278c24b80d5115218544f08325063e08ec19789c70ac2111420a80af11d2007c0eb81628477015c06a8325063e08ec33f8a088477035430b8611064a0c7c025823a8cff075c35143e78a161334192831f0076075c1d786a300ad08ee0eb896e822300dc4be40cd8c22185c30989e3019618b4088861513c2158c4c186170c2203344e384cd064a035405388c70dda184c4f1849709960c8c07988e9065e015c02383e704760e6a088c6170c22032c31680cd138e133419280d5014e231c3b6867f0c26278c16a84970c0e132c19185e3022203cc47480ad13060cbc02b804704771a8c4f58161002224b2088c6110c2e133419280d5014e231c30989e3092e051454c80470475033630886170e06184c4f184970c2a27842b08445082a185c30884cb064602bc07988e88197184c308861713c60b540a280d50c2a278426683250cde1d5c0668983019623a4224828901ca038c00780af014e271c4638011125a04440ab816112de0114101832f00ae0f9c35341118c0e0c94191831f049606dc2af84df0b41032e265832301de03543088617099a0c9406588c70036029a065c6110c2a185c4f080cb050e2a7449640cb8c22185c066898301a2274436681450c26184430b89e305aa181c3ab8a6906220c8c30886150c2e278422088a90c0e0c7c088800d019609142af859c8223185c30884c7019e015417582f1135a25e40418110953b0c8c2658f1094d3035430b8611040e080c4968ea512dd033633786110c2e18544f08a5311d2033422089d101a239ea11dc32f0475033619186110c2e18544f0866f14a623a426580ef0506184c4f185630c0e1d5c2ce80cd01a22742066c6110c2e18544f0858d019e0152065c6110c2a185c4f080cd019627442c6805494a70a0c0a28449015a038a4c7cf03145125fe0a3898e8eab02a4367c03300191afe18880e50d9e18be3ad8670857313341928081014903564bf86170c2222a4191831901aa09b4069800c81ab01544bf86110c2e22a406a800c84c71b3c18840d58c22185430b89e10996131c131858d13a2035421c42638c22185c75b88e90996131c13180a91df62902131c4c70632098c09f40fd863e03f40934263817a0ae40b486110c2a185c4f08eb711d20a24224861313c6181c18f83190c5e049c2af89130b3a125c16a87550eae18dc31686bf0eda098c2ef82eb1d610ae630b86111152) (ReplayFast.packedGroup 6 0xc8c18f81c1015203bc12582450832035447741c180a2184c30884cb06460c7c079824b024e09140e088ee854b014455b86130c220c8c18f8a25048a2a5c11a8984819b03341a280cd02c20d0c125c0510c26184430a898f13c903363098611099a132c1928323063e033405288cb049603cc09588ef122e0a9405789cb065e270402383bb1d82284c76b42a593fe27b40468a0e8497184c30888b1098e0c640a187550281058602886130c22132c191831f01e623bc76a824501ab272c0588984819b184c308861513ca032c2638319001e033427089310106007c00e88ef1196051c144844907d2035404c86570e7e19cc55280e481ab184430980cb0c2a279406684e112620074465801f11de020c007831f007e092c06a812b122e0114056897302c2261206ac03f01960fa430986110c2a279447784490512051c028860701ce19d438c87410a923bcc48b80d5008e25cc4e08161065e26144e585651451092e01f80cb0c22184c30a89e5019a1384498801f11de0a9402886130c220c8c18f8a290496285c4c2823314390a9602886130c220c8c18f812b0496070648b80ad130903361ac80cc832b02bc248897e819b020c06586130c22181c26684c7064a03342a583e907c20f9446589c313823b1c05140cd80a22adc041800f0c26184430a89e506460c7c39e87430e7e1b5c35080cd11de007c4988287032a055c512824b04722612066c6730eba279c55186130c2218544f286070996131c14484490b3e039421780bd07cd020e06586130c2208241058931003a232a03dc74100ab1c6432c405384160fa404a405180a2137c2af86130c2218544f286170c0e0c7c029807b0256245c04188ef051211242d087590eb6195439d805514ce13ca02ac145001e137c06586130c22181c192831f1196008410583e91e3206a402a80988107014434f805280f7014402986130c2201ec34f88ee80f700fc029800f00a2137c2af86130c2218544f280cb0c0e051c14484490b421d643ad865500f63c24465407b8c2a014c0288617003a13ca02ac0450a16076c4b940538c26184430a89e50646132c07988ef08920a242af805109be181c2d0875f0e3219d40a38055017a03943ac875b0e261d5c3b786ed099a0c9418f8053065e270403d812b014e245c4658a530022011c4c289311d4a0eea03dc0cb07ca184c30888b10c0e131c18f803f0eaa049c48b849509820e641b0847d13be11842328a4880a7184c30886070abe014426f8323099603cc477861513ca015405e88df063e272c19880af122e049c09580530199015602883430c26184419184cb01e623bc26584c7086e184c3088323063201ea028c31f00a204ac09380330c26184445880fd0019014630886130106261448b81450abe18544f288b10196181c26684cb098e0c8c15280f306be23bc02a8289089200fc1c089c10d760f9424a89bf126213840e08a2513ea2aac2d088cb01be1d5c3ac8051147a1dbc3ad800d0dda1c4c05483990982293c1b0846308fa277a1c0c6150c261844263832f0746272c2bf80af0ab6288c5168a2108f6119c4ef42a58c26184430a89e5054a0a1c1448931003e23ba152c345001e157c30986110c2a279406586070996131c1c088ef089210942708931003a232c10583e90a8e167421a89d7085a270419789cb015e288c1528a1e885b051424a80470132196c32b86d70e7e1c6c33984c1085a03922a3c0cb07d2082c30986110c2a279422481450eb21d7c3ad87190caa19d404c80e7008e02bc4e0832f1395109630986110c2a27941c088ef08920d1400781450abe032c30384cb098e289455585a1015e1d643af89cb0eb61c6419787130cea270407283e5092a02f421283e7886e275a1c0c3450c26184430a89e50196007c49884e115562a8c55d82a58c26184426584c7084e10d44eb40838c26184448b86150452161c04188ef065e264c19184cb01e6184c30a85870c22245c197801b003e27044658165008e230403383ba8107185430982290b02156c2c382cd0c2227941418145115e22cc0658607089202b45128a1d145a0cbc4e08993092a0e0451380bd0a8e13dc07184d50cea19c439087190eb61d3c36986810ece0c4408f82a50b7901ee136862d13290156041807b00aa033605480cc8777185c309870300ad03360068323063e054c120890680ab0334478805481ab032c30986110a26011448b40cd8646132c077831f02560eec2af80cb0c2a18442638439019a18b4319851307ce245406a890e8c671854308897112ce03562c680d487cf132c26384390abe0eec18f812b064603bc066862d028e020c07a86170c2a184c308860707ce23444ea80af017e272445c8a3e8c5b184c308891b01aa275a1f3c44904f6051c06586110c0e234424b82d50c6e02bc2f184e10eda1dcc31686330eae1a142ce81210b1a259c4e28927008a012c533832f1185033606586150c26184430388d9119e23b447788e507ce0b4c24b827d0a26110406685e28777020c03d855f0c2a184c30886070996131c1928323063e075c0e8850b02a604ac00680a9077603bc47188cf11da23bc24b82d50bc61db4316875711d2015413e843911ca0f9c220859c91d30c8c03d8083063e0c940e88153001a02a447443bb810601ec18f832503a2054c00680a90646))) (q (q (ReplayFast.packedGroup 6 0x17f24f2c9510e7d278e2ac821d0432058a4f0c42b138d277e29e821f011127761c7833084e70edc19a426f84e60c5413749d98b1a13a24ebc18d02e1275612b8ae6813b027402f41a5834a2746132817a939f08a4713465586f21b9c32a49cd8dc20cda4e5c5051db127260f481a1834205e24e3c4110801271612c899e9387098406349c185861b522e9c2890da917462e984d70ba126ee0c2815a9367391c1be47638ec61d4a4d8c6f50e2126b61c78407066126a622f840493471b0c76449a18466057a4cfc2331c4d243e48785fc933b09340bf817a9337166c2b5497d856225f24cbc76309a926561988993880e0cdc4c7ce830801262606f80c50cd23a1a4c3c625130b1adc713498382fa05e40998981851a09b2159c94f08590ac615882b292fb156c28285d70baa180c2f38326847b08f40cc816492f7389c058840092f308d471342b385660c9a4bbc2e7025525d630085388eaf1d5c78585de92e707a40cb817892e30234026496f876e1c0a4b4c2290b05259e213842b191d25761f7821d1d9925560c8815a92a3106c1d8833c92631bfc348492f83e205e248dc231123524b62088235125710047338e26924f0774492c5430a79248e046861f0c8e0132490c2331237389c72a815e922f1c7c48ac74d0b29244e2828746921f1c5c3be490784b2234246fc6ad0c511de62cd84110ad51dbe19680048ecb054c3aa47638dfe10023adc12d19411d3e71a83368e8f054c76c4745872e0de239fc46908091cd61db83388e6715244a787108e630514772472b828a3a8a38cc1511c9d05860a381608d7b0b3435e470d829e39d20cac44703290eee30783ba8e17183446f43838c160e0a36bc28d1d75168630685a08b3f18342cf4121828a048208fc145023d04760a2811c8247051409145fb8c1217ea2fec6090bf917e630485f881270524049459d8c1a16722eec60b0bb9056e0a6815a866f0ca419b415d829a057204cc149013102560a4809481cf051c07340e3828e038a070c14701c103960a380e48bbf182c2ef45e38c16178a2f0c60b0bc10de6195837886f70cac1bd437786560dda1bac32b06e90df6195837c8a93183c2a446c78dae1b1a343c6d70d0d1b2638c870a800b1b2400246b98d921ae2336c6c90cd9192e364864a8c831b24320467b8e1a19ea335c70d0cd5198e38686628c931c34324463f8e1a18fa27ec73f09f91bd639f86f48ddf1cfc37746ad8e7e1ab2352c73f0d491c163ad87048e131dbc38446c38ede1b0a383c7790e0d1ca639a87468cf31cd433c46618e6a1982392c74f0e65191e3a786468e371d94395463b8eca18ea38ac7630e891c4e3b1872889fb1cc427e44d58e4a1352260c71b09811c4638a84c08da71c4c26046d18e221302188c6d3062118a63688310800b18a40024401865a1002202c32d0809025e0a4809692030544728422582a208920b8c14f02e105b60a7816c82df053c0b7433986520ce2212c4b30849151e25485468733184c1cc48ff8c2a3ab2029c14900a5092e245824a91fb0534775417982aa05e22fac6130be916be30a85ae82f705540bd417d82aa05f20bbc15502ed16b630a85ac8b5718542d545a98c2a16a22d3c6150b4d058e0a9816282cf054c0b346058c2218122f9c6130be517c630985f08bdf184c2f745ed8c2617b236ac31109823af436a46cb8d960c4247cc3110dae1b5247bc3d7067923c6018809b00c523be0a78e6291db13ec27b8dc091c70ca421388e28d531de435448e99c6a1a2a472c1511cd1238e2338e8491c338d435948d98ace274a344c14d0d1123462cd859491970ca419c88c38b2a22e636f87518e6a1d420afc14d02bd1da639a876891672a34458ca7b084e29c2113c151044d22be3b28e8c866b0ca419a468982be135477b86889153185430880cb13ba1384495476d898e11ea3b3c11b11fd1d6630b8613019627642da89a48c4700bc311473d86522a4c714472786522abc714469f8c26184434f8685134616cc4d0469f8c26184434f899e8e471c843938aa68e431c8c3904727954210ac51c4723884e10bc51d46cd8d9a28bc470825914c91c86558842914811c0e1948e3c8ddb1c8c20246cd91c2095c1308a368d7739b40b846a1837214a234fc9cd0b6a273a34ec72709a91a162dc85b700a119d63098057133616cc4cb465b8b66256232bc3610cb611b432b467192a216e44ae465b8d9a294232cc9550b6a25a232bca0d072e2afa32ac7211c8918de0a78e8e8c67135471b83348c5b0eb429345738ae613722a5c4b10869151e1f58eca88cb0fcc267442d8c1e152a212c0d102850f9e1fd80a2877707fc2a443998afa17c21c1c2d50bc10e0622684af07da133a152c4ff0a81092e0a282c701ee047a0e0c149008e125409141618512112426089bb01c5035622880ee819b28e406f89f281071a740b840518106014430986110c2a2794191831f145207044e585650495020e041835902c1020e066806900a2184c308861513ca032c26684cb06460c7c06a81c11396111415284e112620d7c00e801f001e020c46588ef02920fa404b82890cae1cfc33980e70162092e122898483830144265841881ab0334309861111620c9418f8319068a035471f800d006e00e409482b5136602140e081d70705070673f88a881ab014430986110996) (ReplayFast.packedGroup 6 0x15c1d780f500d200fc02880cb010a046424b81210d061bcc318877300a6177c2af85610eb2016c34f47598c22132c20c88c48e471f9454d88f48e4323d402d88b68d77125c247832f12191a8e09080530c621a0a34fc4cd02e6248c02b83af007e032c0288513010a184426588f505aa125c09086f30ee6177c2af85610832258a33ac71b0e9a13a44ce8594810b020c1a180848ce3053472140579532015a32bc2890892167c313c42d06eb253c3ae423b829e1aea066c18d02dd02165408173150616c4263847b14ee13ec04186150c26184453d8467047622a43ac80850bb614442898a870cea0d141978587137e19644b54085810629dc309889d019a101c4ee832b1c621b9c72b8e6f010a0dd20d4c1190cba02ea066c32b1ce102161d889290679020e4c98a81010a29dc30b86150c2213cc0bf80cd03ba020c1d8853909ea2802066c6170c22020c1d8853e810729dc06686270352020c0b98a7115062a44522833509f200bc23689b28c4f02140b486170c221334263832506320f6c0fa853e886f07fc1f482bb885a01ec04b41a993262a04192808502d2185c30a832309e60d640d640cd810a264c30b86111d16141429d81dd07622a043138a708107054c0428169029e29dc19586170c2a132c2638323063213cc0d4817f022203cc21b82690e461b3446e8083019a287a042c4cd098e0c94191831f063228441ed80850a0a2ad453140859522021439086170c2a397427984cd098e28441ed8173064a0c7c52e815513f2299c0e98e3f1dda05cc26683af0b6229dc30984c7063e0c6415d848102521a8c33886570cb102161928323063e0c6453184cd098e28441ed8ab50a0a08ec0f8817d063e0c940b98e5d13f2074c005872115221a7c08880d7010a22cc4a94721899a131c50883db152e297455a81f10a0a05f4548876d04761a7c06b8e388d3f29c411d876d0996131c21b87210d3d2a5e72e84cd098e28441ed832506460c7c18c8a6302e605544fc8e3f13b528464c98a81064a0c8c18f831914c6185c53b832b0c2227e429f8e8903e213d45388a11076e2a5a72ec9931501394612a8e2694cf38fc53349bd8c9e01da4dbc95f137119d63098057136e16d433a495f8c2a184c4de851312bd393e23484029c6700bc1be4e2d9c660dd2715ce5715531ad47134a9f9db6003232dc5b102e6184c192831f06320e2c01d80350576075c32c86850cb52a66065851100a11bb621586ec93ef391c29d49f3806a0e8c1c44993953e29dc4c9892313ee29c454c89f3071e2aa24f9c4f913e62844457c3b7115e3bba4f9c6110c2e14e4282853f03ba13e426f81f11c5a0c94191831f06322a4453185db1c6218dc392817f1c5627cc28d4a9994e229dc49184f913262a7c1d88aa9071e2a64000863295533b541984a6d872e281207ec0fd1c7d27de543899394e218543098a7b13ee15fc459899294ab1d3c37c49f78996131c18f83190ab610d44598a9108f60adc34f49f18a0a19fc4f8491784b2245a4f8c6170c22141429c86170c220c9418c83d70a0a07d429d49db9506296c0de8a04934f0514168804b1cb924a620d8404924705cc54148bf830e05ba458c19b02c51cf611c815c8cff055426e462d955208920b9c67f134e276c26989290a020cac52a86170c260c94191831f063218b42948527075a281401488b103e21cf40b98a6291630eb4502838f037222fc26684c714220f6c491834513e11cf61d88a8d03ba0c94191831f063207c41eb811114c629c445886cd0e79276e28086170c26149c1c783ad140a00a453681510caa0ec449449af8c561cba4d3ce4f152124a630b861114a5247e1958620923b05fc4fb48c989fe1372454c91d11921a14454491d8c2e1854309891d0d0a16cc4d589af09c2247a48ec6130eb2269c27089290b6a24724d3c6150c26276c2da89a69c9f22fc53b84fb0656295430b861109fe14e41d88e4f03e228440168e511cb705445364e51917e29dc27d86170c2619541c785269c9f0ec4192831903ea38b41eb84d51c7a29c2724c98f0671391e30b8611064a0c640fa83d30a7116462cd85909c8b185c30883cb0a7138f637083349c7322cc34f4e378d22056a573c02b0c492b06069813e957f054c26e4abb9e161b4255bc15109a92abe233840494730cb451c4aad86fe11ea4b8c02512e12aae01289229553399c2014aa782b62a8e3458e2f02e12a8638d84e8953b38e40b84a9986f222be45786e4952f296c0a686328cff22fc53b46418c821b8a316c6170c26136431686170c260c9418f815309b219fa549c19b02f129a62808746939b106c4e64a658a0600d41d2838894bb0c94191831f0632298a52ac6170c2213fc29d4a5389fe14e2528c5030711293e14885ac94930b8c0eb4a4786060502520c01f053203ca51fc28f04d528f637f84049477109c19c48e191c2389a51cc42b1311192e32586ea946f10ac2004a2f8232045a515c24d02f528a612b8170944f0be415a4a2584c205c2511c20d02c5288618e83210489287610a81d6942f0b5c15a4a1584b2089a509c2dd041a0c9a507c59b09d128362ad857d0ba9282612b8e26940f0fd47664a01865618da4ffc45701dd27de114816493eb095c4e7c17102fe273c0b249f38372058a4e1c42b138527b6213833693d706740bc49e79d66)) (q (ReplayFast.packedGroup 6 0x72c3b686e50a5214b42a18151029e35d46d28b2102f605fc273872d075a18fc5c587e1811a00523b9c151029e0de46ba46e58336205a1bcc1f102f901e640e87e1008a1e8a03bc151029e35d40bd81510c9a1dcc03b8b8b039201e203bc1510c9a053c6ba819b164205fc0ee81f117ba023403b40798c9a059c16f81510c9a053c6ba819b164205fc00084d302fa07740f88bdd00ee022c0468b8b00ce017c1c780351b420de4372864f00f1205e0b182dd02c914be32681cb0002054426986dd0dce202c294852f0a060e3c1bc8da0901719340e587e585c2059a3b9c151029e05f46ba417782fe05da3b6c19d02f51a9635286c48eb31d6443a880b0a2621ea3acc7590a2a144440e4759902e145c452464d829a054469c4077800201dc00a86390c991c8e06f80168c2b166c30a84e88d9b116c52046118c22031235dc44d048d1a7e1a081028d0b12dc25c85408cb7085416c80ca8cb306740b1465588521b6a322c2e10a3e0e6419846338a52185e17085f08c2b1b8439644d189a6134430d4613818e0ce4308c66d0dc5181e29d854112ba05e22fcc04d002a18ec322457585f212b408a813e8a8f13ec236837c899f0cac72544cd829e095454e44cb8062026c4788061098f0b8c093441f8a26107a232c2eb04ee3b22230c4970096145c09088c70bc1107e1028548872712c41c04391811212cc06c82ff006e04fa1c0c3010c090cee1d08a50864f0b9429285f2864b117414e80f28647087c053431f831a13a44d781708633113422d80da857f117407742bd8a9e14f215cc06500c2085c05242b18a9e14aa028c051142509c6028897c84930144158424780a211920edc051070105ce0288ed2820f0144761410380a2133a065c051064d017615e8313057d015e124831b048d0146028810314e1014602e80510a12015c22f831f0632184c30885d1056a00ec1c683b10542041c2ad8a8706460c947508a7b151a132c2638333084e10d406586df0671032e30a86130d6a39bc11284010aca236202bc05114f6040c4598a711d160ec436d405180ba041c26b8e891c8a29c41948a9100a21a141d88a7b11663a12028c31f06320adc548892300a2032c02e810709ae185c74481730c260c9418f89ab0b6626941bf89990a2e255c02b81d280a3014402e810709ae3a241d88e451522248c27b8a5b14e20534194863280a305cc54180510372017408384d70c2e184429d8e4713f2391426684cb11620d7a028c0511522041c26b805d02e6184c192831f0632076c02b845f0cb60e8c0eb82b712b1076e0288a910b66015e02e810709ae185c308853b1c8e27e472284cd0996015c198835f03360594086c5750831015e02e810709ae3a241e98e45152205cc3098325063e0c642a383a303ae0adc32c405180ba18440b98325063e0c6402880570a260e8c0eb82b712b5042e012862482131bfc3a44107820e017430b861109ba05544fb41078a0e0172081c05d0a0e3912042c3b10669020e0bf816480bb11844918a7702e60c9418f808300ba054c00486bb03a6042c03289db14da203202ec085001a008c491805d14ee13e474581091cb60ec43aa8a05072e1952041c085010503f63ff87fb0a261f9a041c4cd02e60ebc04189f109b609c2042c05d0c261844263831f063202a4083405d946a017404286150c2602f40ed82b913a5021605e80850c2a017430b80fd12461444192831f02e6145c4b681d711460432042c0fd00ba02f449180850106132c191834501e227ec08186170c2a184c473851111d5076e49180fd1532076c2c7805d017a1854309832306320cec288826d13210cee49180fd1532076c2c7805d017a185c30a8323063209b44c641db83b6107c55841db810a27a449180fd1532128c53b83930722181c38b877d0bf103f605e80fd02a611840b984cd03b604341d742b98996131c21c410d898e0c640a1813f021a38fa0edc61500ba02f407e89230c2e26e44af8325063e05cc23081d702a6131c18c8271021a04fa081c0df145903f60428a91017a040c004800b01f9040e191808302e60d0c1928345036e0c7c02e810303a6076c19d8e8a83b7076c138c6cf0211076e041833d0c26184418f800703b605ec0bc82b900be1a7c2e88ee11d3d076e02e80bd12460c8c18c82710d9a185c30a8613131a2644289894c8207248c0b986170c2a1334192831f075e076c4db40fd8c260c8c18c80fd001a055413486cd10b1017605e805d0206132c19180ef14ee248c27c832b098e0c9418f831914f6286c7508151087209b454685890b1623ec46e80af132d1c866b585fc8213184c30884c7063e0c64083c2b508fa1742081c31f08c2040c0838109024d041e3098611063e174408381268207118430986110d3e174435d810300191aee309861109b2136c2e64103863e040c093469f863e2a7c085c6130c220c7c18c84d909b6173c08582b488c3021454840fd9246185c1918319001a03f40aa82690d9a201c2898854821b184c308810f021a174207ec173001a054c460405d817a131c18c80511cf6050c09f805d05aa1a7a02ec173099a248c02b83af00d200fc06580510a26021453b86130c22181c07e805d119e1c8c39081470892043c08683e900a624442e886bb0c6a2acc23084c081fb184441080fd11e91a7e0b984cd1246) (ReplayFast.packedGroup 6 0x1adc515c15d02fe28ac7134e4b884e265a723c69102b939160178004953b2a744cd4e3987960cf2716c233141138ae1e5838d0eda0e226b4c45f0db526a619c83b113520e32310c469005e188255ac6eb06f52ace1198e509563290434e4a9f89f62fb254ec7290d1d2a6e23384fb12b52a66154846b11c92a5e154846b0c591d663ac838c95272fb427b8be69523084c0fa4a8d837201922e9c1470ba52a1e0a88e2a922f054448b4997865a265a20ac44708291afe0a386be8a9b05242a6473382921cca37ec1510df925be016896e934f12544d34a5185d6294251ac14914692a0e0a889b688cb0b0c2324a81867e1a7a3cec79d071129ee0a6862482c318340b049fb841627ea520c329135521ee146887a92bb0e844ae44d1804a1342230c2d308c126be2248a4092a7125c4a941b38a0626ba0d8c1b3064206c24b5c03512d50af627f82bc8a8f00bc2a34383892e0e0a36bc2fd0dad26e617f89b894ef0b8c78a48fb860e23ea269c30709a50c8e1fe8322857f0a7415f45cb85f6172a538c9ed131f109c4c74a6d8a9e13ca4fdc3e9012a01ec4fd4a678822256a531c42f066d297610681f494b707340b14a51858609dc3144a4586420c741204a418512167a51ac2c5040623e220ac0af01ce10546b4866e8d7f112414486be945b0fa44fd454d84160fa42a64a239cbe05c250fc035071519d62cd86749437147c29c4a138a6e1742508c5010a9e137450285bf0a4d1b1e3638774940b13fc2a7853a94030f4c4b149fb84161522399c20b07d21cca2e9c4490ba527e62818035074a0e2a000c001123d27de2138e488ebf1d7c2d047578eae16824dfc9bf0b5527c6318862893d3109c4e349db93561b8c19a49d38cee03e2094c101025126fe4e5860493730364259813e842f085c05349b7805600124d9c417020526be1d0838a9357053c00249a587da0cf2287c14d11fa08e426a850f0ad9266616e824093270b9410681d093230e2c1f5838c931b14042ad85e50ba91096212845101a20c540774645839a239c1d6852b0c8a14b24bece870cc21ad405d896d81ee08924b5c3a3070d258e283838c92bf1984347495d867612a41c5495b865a39c24acc1bd02b5255e1508224800708c411240018002000c27d8e2c84c7038c317826292a70b542ef494d85da0c4246cc29311b124a626b82dd05c214b2473c1cd02cd22a6253847c848b11ac20241d989e60a5c2b8824483ab075418e81d890f70a2c0b246e78042113436ec3fb0205193610583e9085914fe144844901ca3bd404b452f889a10d20bac28d041e05d40da44d38972050a1ccc46b080507260e581c50195070e0e181c9019501de43d807702f2193451184d286fb0b841cc408b80720f341c4407786fa21ec045807702fa1b74086c33d0a7a14fc282839280ef21ec0f78076811721ec326852f032e06742ac81510c9a21ec297819b16420df42a1817f033a3694273872d0c7e005404584ff157e1b9c19e8341021a2e2c0468bdd03e20e441bc410d839a0eb40b3810d06611b9e1be86dd87960f5c1ea81068a5f21ec0bc821309a721ec0bc817b05fa19340a888170a5e059203bc87b09a605d403b452f85163a82269c87b0c9a05440cb81991d410df60a8887b1152367c326837903e225cc0bc89eb02fe06646d288e70e5a139c274854306fa369c27f853d0a760ec418083350a5e032a1bec1510c9a21ec45481f113d636941bc850b06fa181c29e84b5060236ac302859b0e8e36a21bec1511b3e000426985050a0e36b46d0892907620cd436e86e706fa119c6d149298a0a21ec45481f10a7e0de418088fb89721812473c1511b3e1b8419b8151119f36ac2138da2916f141c1e98388915321ec32688a91163066c4588a9302f605940f788b691531934454815117ba367c43d88e702c6059c0cb88cf11f63684491c507122300d4486c3a30f3a27ca47dc22902a2134c1db88af066a0e3c36c80670662197408c84070176312a473c15110f619340e481c311ce3a840f782ff02f923d631c801491d710a420048e78c9a21ec0cc88e702c922a6326887b1152059440b88e712e6054443d8ea103de05e2473c87b11b30a2c0bd48a982a2367c5ee8b8b0c9a21ec4598b21011a05fc0cb8199033a00546d2863f0c721cb436c84e7066a09cc2a183b11b42141c29e81ef115122ce0cd88b1152625cc0b281ef11660142467c3fb01492316133817c918305ec17e88b785160142459c3e7051e05ea1f3c3e7004122a60ba80770195229618384b9028122760ce829102f521ee0a8814f1ae9172e25585cb0c09207629c854104263b32405c44d02051e8e22581028f3b0cc41c5845309521dce1f681028edb0cf43acc4a70d751b962ed856c8bf3119c201410982ce0a4c0b140798212266a03bc31d0c9a05440a78d750dca2c843b98bdd1016369c03b81b905ca07245c580a1011a1e8c0bd800102fe06742fc85590a221e7203bc1510c9a053c6ba86e50ee62f744058da7103a0b7c170876d1b4a01dc1d8831d00f2205c0bf87590116017c03380351b420edc6cf833d10eb0fcc22687878966040a3acc1511642005431f872d09ce150c3ac83a9014a1e1c28987a280f305446d38bdd16422e2c050808d00f21e1c28985590f3920760b3864c9017202c0a8877317ba13fc326814f1aea)))) (q (q (q (ReplayFast.packedGroup 6 0x3d267dd800b02aa3f2c7a44991801213641c6899110ea05540058d7b1ea23eec7e68fc51e93002c18c8fbb09b6054c7e7857f0b060a2c7a44fcf882e3eea7e6cfc71f97169422e80db1f930bfc1354fc7896e040a7e2c3cf02053f0e0aa8d7502a617646934f5182aa32646ba8d8304de3d4421588509f830be415b4fbf82aa35d4005800905420aa47dec11719d517661188c3e8b6f0a8426d815509b217642db85d51b093eee0aa8d7502a6349c6c082331daa35ec02b8c3f082220ea7dcc2a91b093c261b68f08951b057c5468b7e9f6f0e741c44fb5804a2f727d8cfb116a13c7e0128b729dc300ec66f43cd9c4e08c45d9414d829a0f321c3c3ed070d3916194862493b70cac72244158922105237ec32d0df91cce30787328a9b183c2a6476f8652276a0a7c14f0edd3a260168e8892bb140c4ae4eaf80763c7a287c03b1dc1062e3a4850e8313062c0c48eae9f6700945f44faf9f5e39927d8c02517653ebe1188c4c9f5b11d41c64fab806a3cd24b0c16712c2058a7d4c21d0ab13e9e2ad85010cfd3e962f285cc9f47061c5534fa187620e127cfc155130f142476c46678cce1be4202415182a2261a7cec1551579022e01c808a9d5317947544d17999e02a468b48e7800e239a7cdc5e50a513e662138d469f2f1b7c37186b51f2b18ac4fa4f8d88523e341b883730ca93e360a8870306da1bf278fc5091e3d3b862848ee093173e3469d4595931616527c9c6c1055d282e50580e6939f09544e740838106089a05bc145016d020e1148221010502de0a380b69f2333dc0548caa9f1f05940b3819903853e364588b228b7b182430585bc9f17309c0548c169f1300bc23486fc9f0f13dc6da4f85855239da7c1c4691b8d3e066dd84fb1b5d39ee21382449c6700a45b548e793f20e940e68e7b11cd086e10d80a493cb11a438086eb13ca38ca7bfc4fb19713df6797897892c308a40bf89609ef732dc0548d029ef30a341354f7789f6316a7bac161002d3dce00589ca9ee33af42a78f389edf002c7b6c5011db13aae7558e769ed717942c24f69804a2d727b3ccb1015233f27b2c0df01893d8e66b80a91a3d3d8667980a919493d7e017802b18053d766de8f5b89f637427acc8ed1bbd3d5e1548dde9e9f05447a74f55846a2a5a7a9cee70b39257e4af815c9ea3326412c8d8295532aa476e4f4f9cba1a727a2c02b1e8a3a1a7a6cdc70ab6370a7a5c57f1e930b84120490f8c12243a7a3cc2d015230824b4c59912d13d1633480c69e8714241c64387898a0fcc23f83869e8332640548cea9e7f337c79ec0a9191513c627888fe9e6f11b41bd48d993d60674460c1651182058a372c2350dc9020e041817080a323640284e6d82a239b479b4f3b805a2f8a79cc3d703e204341bc4f3784aa2a1c48e81709d93053c7644f358a0e38aa799c4f91b8d3cc61548d489e5f1ac438a899a930f09544c34f2d84c2318a795c235150d0eae1d581029e53037c05c4f27805e3682324c64902bd3b0e0a686251d853c960c886911db93c8e1eb8bd89e430f5419e4f1f88f20e2a78ec69b02e13c6e27c8c4e9d7b23dc1eb81f106f224bc78d8ebd07213c6e47b83d703e20de4497801d07211d8e21582590ec6234278cc6ff0ea53c5e0fa853c9e2b166c21589169e2323dc4dc8378877326c41dc4759855236ea1e6c1bd1555022e04583cd0eb20cf2780c47d0bad188e3118f009e1f10442014f0d85f204fa660ccc10152342a749c4290652135437086ff1d261014784c36f1c8525f60a8897c9e0f32b40548cf89d6f3adc6094eef9dde3042272c60f0c1a1392782c0f501553c0e1b684049e0310a439f45698c1618342b44eff828a051c05a49af9d7226ba77ec6ff1ca11b1e36382ae9c770ca471d8e8c8c9319243484d1b8462313a461c8c314c5335666a80a91a353bee0de8cb29def32fc0548d089d073a0c6254eb19d62061c34a8e531db93bd662582391b51380611c8e009de732a40548cf49d0706f447e48eb9d1a3a0c4754ef18cba1ac24bec02b12f9395672a82249ddf02a46114eed84622d5a775c41111d53b961198e509cbf08cc1188c56956735fc0de8b7e8c9f2acc72f8eb080eb193c03a4ee38d6e0892551caa31db93b8623c838c9dbb08c40ae4edb84623b5e12a8ed3830a3b2e551815c9d9300ac7214ec79a0a13dc67f4ae786522b9a761c2311ca13ac60c38eb09d8305f414681789d7b086c0db49c39cfa270a4dbc329136d3aee04d805e8337066c4974eb781523092759c17f14513ac612a817099c31b8c38089a8991b32346704ead88523ab47464c8d815232320dbc17902fa0a340db4d4f9a9e06346944ead9d061012752c231150d257e4af80b892fb00144be870108053a8e0c88e4794f6391a750c45101d93a4e21483389d1f0c0c09f4d6993e60e8c1d88d69143d3a3621483369d1712a42404e89805e2f2a742ca9f17c139ae16f82dd1cd60c7416f82dd014a017a346cbe109f22f9a28dc15f0a361c943464e7f91d20cd273dcedd00c939d64c588d09ce31b8c19b4e6b80ca0fdc02f498182fa26040bc44c7898e018a734c3030a81399e14780ee97eb01841718062977b0c0c0a14bb5976a2ef41188bf49ccb0574554caa90d1d071e0e781c70195398e394856a9cbb1a4c35c8a2a976b08cc11c8bb49cb708cc5154e518d22) (ReplayFast.packedGroup 6 0x18b21b4c4f91bba13ec6f2836906da0dac6dc8fdb0d3e0f141f9886c9fb7136c26c83d50c0218b44368f4b8a3e17321b5cf4b066a1b8c27c8ddd1fb60dac014837317320eb44394f4b88be373c19a86df1cde13e46ee8403080e3d2c0148b9920230eb41984f4b8ede000a75ac32b1c8538060aa815309de06c26fec0b301621ea2447c8ab111e15944224d7189b6054c02b82951e95354675a814098ff0b6c15b4c399aa235c411a8c3896a708e45a94c7b8472312a62ecc5d046208e46fe4c5d98f608cc62e452185ca054c290821903a5317e62f82311c01317e62f823318fd403e1ef83630779403616c82b5062e074200fc01f0361402e2a9853ca007400c66f4f839f063742804ccf908ce33ea75dc0091d75231e4638952a00f0b5c7e0500586221bcc08f500396d606f467f5001803e3b127ffc045008e2032238c49d07be11c27fec9b300ad29160a98a449ff71f8c28b87d498c3055460f8c4504aa318261dc15302aa06c43f387ad1036204426d88050b0615940588ad71876064463d4b1b96362d0c12b8b349ff30a1c270859e929b07fc4a64ff78416025a7acc2951d353a660048e989c3738a473e80c692f71acc37c897a9ac72a343594b379c3608cc6b14b0f833e068c0654add85ce049a56bcad7160e2c3c11a8ad095af2b7459b823915ad2b76119823115b93cce23384ce91db23b47998f589feb14240454ff382de187630e83389fe30e841984a018072280210bc05b042d07160e2821d02c53fbe234891e9fdb13dc26a4feb88521c0a55ac467156922de01c88b69fd310ac7e84fe7880e39227f2c6930d393f8e1198e648e8b00a427c87449fc3009c7384fdf885233827eec0270c493f6e19480049fb30d640d74fd78c4a1a6a7e8c32d1fa13f567378e569fa738d438f4fd19f8610127e7ce770cee187a4c2c62513093f363a786b2955308c45544e71865239c27e5c1851c8d3efe7df89008e1713843854fc3800a1c027dfc6250d6d39c60028e70956b001455a431f8b360c7a7dec4ff157d3eee2808abe9eab074c1d681d094931894348407780ee2922085c0770215338e03b8ce2844701dc1114e4b80ee392a311c0770c452ac603b8ab0953701dc54d46ed80ee1bb27a2c0771e893a4e03b8e929c8301dc7204ae780ee2b9a4dbc077136d38ee03b8e3a9c8b01dc722462180ee18824edc07713b5299e03b8a669c8701dc721496f80ee25ba4adc07712b5133e03b84ce932f01dc4cb491f80ee247a51cc0771471262603b89888c3701dc30d461980ee186230fc0770c3d3a1e03b8e868d3b01dc34e4e5780ee395a38ec0770e3938c603b8e3089ab01dc26a471f80ee1c7a002c07700091c0e03b8702955701dc555462580ee1892000c07709f600027a8c21503693d2622b80ec9e133c240be830301953c7632e8f289e1305ec107817c9d6b0bfc06d813c9acb036c09f47778b8623ea384c4a30b6a17ec3bb85de88e30d8c24386d10e1211c2674c035001933963da800c9493042c78e49d3842a292237dc9d30df5338e196862491fb1794280898d0b9e12ac23e456d88221cf447e8e61017615b410082d3037e3ad41c14a8d9c6a27b24c8c4111ea925d60f788c492db25b42014481890233a4672846719c512066b2846d08d635821bfc37f0901199e33380c68873113421c42ab8d860aaa4abc2c304fe1b2a43ac31d024d102e207840b0e2d1ac671386b31c6a298a17ec2fd0426032a331c4590b4d16de2ad85850afe11642db462d87aa25d22ecc54f029714ac29382e50be1000e2ec84c9098a000c08cc33f0869000e7e181551aea04646bd8c3f0006117c20384030e021ae4713824d0dee197405c80dd0016052a2ecc003095a04644d98fba8897112c25381028b6f0a5c2d641198b6e046412383308b6f12b400141a98a8614e208ccfbb09b6002c0aa8153023215fc2c182e104820a2c14a8d7b089a052e06d8f5082333eec0058155089e3f2c7a88d7a8007055461f81551aea054c69384db09b208c40a58d850232198c35b800312ae175a001c1190cc21a3c0aa814b1b0a054c6938d75046206a42ec800909b221d41c58d791f76000c1508a0d131a20dc6bf83631072057c25a851513660fe442040038232198c35b815502a6349c0018d74823305540a98d271aea08c42ec8407017618b472a8fbb0bb205540a98d271aea08c408c88750b6e15f40af815502a6349c00484d9037201942968ab28b6f05540a58d8502a6349c6ba82310b6e002426c8875071635e47dd84db0b0220dc2f28d7f072e2a32316c1190352002c0aa8009054203dc7de414b82aa054c6938d7504621764203814b0cc21ad405d89910449052e0aa800909b221d41c58d7909f60cac0a58e568353176420381551aea054c6938c3f04621ac46c28d7b080618b437b81a91f7d264608c8fbe8d633eec2ec815502a6349c6ba8c3f046220fc20384d9141a0a843168d7a8bb321d419845b790ea0cc40aa88751f7635d40a98d270af616dc2ec88368b6f3eec2bd857702aa30fc20381550012136443a838b1af235d40a98d27046220fc42285b71af6119c23482250d6e1ac43318e53017611840af487582aa052c43a8d7b065a360c7a889911af23d247e6810307d626946bb842711223c244404fcd82aa12dc09c833d17b235dc1db84271101)) (q (ReplayFast.packedGroup 6 0xa74165852f0f721e041f182cf0f6e0a5c26d8415065e161220ac29b053a0b2c3d582970f62056429787b90f020f8c16787b700b2168c2d2831b0aee1eec35e815302561ea46fe8045169d0b3e14e878105361eac14b87b105221ecc02c85a30abe00240a9827506360c8418a838f059e15dc3dd8623082a1eb40318159025637f45a7441580160554004815303a6148428585e50f820adc672822105d60b0c3e6854d0322353a167c781040e05240a9827506360c843e2860b059e124c20a87ad03a60744285803f0bc61dc43ba863111f2025417880691c4a1eba20ac38f001213640a981b902b2012428b80630a5a2de2165c52f00b2168c2d2855f02aa054c14d829705220c6c19085590fda1fac3f9878507c622bc0e887e7059610543f8804911ae15dc3ff869f0a2e2e145cf82571761235e3f587f50256111c058848d0f9227f4398441587e61052457c29b0ab21fcc297878507c601642d185a5115e1af43f848af807e0a6c3c282970fd60a443f681470abe00240a9827506360c8418a838f00c6074c34f85770bca14843fa82b70ff6111c24687ef0c1e082c457469f8a161a7c3ff4559902214bc02c85a30b4a157c0048153052e0a4413a831b06420c54008878f0f1a1e542ac803f0d7a1e4c03183df03a6142c46b85770f4a1a7e16784930d3d235e3c6814709b616143cb85e50a42111c24682b70f3e1e443078209115f0bac4e046bd87e61af22acc78d09b605540a981d10f1205646a782210f220ad415b850f0ab21e4c1f9832f1ed60eba2acc78902aa054c1c78ea90ab21e7c28a8d6d031a34c2415c853107e0884431481180b2168c2d2829b052e0a4440887ed0fd62c840a988af04ae20ac58848af82aa054c581823115a520460aa81530f9a22bc1af8811098a2c7458b8b0315a62c6421a8231084e20f2457c33d067e1e1a3e6c1530f9920460a98811115e20ac11887ed030e2b6a457cad110632c245888b0b04ae109c546897a9023054c41987eb1022095c0c38b10905708c412b8ade9023055458d47d7830e2b4a3e6c7cd160d0b361548b30823b0b3408e47cd82aa2c540c38b348da7054c58246bd8da61af23b6c25504ae3082369c10309b212c41d6881c8d7b0cf41af46718fda02fc3fb4621816202b43eb452f80b2168c2d283fb082b040c1af83e189660cf202cc5a30b4a157c005815505360a5c148829d06360c8401083fb0206126402c8577082a0d1419784b301b612dc29783e1112e1f143ff80bf00b605ac418807d1c490f86010831b06420b3c31083e10f6e1ee424983df0c4619c434fcef90bc519c60a9850b0a22145c2ac81d311ad188e0a9803f03a204ac3d6804b0f5118860a9831b06422204438849307be18842f187710dde0e6c01f81d10256204c02587d88c43054c18d83210a16144428b855903a625921f0c147001e055413a831b064202fc221805b01ca19bc3178f0b07c2124c24b87f10faa05ac0958829013638921f0c60b0da6178c28585590c4221b41f088768c430f7c1f288848a5f054c3d9884b10b22144426814709260f7c30582cf08861b4478585e30a16144428b855903a6252a20ac02107f6040c13a87eb108a182c3d8814710661264007800b02aa0cbc1a288370966124c06d883d017e110c072862f00b61b4c0b583df07ca208c41c85351081016e64d8ca5084e327a02cc5a5053a0a6c14b82910662002c01083fb0206003c2af815304ea0c6c190805903a204ac1a2852f0966036c02d8889109e20ec40887bb0fae02fc0568159181d016e00580db02a6016c20a87d10f961f3c3ec81591bfa02fc607405b82a61ec43d687bd1bfa056461e8967186d016601083fb0206157c13a803f00b6016404d8e250016003c0aa852f0966036c310882b109e20ec3dd88890fae05ac05686228c43002c06d81550c421f343e887cf0fb21ea40b58dfd0c4702fc6084621892210543d887ad1bfa056435e452f8fea1eac20a87c886d705547bc4213952214e2083c52f0c423c846dc810706d62fac1db821286d714bc3108f211b72373c19581351a06188c1b541078a5e18847908db9020e0cac1d88fd3066918863388db90c42040c1f983ed0006373c0a98d47020e0554198835106a6101c6eb81b1030e1fcc3f8836312b518862298dcf020e0cac198838f115e18845f58d031d260da2338c52f134a1a7a297c1531a8e000c083832b02aa11340ed84b3020614bc1f98349068e2cbc0d881850fe21fcc1b38670878b2cbc0a98d471b563164118800302aa09bc65b825501be20cc7ac87b2842713642568883078a084c2a043c58c0237942338dce8427136429c8213096605544408dcf060610a40fa836b827232da1b4c12d196d041e1e2836909f2377427d8de506c20dac6dc876d09520f5c083476d89b21db21e2c36909f2377427d8de509b20ec41e28db90edb0cf43b684a7089a286c0814fdb8b82149a1e2c36906c20edc1e28dce9437154429385c10a710f165f5845f1d5a32dc256812d08f90da627c8ddd09f637946d581531a8e136c00581551b9e0da41e28db906d60ec41b2887314361804301824708a611647568cb7063209ac14585831cbe20fa50dc4db09b2286c2e643c586d213e46ee84fb1bca0d041e2887306ca220c7a5c3ed07aa040a1e2c4db09b20fcc08186011e96) (ReplayFast.packedGroup 6 0x3244a080f70916183c00d83dd028a0b0406a8945024622ec02380e302423afc49f412387f6006a071c60f028a011c09086a31d2e01a436884250892234a06ac01b09920c6c2bb83510b5d032600d84c90192179c20c40c980360fcc17282e101aa251400d84c5100a0b9c479831b062624e424a80e308f611fc01d86051292048c22488d301920032091c36105ce0b9417088f312721254307801b099213141ee8145086a0ccc1df893b094a0ee2071c2e505c2251400d84c5062624fc07186051291038e220860f00360f7417382e505c223cc0a282db126e0bbc2c484a30e1d03562a1801b05ca15dc06a85ed01c613fc29540e3898a0e7c23d40d585ca0b8440285c480370b9417082e711e6006c2458941092224f425685c6811f034406a401b85c20b940478103003612e44a4401b811e040c25682c105c20b9416d893705ce23cc00d88bb011e040c0ca80e30242011c49c8499128216e409d8123082504ee17282db05c224dc17786c90efa17f2091c46f07fe0cbc49e40e3820619f43838d6b0d0e24dc479819509320514259893f095a12e425b8941129224ec30482ef0b7217ec1f1846f083a1302047c2e105ca006c45d82e711e60b6c49b82c1063a0c4c261843d08b2116c3dc894511a60a240718069011e25fc07380470ce624e431887731286147c072c3551d99038e048811f0d0218bc55280e2812303d422e408f85c20b9422d88d308b22514144860d089a24fc17388f30f7210f4261814505b624dc18d82c1063a0c4c03480e5008e023c04889390246047c12580f5128204fc05e81610942128c49d89490b820dfa091c6f31d2e0c4436882ed094224cc043893a81cb116c46980111232003c22c89450512113449f87b9087a048c33e86810d061aa4317863101c6014c05f8943126a13bc0ba81b5126605a417681fd03c9006e17382e505c223cc0a282db126e0b0418e83130036234c07284c3087a116422687b9128a24fc30682890276003c05380a5007e048c379868700fa01fc499893b05da25342508311128613040fd83df123224e4277851f140d04ee144860d0d4e25fc07a803f08ba029c03e813f003a24cc05e891905da07ec35f40e585c20b9400d88d305ce23cc16d82c1063a040c07280a7001e007448c82850e0a04ec14e4705926e23cc0ca86a70886104e259893e832b03dc3e3413b85ca0b8418e80e5014e007448c801b11a60a14081849905ca0b8418e8ed5065e0d642af85eb0aee24e4766894512861834270844907ca1dd43af40e582060b84172801b11a60b9c47982c1007e104c007801d013624641428195127a0394019832f00c9039617282e105820b9c47982db126e0c4c22e81210d0218bc259813b127e02f422180e48827006c18e80a5020600c401f82e105ca234c17388f305820194197893d053a111c09186810e0a12cc49f841307fe1f1e25689408f73114c22d829c8f6f0f4c1d745c788a6040a2e2c5c70b8a13723d7c3fb1175117607b8941095a050200dc31b08b6006c079429d853a234c057893c853b02cc05688d481e30a7422e80f08f4f0be40a143f7897204fa064c0c913fd085e1fb82168a930f942a44775828e112438b444f889e12c44df477387d23fda35ecd3b1b6a06f45c6439187ae0e4447b469f918205e2311c33b02e606ca2f1c3291fa627b22e5c261085e031202cc059096e01642d3c4590ee5168e0aa82cb0f990a4614889d515e110ee104820110310d1e00584b301b50a460aa82cb04c22ce202cc29100b2116408185a709d60aee26c84b90a710a6e03e853c8523168c14e82970536169421d8291106613241ee834700b20fec1fc878d1082081c2e582bb09be169a2e5c78d107205540048823011205ac0378ac68577389403482ba8b4b0fec01045a3868e0a4414e85a3000606140a98d3904ae351a2d1c7b300220fec3c7455989b2155429e44bf896214e221dc05902a62b5a1cac4d90a710d1e14d829d097e0fb422c82970fd60a4402c85a7072a137c26287ab028e1fb426c831b062a0d1c2aa853d08761fec712860f07f604b43c282b5041619343f7894f14a10e5626f87f307ba1eac0a384d90fee128422185550a7a1fec712860f07f60fcc03487850fe2082c32687370e823a4402a8717077a0e5404a44bf88b20a5c14d87eb053a1eac14887ed00b2002c0aa81531f8e12fc19e80db0fee19c425d805b0a9b095c297ccbb084e32fa25fc45900b2169c7e3810309b212c427585388977331c64b823319b50b2e12c82551639063e0aa815315da2b840c38ae2823306446504059823201642d185a5031e040c1ea835e831f0fb408cc5a505360b2c24c8103031e1fcc25081190fed063e2d282cb0932040c25f84bd0976157c14b829104ea0c540c788331072129424e8847107e18142e585c10b6220d442282eb0592177c3ba88f907f6081c3c6418f8b460164148829b0596169424c8103062a09d414e82970abe063c408815502a600441678415094a12741fd878f0f4e1e6c11085cb0f2110561fd8794859f353c0c281911b11063e25f84bd0976126400581550012054c3d987b10f561ee4252849d0f8e1efc30285cb0b8216c467287c504420bac16187cd0bbe353c3ba818f11f10b2e0a9829d06360c8429782cb0f021ee41f182cf0f6e10547aa87ac882b))) (q (q (ReplayFast.packedGroup 6 0x54c1fa842f0a5e356c70781870fd9096e1e384c5017a04fc0aa826b099216c426f85550ab201f40f580cb055a16ac2af82710bce040412d876b91261e6444b864d0fb21ce47858952855b15540aa815309e60d6c0d6425b934a055405e805b058209242aa84df01ea132400484d902a616c42d5855f04e2179c08083f306b6149c03080f103aa0ba42bd84971292177c3b587710d82253c12d88550c9a1e3a12dc0bf04aa096c15687b49293216405f87c4928b124c307851115761782276c05902aa054c276870492870fb429e49419a6a06446cc493f87da3eda479c8f3195d24f610881f480b7016c49e8d910852365a49ec42b085e363a297c25704c214ba2a6c15500b6153465b47578ac21d5a49dccc504ae336a0c7c355020504660aa818f1276061408c493b82aa054c0c78c89031a324a49cc15504d524de3318b05031a350249ac3f909e520b60fd8209105a14cc449493380060954494c2611b5524660aa826e9217095c65b458990d61624433490599ee109c67d49039f261b2a479c427085632aa473c8470b12210a470c5890b1a216a456c8ad0b1e215a46bc02d1b4123561968ce3156d234e0838cd2918f041c5f58dc51fea373c2148db885ef055417b48c5892212343ea45178a2a145c453473382a6317c61c46ed86b60c9223bc47702051b46307860d11451a0e2ea84ab0b9d0bde17b826a8ccb12843994297852e1a0c16e88c687eb10ac130885085f70cb437642d78da21d7c61942978a021794294855b0afe1a0c14b83f50cca263417d82d70aa6032a1fac55b0a0217942bf8683052e23142ad85011d52179429483f50afe12ac465c459020523162e782d71189231e2ad85e50afe0a5c462ca690481230e16b8e9e91830e8476848b58ade08d41198b4e915f11ac7558398902300bc7f747d7806a054c473800c8f8f38f432d4707898a141c38347b985323a6a308c42f01be184453147af8652390a3d3ce8f01111df60de839712e11d7e0c2819118851d3e2618aac8e630e141c4872b807611fa24bc72b092e123c2488904892f1cac481849713691cae2468493092a242a390c18d160915e617085788e0f0f3c40e46fb815a02bc41d451d8df61472382c21d035d1bee02c808e8de71db460a46f189b22072368cadb0fae2b42364c31d02551afe30489e68cc706140c38b288b53056456b8b77031a2dc22b7cb7b1dda2e8228ec6630b5215bc26e851d1d9a0c7428286be8cc70c84766851d09ba15bc33146c38c120bbc39089568d7f17c42f9856f119115e614b85790485048646381208d6300a475a46a38a120e12343c39d02051a0e2ad8f6a8cfb0cb438e45eb8bd615fc49485868ccb156c2808fa48cbf0e14225833c8cb70ca426a41c18382266a329c0271f9d131e263806084470f0c1c440c3896e021c5de40b78652088a05aca790033051c05a8a31016e006453780c30cd21b7c74640b5816e00645378a6b0ca6054c52b8a19028e051411880b50e9e197a329c01914de02dc33280a9132a290c3298a730746280c013865a8ccb0034011865b803229bc05b8e70842f13ec79940b7803229bc2138a8880330d145358a19028e05140a489ef003218f43308eff016e08a4118840714ae059419881670d9a29dc10b4019828e05241a1801914fa05fc0c6819114c21a7c52b4653805e051423486fb0e7d18d618c81028c5f13ec1db8f328bfb18e43324217842e22d22f6c42711960ce4724856511c1171659285af89f22caa0f6c1ed118915de0f78607060205f22b5c2590d6113062cd842f04b2230a033c0670a5a3b7c56e409d8062027225ec46b08da36f2251c4c90de112660168e4480eb009404680750c35122e161822108ca1b0c156446f89520fac081445d88b216aa227c58d0ad5111e7e18400884b11a4201802f065a3f0a20ec2351e5e2822209ce271de23ca21fbc313063a07d21d2c41108061bdc37f8e5303150e464fc8a6509520e941f685c706610c8e2cd8aa10e3d04361eb839106460432037c06f02dd0efe19e83410866040a1dcce7f12a90e4e311837f874222da18fc92902cd0c162e4810305cb0fe429c40178c82005a16ac7a7022d0a7629e813b0a710a1612b831e850700cc5c7424b89f6378a0f2c31d0642090a0e0c7150e3901be0378014832b0c1c1fb417583ae3eec0e8416180fe134a090c49705aa048209dc3050c09048e29389930a5503ce0178027171d038e017802716a903560c280c984ae2a8a049ce991e69024617b865a80f7193403d8772811f13ac47f40478506168200dc2e505c2006c3d780c900360b84172880505ce23cc16d893706360b041898093011e12f41f983ed07f224e449d8943008e070425284a1093a082c3418949127e250431885c1089e014c1c9894500d224d413e809105d61caa04cc02d099d023e479808f127a124404c860f01a902661ee80990e61024e47980d5053a0c6c26480f3001e03bc18982c1126e023c0498099808e0fcc49c40938416183c49e8491098a0f740a28093013213043298e97024203d407b80911282034449f847d09420f0c49d408f927a111c21f88d3011e24fa064c2e505c2006c06480d587f2250a049c6870c6a048404980690121032600d83f305ca0b8406489410036035424e83ed1275035617282e112720b6c49b82e711e6) (ReplayFast.packedGroup 6 0x54c102850b03a617d440c8511103d081624383dd09b628b440c8175007e0e6a101c01f00b21b4418384c500f6011c18d832109920f7426d84d902a616c43cc879f0f421104101878903a605d428583ab0a4e1e4c2e0879b0936121c10287410a920eec187878b1c4a14dc20a806912c9081602c87a108821b441ee87170eea0c343c0828f053224d44da8784840701643d0879f06360f7426c81b904061e942fa83f30a55080e0a9851305a6107c39c8f0b0bba158c02b878c80f70ff4104404787f2157c00f805904ea0c6c19089a507ba002c0a982110bca074c02387990f3e1e843c48441040a01ec2708785051a0a643c780db0f0203be05f854c80f7189c2d04047842217942e087770abe0d440a9801f06360c840e9800b00b20c1c4d285b104b6011c14582950526036c2d284d300d20482023c5b102a60c6c19081d304b6052402c86d104ea269402382b308820ab403d885510ca2064420858d05860bac1018f5280f7096c13a8059056611040a486d1041601ec2c6859d0eba1d844a78a2d04e22014077883484e3082c0a4827110120b0c17588f884e309c428a83f310b901ee02c86d1098a002c42987ed0532359407a83ed07e601ec238884a85671b4442b88a310ce206c1388842855b054c156885510ca206442082210b1a05646aa404782a60c6c19081d3051a0a3c2d280470ff6206442087c102b200443694047851a054c18d832103a6016413a82b3055a210c433881b0586056402342ad8882138415685a0856701643fe87f90882126c0a480590da20f7426c82b2808f0a3414785a50292136402c86d104ea0f7402387fd0ff2110424d82b387da14f43f98e2507e601a44b287f0808f05540a980470f86110c0088a0b0f9a20c458140478882138402382ad86ea193212dc14900b21b441ee8153112a224c430881304160b1412d883d04e22144146828f0fee16943de84e102b200445864271858a082c0a482eb04420aac232425b80b2225413a828b052621443fb82eb09c23a52108c01f00b2269426d800b0b020a2c14a829301b6169449a84d300d2027c0908851129a1fdc3de80110b45048600580db02321ff43f687ab0b1a02fc65b411982aa016c08c83f51292215c4b38854813f002c06d87990f1e1e143c080bf0231007e262830700160554135801f024222946b2809f0dda0ab2090c3f3003e084418385550412002426c81530242096c06585e705c6149c03081d484b7083412d4121803e0844183855504123b7c09081010d9209c2090c01f0422157c183825d02410a6e2aa84f3041e096e1f685588423155426484d90b5613cc15683ed041e14f2090c00900ca155426c852b01ea082426f89a507ba054c2d8876b0486096c09087d50f061f2c7fd8210824304844a98fff0ee20acc3cf425b81ea13242d881f706120c2c0658249055a0ba412d85ab0af6125c36385de841313641f8829b0411097600580090eee170408b424389b214ac0a988a70f4a21f4121881e84231af4024821084b721a442e87d308c2202204ac845106e201423087ce80f72134442885f1072183c175848a803f0fe40058155060e09ac03d84d301b6229407a84c90b5a26941ee85b10da20254104801f11461e7c220814904b614dc52e8885103212841f9887708e2269c44d81010fb9096e26c8942803f082426485ad09b2007c4a1815514ba0fcc40d87a109b2054c43c8edf0a56090e02485150d7a08465d88427175908260aa84d907e224f429e401f82aa09ac10484e1003e16340aa84d907da0fcc29e81f514ba083c3f38edf0a561e143f880490a2a2ec200fc15502a6007c3f6420982aa09ac26c82090f1e193439d8eb9128611040aa815303ea0fdc52e820f100e1fb41438ff90b42157c121883302b2359c2138d5c841316346eb40958da2002c26980db02aa054c4288895012a007c3fb409584fa224c1ee84d909c2082421689430e723c2c3a188a5060e05540fa8a5d0422204c3cc809510c203be1758a34812b16c42e180ff112e1f64289838280f713242d6825b02aa0c1c13583dd02a601a41e3809f035e032c160894b0a6601f4077809510a222543fb88930f3209f441684e112ce052403d40958da21ffc4bf8857110e228c3d084a1012a251203dce9500f6094c16740958292082413c888707ba0fcc43c80950c52097400140958c621bd44a78095077a0e5c5164945928a000c0a4820904f2054c0c3818d1aaa1dcc12889f0928b05540a9894492ff0f744da897f109a26c444249b5850e05543c7879f0b1a13841048ab91b32297c6ff497f87e625fa4d8c58d12cf05540a9896692ff055400484d902a60e244d8884b12fe21da4d8c1490942110426283dd12ca11f40aa815310a6226c4bfc58d12cf13844a2cd991ade061403d47ff8da20f742d887fd0fe61fec3c28441094205241f987f1128a1ffc4b285c10ff125968078487136103be03484c90b5a2694096894d01de15343f640ef8992046407785a4929b22543fb88930f320464270800f00f5252e1e3800909b202241fe853c813f0f1c004809e84b70c1c4d28009017a134c1e3825b1296032c04fc1eb013e02224a5c0bd09a601a40aa830704d6054c18e81af118e24cc428494982a609546aa81871bfd231e05e815500b60fd446347b59bde10a46fc43f5817a)) (q (ReplayFast.packedGroup 6 0x2fc65286f309761bec3e7411d8016036c44a8851111220f42b28dfd18c10466005828d01b601641498095003e12e4269810311ee114c14b809f01ca22544288889107a15940588c6081cb03bc42b8833109e15940588c6b183e10bc64040e187a6143a04fc00b01b605543de87c30f621eec3d9805b0aca16347088e1f085224ea04ac095013e012408a409f803e0c8404f8ecd0972063a04fc0950636027c2fa81d1024d027e04a831b062a002c04f828d01c20b4c51383831ac9038626d80590526160c00f80a38972171a04fc55f012a054c18d832103a6007c00580a30516036c09382d301fe12e4269810311ee10f404f87ab0fda1fdc338854c813f016436882750876027c44a87bd10a2218440980e10b42051c16282eb1dcd027e00580db09a601a447b84f301ca05840108119013d039603488f709e6136429e807d0042048404f40e1912a138444940a380b2025426d85810b06007c22981030972012204ac31b00b2007c26d830b0516039425b8095022a0ba42fa409581ca0c2c1458095003e16c41d58531096e040c229831b0bea10f40a9832103a6016413a80a3100a210c3e787eb108a20ec42082d109c20e6a051c05909e60c6c2fa81530642074c13a81550e6603f41ba82d7001e008403f81610146229405e803f01ea0eec070866f1d2e04743ef87dd0fc6158c38543bb8f821eb428987c48757007c07284b702060c2c145805909b60dae22985828417082c3f840e586160a2c18d8059003e136c1b58a2701ca160c4d9838389b6136425684b90bad039618d836b144e0c2c145809502a60c840e98059003e136c26c85f5022a1a0c452810301ca0e0a1cdc4910ead0e0e0aa84d902a614f4279807d004201ec39980fd05ae114c1bacdfd0c421eea03dc00900be20143e787eb108221143c680450a2601ea1b5c01f06160c340818321062a055426c826f025a07d4072853c86c713642a0430d82aa04c4137430b86360c8418a84db02aa1364185809500b20a7c0a9801f1ffa002c06d831502860d8c03e8d65061a025402c829f09b613640a980570afe09742a04363862a002c6b2830d0a1e007c081815306360c840e9800900be0ebc768430d812a054c00f8059053e136c02b830d061f26cc2bf430d812a016400580db062a050c03f80211aca097415683c4812b0c6c190831509b6055426c8095061712b425c85d7056a026e09a81f50d0902560a9801f00160254185828d01b60c540aa81030286026c1aa81b086170c8426c80a7014606ac03e807f1d9a14f2160c4d90a7902560058293051a036c02c817f02a60c6c19081d3062a007c0aa800900be0b0425b81430f6e011c04a82ad17462df45c48b6916b20c2612a8aa885d326cc2c142c18012054c18d832103a6017c18a801f09b20b041d7838d0a1e11cc09f42c18012054c18d832103a6017c02c8047012a0ab45cc409589b6054c2d8819501ea097404a8581116a15bc5a98b74803f0fe400f411586360c5426d84d90b9e173408a82b4803f007c160404985a62b72023c049008e2032169c4db09b2040407f85d6858313641f685388567055417f8a3e855b0ab44568894855b238444c858b10a109c617f836a84071ff43c287ab0fe21fe4224820284b7004429f421182aa054c0d884d90a56011c5ca820b05ae0844121c7cb100a02b43d6421189b200241c48205171e14541b1888484171fec28a87e6808f012402387ca8413206440387cb10121e2440288150c1e082c175814501ee122a094c4d90a56002402f800b022e054c801804902510816439889b0a2a2e52094cb8f17162e44234882a80930124022812880931e0c02487d48407052423841d189b6136408082088253011c3c9407b82aa054c5c28b79030a2b12023cfff00961e2200fc3f9060e007c190815509b2011c034825a808f007c02c80471146080c18d832109b6054c03d881b03a605d4285803f13f501ee00f8059008e228c101807b07e621e203dc0490a2a27ea023c01f040608143a08055025209c403482b312960f1c1c7894f02920164368830700f6011c18d8321134a13241ee8009055a074401f806300a606e44428211094225920e8c38f029213640a9812303a217d412184930e22128440788850092014a159c31b0642054c4498053007e01240e88812855b11042228419111109c6183801f0642055426c825b83ea250a094c2050e82080c0a4801f00b21b44183807b008e0c6c19084c907ba13640a9812907e6203443881d30882149c2e0887309361c5c242841910dd04a639c8f0b060e01ec023801f063616c41f98128841303fc2ea41298372002426c887700c614ac2fa887d0a260b4c1c185e10faa12240948872840b080c183807b008e007c18d832102a608144498a2d0a16074c2fa83f31026145c438420584060c1c262807b008e007c18d83210992136c0a98441040a082412d81d302ea142c1d58a2d10ed096e1f9880c84130c6c1ee8209145a107c28585f507e621f2104c3f310ed0816101801f00b21b44183807b008e0c6c190820504120e3c18d832102a6084451685110a16074c2fa881e84230c6c19084d902a6206444d8fdb03a508261c7800909b206e402480630a5617d428b8b94840b0e3c0a483dd09b2126c24387110dde08140dc80490a5617d428b839a840b) (ReplayFast.packedGroup 6 0x11604e80630092007c259844d02060fe409e80e5012a034426c800903b60fcc1c4804509b6054c2d880d9144e17542eb88a50112264c094820881b312cc226810307e60fe40ed84db02aa002426c815306260c7418d8141022a02247628123126a07540238b510486036416d858100f616a407e40d982a6400c0ea8047042208143ea80f710b902760248125013a04aa031c049027a039400f809501a21364259844d02060fcc1fc84db023a1704293858100c60404092406382a607540238ed501b1012600f84d9001212cc226810307e60fe403081450a4e0124004801f0966113408183f300c605141fc84d90a4e142c01f813d0da2025406880eb07ba076c18385c102ea0504034818f038e27ec45187c1110a065443b41c781d61e843c087950f260656224849d12c9063e3cd89fb113505d618384d902aa04b452e853c828b002400f84b3089a040c1f9806300c20b8c1fc81db09b2054c0e9820d0a7904f602c801f0966113408183510b59047600f84b3089a040c1fc81db0729039600f84b3089a040c1f9815301ca015c2bd8330822b113408186e706b606ba072c0e5003e136400481db0966113408183f307120fe426d81530a720c1c02b81150afe22a450b8a0c822b054c00f84b3089a040c1f980570afa0cc2072c095025a04bc00f84d903b612cc226810307f205545228f1681b32d4404fc375022a1f3a04ac01f096610e2025c2030fe5011600f815501b209ba00fc01f012a040c22c80450136012c00f80950206002c0a9811d00ae116c22983191aca03941898127013d0476022809b0096007c04a810309b6002c26c8153023a04f42f38a270482160c22b8d5101b60f4c0ca8f00827b136c00581530afe160422b82410626359208ec0a3023313640ca8e69027d039626c84db0096065404a8f0d0bae04f47fa847c8097007c04a810308b2012c169804501ca074400f80950206136c0a9811913320daa08cc30705c617d40e3812a8097039400f80950206011426d800b02a6046422c84531332160c025809b01b6048426982ac8097007c04a810308a6116402280e502a604644cc812d11ee012a08cc01f012a03be22d810281cb007c04a810308b6002c072812f008a055408c40e5803e0254081834101ca007c04a8103008a136c0a9845b08b2114c02580570482179c2bf404b82aa0114025813304d2136c2c1809e8097012c04a801f001600241ed847905a9039600f80950206116c16980e5003e0254081845308b20b4c1838045013a032c0fb80ff0202012c07a81550b6204b403f808704d223dc298811d0da203ac07781450f7903be144817501de204c43082c505d6240a0bac851100e2124412885510a61e3c42782c505da126c24283e90ba505163d989330a9903ae0a481470f010396022800b09a6026c06d404b803e025408184590095027617381d08097007c04a804b09b603ac0998045031e032c2f3830e8097011426c80e5009614e426d84d90a42086412485ce809705540758133008a04b413480e5055a0b4c00f8095020610f42d8804b112a21443ec88991102204c306827d028a0bcc25282d10bf61dec3bf8eb911f2167c0fb84df013a1bc2025c0eb01ca0114099804b031e027626d84d90492032c2f485ce80970394169815501d604cc022812d04d201a4287833d01ea007c04a81030b62012c1d7809d1d763b141aa88c702e9012e19e815500b60ab421e800900ca0ad414f804700fa0ba440d87df009621e2174c00900ca0cf40aa805b053e10f4306827d05d2203c3e58803101a2084252814505e20f7c24a870e85d30cf4174845b01de1ea2174c14505a2012c436882910fe129417881f90d7d0ad642b884d10b61f44403884b0c1a12941ef89a681cb054c02b80e4853f2da412a8ba2843f09543da4175867a23cc65b411d82aa225442b805b0a5e24cc65b40e5812a007c081845b01d602540998155008a04b4134817503a20cf400f810308a6027e04f80e50239063e00484d903d6277a0bac4d904ba0b9c06585f503d6402a075c01f012a040c22d815501d60114183800b09a6046613580da81fb1fac07e8732822b0dd437d87b081d7007c04a8103008a026c051814306060d8a053c5830241028e0058318813705547e44095808a007c26d81550012136425b84ad09720e0c1c685cd05f20b6c15a80ff1d9e04c41348095055a023c1ca409589b214e4004821f0a42017c04a80470a3e0eba04ac1071755011600f815509b20c541908045012a116c04d8102812b011418d8315003e289c1c1810301d604fa022c0a306360c540058a2707063594145801f0206016404a818f051a029c22983310a4a0112053c0a30636289c1c18095003e040c26d84d90baa230423e40a3812a007c05385e5052e028c08a40a782a6015c08c809500b2007c14f830d020605d402240118f761fd40088796808b114c02c831b064205540a9835506620d5c61d83ad014e04ac02287b10fd61f3c37d82d6808b05540a9837505ae1ff43fa87850f9215940228b5682eb007c02c8119053e0c340818453012a0c6c19084db202205d20c7c4db0bca160208cc09500b20a341498119022a0b4c15685e502c33b54090c00b01b6047409087c30f621eec3d9856506ea3182090c12110ae20cc427856501623202090c15502a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x258c2c788d2841b1834119822d1ea5041e0838dc481df10c410683f7079e03ba257c0ad003e33ec1548dd081df002c0778d508863076c1fb43d58c3a05c2106c0ef07ee002c258800307aa0834257843107b50f561fb83d5015a0954167815505c609bc42943d587ee0b3c00f805d06fa0f5443140ef87ee136425b88a5148e03bc1f7853a897b0b8c41744b187da0fda236c429085e373a1fbc4d9114a1504109c15509b20c0c10942fd8a82055426c83f71c4a0bf429c43d5803e32b4643846d19710df6056801f190e0aa465c42e3803e0b8c8048d0485c712f400f8f82815b02b4256801f08fe02b605683d51c720b8c1be88cf11210df628b837d19e90f56056800907aa3cd417143d589b20024056838d08360ec428b8cf506fa1b6c6d1437d88d6368a171c517003e017468384a11bd211ac43140ad8a2e36842a480ad03b6149400f805d015a0b3c43184a105c6000c290815502a6269422181031b4a0d340c381b10ff10b8e05682cf1b42149428b801f00ba152443183d509410b3e00f8e8a815b36842938b210a2e007c02e84830a9214844318883015a224419e84a1076e0b3c1a8835502060b8c09c8bdc85c7055402d826f020e14bc42942cf82aa054c0d882cf0ff1034635d8330815b145c2a4853718960df441f80ad0fb6049c18e831b05c63b1440a81590ff102b605687bf01a23a821bec01f00ba218c28b815306fa0cc4445844d07e6040c25888a10b6a227c56e85790fb635c405787be86fb007c20b837d113e16d445084b102060cfc2a545278a2e007c02e85271b42152429f88628a93119c2368d088a7f368428b84fb19ea3c9c0aa8d75003e0d1408e84a08a6f145c0a980571dea20fc233846d19f5149e00f84828a4b368428b84fb02aa33d46ba8f27023914860a98d388a3b101c2124517803e36b21c0c4b50701145647d85408a27369c7ab8cfe8a230ca47214503839a0ac2275c131020513860de891a898f00d426344c98a0e0e1425fc3c11f8912ee1fc83c289570aa411243c38a06052a1ddc3c307750ff619888b111b2114c1af408987fa0222253c0350c45129619387e50be512862508d9e85bb288416e81d687930f2454044a18eb233da24ece5312b1122e12c848a8937054c0aa81b0865b3d942fe8722865719ac7b24329865a0cac6de809306510d4e1a98102892f007c4e54495803e261a249c01f1db112460c380c886d7117c7d0432986520daa111c0390445122e73a8978886310c4081448989f23ad2243cf651d02271a221c9a5088511f61548c5a88e30094561446f880a3a047b2446589de3ea2230c1bd172111566e885db1b99111e6e584f71ba111162558706819b03344938432812711141d08092873f0e7c081413b82762072222ce3906862a042588706827704ec302853d062e281a049c3cb0a0e0e1404983891c72129c3954305804a00ac5a640938686024a0d4c74d0e36166c2c884e30bee06a2049c3cb0a0e024c182838507420f2c2838093060a0e141f9881d0c022a02182c3cb1c7211342838473060910ce0c684e680c72d2c0318bd4848f0cf4219824688870d2c081443b800e032c7358f8e885b065c0cc80ca883f065c0cc8f8f047e032a0c9c3431d79047e224811f0d4e1a040c989ae883b109c39a441583ee104e474833684870cac12143f5805a0edc05b43f1804639121efc4fb171d0916213865b0dfe09121eec427082203f21e8c3b711c50f1e2138ce0878b29244dd42b189fe0ac2038c3291c36031c309866900e23a1a07cc02702360cb47f08e8707fe19e407c43bd9cf227cc22983bb87a2040a1d7c97b01890eae208832d12f9006e00d85ee874b0e8c45b439b8e7a24c44e34397872e37ec2368df0872f11a42358df4870705f476081b7062e09b21bac59b085609642ca89c48513009c144436b865a36c2187c3a31d5d0c36195802d1d850b2612b82c885d3061c174430b8462395476e42e985d23b72183cfe51db90be627c839710210bce208899685d329ec34842d5805e3ad2169c4691e1d0b4612b81870593288c4cf42b584ae3b4a14fc32b09f21a7214dc96d01750a260de8e408507006c509427d8822104a13dc9db13c9097674386611e51090e016862480f7119c03d421b846607da10cc01f1ed908462c0858508aa293a106c4b71aa1082600380da840b0bfc560420387f213ac28e41f7832205720fac2c90e11074e1968f1483a309844a441c7865a0e920cdc4110839065627f85d8831f0cac7c4418b8652395a024c407009106260178f3682eb00ec1414145833622ca0a0c74f08dd04f6282862c81230a34048412b830a0622094c691031504761948ab0822b0fec00e821a802f063400b833681fb0cb422340f7837a26ea072c32d09ee0e5c0148ab481b309ec1448856813b09042c14095895e12c42a0407b9faa1012031c1bd17cd0126024888f0ac2210a025c60b0c1a22aa024c567111d011625784be803f007c2268045003e12cc36e404789b6054c2bf8056808b007c25984d902a6076c226810307f20fcc0248045024614f2022c01f09b2076c259844d02060fe429e809d003e12cc226810307e601240a981d5008e0254022812d025e03d407280d100c60fe409e86d103b6136c0aa84d90b6207d429c829b041e09743738b510096160403d85a90485) (ReplayFast.packedGroup 6 0x23ec5294055803a004400484d91f59014e008800b00120b9c16d8117095a232a00ec09700390126024808910750076029801107da13ac00e835706aa126a00ec05300160c642298153003a0a2c02a401d8016014c18c8011025a04bc03f805b003a0bda03fc1551c4a09aa02dc45309b6160c02981db00160c6400f805b0a62026c18d85f100fe021c044c049111e158c446408789b6160c0a98c571b5208c46a2407f907a20d441d882311ce211c422804905da123c0fa405b88a6116c029843d017a1b44279805b0fde1fd43fd87ab0fd21fac0ff814705020bb416180b104c5014e0aa826f00a5016e1ab8153126e000a029c1db003e014c053845911f60ab2029c09700b602240ed815502a601fc05384c3010e04ac221834d03a22504029408782aa054c6528c97010e061c1ae8cd6814f0fb47e3407f80b6215c143860d01120fb40ed801101ea007c03f87b3028e12dc0818453109e23ec42d80a710920bbc05f88530282040446287d1015e0b1c08f9004817f16e41ff8e20814f004400f84db01fe401c053408782aa054c6528c97030a2bc203fc3ed01dd016e1f68fc703b602fc3f680e702320ab465b885b0112215c220815502a6130c22d80eb0f66051c06c814300d201fc043878f104a07f417a813f001e0d741a6805b1abe1ed410688331c4e0a4c35987051c5e21544778436827f07f424d8e0109be21541f4865682330fb400f84b51dd203ac30240bf81120fb40ed801f096e23ec0818119196e116c0aa8153017e1eac0958443069a06c2095c155043e016a093c3290c6d0466156858f01ce2002075c15502a60c5418b80ea8113076c00f808911f62262075c1ad06ba06ba044c1db0bee02241568097896e169a044c1db012e1fdc04480ad01d503be22d8fc681d72244008801f001600240a98117200e3f0441e82d905b6204c44b81590b6635ca04bc08903b617dc04b80e7055a02b2073c05909e102b64488851003e055405688610b72380c6ce825519b902b607f8010812f0fb4008801f001605540048153022e3f0400e831d096e06b40d7835d020502260ed85f710a20fb40aa84a90b4e040c156845b08a61ef444480890fb202bc631876d188d0226080801080fb007c302405382aa0a440298b1480ab0084120405382aa0a441658ae280971db479686f2803b007c18a831b056d004600880ef010e012c001801d030e061402983590111007602a801101de01f400e81390dad007603e8011041e025c02a804b03ba000c09f80ef00d202b41a3837d04aa05b43d986950e2603ac13a80590526215c41984490462046404480e70356007433980530f1e18c43b984e6823301f402a800f1c020aea075c07d0022083c0aa81531fb23b1204bc299200101f602a8003027e03bc056813906fa246412a87ec80ab012c02a80530006061c056801103ba22fc34a8e531dba04fc00f847d06520154029804b0006061c00881dd0c6e007c682800300aa014c025818700fa04fc2dd847f0ff1022609f80ad003e052203ec055002203bc0f981eb001605540a981af051a0a646b2880b02aa004407781eb00aa054c0d78299051a126c0bf81f303ba000c09f801f00160d24250816f1aca273434d405580aa004407781f3003e136427786050a71015609f801f0012136402a8059126a29b4081834b094212bc23f838d11da178c0834055802203bc0f981eb027e007c00484d902a6032c03e81190112040c2aa83f317ea048c0ea851300aa082a044c00b01360c6202ac003027e02b400f804b030e061402984f308b2040c1ad814880a704fc056801f19fa0aa46ec401189b2004429e805301de007c1ec83d308fe12f2029c13f076202240778069003e0bb40ff83d707b20f4c250847f0096078c17186af0d52015439b807f0f360fa43268a2d012e014c0de83b8809704fc056801f02a6012a044c01101120044160408981de007c1ec83d308fe0b8c44d404b9e62337a008c011003e136428a402185c2011a008c13f045e0df40778089043a040c10383d307ae113409f801f094203bc03f83b1095e116c001813f015a007c26d800b01d6036c126809b04e20c6c145802104b6114c39383350b06004417686df0dc6049c2f886b50c56027c02580491c4e05c4161812a84b704fc056801f059a2be458088e315fd08be077821d027e007c12d83b1045e0f5c250425b817a0462117c13f045e10a4257422f800602b412a8612843b1364342408980120fbc044420781de252c26c8685119505261668af2827f03bc056801f00ba13640a988fb10d604fc41386851296150417a810307a601fc21e82cf0f22218c0a481fd040e21244dc809b10c209d402c828b0902219c2c4820d1069081e00f805d11f621ac26c813f0a8203bc1e982cf10c6127c413807f0f2207f40a486851296040c21e82f50a761824056815502a6000c12b824f02d617fc3f7877b0efe13b410e8eb911f2219c2cf859d09be08bc0d78293106904fe07780ad003e01740aa8303040e02f4137813f109212cc12a886111ee016a103c01f00ba03bc043885f00fa1e441f180690016002417282b3013609c467280590fde219c103825a85cb007c02e80ef010e01f4005800910920fdc3d38635003e23ec077808709b20b921fbc01f00ba23ec43580ef001212cc256813910c2)) (q (ReplayFast.packedGroup 6 0x241467a8c251a0224b44ce839a85cf340c67c82e719be33d403d82cb81a20b2a173c34500f63e9c67d8cdf19ea30946808e5f15e610441a18cfd153a086a172c2330095079e20989548343079c0d0401d805a007426742e389f6041a16dc23305b307447284107842e05041d886ff020e0cf2168cf3908ca24ba167c951155d0b3667a82cb85823092163c23303fd0b061188058857f00b428842bb8466090c72842b781d21d4a15ac915027d0ace24c865a855b008c28842a78e3604fa14ec69302a90a6671a813e852b03a477142938c821c8a148c36d0e050a3e016862e851b39bc0ac428b8462389a144c1bd03fd070619481c0850f0ca41e2428186520ba213ac3291c8d09c6194830684d70ca4144426386523a8a12ec32904b9096e194865280eb0ca403a424186520c8a11dc329130908be1948fec843f0ca47df421d86523f7203bc32900ed042e194810a8007000c789421386523e320a8c32902a1083e0018abc841b0ca4736420b86523d12103c3291d910536194814c84070ca479541ff865239020fec003142107d61948a8282530ca409441f3865213320f5c329122d07461948a7a83630ca44d541af865226220d6c0030d9d0446001811083570ca430d416d865218620b0c3290c3d05661948e8682ab0ca434e41538652395a0a4c3290e39051e1948e3082830ca426a413f86521c7a002c3290009045e1948aaa82030ca434440ff800615ca078c0030ea903be19487188163000c71f400d80060032057c3291c9901ee675832919f202c403d8d2519ce13ec68780af0202347a057ccf9015e343c6928329030a13ec07f40af86b22bfa03dc0b119be03bc67c807b015e03c427d813f08ce061c0c18181149629346858c2b1a26095c386823111c6109c15182a712560ecc1da840b062103c61948d111a32348412b8427151a061c1ea86f91e061c7a057ccf9068a03c457d8b01015e2bd2078c32919f2061407884fb022e19f472b80ad0e2639bc4ec8aae822f342c0648c2a81e3344412b8117015901ee1a180f100f6109c0a0407b865213ec03d414182820d6457b414189f6061409fc5e31a0e032461340f181e204fa077c0b101de337a057c4fb030e02ba09fc359160103be1948cf91a3a342427d80ee81e306140784137884e2a3437c8aae8257095c08fc18d00f904662138fd081cf000c46440b19a06337c0588497017d02c60588d02819f0ca47e540b199be33e467d80e706b2125c058832901a2033c67a40b19a462bf468684f90161039e10c835902322bf457a8e2d04ae1acc717874d01cd04661a1818502320b2468a811f0243109c04d41199a1a2bcc08c8cf4823f0ca46868afd16de06140148fd71451046611982b4822f036467c410788362aba080c18701ff1a743498edd185903c668880c9185d03be12b8ea5185103ae0148e4481d30ca431240e79c5205c40ee817f140a29b42fb85990b25036627d8d0481a313e467f40bf817e3402067c23304ae2a1a066c18700f902fe67a82d119f902c60c280af84ae01f2056c18500f9029e20882351ef9028e0e4863302cd027e27f8644813b3c7437b409b875a265200bc429002d025e7cb89ec811f109c30a83368113104411c873d07363b2c347858d1cc5021e21582611eca39f4512407f8652095c4c2862504521a6c759816480fb0ca411d405b8006137202cc3291e9d01561948185060d014e119856a80970ca4543401781be005a024c00319d1011e1d880cc803f0d5c1a9401d92a23f42008c17100171a6c31f8722801308c44af400380060fe400184c5003a007c26c829c800700440018009001603a4275400b808e134c025800b00060afc156804900aa040a024c45b0005002e00e84d90016011c17e400b80060a3c0aa8301019e09a2004c0030022002422b810302623d22004c00300a63a6c26d80090006014c078857f02aa09bc0258295001601241568de080a7000c008845b09d5012e00184510f0d011e001801108b604d4081400b803e23ea001c00300b2002c08184b9011e00741ca400b88b2000e0aa800304de0044096801d003e002a001c01d0022007c001812d001723ec10983628007011c00584ad0206004408085750012007c47d804b0896027c001404b89b6160415684530241011e00584ad0012054c02b89b3008d002e00484db02a6002c02b857f0096171a005c00b009712e4029400b80120074008801f02a6040c47d843900960cf415680ff001632dc229812b0f6a357c03f80028097136c2c0801f11f610e415681608007136c0a9857f00ae007c001804b10ae2164424885b1066158c2da8c8280a7055413784b3011100867c38dba8013016c00484b900f90026004809b09660342004c053012e0ab402a809d012e014c156809b09b6007419e805b010e004400f81030286116c05185830012040465b800b0256212442d884f017e214a005c0ad1131002600f80210be600440058009022e0dfc23d40a3803e17c430b82e70241027604b80110262028c081409b812e014c04d82ad00aa171a04bc05b00a600440aa8939012e09bc09885c6813712cc3d14097803e136c18d828b0b0617c2044c2ad00a9021e00f8c7e80ff08c4419405580aa041a02dc01f062617c418a80530022136c0a981370206114c04e405380a6007c2f98203003a) (ReplayFast.packedGroup 6 0xb141578a7314ea268a1aecdb7052e36d2044cbdd01120f620fec35d1b4102266d181fd1b4a061c6d582191b52022462541fd97ba07f41ecc06f06bb00b42448da683fb01bc01a83d71b462f741db83331b56109c1ac81fd164207741ae43d78686367a1e6c71502910a6614c841c8537109c73841fd940a0af40fe860107d60f6a037c0351b4100f601a803d00de0a6c1e6802f000a0f641eb43cd9b4600f40378035079a0a6a1ffc4e50d950f3601780050e02312c1698f731b510b264e18a248537368414d8c05030e30247b982c9180d0a6e015827680df00d403783ff05362f8c017846902322fdc24b83cd18190ffe14d8be087df358c504429b87ea0a6c6de406f806a0fbc03781d1030a0d0c01780e90d362fbc5148c0083a30d0c1ac8aca80df00d41f783ff068600bc0d5863b000a1bac0e8869b030a36c42348425080e0cc41c7806f06ed0ffe1a1835916450fbe1f7834317f50fbe01583bd001e0744348834307dd0fde5f28bb309222faa1f9cdab144a32a21f7cc651676061439e84971c110fa6629864f07c7125c62b43d9835638bc12b8a29053e08ec0c3823118ba086463c43d79bae0a0462c4277835638bc13b818714520a0463a427798e209dc70c43d5989e09dc6e243c58d2e28921decdaf069e2c9201ec035007a3d7c052c1590d6a029201ec03d006a0ef41e243cd805e08cc0678359159d0f165f0802f08d204645f543bd806a00f41fa829b8b6202d46d08dc515ce1d4c35b869b0056109c08c846305350c8e1ee8c4e807b00d401e8f5f064600d46de83b98912372a191c035007a14047af8493064500f601a83b9007a2f8401a868d05a900f601e83bd006a2f841dcc3c5077200ac01a83cd091200ac6e9818704ea125c62f43cd805636fc0c382751b420f2611984971b850ee61a1802b19c61adc24b83b8878b00f401a83ad0662101c212802b19c61adc10c83c4877b0eb41de43c59b4237147168dc2877b1474198403d806a03d401e800c864703a435b8322859b37b470882cd16790ee66cf8db71c5a36e2187c55b11f90a6e12b8a291cb228242cb81810d8503de118829a806b00d407b8d3e838f23d40b64035838e3abc1d18035038e11e407b830f00722e440d98dcb022206f465782551f462a9c6e48395830a0d64593430f81ee368a01ac0f7006a0e541878cfa872b03dc0e38be3172200941a98db11c8a0ca635b80a4838f00d467d80f786520c3c07b40718852095403840f781ee337c07b83290a120e8c50f83910926117c67f8d01038e3092194c32901c20e52194c32916e60ca41dc839517aa009428783b11f321c0a1dcc32906950e5607b8cdf06530ca40708394876b0614553439581ee0ca41bf8c2519ea400c48d838d84ae340a1bec2570bd90d760c28ff286530d74194837d0a1e0ec45c58b9904ae17b424b8b9686fb03dc5b5832986ba0ca41be850f07620e340128beb04ae17b424b8be8871b143c1d880f70e06109c214803b1ef600321bec35d01ee2f2c01280050dc627b4681432986ba0ca47da850f07621c0c2148ca906d700ec1b1435d81ee0d741818eaf0742143c01d83c90d7a0d8c655825512420b1a1b1c0a900190d760498d9e86a70f24287432981ee33d2181c09319ed0b1e24b8db681ef0ca407b82c7006a2dcc0138302858f0b1c194c353006a142419489f307622f5401580b686530d4c01a8329006a0c0e1818d4686b7046c11a841101750d4e01a834b812634ea194c02700562d2206ec65b0dfe1b8421389a881b7037406d8c8a858f3fd4163430394820d1a163c0351a750ae60bf86911dba314207bc5090445029624b8322806b03dc284822301ee00d428480f5074627cc1f684c7058e0ae443a80a4858f14241d18a1f08e6007a085c085067503de07b8b91058e042c07b8039171614245cc83c704ae1ae4713823116a103de07b802718a2368c6e782778462077e12b823a81ef042c16380f7004e338c348837f03be09dc0c3828112b2369a13bcda51ba608c414440f7804e142401c8a41078e338c3488359165e03dc1bf8ddc83bf314c1a58c5483771b844f6410b8606042c18b8bdd17ca0a045d9410b86060ca41638303062e042c5c58b9305022d42085c10b0d360d4c4778691030e057413b815b037622fc0f081df12b20c5c52080b50b620d841a38a8b0a2213f43144353862e29041a38dd6869b11cc264434b830e25621a4c36b08050d1e37189ec86070c0c18b8bdd01d22fac35b825707990c0e1ac831706062e2c5618b99030a074418e430386b2142408586910d361adc02d855b06060d1c6d380f716410d1e1a3818501ee28a46ee4347965e38b459643299722368c6e78be31b92095c0c380768647368c6e78e2d1b990b1e04982c6863b1a6c5144317804e00ac5a542238746088c1de43158466033a163c2c71b66367c0c3850900b6156c6dc82c91b6d0c4628484931b6d0b1e16383078a12244217ec3a313e605cc50f42c786061af417e8509092636dc1638d9e860714241d083018a9e048c0fe428d851a100a17ec02717190bde1a18db085eb109c7f3829685df0b1448142cd830a28a204cc46701310b2e213896e81b30eb4478407b859601ec67c8cdf01b20b32174ca3d0cb50b9e2158aae859701ec67c8cfb05ce340c66f82e9059633d2174ccdf0432))) (q (q (ReplayFast.packedGroup 6 0x3c6439f40fb89f20e5201ec019007a029601a8d3c807b00f407d834500de00640528129005e3cfa094c1ab151a00646a340fb811201bc1ae803d068a0292059c6df1c6a19a41d740a5803234ea044c0191a7100f601e8019186500f601e8019160900f601e818d003200d4005806f01123cf403d408988d200bc212818f017e03a40b68005080e103c21f84f90e5a18e43758331071e0054273866506ed01be00c8d3e8017063412a800b13ad00f600c803d191a353401780050e020b4c7b98d52807b063400c803d010e355201ecd4d003301bc01e801907b500f6044803d00d200d405a80a501660ba2052c019014a304a059c02f0455006600c808908620a0200cc01918a2006401a8dbd014a006401a80b3069e01ea059c089005e0a02052c0891d620064628401381be004a044c0191b4501be00c80a51b910066037801901120d7400c8089014a02cc75883e8816709546298db315460d143314089803204a40c382c91b5500660378089007a01a405980fb030e08dc0178019045508de75b80c91ef503ee0378089014a03ec7b3802f07d503ee0378089014a00f47b3802f052502ce0378089014a00f41ea80fb0166330423481191bfd03ee01e80a5011201bc1b880b380d216c4625818707aa03a40ac82750d221a6c33c823702b622fc0b88ef303f20bc4234842503c602cc35582ab01f50e564ad89ad123d0dc666083d5052711a41b88fd080df01bc01a8293030e0f5a044c089072a0f241f9835d007a01a401a8019045600a4017807b016204445ae43f3801a0f241ca80a5007a00d4011803700f60fae23481191bad0f261498089006a0f221cac03d016200641f58395030e022401e8069045600a45a880c9173108ae0c3827501d208ac11686910d361cb40ad88bf02e207e412881e30d520ffa1f5c089072a061c01a83d7989e03246e243c9801a008c1408c4e877b00a45c94395807a029404480351b7e003401b807b031e0dc620d88f71b650bde088843881130224052803d006a36946d08187017a02c45c5802901d21a6c1f940bf902226b42124089817e01bc01e8035195202c45c5802901120ba6088807a811311a4044429f884e0ba2094c0a51b4902fe052803d006a36ac6d08ca91b3e02c45c58029189602fc0a78154817f16c427a88f70926106c08880bf025236a2149c0a5006a36fa0d4c41b03521a2a0f0c34318cd02961b883c903c200d414980a500f602a46288caf04aa0e545514293853e0dc41e481e1007a01a401a82f700f602a41eb835d00320bdc2d88eb714660ef414943d785ee16c41f5835d1ef50bde017846902320d6462c8231019e2cba166c8df03c50a7e0f08343006a0b3403d80a906e20d6414f42cd87920dc417b849705990dc66d183c9092e0f5c20984291b52312c2088eeb1c92265c38083710009104e1eb84970792078477983d51896290438082d31b510f560178ef2825308e420889c70dee1bfc32e8e530e2a04a42b643c9879200d46de43c9806a371401a806f0792346c1f743c9868636ba1dec3f7196d0d761098e92853f36c46558daf1646061412a81710d361a6431586ff0d6a36e414f8e2d06ba28da18ac02916b907860f0803d05df00dc0064293846205240a9804b1ca61ad4128824f1dba057c112818105dd07860f0803500f636f4052c02f014907860f0803500f60a4c24b8469005e0b3408c83591bc20c5459742cd805e338c34d86b706b20d0c6dc8e2d05990dee4ee837a8527078401a807b007a00d4149803507a90a4e013829286bb101c1ae43298ab623f48068f9a852702c45c7427785263a320f0c03500f601bc234802f0686367c044c1191b5500f601a803d00f602240f0827701522f745d98bc11d622f9213bc1e1006a00f403d8089015209dc5f88bb918062f0c1188f3b02a109de0f08bdd0686104c5ef41e1806a00f403d808903c20ca40548277005a36fc6278eb1195909de01e803500f602240f08277065302a46d082430d360ef20f0c03503c20ca21a7c0a9195d078601a803d00f602241e4834f005a0d0c0f08dae869f00d401e807b01120d3c1e4c3430791102e0128b8e84ef102c13b43bd9b4a061c1f9434f806a00f40f0834f07790f260548d9f1b4232a40e8c42912dd02260e883c90112104c5f1443180460032209c035007a2f845f585b107d6178c1fbc37306e22a5218ec0e90639074604481d107920fda0e8c08907922fac5d98257154606140e843eb84ae03a40ef869b0d6e08b45148e291cb2060417682af03c61ab436243c9806a00f404483c903c20ca66de8243065107860f083d987ea37120f0c4270376095c2d8869b0d6e1d4c5148e29141239642cb818103c208b430482af016a0faa1e4c3d907920224205c03d005a090c34d86b7081600b46eb818704ea08cc24b8de0881716c412b81df14523964714822d0302061c0f082af016a29fc1f5c6c112ad0f661e48089069f00b401e82430d361adc1ec8db9069e2cbc24b83151bc10f662d8825703be28a47168e591c5208b40c081e1055e02d43608497150a255a1e4c089006a00f403d83c9004a00d40d68b8e87930f241ec43bd81d21a6c00283d90466055427a83bd092638721deca29030a0ef20dfc2c5037e1a9415743db806a313a1ecc0e90d6e16c40ff82751c4e08940c1818104a2) (ReplayFast.packedGroup 6 0x109c09484050bee1be419c82a4812314042ad830f0bca024446185290a9e084215ac11903423e746e282b503110bee33f83231e990ad628085b1189e08c433f8f4d1dfa27a208cc1a11f3a04640c441cf9cbe399208cc1cf00f6046415a4129884e04a42cb42bd9fc6378208cc02f08d20b5427c81191bb90ad60e7807b125e05fc1bc824d0162125c0798ce31cca1a441198b3712b22e5a0d0cf9d056a06840c48d411a7a0de41268d47084e0bbc03d84690e7e239437c82a10e9a0c3c4688d44839f07c427641a186f209340f88ec1031214140d08a05057a153c30183b1019617a429481cf09da0ca46a385ed1a890ad67ce8d3d1a8613e41bc824d0312351c15a84971a890ad62138e4b0096159415a42c188e60eea102cdab09fa36a20c4c1891b46062416082051eba126a160cd3f0313064c28e8379125e09340bf81891f5e367a0c4c51d040a0b0417d818909e23c9c1cb83951b41062616082fb06f2093426e846b15320aa421382270d6e1ba437f8403080e0cc41c781891b8913761bc8dc709de379217dc92f02fe0de4126807b09ba0bec6d644dd86f20934497817f09d2119c26e84e4867338d41d8833889cb02a4497817f06f20934272452188ce0e5228ecd3b058208141bc824d1a92147469c8f99153114761bc824d00f602a469e8c8b08ce137228bc23104b2358c71342058582043e0f883791402141c0878685040914566d183b91b7913f60c8808e89ab13546a644f185d23682276c12d09d50ef61de8dbe89d705f417f89808583064c1608db1058236ec7ce8daf08ce313469d8d9f05de01ec25083db0d6e19ec73b80b117190b061778f9d05823d7403d82d51b790b061778f9d09d601ec1bc824d09e213b462c8de509f60b046d544f19b8a371c2138a991b4113be213873f0e021ae412684ef09f60912277cc5b051636b2276c469005e0462275c2ef19be351c6a48379084e093454c8d3889d3313c5548da089cb32a45548c1288df10a423744df98aa06f45a844dd8852199a26dc18d010d09861308a3889b3096c5b944d587723582269c4b917a9133e154821d1dc5131e01288d480df01bc696400188ce00044d6895a891b009424644b1804a3912248c4690231123604689bd0355108e213870286f7109c1d0837a877700e41dd8f4287cb39e4203839884b70aa412d40b384aa3a3421480b287c71044372439f800e0e4a1bdc331080e263c19b430989ee350a12dc46b04b5011e023833485c70e7c1c441f79cbe125c62d41a9868606a400c81f709f6379427d801904ae0b8c0c282fb9552316a171c019068a2cc210dc5f908ce101c1bd41f783ee06a41a28511004600bc014821b030a0b8c68f8baf035a31f41848f6285c7033413882551e8e003210dcb43030e09c456f41f78352095c05681a9068a2ca42488ad4835306a46c181a903ee13d427d81931bca086c15d8bea8437124c6f041f7858231640d4c343043606a425883b9068a0bec11882e3059208c41b081f704e2012c03d819104b21d6c5ed42e3805a098c1718d9a85f7086c0d484b105920ee40a0813f0c7e1bfc38d8c49155e108c215875f18862abc20d8a9b08ce0cf41d884e909ce000424683e51ee9086e0d4821b06c20b0418683e2843706a41b0821b05f60f8e0c98e8485f706a41dc836104f601ec28884cd18b606b423382fb1d6d086e0d48f77057d06a626383e30962133c1a183b904621044227821b09ea06a2227c02d048608ec07e8749089d133e26383e309620d0c10d84f50926360210dc271032235f20d4cbd91afa3c8c10d81a911ed131e61f83e387c608c41dc80591cba13d43a58493061a133c208899b0686131a267c19317d10f8e1a183e2899b00a45a844c783262f921f1cc53096206441f182331cba1cbc50744b1899a131c1dc8231068a2c4c2588e5d08221d2c4cd8343165113361a28ad5046209c4025817f049a05ec58944c7868a2b5225ec4fb166112e6233801c896b096451c44b380522b0a258c4fb0b5e2cb47d38b30877334fc1dc8d7b068a2c9c0c28c510192373a1dcc16906c20ee2257cc51095308c416c43b99af60ee45f184a90a160b42254cf711b950ee669f802d077200b416d8dcd04323d74288429d853a256224dc2c118a1070620881c0893339743a541c1846a070203bc077123a08ea247c4f91b4d120635c8f9488fb13e46e5447b89f235fa0fbc14902a6394c35a84ab1a6e366c0fb8b1e88cb37140148b9888c700a45bf445b828e19dc73b445787be2e6a229c1bd1a4d1146014848887870964025896903d50bb6176823107850bc61788dbe86e30dc469e444b8496370a224c0270a21110e27b820c888300945b54439804a2dfa21bc0250a21104e78d8c7287ff024c69e43f38126371a1f5c0e90d221adc68d8a2a87d30b0462743db846212aa1ebc6b502a50f26118802b05520a521e1c2351a650bb6618823318890b3603e891d0095047e130811e858705947a8816683e7077c48e8a2882a307cc0bf81650452054213fc16513a6059a0fdc1fb05da0b0c13f82cc875f23b4288437789f637921b8c4fb1a910d3e014802d1695082e12c820a85e313ec6ec42e989f636b2164c4fb1b090aae1d083c2852700bc719418989f6062200cc157003108de11a823a84570b045d9418f8a0a23dc04a84388253)) (q (ReplayFast.packedGroup 6 0x10e01f800900360d745f0403f829a00fc0218233003a03d4029802d048607fc13a823b057e1adc10084fb09f2240417581be80a700740a680f10086006c0048cad00a637120a6c0430012006c00e814d046603d40bb802d048607fc13a823b0d6e080413c890105d60b1405a82bf09f62a3c4814177971e00947228ee4829b16c411980f502ee053428085b1171e36f46e2802505f505362d8823301ea05340bbc02d048607fc13a823b0d6e1d24100827912020b1417580b5055e1b042b486ca829b08cc5c782891b81010e004801b1b9a370c1658de0803705dc004801d00760c040a681b717ce002400e8301007605340db817717d208cc5498bed0bb60c8c0ea8b4b00c607fc00d851b128e010c0f280a1117905de004801d00760c040a681b702ee372c004801d0602053401d81b702ee37341198455064607545c88461011a006c45e894703ca02820bbc009003a00ec180814d036e05dc11981b303ba0c8c5ca41dd804a0b620d9c177001200741808323001208cc144814d17360ca45a841778012007401d8301029a06dc6ed817706462e5a0bbc025037a397c0ff414d8076142423c8eaf03660e8c0a68be917c6018c119815f0d260f1c5f5414d807611e40d98eaf07460e3c0a68dcb172237342308971046619220a6c03b08f206cc75783a3071e143c1d88353046605345ca8025091a08ec13a81dd049a05da0a6c03b08f206cc757838f07460d4c1198509029a2e6472e83c686a72e5c0a68dda86032b241808b2700760d4c2538ad5165a2cac1948b3086a70d4c238851086a72cc427b8353000a00940db8ac486a71b8c0858b2a860300ec23c8eaf03660e8c5968ac916562b0c1198289804a0a22135c5010601007600e826b19e90c3e0128b6c84d700745ee801d04d6368a155c4071fe106de19d82ab0aa6153c29a81b684d700244db80b98dc627b46d5401d803a2f2c00e80b917c23a240ac86b505b62fa424b8bb307b62fb205cc0b9003a00245f1821f892e2fb410f826b17cd087e27b824517d502e6004801d17c62fa411980b917da0aa454b821f080e39e418b40b98466142413580b917cd09ae1bd8bea817309ac17e8b4a803b0c3c00480b900390d2e7ae865a803b01ec0fa86eb0056125c1a5801d0952316a1a5cdc70792313a187c00901720c3c03d405b8a0e016a05cc009017233ec0048333184a08c42838d03120a0dec6b49003088207fa05cc30f017207d4380834b046207dc73d8c5886972b9c35b84ab06963e7c6f2434b83ea0d1a187cae70d6e1a4472f8a2a817331441e48f9f1ba100761db85468013002469d8009061e353405c8d570126352c23384fb003a2f5a187c009061e0ee41a584fb09a50d2e05c80091a910c3e1ff800980120c3c6cf43398a0e0bf2187c009061e2f7a08ac7450c961df2033c11500cd0c3e05c8009061e3e0415f8dae865308c424c83e2861f0c3c00480b9189a0e446dd82311f0e0162191ced51cf10c3e0048db1017200246dd830f086e2e32187c4f7171a36d431183a100760cc467b84a1080e22bc626400980122f74049851501720024187809309e212e46d0430f801202e46d640098012024c194420b804a071a004c34301260d1410581a9061e37046df8323171e0eb419883eb080e0644011802b001a3c1c62780df00110c8e01283ea861f06a4592420b812602e428588ed04150c367a583be860b140419f83a1061e3fc2131c3ad06aa097620c8330838f02340e341cf87423aba0c9c2350ef102e605c8d9f01722f740498193068636920c9c4971b5236841a28b211a7200b463d8262817302e40e78d3b068a064c26a8bd5160a34f401680050e023dcc6a28d4704ba3cfc25a8c3284bb0b4c61941cf8172073c5ef825d1b6105ce00389f3074605cc1c5425d9b723dcc6db82331cba1c041828f9113c231320e7c3430326145419481cf09ea082e0d483e8839f16c433f81a91e9a36fc6e282db06ea00ac7834193800e073a06dc42b041502e60c98d3b1a7e2f541a2834b1a7a00b45828c33000a090c0b684970e021adc32e8d45138e25e411a84110836093405c825d01b5064e0c9832317be31341868dae86470c8c0d48c4e865306a45f04323886212a2182c02b05b5064e0c98bdf00922e340128f9f05b636da15ec0251721064e7d58353057a2f2c0c98bb2857b0d4c7d5850909260af418282db18ad0c3e1e5865e857b073c01184a8839f14247154193862e12a20c4c4ff0a760e0429e410f821e3e72094c111195102460c98090823311a407d40918232368c04881891ee624bc0bf8379049a04640948d3e823302440c481191b3e24bc0bf8f731a7236a46d584270736312a08cc091125e05fc1bc824d023206247b98379049a0af4497817f06f209347b981ce857b35146a38427125a30ca15ac5e31b550a962668c4e853b14042ad82970bca1a0c4d94211828206863708e8c812302446d180911a7e24bc0bf8379049a062424b81299fc63732048cf9d012206846cf821106f209340f882ef00f636846d48dab08d2109c09484050bee1be4502874d11a23692108c219031106860488f9d1b42369c69c84f91b4e24bc0bf80b1053a2e2a048c091125e05fc1bc824d02333ebc69d40919f3a068408c82b505de062403d8379125e02440f88379049a24bc0bf8469057a) (ReplayFast.packedGroup 6 0x5ae28584f702d601620fecdd7090236920fbc69b0d6e273a0f2c0931b4107761068cae82d723b45988923173600940398076814305ac05041d59d3a104a0e8c4631af105ce11181728353055c0d4416b80561102048cd2d011b0244001406f97aa34fc0018d2700de34ec04981d102d60864091808c82d7024c69e809306e205ac0838d4883a301bc69d8d45068a34e458283431a8e0a146a040a5829e1c04787408d82d61442037cd3f00de02340e883b705660d8409182f51a8d023669e85071a8e109c6b48f1f053501be04680a5000601ba052c0031a4e34e404680a5076e35141be8d46811b34fc04681d482d700b469e408d811a141c25389f3029a0ec43e3408d9a723c7c042814d11a901ce0b6863902c21944046801502d601ca0eacd3d03a30edc01682171a9106fe1e785a714d906561d08194837b3a4c1fb8fe906da3faa0dbc51103670ddc6e2413b8a0e258c1c48445073a04ea0d6cc5509ee316a0d2ccb909ee32ca0d1c0251731002625e8b24800700240018d388013000c0048bd4833f10bc7e68a1482f323041d0834d003d048e0918d3c829b0c246a4412389f2350a004c1230012000c19c83f51a79048e00483f50006048c69e80031e3e000c69f80050012000c2838c3316e6352412d8ee1078e351a091c12300063c7a091c0031a7e00240018c33092e35141ee8d46824308d41d54115972a13dc5cd40578852109c669403f876e1d1200dc47d1b79000e001801b17b9000e00d803f0006007446b8057001101361598da08007006c0fe801b007e0024001804d067202e628880251715013627a80591b4605cc24b80b90d26013204cc48f1b4100fe00d8009007e026402bcda30093001405c4043800a02dc3808348807f006c004803f092e0164021807b1e4e015a021c49700b20ce4024403f8036002401f804280c712246fb40439b46010c6d0403f8036368c19c803f19c61a440264057856605046718df0809305042888ae7061d006e0248be300360124115401b8012006c0248a9f092e2fa45f582331cba1c044f48bb28093006c004804906c20acc7ae849705763732024c2430d2200b435b8a2b09520edc10b81f68037012402b8be100360d641b5801d0672141c03181150aee05fc0d1819f161e056c349812115260552090c49708f2143c1248bb505062602024c05702422f84024817309ea08aa090c05717c6015c5f08bcb062e0024722821f0d221adc72d8be881430c5c5e540578012015c0508123035a03d419c8f07189e145c6e240a180ae002409084a70132391434886b70142144472d8f5d092e3852050c09902da197400287011c8a1adc1d68331080e129c03d80f70141048602b81210011048e19c8dbc82430ce403d8ae700561a4435b8e5b0245015e0048057024200742058dbd000a0d1c2548c748243015c004801b024236f415e836b022a391415c41218242102c1f541239b86125c1d7412180760dac283811502fe04840128b5116ba08c42148e5d19c104862548e4509be38da08ac17b02f207a41f383571ccd021600287010dc6021202bc00900ae026472286b70d220014515823118a2028638086e3068e31d4042c4ff07420cc4203840308be02141c24099804600ac311807a80af002401f8e450d221adc2548a2b09be056c0bf817b049a309411382a903ed00fe18b8440803b00ec311401b80362f74004801b007e00746d1849705d20edc0168057076e026202bc4231c05007600e801b007e015c24b8da109fe00ec253839f0742257419d83c11366040c1aa84590bd602841c18535024502864ba831904ca032c0f485530311015e00d80571b42368c283801d0076002400d80dd1b55015e02b801b00b336b427b8da680af00fc00d8f9f1b4101366d48da71d062e2a01fc009003600fc02680571bf613ec1594057809a002401f801b003a015c2ae80e680af0edc59081d1195202a40d68da7022a2e2a026c01b1b460134004803f00362c84102850100120edc0168feb1b563694654841d04c6153c1358975034a1b645c5838f1392032c32185e90d4225c2026c01b1b46006c004803f0087369c6d584f9053100fe00d801d007e010c6d0803b036d010e0e78da0807f006c6d3804d0086006c6d0801b001200fc6d48da500b20c8c04681bd03aa272402b8c4b014208e445d403f9b5a13dc01f851080b30c8c5c5404d80362c82021c01b003a00245908da31b4e36842878eaf07620e3c1d18dab171628ec012808d037a1b64321804c8037002400e801b0086016424b8a9f0a222f8c1a7835d00a501660218bb30036010c004805900b62f8202cc2310ab62fac02c8be317c20dec549406d8076042a021c0090036010c1b08243092e0d2c01681ab1c6a10741bb851080870024021806d1b7a04842f18dc482430024021806d1b7a371c476814d004a0f7c6e281211b7905360d58e3513da3712036c01d001201b4283814d004a06cc17e8b90807f0504370863f007d06ce01d850701ba009417e8b98829b002400e851100db00ec0368025029a111c2538b90829b009427a82fd029905de6f284f71bb905365cd8b9909ee0dec5ca406d895e06ac71a800509ea0f1c6f284f702163772021c497003500fe0c8801500da0cd200dc03f17c6007401f801b17d22f8402182db00522d2c029c0f11781)))) (q (q (q (ReplayFast.packedGroup 6 0x820b5c4891bb901de0838077040a01fc1ec828480ef03d4177811100ee054403f8f7a820f2e346d7802900fe36e2039cb8d17be32ac0128072814b02941b58155041a18ac35c89f5196d039601d8392814b0554052820500090296106815505d60444520807785f207dc3708e8d172200a46de407384aa01da01fc36b00760e4c0d2401380262c84009803f00e62c9c1a18b2915aa244c596819b165d01ce5938b23012e2cba036cae915ee0444565403f80262b0c01f806d0966024c592406d80262b0c01f8b2715aa2cc40a88ae504b62bcc1b58009020e2c9201fcb2715aa2cc4591825b15e600fc0128ac9022202cc572403f964e2c8c598815115ca0444564828f164a0214595816b11a9004e009809300da00fc6d08c4b171636a46d184110052109400280a519ea03945ee807302a902e6191851080db01b4049801280db004c01f806d040a03a434d81f317d6373c6e28b9918b23784052851100e70db403a406d868601b407982a502220be412a8011031a0ef2009c01300e602e45c58d9f1b460124012802717ba038467a40b980e600fc041cda118962e2c6cf8da9005236ac1ee8da280e700fc0098083017214240b8834700e6008c012822280e70d1c074869b0d6e07cc62c8beb00e625e20d0c3a11182097205cc03f0026020c05c8347004e06846288c4d012e31620d0c17103420384130c2b91a05068611a82db1b62095413e41719b6e378404b8dcc817305440b680e90cba1a6c0f98de118b232dc5cc8dcf046a04442088e611a05020e05c820501d21a6c35b81f302e2020c11d4171840a2e640398bea817300fc0d0806d81d21a6c0f9806d1bc23164074869b03e63714074869b03e600143808d0305a6373a036c0e90d3607cc08882c4802700fc0098dad171601b410780591b4e08bc05c821d057d01b62788292802700fc036802305fa0e4c009826100823ec4011839302e2009408a820304ae2e620b8ca930406095c5f540419f662e5a009c03f02d202f412a896105ba059413f817f0f7228740b8831306361a6c34c82690c7e1ad4009897918b6110c62a401398ae2e5c06f801300822332130c261064a2d44013821a864b0c940d2890b04050c9611a811106a610441a783151736009c682431589ee0f341f142619bc6315c1308b9685fb068403642f9862a32b2130ccb50222373412d8d0080db03a434d803f00da083c0f98de501d21a6c0f9822f1bb9086e1be8c12841f0e84460819509760d7a08fc3250d9a29b2072cda31896044465482611b5500fe489803f01ca2e2c10d83830052009401383231b422f741a1820f1b4a3bcc08f8daa8437368c00287010dd6024c0dbcdad09e2086c6d040e5812601b410280f30686044423280e5099a00a45c88b5d09b62e4a072cdbd189e32b426d8dbe80db01fc0db403f80da00fc07284951716369c2288da081cb00fc0368059171603940128027057f2f7467a8111057d0a4e3588da081cb0164288403f80da039424a803e84470bf45ef403f807e068610280f3070204442668029171a2e441958b5c807f068403f803f1b9e37145cc82f91a0500fe00286eb00fe06846e282c5173236e401f8111050906866e582931b690396072806d044606841a3cb8d1722025c5cc41a18342009c67b8cfb043f025c10f41a1804a008c1a381a1012e0d545ef41a186d236e40d081f686d300941b48bea868f31446d88be3022232bc0fb80df0cd6172c6e7422380da01fc0bb8510843f379462c825b1a050396072820501e60e0408884cd00522e6c5c68b9116ba119c12a846e81cb01b44768151000a01fc37187010dd6085c0728b9b1722086c5c740e591da0e241ca82230222087c1398be301ca2fb2111c8ed068e371c1118dd0868f0d1c62c825b1b9d0d1e1a38cfa872b32e465680e5195d0e266dd8db101ca36ba10bc8ed042e372c6e08cb3022202fc67f43558a0e1e7450083d308ea1a1c1aa813a80db01b45c5806d1b3e368c0248383804600a41c98da080db08640368b8d0706008c1c980f3040a04445ae81f70dc23a345c8438380fe2e62036c06d004600a41c1406d800a144403f86e31b9e31646dc8de50366096c0368d0287070e4c1c0cdbd040a03cc6d78c4f022232b4195c25508520cac0fb437d822230921bdc09318990dd662d84fb189d0d4e5c88dd11b46133c67d434f8a2633fc5ca88af1bbd0d365ae80eb19590bf65f18bdd05fa2faa1a5c0a10a210d261028510868f039467c43399ba613dc6ec41e583ca367a19acb3109ee2caa173c3c505cd0ca604983088647024c04c431788ba29b2187c09300350c367b48bc08387070c0b143099b7e13e46e943018a0a180c2df81c90a510bf624083c6838b0eb40e68a5b02123a9c0e281b485f7083417542f59b6a13e46d742eb9b6236bc05f82db99ee044465542c189860b0216cc50912190b160a88cb6857f07fc6d142bb875a140a15cc09719f50abe0bf820a854f37c414d8df285330a2427c801b0527025c6ee42899b7a025c6e2428597c6025c5f5421f843e36f2141c02f1a7909e6013811c84d7009414d4263854e139a026c04d17b908ae1cc8dc6844f0acc5f64223817e341210fcb8f098e2f8210bcdb51bbe372c6e0828f17cd03ce079829319f108161a7840b17c1080619f8341061907fe65482111b3d) (ReplayFast.packedGroup 6 0x2e400c80ed009e1454091800b003208646a283431866351c0cd8d4081db03b405c8019001634fa076c0b90032002c27a84931a8a30cc6a3841114e103ae1fb842705221bf205cc0b909f6013c27d80eb06ee0fdc6e840eb81d603b427d800b1ae608c414080cf1c460d645a340ed89f63212075c4fb001635240ef836104620dd2070c3f301730d8405c81a909e102e60058370812f021404b8085003202e462d40d9854608b411240b9830e049c0a9876902aa1a4c066824f04a20504121815d02b608b411081f90b7a078c05a88de812f00647bb40858502061c76e86910486394c75883610032002c017807b06c205247bf812d1d09020e0708cea809b1044026407f804a021203ccf6105dd018e1e7803b08ea258a029c00b1a75013e0058d3b003236ea026c23900f227a2022c72f09cd00fe0758b828063153c27f844d008a10d200bc6e10215004e23380f88017002c4918013007e002c00b8d9f1716053c6d14017807e004c005804d092a01646cf82b51b45002e005803100a5002e0058c4f00163154029804f001601344898c5109f2316c10680bf0a42086c00b4053807e013e625800b82d2018c05d804f009a244c005825711da0b32005c00b1b89013e0058da0802f00b40298e888017005c1a1800b02d202ec031400b812e020c00b834500fe00bc005804f0eca33f2027c169165232c46e4825501be0d04076826f1bae07f42158701080a23741b781db11b5002e03f802f012e020c00b834500161d9406881550902340a005c0b9001632dc0278cb280ff020c03f816a817301340bc84f909f6244c5a24097807e020e00b8083017a02e401183d50019020e00b83451642368c6d28dab09b632a2031c013002d00c60b480ba802f005c6d78031002e0a22018c0171b41007e11f8166802f005c24b804c802f005c00f8f810282090c5ef4017803e005c7c082fa803f005c041801f02d202ec476822700620a3c14240319e76144200fc017010605a405d8161003e044408e802f04c1007e00b8169010602ec0b08096802f367c00b8359003e36b45ee828f1b45007e00f8f2719ea36b45908da30222119c654892908dd007e00287010dd606dc6d14017810613c40b480bb002e007c7938cf51b4603c40ff401f800a1b8c139801f17e214845fc401780623c9c0168da5164233d45ee8da3002e04a2018c0050dd61c040db8062803f00c4006835701b204d400f40d98156132c1d481390205020e041803f1b41020e01f8d9f01060364014829b007e36aa06cc03f1715020e01f8da2809f13e4095404d809e01347d5804f00270d14009404f809a013c491803e809f01344918083009a03645c58da31b3e0124027802719e903660268b8b1b46367c06c814f8706021206ccdad1b4e016411781ff043a0dac67a4083809a248c009404f8a1e0f3c00f404d82d2020c05d804d1b42370c6278dbd009e05846e2819b06860c2205dc0d900cd013e6e1820304ae3712026c04d068a013c05d8169010601dc0a784f90d1a00b403f8ddc829f013c05d8083041a05540a787651d1206c20a7c04f178200b40d8404f817605a4041804d068a01dc0a781d518a20834027414f809a020c1a180bb02d20d1403b814f003613e41948ddb033637720a7c0bb02aa053c08881b1059a00bc1c6414f809a054c39480bb041a0d0c0ee8cb51962064c65b40ef997232d418a8cb2817705a4041804d068a01dc6258da90646368c17981410836090c47b8bdc809b020c0b88067009a058405d8db117be0554016814e8177020c0b88067009a06340b0809702a60554159866117c62fa405f814f14ce104411a80ef1796008c22f80bb054202a4517418d83aa31341598bb2809b020c033804d1b3d019e52d81cd013e0eb42808066809b0264026417182e206340b4808301b2058417d418d82d2020c06c817102c2063404bc1dd012e083465b418d859a05540888257036200bc6814179841a2b920b8c169010603646d1809903fe02fc0888cf481b3073406c807682c30a6417a4151864228841614083802600fc1a28082824b340c0138b988237313c6e18dc507ba36ba083c557034e076207cc46b19f1029610d8bb2813b104404e8eea80ef027c15d81c480e704943b3403f80260d1401f404f817e086a01fc107007e0d1c027802704c1013e01f807300ee004c1ac8107014a05e403f8d0302c2191c0ac866114821c0462c8ddd1b9e013c1ad8170809f013c2038417080612fc22f832f0d45013e08d83310b6e0e3c4f18977009e03e42868908814b13d40528447043e0452052c3930742008c19880a5080e010c67d410780ee004c1ac8073007e2e346d98c4d1b62041c6dc8257014e0c42083ccf7094236ec45782ab1f0d01de039803f002601dc08380a10582007a083c11d171a112467b4077807e01dc0838261004e0d1a083c03f023a01da052c1590cf2290438083a10662101c3b783b1070a117c2018c5117223e146e84077989a2e3467b8db1094236ec235845a80e700fc0398107053203cc03f81b3051229043808d031b9e393c20382971bc2104462c4073807e03cc08e8cf71b5e02fc6d8403f814a01dc1b5803f00e606340a881f70dc23a340f9c2bd17c506361b5830d00fe32da01fc03b0726063401f81f70dc23a340708446807f038401f418d81c2)) (q (ReplayFast.packedGroup 6 0x162018c00b0076012461f801d0066006c004800f1aea00c4114823502ca0b0c0b3821506a2092414e8d808063002c0248d750012008c00d800f0476093402c811f0062082202cc00b007601246ba800900460a54150801d0066006c0078113025e26340e48151036a058a024c02300360164126815d02ce08a4100823b1b4601246cf4045800a011202cc69f0066006c05484f5026204bc0e4842d02ce0b8429485510c6900ce019819913a100ce1b18033021206e401b803b00162f646bc8b7f0012045c1b2807480430e4c00d401d859235e200dc01b0126008402c801d1aed0166010807f01120164004407f8042006c01a892316fe35ec6c1829b0872009c0418bd88043008400d810f020e000a020c8d90119008600d8041004200d427a80931b6635dc08780030e8e36dc03f8db906f636c46cf81930e2a05b203fc093006a35dc0878bdf004a248c5c640218036024c01040418012010403f808900b3002c0a681ad02ee035402c40899b0a13dc6bf407f888e006c0878923022a2a4c0128e71084e05da020c01b006a01fc0208089011a002400d830706d602845c88cfb021e009c34f8be302fe071a050c01b00120c1c087869f014205fc14d80999732082c5f54089803600d42d880b509ea35fc6bd84931b0235d46c1842713da166c36c86df0e2639bc3a88e73080210144688591081a1024129849f121d010600d8035001213d4020808d014a35fc6be8c991af635d42148e711d5a079c20a802308be114c119838b092a0e8c5c34041803600d4020807f9afa37240878be5060e375c1358b92808301042368caf084e32da020c4f50e8e01046d18caf00b737342608dce8083006c08e83371c6a00d40208c99021e2f04268830716b9010671d801b1d5a117c50088eb090a13d400d845f00460e2c19b86df0ea21b6438987470b6202d41838687008210f402d859b11a2097c260859109c6369c24f8545121d016e0d18bea8037016c046808909ea016c03f868d03e224bc0ce86071b8a17dc16882f506f2093400d842713da22e42cb408980b601fc34682d105ea13e46ee809901d6006a02dc05b08f6016c6bc407f80d223b4001807f0112244c5c780d102ea33e40538dc281a3000c27a80b912e60024007800d0876066434f40a7814e0bd404c830f0242075205cc1ef13d615da057c23d083e070a053c07f01122e3c0348003013213d46e280a7033a36fc0578cad0982370c2bb841e815f00240448069000601fc5c780a7033a36fc0cb819902fe37140078975083e10ec6e18a0f0e5a0fc400640a79b8a026427a88d902f615dc6df80a704ca070a053ccad04da130411e8dc281130264034800300fe13e45ca88ed092e376c00d8ddd01120bd41a1833f13c60d0409e8102811313e41db8a950bda11a412c80d101e232ca03fc00900d2000c157869e80b723b40058019024500d600580348013016c004802b00b60024005808880870adc468402b8032002c01a80af1a7900767c3804e8013016c00e80091eba0dd41a28f81014e002c1b884fb1b4208c41f78dc4803b016c00e8b31164e024c27b8b2316560e841c888b7158601fc564401d89ea024c00e8447008600ac01d836b034a02e47c38fdf0c5628940bb40b9812613d46dd8fdf0c5628946f2402b803a3b1c05c802b004e2a4c1d281148173010c00e8177063a0162021c00b003a05340c383590671007604983a106fe0e441ac801d0142002c0378331080e00143808043009e36c41cc830280870cc420384f5008631446e482811b45029e6e380b909e1016e09380a7021e000c458814700b60cd20a3c14f164e029c049814f164613d4093814700061d1c1838ac9165a2b0c597802507ba2b520a7c127028e22c40014147814e043c093405b814e049c02d810f0005016e0538127021e016c04983a1118200741fe84c507f20f042648a530b9211fa094c093041d029e0938129029e13d40a3800916422b540468b2702562ca40538b2304322cb459784110ec6080457240a789ea04ac5948b2702c22b5405384971659029e12680a7165d05865938ad506f22b241db80e70ab62cb4597841113ed057643d82670391053e0a385c4825304a409341479162023209cc8f706f207c40c7810d01ae02c2095cabf033a156c536889d062d04a604688b11649049e5898d7b068a35dc0938d85059213dc6bc8d7f06fe0e445ec807f16fd049e24b8d811aea0d646be8d83024e27a461f41279b061bdc38a8193187d04763008706821708f40e4816302ce08fc216401f847a07a400f4095847a13fc19f834112e6040c7908095003f07bc0e4801f0195041e02d8923033a196406c8165102e041c0eb40d9833a05947de8a6d113a15c422e40a5811a349a02ac0f90172052472980a518a2015476e8b27030e0d646e440a581720d8405285111d26008c079836305f1029605c80bf015e02e40528d0500663a4c1b18cb8814b02e40a98e6f051e2abc21480a5017202bc0a986b501f20a2c128851104e206040c181871536103c7378aaf084210a421f840701b2051c3928333016a0d84000833107660d9c1d686d51d2a085c305851881f302bc05c800b1a9234fc233829f1a8d03b652a8aae815f006400580b914b202d403780691a8e095c057804b00fa04fc71781fb1c5102e61b0800b09f6) (ReplayFast.packedGroup 6 0x32a409c8c131782104411a844e80530074046802500420d8400d8029005a3e0404a824a805b0094163801d00360084004800f1f4e378409c8da908562fa412c8c57005a06ba014c01d011a00940108361003600ec7c0809f0686115c0d982f1005210ac33a81aa8077007400d808d004a0024007803b085636e434f813902fe019c04c403b803a0234010804700761be420283730355011e27a801d011a006c0958da51bae09644968c5280771d34012803b1b72241c6cf403b80360074004800f0d3e04e40bf80670cea026200ec01d0042004c64c80251aee35ec00d82c9043236041a18d831afa35d4215848b187d0096012808d004a00ec00d84f5025600840098497008e32a465780eb196d011e0108047037a084c6d540479b46016c6e4403b80763d6c010403b8042004c7bf802104260ba40104025803a35ec00e8021002632640de8d8280430084012801b00763e9c0098009195a36846e28dbd1b8609642158487189d008600d8021060a00ee01084f5003600940468abf004702542ae40218042008c67c803b1f0213c40248043033e06ca021c2a91b8d00ee00d8025043213d40118043025600840098047075a03cc027803b1c0a334470b8e150982384a027c2a71bcd00ee011802101e6015c6d7403982ca059c0e5842c80470084012808d00360e4c01c802300262f7c6558d9f19ee36e406d8db0804700e4011801b0fae002434f817f01320a6c5c8820b17c5008601d804f00460082027c0491b5e371453186df0cd210bc6d08259018d01260098cac80870234012403b8076004c0218f81009e3d72021c03b1b7a009400d803b011a004c27a8049080e0a5c09580571992379c7048db91b660964215804280af004c027c0571ce1012601d80131b5e015c07e40479b5e36f40098057132900ee072801a804b009401d8093003a004c64c8d77035638d400e8e8d1af5009600e8d79003a024c0118013003632646bb8047087200945ec4047803a006c53289f90762117c32a8d7a807735e400ec01d008e00641ba803b003a006c1bf8bb2807700740098c13003a024c6268c5100e2312a00ec00b003a00ec1b88045805634e201dc06f06fe006a012c3d306750076009801d0012061465b80c91951007600e8009030a368c0438daa803b3b6c0044015809e35da009c201002a00740098c25189a3144017849118b1004e00e801b002608041d68025002a33e46328c6f01c60a6c63a401d8036004c00e8201075a009400a803b092e03cc08d8dbc8077016401d88d90036004c00e8201075a009400a84f5002e125c34f81cb0bd205fc294854301e6012402281591baa372473782d28093340c67d829b19ed00ee024801b0026007410083ad002a018c231821900d600ec678406b82b239bc6bd82d31b01018e00d801304020eb4012801519f2364c5c08d8d004e0a6c6ca405980920804012801500f601ac017808d1aee360c2488d7a8093012400ec02506ea002400e800b0036004c1d68025002a03cc1b880cf046213c200ec01d011a006c00983ad004a005427a88d912ea005c34f810b063605fc051854301e60114178401380260cc200ec0250039004e0098407004a005403a8059011a01ec2128d7a80b301d400d8013080e018c00d8009001e01dc231801519d601646bd40758036004c012807500c635e203ac025002601ae0468d7880b311a414640138026012600c80478016009402c8d388027002c012801500f6101c00d84f500d6052c024800b004a0054004801b09ea0dc47ae844b030a153c671828d035609d4178869b0e5a004c71a8239008e03846364049801600940178f5d06ea112c6e38991009101ae27a801b0016009400a807b080e002407f852d037201ac14389bb005e1a4437f822b1eb901ae1b880258036002400780251182024c03a835f032a009400d83a1066201d427a89b3096e01aa03ac01b074213d426283ed0e6101ae256838480c7005c7de81cb063d00ee6768cf319de0f74611401792e625d40658265002d00c65e78bcd17a2023c5e940258036125c0d0401792ea10b40bd4015804a005401d800900620234031801702fe06440c28d7d003613d42a784f3037e11641714017802e06e40128015025a00c4046801b00ea01ac5ec4075802e06e4012815b0d2200540968031011a006c03a84a7087203a203ac0170372009400a801b00d701ac126803b01520cec18c84be80d70ed400440258062009200ac03101520054177806e802b01d400c8009030a005c0dc89bb0d1638bc0b7863b0d2203a40968e8500d6005203ac031011a349c018808d1af201fc018808d00e901fe018803280b30dc401580a4802f00c400b8025822201ba00bc059004a00ac00b8031011a35e403ac1a91b0635dc0758d7a804b005c02c80310012023400e837501aa06ca00bc059006204b4046806f00ea0024049803b003613d41d084a7056214ac2a1802517be2f9400b872d0865009603f837b171a36cc012828080ff006c19d83b1001202dc012801717263c945a84075812600ec00d8d7717b20cec25383b1087202da02cc03100b204b4037808d1aea00240c2801b17ba01d42538b8a80eb009400d84f5074214ac1588543008a369202cc031009313c469c8019006702346ba403186c601240198009001e00c41a182c30452))) (q (q (ReplayFast.packedGroup 6 0xc0548cfb000e003c0138dbd05b22e42001c001000602a40098cfa8007000c05f8f7a80070b2c0008f73017e023400b881702fe0ccc46c80a90062034c1bc4001803600040058ca9195a322c6098055195602141a18cb0800332bc00d8cad000600046594037807204cc0618980800332a40008c99196e023446c8cb1009e3adc004849719690006657801b195a32e40018cb3196e013c09b80011f21009625b83e0800301f40008e6f059d008e03584aa800700dc782800319520094037802300363e440d48cac8047009402380231791011e001808d0036011c64e8ca7193e0f446524047803601da011c025003600ec0078f3b19a1000e012801b008e03640018023195606ac71a82731959008e0118fbc804b006c0128069066600dc04f80d906f207c412681890aa20ff42918167045201b47138ca880db0d3435b4037806e02aa034c0250016326465581f106f222c409c809f021900966458ca9004a023464c8069003601b41a18cad012e32c2036c0ab01ea006c6648c17010a332c1ac806d01aa333a012c08d1932322c012800e80ef01546564025803601dc01283d5197901de00d8c19005e086a012c231195e0fbc65b401b800e0e4c012801b0a0e05cc0498cd9198633345b2809d192a003c60e802704620fbc66a40258036141c0b9800700160e4c6518b65021e051434f8bc7055e2bba00dc50702e6024c003850b0036009404688d90172043c34f8199085a32ac47f807116ce01dc5f440718a0e1e7449f8497047e129409d8587079e26ca012c0d9012600946638cbb007632fa012cc99015603d47bd850b0a0e05cc0498257004a2d8464784e1182d00960338693004a141c0b981bb183601fc648401b80360364285855f016a006c04d802d1ca6141c0b980dd04ae01c404c8c0e81bb2d6c64484531341026e65280350135006e28381730126043c186801b195502d60498cbb016a141c0b98b5f012632ec66381bb043a3bda030c061011903660058c98816308c40254061800e0e8c1fe8061070e0fb4082896a813b0234651409b815603d465780ef1d6d01fe118815f1df62d7203cc06b07b5016e05f8d78809f00bc08c404d83ea019a022cbd90872003a01cc13505ee0cf201bc1cf0072023401b80451af2013402781a91aed013e01c808d008a35d2026c045006e00e40468d29012234ac69a8c31092e0d0c6c080091a5d00de01b80458072006402240378072023401b8d81052e101c0268a711b05013601c803f811a35ea01bc037007202340e78d79009a361c6cb80b500fa1ad44e28c9f01ba02a4058803e809b00e404681cf1b06109c007809b03a100de2808039011a073c6bc80371a5201bc048849706b236041768c31160602740968c88806f124c6c0802d006e1c54694806f012234bc69a81930982013a01bc4931b0200dc6c48d9901ba01c412c875a806f125c6c0807d07ea1ad45ec803700b6013401d8d8a809b0d74026405b9b0e365c4e28363193d013607a804f009a01e2027c0f51dde0bba01cc0390016016a01cc4971daa22c424b80d9039e0cc480883a700fe02a4088801712ea08040018205102e00e41af817f04520c6412680e30476013a071c3f5047637b46f780a71bd501fe19883a71162036434f8199032e092403f835f08ee040c09e86010a3e174203fc69f032e0664124817f01ce073c074807f03e2260a03fc34106620e3c80888b1092e03642808003040a128c29c851f0ba2117c03f80e301c903a618086030a662602072cb4116662cfc57580e508ca003a072c08f085609644968ada81c700b431c87e117522e9c5d58b9d16c6023c5d240e186260bfc784405b839e02ec02d40dd87ea2f6206dc8d7001d01861d483fb00c103463368066801300240e040cf80120372000c0090001033600480cc819300241e140bf801202fa056c0090159031e0048244816f00240c540b58012196a053c0090481028e004827a8143002410340998012080a047c00903a502260048a66809700240254087801207aa041c009132d01fe004891e80fb00240a940778962009203ac009042101c600482e480d700241eb406780120552031c027001d016e00481d10a21015e004807c809300241a4404780ce0812001c04917be0024023800300b606740bf84ff00c6015c60540638012018c5f4805b02fe0904001805b033a2f92031c00300b605fc02488b1021625d45e08ac917c62f7c13b8bb280af1f1c1d8892500ad011e001805b033207bc0e481670006016c0cc81ef039210b40ce817f008e22c427f82e1047e14a42a18067025208140d5871b09ce2f9202dc69f00050166004834a80af002413140498006025427f867f0aba011e5f184ff000604ac45880471f4e024c5f480670d3e08040bf820500ae1c6c0248bf7141e2fca02bc009027d012631d871b00922b3c5df8723179101265078acd177612d45e24047808e00ec5f540478012000c280812b17fa2fbc5ff849718022fa40e08bb6807700242f1402d80120522014c0090559009600481408043002413c401d8012040200dc0090f5d004e00482d4801f1444004c009002600a400e8025004213ec00d800f1ba236c46d18fa71b9a373c09c82591e7608dc62840138052004c65740298052007401280210026006c004800f1efe32ac7d38cb5196e) (ReplayFast.packedGroup 5 0x412a80cd001e02c400281e0801f003c63b4017800e31040058c36800b368c6288001002e095405880051a7d005e0028091000e00560078c40800b001c0058c41000a361a003cdcf011a22c434f817f1b462c9c628800104b2037c391863d0cd20302002c005002a09346bd8973047a0de40be801f03de02bc0658049047a236400388ff00e100566bd88b100022c9c3088dce800b00541268d7b12e622c41bc817b02fa06640f7843b00ce07cc002401581323732009c00b1a7e003e6d1800302ae00fa004c2550161000e118800104aa012a000c009000202a467d800918a200246d180030016002469f800300fa1ad4004801907b63742001c009000635ea004c00f00063d040018009001e016a004c0930011003e00480930016002400080a9001e028c03d400f9b4200241a18345001e002c00080a900f600ac0178283189e010c331830a8013005c00a80130012000c6ba8c3f017e35e41cf8231003a02dc55986610d6a39bc73c840701ed005e0008015014a000c61f8013003635e4234802f002e02a407d80891afe360405d8f6f16fe01742418fb900e5006e00180150026248c0318b7e802f00540018d74802b004c00a8017017e368200bc009002a005c00c80130036313c03c8dc6803701540044017801634f407c8d38802b002c0098035002a30cc69c806f1a920e9426c40158012004c01a802100fa00545c58e6f07ca36b200ac0350042019c03e86b91cde00541ed80a117da0e945cd401598b60f945a84013801200040548013001633d46128f3f04620fbc7bd401380063d02004cf910006002469d8d9f000600542358013189a0aa411883db152e1adc203867b1cf239dc5c640138006004c05f8d591af2379c63280190462008c7064013800600260058d7680070004054800919f6000c00080a90012368c03381f51e222f8a001c009000636c2004c0030012004c08780171b3e01345ef40178012000c7c840138012000c7c88009000602fc6d74009811a0d1434f8199032e006c00b800103da004c004401b800202a4788800101520162009c08d1f1e001c34f8051068210b416f806500be0204123400980020234057800902fa035c47b40098006023446c8013003602fc7058e071bce31940048e088037000c000808d11b202a47c58d131a0e345c0048d14802f038421d4013800e0b6403040038002000c199801300c202a408780588027000c00b801b0026371a00dc01b1b7a005c0638dc50037004c00bc001015233e400080a90006341467d80ed084e3dea001c0010006005c00d8dc50076005a00dc00705b214240548007019e049400740178002)) (q (ReplayFast.packedGroup 4 0x246eb40118016000c00480070022023469781a9012635e2008c003001235f44588009165200440048c528023000434f817f000e0964002842b0659003e00080050856001c04184070191002e002800f000e0004008800b1316313406f8db90856096400a4011801e055c04680031aed002e001800f1aed000e00b8001000e000c758800f0022014a001c007002e003c00480110016000c6ae4011802e00640098011068a002459440198022002c0048d4080230d1400b80070002002c75887210002001c00580171d620d1412a80111609005e00b80070002095402b4017801605a4007800905ae005c0c3834518d1005e005800f068a30d200ac0d101890026002800100ea0d0c00480411aed004e00382311dae0002004c015000e00040048012802b0d0c00380050002004c059805280270d0c005800f186a0d640008343000e09540568ad8800f001400080071b4a0d0c03a8d9e801f000403a8004800f00140078013000e35d469c8d9f0d3e05fc00a8da71b56029c04a8da8802b142c0f28361000e35d46cf82d101b62f72009c00702ae00ca007c0750001001e002800100ea001c002800b007a000469c8dad1b42061c1738daa800f002c69c8d9f030e0e7c7d5802d1b4e12745c54005800a005c00380131af5001600380151b46) (q (ReplayFast.packedGroup 2 0x14000808f1b02004c6bc8fab001e135c04580448027004c00380110016000c0d48d268027000c0088009000e0014000808f1b0209642158087001e012c04185990ab608a4203858702ce0c9c1984011800202f4275808d0d3e00440f7842c8023000405e83130156002c00080bd006e00940a140098022) (ReplayFast.packedGroup 0 0xa400680010022000c6c140018006002c0088009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29545 : (runProg 6 (evenMask 217) (s29545,get4 s29545 0) p29545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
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
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h66 h67 h74 h79 h85 h89 h98 h100 h105 h110 h114 h115 h119 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u80 := (R u112 (R u96 (R u79 Z813 79) 96) 112)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29545 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4310,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z1212 32),Z6044,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z7143 u123 123),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u119 Z3251 119),(R Z7724 u89 89),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z336,Z4626,Z336,Z336⟩,⟨(R u32 Z1425 32),(R (R Z6472 u21 21) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2345 u110 110),(R (R Z7290 u74 74) u123 123),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3454⟩,⟨⟨(R u79 Z648 79),Z5147,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 Z1605 96),Z6792,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2712 113),(R (R Z7431 u21 21) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3706⟩,⟨⟨Z990,Z5642,Z990,Z990⟩,⟨Z1901,Z6963,Z1901,Z1901⟩,⟨(R Z2994 u114 114),(R (R Z7575 u21 21) u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3974⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4366,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1255,(R Z6204 u74 74),Z1255,Z1255⟩,⟨Z2200,(R (R Z7186 u74 74) u123 123),Z2200,Z2200⟩,⟨Z3322,(R (R Z7832 u105 105) u123 123),Z3322,Z3322⟩⟩,⟨⟨(R Z400 u80 80),Z4706,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1466,(R Z6576 u105 105),Z1466,Z1466⟩,⟨(R u48 Z2406 48),Z7326,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3515⟩,⟨⟨Z695,Z5372,Z695,Z695⟩,⟨(R u96 Z1652 96),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2775,Z7478,Z2775,Z2775⟩,Z3769⟩,⟨⟨Z1022,Z5741,Z1022,Z1022⟩,⟨(R u98 Z1956 98),(R Z6989 u89 89),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z3078,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3078,Z3078⟩,Z4038⟩⟩,⟨⟨⟨Z249,Z4454,Z249,Z249⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6288 u123 123),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2248 48),(R (R Z7220 u74 74) u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3359⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u15 15),Z4848,(R (R (R Z533 u3 3) u9 9) u15 15),(R (R (R Z533 u3 3) u9 9) u15 15)⟩,⟨Z1519,(R Z6712 u123 123),Z1519,Z1519⟩,⟨(R u48 Z2471 48),(R Z7347 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3589⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z5438,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,⟨(R u100 (R u98 Z1846 98) 100),Z6860,(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z7506 u21 21) u85 85),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z3831⟩,⟨⟨Z1121,Z5816,Z1121,Z1121⟩,⟨(R u119 Z2006 119),(R (R Z7056 u21 21) u85 85),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z3134,(R (R Z7662 u21 21) u85 85),Z3134,Z3134⟩,Z4106⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4530,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1380,(R (R Z6401 u21 21) u85 85),Z1380,Z1380⟩,⟨Z2306,(R (R Z7245 u74 74) u89 89),Z2306,Z2306⟩,Z3417⟩,⟨⟨Z586,Z5028,Z586,Z586⟩,⟨(R u96 Z1558 96),Z6765,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2646,(R Z7400 u89 89),Z2646,Z2646⟩,Z3649⟩,⟨⟨Z920,Z5480,Z920,Z920⟩,⟨Z1871,Z6923,Z1871,Z1871⟩,⟨Z2958,(R Z7539 u105 105),Z2958,Z2958⟩,Z3864⟩,⟨⟨Z1165,Z5870,Z1165,Z1165⟩,⟨(R u48 Z2038 48),(R (R Z7110 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3182,(R (R (R Z7685 u21 21) u85 85) u123 123),Z3182,Z3182⟩,Z4181⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4326,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1219 32),Z6084,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2139,(R Z7150 u123 123),Z2139,Z2139⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7773,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z349 u67 67),Z4650,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1432 32),(R (R (R Z6485 u21 21) u85 85) u123 123),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2351 48),Z7307,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3488⟩,⟨⟨Z653,Z5174,Z653,Z653⟩,⟨(R u32 Z1629 32),Z6797,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2724 113),(R (R Z7437 u89 89) u105 105),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3735⟩,⟨⟨Z995,Z5692,Z995,Z995⟩,⟨(R Z1920 u97 97),(R Z6969 u123 123),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z3005,(R Z7582 u89 89),Z3005,Z3005⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4386,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1307,(R Z6224 u74 74),Z1307,Z1307⟩,⟨Z2204,(R (R Z7195 u74 74) u105 105),Z2204,Z2204⟩,Z3327⟩,⟨⟨(R u65 Z443 65),Z4718,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1485,Z6628,Z1485,Z1485⟩,⟨(R u112 Z2429 112),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3536⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z5410,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6823 u21 21) u85 85),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2782 u114 114),(R Z7490 u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3793⟩,⟨⟨Z1031,Z5746,Z1031,Z1031⟩,⟨(R u98 Z1963 98),Z7013,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z3100 u123 123),(R (R (R Z7640 u21 21) u85 85) u89 89),(R Z3100 u123 123),(R Z3100 u123 123)⟩,Z4050⟩⟩,⟨⟨⟨Z263,Z4470,Z263,Z263⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z6324 u105 105),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2261 48),(R Z7226 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3378⟩,⟨⟨(R u79 Z539 79),Z4902,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u32 Z1523 32),(R (R Z6736 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2481 112),Z7362,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3613⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5442,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u100 Z1851 100),Z6887,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2864 u55 55),(R (R Z7511 u21 21) u85 85),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3848⟩,⟨⟨Z1138,Z5851,Z1138,Z1138⟩,⟨Z2014,(R Z7066 u123 123),Z2014,Z2014⟩,⟨Z3143,(R (R (R Z7667 u21 21) u85 85) u105 105),Z3143,Z3143⟩,Z4126⟩⟩,⟨⟨⟨Z300,Z4546,Z300,Z300⟩,⟨(R Z1407 u89 89),(R Z6444 u123 123),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2313,(R Z7259 u74 74),Z2313,Z2313⟩,Z3427⟩,⟨⟨Z600,Z5053,Z600,Z600⟩,⟨Z1570,Z6770,Z1570,Z1570⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),Z7410,(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,Z3668⟩,⟨⟨Z936,Z5501,Z936,Z936⟩,⟨Z1879,(R Z6930 u123 123),Z1879,Z1879⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7550 u105 105) u123 123),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3870⟩,⟨⟨(R u119 Z1181 119),(R Z5946 u123 123),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2050 48),(R (R Z7115 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3193,(R (R Z7698 u89 89) u105 105),Z3193,Z3193⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨Z158,Z4342,Z158,Z158⟩,⟨(R u96 Z1235 96),(R (R Z6124 u21 21) u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2146,(R Z7175 u74 74),Z2146,Z2146⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7794 u123 123),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z366,Z4674,Z366,Z366⟩,⟨(R u96 Z1446 96),(R (R Z6492 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2361 48),(R Z7313 u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3495⟩,⟨⟨(R u79 Z658 79),Z5186,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1642 32),(R Z6804 u123 123),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2748,(R Z7443 u89 89),Z2748,Z2748⟩,Z3759⟩,⟨⟨Z1005,Z5705,Z1005,Z1005⟩,⟨Z1927,(R (R (R Z6975 u21 21) u85 85) u105 105),Z1927,Z1927⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7603 u123 123),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4414,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1315,(R (R Z6245 u21 21) u85 85),Z1315,Z1315⟩,⟨Z2224,(R Z7202 u74 74),Z2224,Z2224⟩,Z3335⟩,⟨⟨Z475,Z4730,Z475,Z475⟩,⟨Z1502,(R (R Z6648 u105 105) u123 123),Z1502,Z1502⟩,⟨(R u112 Z2433 112),(R (R Z7337 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3553⟩,⟨⟨(R u79 Z763 79),Z5417,(R u79 Z763 79),(R u79 Z763 79)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z6828 u21 21) u85 85),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u119 Z2821 119),Z7496,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3806⟩,⟨⟨Z1038,Z5751,Z1038,Z1038⟩,⟨Z1977,(R Z7029 u123 123),Z1977,Z1977⟩,⟨Z3105,(R (R (R Z7653 u21 21) u85 85) u105 105),Z3105,Z3105⟩,Z4070⟩⟩,⟨⟨⟨Z276,Z4490,Z276,Z276⟩,⟨Z1371,Z6332,Z1371,Z1371⟩,⟨(R u112 Z2275 112),(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3385⟩,⟨⟨(R u79 Z545 79),Z4951,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u32 Z1533 32),(R Z6750 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u49 Z2500 49),(R Z7370 u105 105),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5455,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 (R u98 Z1856 98) 100),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,⟨(R u119 Z2869 119),(R Z7517 u89 89),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z3855⟩,⟨⟨(R Z1142 u85 85),Z5859,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2018,Z7079,Z2018,Z2018⟩,⟨Z3154,(R (R (R Z7672 u21 21) u85 85) u105 105),Z3154,Z3154⟩,Z4142⟩⟩,⟨⟨⟨Z316,Z4598,Z316,Z316⟩,⟨(R Z1411 u123 123),(R (R Z6460 u21 21) u85 85),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2319,(R Z7266 u74 74),Z2319,Z2319⟩,Z3434⟩,⟨⟨(R Z616 u80 80),Z5087,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u32 Z1577 32),(R Z6777 u123 123),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u100 Z2674 100),Z7420,(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3677⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5507,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1887,Z6946,Z1887,Z1887⟩,⟨Z2976,Z7558,Z2976,Z2976⟩,Z3877⟩,⟨⟨(R u119 Z1193 119),(R (R Z5984 u21 21) u85 85),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2065 112),(R (R Z7121 u89 89) u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3207 u110 110),(R (R Z7705 u89 89) u105 105),(R Z3207 u110 110),(R Z3207 u110 110)⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R (R Z166 u3 3) u36 36),Z4354,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨(R u96 Z1242 96),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u110 110),(R Z7180 u74 74),(R (R (R Z2185 u74 74) u105 105) u110 110),(R (R (R Z2185 u74 74) u105 105) u110 110)⟩,⟨Z3317,(R Z7806 u123 123),Z3317,Z3317⟩⟩,⟨⟨Z379,Z4690,Z379,Z379⟩,⟨(R u96 Z1456 96),(R Z6516 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2401,(R (R Z7320 u21 21) u85 85),Z2401,Z2401⟩,Z3503⟩,⟨⟨Z671,Z5314,Z671,Z671⟩,⟨(R u96 Z1647 96),(R Z6811 u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2755 u50 50),Z7460,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3763⟩,⟨⟨Z1017,Z5721,Z1017,Z1017⟩,⟨(R Z1946 u34 34),(R (R (R Z6980 u21 21) u85 85) u123 123),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z3052,(R Z7621 u123 123),Z3052,Z3052⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4438,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,Z6260,Z1327,Z1327⟩,⟨(R (R Z2238 u105 105) u123 123),(R Z7210 u74 74),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3351⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4798,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1515 u89 89),(R Z6665 u123 123),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 (R u79 Z2437 79) 112),(R (R Z7342 u21 21) u85 85),(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3561⟩,⟨⟨(R u79 Z768 79),Z5434,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z6837 u89 89) u123 123),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3827⟩,⟨⟨Z1095,Z5811,Z1095,Z1095⟩,⟨(R Z1998 u55 55),(R (R Z7046 u74 74) u105 105),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z3121,(R (R (R Z7658 u21 21) u85 85) u123 123),Z3121,Z3121⟩,Z4090⟩⟩,⟨⟨⟨Z288,Z4506,Z288,Z288⟩,⟨Z1376,(R (R Z6355 u21 21) u85 85),Z1376,Z1376⟩,⟨(R u112 (R u100 Z2285 100) 112),(R (R (R (R Z7236 u21 21) u74 74) u85 85) u123 123),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,Z3397⟩,⟨⟨(R u79 Z557 79),Z4965,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1547 96),(R Z6755 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2517 113),(R Z7390 u123 123),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3642⟩,⟨⟨Z894,Z5462,Z894,Z894⟩,⟨(R u100 (R u98 Z1860 98) 100),(R (R Z6915 u74 74) u123 123),(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨Z2892,Z7531,Z2892,Z2892⟩,Z3860⟩,⟨⟨(R Z1146 u85 85),Z5864,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u119 Z2023 119),(R (R Z7095 u21 21) u85 85),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3158,(R (R Z7677 u21 21) u85 85),Z3158,Z3158⟩,Z4166⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u15 15),Z4610,(R (R Z326 u3 3) u15 15),(R (R Z326 u3 3) u15 15)⟩,⟨(R u32 Z1418 32),(R (R (R Z6465 u21 21) u85 85) u105 105),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2341,(R Z7278 u74 74),Z2341,Z2341⟩,Z3446⟩,⟨⟨(R (R Z640 u9 9) u15 15),Z5126,(R (R Z640 u9 9) u15 15),(R (R Z640 u9 9) u15 15)⟩,⟨(R u96 (R u79 Z1601 79) 96),Z6785,(R u96 (R u79 Z1601 79) 96),(R u96 (R u79 Z1601 79) 96)⟩,⟨(R u49 Z2687 49),(R (R Z7426 u21 21) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3699⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5583,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1894,Z6954,Z1894,Z1894⟩,⟨Z2985,(R (R Z7570 u21 21) u85 85),Z2985,Z2985⟩,Z3881⟩,⟨⟨(R u32 Z1203 32),Z6020,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 (R u100 Z2073 100) 112),(R Z7127 u89 89),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨(R Z3232 u55 55),(R (R (R Z7716 u89 89) u105 105) u123 123),(R Z3232 u55 55),(R Z3232 u55 55)⟩,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4314,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1215 32),(R (R Z6053 u21 21) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z7145 u105 105),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u119 Z3252 119),(R (R Z7732 u89 89) u123 123),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u79 Z340 79),Z4630,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u32 Z1426 32),(R (R Z6476 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2346 u105 105) u110 110),(R Z7291 u74 74),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,Z3455⟩,⟨⟨Z650,Z5158,Z650,Z650⟩,⟨(R u96 (R u79 Z1606 79) 96),Z6793,(R u96 (R u79 Z1606 79) 96),(R u96 (R u79 Z1606 79) 96)⟩,⟨(R u113 Z2713 113),(R (R (R Z7432 u21 21) u85 85) u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3708⟩,⟨⟨Z991,Z5649,Z991,Z991⟩,⟨Z1907,(R Z6964 u105 105),Z1907,Z1907⟩,⟨(R Z2996 u114 114),(R (R (R Z7576 u21 21) u85 85) u123 123),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3978⟩⟩,⟨⟨⟨Z194,Z4370,Z194,Z194⟩,⟨(R (R Z1278 u9 9) u57 57),(R (R Z6208 u74 74) u105 105),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2201,(R Z7189 u74 74),Z2201,Z2201⟩,⟨Z3323,(R Z7842 u123 123),Z3323,Z3323⟩⟩,⟨⟨(R Z403 u80 80),Z4710,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1473,Z6580,Z1473,Z1473⟩,⟨(R u48 Z2407 48),Z7327,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3528⟩,⟨⟨Z697,Z5389,Z697,Z697⟩,⟨(R u96 Z1654 96),(R (R Z6820 u21 21) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2776,Z7480,Z2776,Z2776⟩,Z3771⟩,⟨⟨Z1023,Z5742,Z1023,Z1023⟩,⟨(R u98 Z1957 98),(R (R Z6990 u89 89) u123 123),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3093,(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),Z3093,Z3093⟩,Z4041⟩⟩,⟨⟨⟨Z251,Z4458,Z251,Z251⟩,⟨(R Z1355 u89 89),(R (R Z6301 u21 21) u85 85),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2249 48),(R Z7221 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3372⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u15 15),Z4875,(R (R (R Z534 u3 3) u9 9) u15 15),(R (R (R Z534 u3 3) u9 9) u15 15)⟩,⟨(R u32 Z1520 32),(R (R Z6719 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2473 112),(R Z7348 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3591⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z5439,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,⟨(R u100 (R u98 Z1847 98) 100),(R Z6872 u123 123),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨Z2840,(R (R Z7507 u21 21) u85 85),Z2840,Z2840⟩,Z3832⟩,⟨⟨Z1133,Z5837,Z1133,Z1133⟩,⟨Z2007,(R Z7061 u105 105),Z2007,Z2007⟩,⟨Z3135,(R (R Z7664 u21 21) u85 85),Z3135,Z3135⟩,Z4110⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4534,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1385,(R (R Z6404 u21 21) u85 85),Z1385,Z1385⟩,⟨Z2308,(R (R (R Z7246 u74 74) u89 89) u123 123),Z2308,Z2308⟩,Z3418⟩,⟨⟨Z588,Z5041,Z588,Z588⟩,⟨(R u96 Z1559 96),Z6766,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R (R Z2649 u36 36) u50 50) u51 51),Z7403,(R (R (R Z2649 u36 36) u50 50) u51 51),(R (R (R Z2649 u36 36) u50 50) u51 51)⟩,Z3651⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z5493,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1873,Z6924,Z1873,Z1873⟩,⟨Z2959,Z7541,Z2959,Z2959⟩,Z3866⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5871,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u48 Z2039 48),(R (R (R Z7111 u21 21) u85 85) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3184,(R (R Z7686 u21 21) u85 85),Z3184,Z3184⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4333,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1221 32),Z6092,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2140,(R Z7161 u123 123),Z2140,Z2140⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7774 u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z353,Z4654,Z353,Z353⟩,⟨(R u96 Z1440 96),(R (R (R Z6487 u21 21) u85 85) u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2352 48),(R (R Z7308 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3489⟩,⟨⟨Z654,Z5176,Z654,Z654⟩,⟨(R u32 Z1633 32),(R Z6799 u105 105),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2734,(R Z7438 u89 89),Z2734,Z2734⟩,Z3739⟩,⟨⟨Z997,Z5697,Z997,Z997⟩,⟨(R Z1922 u97 97),(R (R (R Z6971 u21 21) u85 85) u89 89),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z3006,(R (R Z7586 u89 89) u123 123),Z3006,Z3006⟩,Z3994⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4394,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1309,(R (R Z6228 u74 74) u123 123),Z1309,Z1309⟩,⟨Z2205,(R Z7196 u74 74),Z2205,Z2205⟩,Z3328⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4722,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R Z1488 u21 21),(R Z6632 u105 105),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2430 112),(R (R Z7334 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3538⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z5411,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6824 u21 21) u85 85),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2783 u114 114),Z7492,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3794⟩,⟨⟨Z1035,Z5748,Z1035,Z1035⟩,⟨Z1966,(R Z7014 u123 123),Z1966,Z1966⟩,⟨(R Z3101 u123 123),(R (R (R (R Z7641 u21 21) u85 85) u89 89) u123 123),(R Z3101 u123 123),(R Z3101 u123 123)⟩,Z4058⟩⟩,⟨⟨⟨Z267,Z4478,Z267,Z267⟩,⟨(R Z1359 u74 74),Z6325,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2269 112),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3380⟩,⟨⟨Z541,Z4903,Z541,Z541⟩,⟨(R u32 Z1530 32),Z6739,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2482 112),Z7364,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3614⟩,⟨⟨Z830,Z5450,Z830,Z830⟩,⟨(R u100 Z1852 100),(R (R Z6889 u21 21) u85 85),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2865 u55 55),(R Z7514 u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3849⟩,⟨⟨Z1139,Z5852,Z1139,Z1139⟩,⟨(R u119 Z2015 119),(R (R Z7070 u21 21) u85 85),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z3147,(R (R (R Z7668 u21 21) u85 85) u105 105),Z3147,Z3147⟩,Z4130⟩⟩,⟨⟨⟨Z303,Z4550,Z303,Z303⟩,⟨(R (R Z1408 u89 89) u123 123),(R (R (R Z6449 u21 21) u85 85) u89 89),(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨Z2314,(R Z7262 u74 74),Z2314,Z2314⟩,Z3428⟩,⟨⟨Z601,Z5054,Z601,Z601⟩,⟨(R u32 Z1573 32),Z6771,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u100 Z2671 100),(R (R Z7411 u21 21) u85 85),(R u100 Z2671 100),(R u100 Z2671 100)⟩,Z3670⟩,⟨⟨Z941,Z5502,Z941,Z941⟩,⟨Z1881,(R (R Z6934 u21 21) u85 85),Z1881,Z1881⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7551 u105 105),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3873⟩,⟨⟨(R u119 Z1184 119),Z5956,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u112 Z2058 112),(R (R (R Z7116 u21 21) u85 85) u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3202,(R Z7699 u89 89),Z3202,Z3202⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4346,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),(R Z6164 u123 123),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2158 u34 34),(R (R (R Z7176 u21 21) u74 74) u85 85),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7797 u105 105),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z375,Z4678,Z375,Z375⟩,⟨(R u96 Z1450 96),(R Z6500 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2362 48),Z7314,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3496⟩,⟨⟨(R u79 Z659 79),Z5189,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u96 Z1643 96),(R (R Z6806 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2749,Z7455,Z2749,Z2749⟩,Z3760⟩,⟨⟨Z1008,Z5706,Z1008,Z1008⟩,⟨Z1932,(R (R Z6976 u21 21) u85 85),Z1932,Z1932⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7605 u105 105),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4422,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1316,(R (R Z6247 u21 21) u85 85),Z1316,Z1316⟩,⟨Z2233,(R (R (R Z7203 u21 21) u74 74) u85 85),Z2233,Z2233⟩,Z3337⟩,⟨⟨Z478,Z4731,Z478,Z478⟩,⟨Z1508,(R Z6652 u105 105),Z1508,Z1508⟩,⟨(R u112 (R u79 Z2434 79) 112),(R (R Z7338 u21 21) u85 85),(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,Z3555⟩,⟨⟨(R u79 Z764 79),Z5418,(R u79 Z764 79),(R u79 Z764 79)⟩,⟨Z1765,(R Z6831 u89 89),Z1765,Z1765⟩,⟨(R u119 Z2822 119),Z7498,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3813⟩,⟨⟨Z1039,Z5752,Z1039,Z1039⟩,⟨Z1978,(R (R (R Z7041 u21 21) u74 74) u85 85),Z1978,Z1978⟩,⟨Z3108,(R (R Z7654 u21 21) u85 85),Z3108,Z3108⟩,Z4074⟩⟩,⟨⟨⟨Z282,Z4494,Z282,Z282⟩,⟨Z1373,(R Z6344 u123 123),Z1373,Z1373⟩,⟨(R u112 (R u100 Z2279 100) 112),(R (R (R Z7232 u21 21) u74 74) u85 85),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,Z3393⟩,⟨⟨(R u79 Z550 79),Z4953,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1534 32),(R Z6751 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u49 Z2501 49),(R Z7375 u123 123),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5458,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 (R u98 Z1857 98) 100),(R (R Z6906 u74 74) u89 89),(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨(R u119 Z2870 119),(R Z7519 u89 89),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z3856⟩,⟨⟨(R Z1143 u85 85),Z5860,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u119 Z2019 119),(R Z7080 u123 123),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3155,(R (R Z7673 u21 21) u85 85),Z3155,Z3155⟩,Z4146⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u15 15),Z4602,(R (R Z321 u3 3) u15 15),(R (R Z321 u3 3) u15 15)⟩,⟨(R (R Z1412 u89 89) u123 123),(R (R Z6461 u21 21) u85 85),(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨Z2335,(R Z7267 u74 74),Z2335,Z2335⟩,Z3436⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z5089,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R u32 Z1579 32),(R (R Z6781 u21 21) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7421 u123 123),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3680⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5508,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1891,(R (R Z6947 u21 21) u85 85),Z1891,Z1891⟩,⟨Z2978,(R Z7566 u123 123),Z2978,Z2978⟩,Z3878⟩,⟨⟨(R u119 Z1194 119),Z5996,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 (R u100 Z2067 100) 112),(R Z7122 u89 89),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨(R Z3208 u110 110),(R (R Z7710 u89 89) u123 123),(R Z3208 u110 110),(R Z3208 u110 110)⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u100 Z185 100),Z4358,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u96 Z1244 96),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2189,(R (R Z7181 u74 74) u105 105),Z2189,Z2189⟩,⟨Z3319,Z7809,Z3319,Z3319⟩⟩,⟨⟨Z380,Z4694,Z380,Z380⟩,⟨(R u96 Z1457 96),(R Z6524 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2402 48),Z7323,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3505⟩,⟨⟨Z676,Z5362,Z676,Z676⟩,⟨(R u96 Z1648 96),Z6812,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2759 u50 50),(R Z7469 u105 105),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3764⟩,⟨⟨Z1018,Z5723,Z1018,Z1018⟩,⟨(R Z1950 u34 34),(R (R Z6981 u21 21) u85 85),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z3054,Z7622,Z3054,Z3054⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4442,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1333,(R Z6268 u105 105),Z1333,Z1333⟩,⟨(R Z2240 u123 123),(R Z7212 u74 74),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3352⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4800,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1516 u85 85),(R Z6668 u123 123),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2456 48),(R Z7344 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3564⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z5435,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,⟨(R u100 Z1796 100),Z6848,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z7503 u21 21) u85 85),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3828⟩,⟨⟨Z1112,Z5813,Z1112,Z1112⟩,⟨Z1999,(R Z7047 u74 74),Z1999,Z1999⟩,⟨Z3125,(R (R Z7659 u21 21) u85 85),Z3125,Z3125⟩,Z4094⟩⟩,⟨⟨⟨Z289,Z4510,Z289,Z289⟩,⟨Z1377,(R (R Z6356 u21 21) u85 85),Z1377,Z1377⟩,⟨(R u112 (R u100 Z2286 100) 112),(R (R (R Z7237 u21 21) u74 74) u85 85),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,Z3399⟩,⟨⟨(R Z562 u67 67),Z4994,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1549 96),(R Z6758 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u113 Z2519 113),(R Z7395 u123 123),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3644⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5463,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u100 Z1863 100),Z6919,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2924 113),(R Z7532 u105 105),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3861⟩,⟨⟨Z1147,Z5866,Z1147,Z1147⟩,⟨Z2025,Z7101,Z2025,Z2025⟩,⟨Z3163,(R (R Z7679 u21 21) u85 85),Z3163,Z3163⟩,Z4170⟩⟩,⟨⟨⟨Z330,Z4613,Z330,Z330⟩,⟨(R u32 Z1419 32),(R (R (R Z6468 u21 21) u85 85) u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2342 u105 105) u110 110),(R Z7280 u74 74),(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,Z3447⟩,⟨⟨(R Z643 u9 9),Z5132,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1602 96),Z6787,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u49 Z2698 49),(R (R (R Z7427 u21 21) u85 85) u105 105),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3701⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5586,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1896,Z6956,Z1896,Z1896⟩,⟨Z2988,(R (R (R Z7571 u21 21) u85 85) u105 105),Z2988,Z2988⟩,Z3883⟩,⟨⟨(R u32 Z1206 32),Z6028,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 (R u100 Z2074 100) 112),Z7137,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3234,(R (R Z7717 u89 89) u105 105),Z3234,Z3234⟩,Z4298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4318,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u32 Z1216 32),(R (R Z6056 u21 21) u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z7146,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z3260 u123 123),(R Z7769 u105 105),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u79 Z341 79),Z4634,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u32 Z1430 32),(R (R Z6483 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2349 48),(R (R Z7292 u74 74) u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3456⟩,⟨⟨Z651,Z5163,Z651,Z651⟩,⟨(R u96 Z1607 96),(R (R Z6794 u21 21) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z7433 u21 21) u85 85),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3710⟩,⟨⟨Z992,Z5652,Z992,Z992⟩,⟨(R Z1918 u97 97),Z6966,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2997 u114 114),(R (R Z7577 u21 21) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3986⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4374,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1279 u9 9) u57 57),(R Z6212 u74 74),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2202,(R (R (R Z7190 u21 21) u74 74) u85 85),Z2202,Z2202⟩,Z3325⟩,⟨⟨(R Z404 u80 80),Z4713,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1478,Z6584,Z1478,Z1478⟩,⟨(R u48 Z2409 48),(R Z7330 u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3531⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z5402,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R u96 Z1656 96),(R (R Z6821 u21 21) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2780,(R Z7488 u123 123),Z2780,Z2780⟩,Z3773⟩,⟨⟨Z1024,Z5743,Z1024,Z1024⟩,⟨Z1960,(R Z7009 u105 105),Z1960,Z1960⟩,⟨Z3094,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3094,Z3094⟩,Z4042⟩⟩,⟨⟨⟨Z261,Z4462,Z261,Z261⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z6304 u21 21) u85 85),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2254 48),(R Z7224 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3373⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4888,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),Z6726,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2474 112),(R Z7350 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3594⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5440,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u100 (R u98 Z1848 98) 100),Z6877,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨Z2852,(R (R Z7509 u21 21) u85 85),Z2852,Z2852⟩,Z3842⟩,⟨⟨Z1134,Z5842,Z1134,Z1134⟩,⟨(R u119 Z2009 119),Z7062,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z3137,(R (R (R Z7665 u21 21) u85 85) u123 123),Z3137,Z3137⟩,Z4114⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4538,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1394,(R Z6408 u89 89),Z1394,Z1394⟩,⟨Z2310,(R Z7257 u74 74),Z2310,Z2310⟩,Z3422⟩,⟨⟨Z590,Z5046,Z590,Z590⟩,⟨(R u96 Z1560 96),(R (R Z6767 u21 21) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7404 u105 105),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3663⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z5495,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1874,Z6927,Z1874,Z1874⟩,⟨Z2962,Z7545,Z2962,Z2962⟩,Z3868⟩,⟨⟨(R Z1173 u55 55),Z5872,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2044 48),(R (R Z7112 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3189,(R (R (R Z7687 u21 21) u85 85) u123 123),Z3189,Z3189⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z4334,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨(R u96 Z1229 96),Z6100,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2142,(R Z7170 u123 123),Z2142,Z2142⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7775,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z354,Z4662,Z354,Z354⟩,⟨(R u96 Z1444 96),(R (R (R Z6488 u21 21) u85 85) u123 123),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2359 48),(R Z7309 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3491⟩,⟨⟨(R u79 Z656 79),Z5177,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1634 32),Z6800,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2738,(R Z7441 u89 89),Z2738,Z2738⟩,Z3756⟩,⟨⟨Z999,Z5702,Z999,Z999⟩,⟨(R Z1923 u97 97),(R (R Z6973 u21 21) u85 85),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z3009,Z7597,Z3009,Z3009⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4398,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1312,(R Z6232 u74 74),Z1312,Z1312⟩,⟨Z2208,(R (R Z7200 u74 74) u123 123),Z2208,Z2208⟩,Z3331⟩,⟨⟨Z471,Z4726,Z471,Z471⟩,⟨Z1489,(R Z6636 u105 105),Z1489,Z1489⟩,⟨(R u112 (R u79 Z2431 79) 112),(R (R Z7335 u21 21) u85 85),(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,Z3540⟩,⟨⟨(R u79 Z761 79),Z5414,(R u79 Z761 79),(R u79 Z761 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6826 u21 21) u85 85),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2785 u114 114),(R Z7494 u105 105),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3799⟩,⟨⟨Z1036,Z5749,Z1036,Z1036⟩,⟨(R u98 Z1969 98),(R Z7017 u105 105),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z3103 u123 123),(R (R (R Z7642 u21 21) u85 85) u89 89),(R Z3103 u123 123),(R Z3103 u123 123)⟩,Z4062⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4482,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1360,Z6327,Z1360,Z1360⟩,⟨(R u112 (R u100 Z2273 100) 112),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,Z3382⟩,⟨⟨Z542,Z4909,Z542,Z542⟩,⟨(R u32 Z1531 32),Z6742,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2484 112),Z7365,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5451,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1853 100),(R Z6902 u74 74),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2866,(R (R Z7515 u89 89) u105 105),Z2866,Z2866⟩,Z3852⟩,⟨⟨Z1140,Z5855,Z1140,Z1140⟩,⟨Z2016,Z7073,Z2016,Z2016⟩,⟨Z3152,(R (R (R Z7670 u21 21) u85 85) u105 105),Z3152,Z3152⟩,Z4134⟩⟩,⟨⟨⟨Z304,Z4590,Z304,Z304⟩,⟨(R (R Z1409 u89 89) u123 123),(R (R (R Z6452 u21 21) u85 85) u89 89),(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2315,(R Z7264 u74 74),Z2315,Z2315⟩,Z3430⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z5055,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨(R u32 Z1574 32),Z6773,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2672,Z7414,Z2672,Z2672⟩,Z3672⟩,⟨⟨(R Z958 u51 51),Z5503,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1885,(R Z6935 u89 89),Z1885,Z1885⟩,⟨(R (R Z2971 u50 50) u57 57),Z7552,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3874⟩,⟨⟨Z1191,(R Z5964 u74 74),Z1191,Z1191⟩,⟨(R u112 (R u100 Z2061 100) 112),(R (R Z7117 u21 21) u85 85),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨(R Z3205 u110 110),(R Z7702 u89 89),(R Z3205 u110 110),(R Z3205 u110 110)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z4350,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨(R u96 Z1238 96),(R Z6172 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2162 u34 34),(R (R Z7177 u74 74) u89 89),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7800 u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z377,Z4682,Z377,Z377⟩,⟨(R u96 Z1451 96),(R (R Z6508 u89 89) u105 105),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2363 48),Z7315,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3498⟩,⟨⟨(R u79 Z660 79),Z5191,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u96 Z1644 96),(R Z6807 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2750,Z7458,Z2750,Z2750⟩,Z3761⟩,⟨⟨Z1015,Z5707,Z1015,Z1015⟩,⟨Z1933,(R (R Z6977 u21 21) u85 85),Z1933,Z1933⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7610 u123 123),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4426,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1317,(R (R Z6248 u21 21) u85 85),Z1317,Z1317⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z7206 u74 74),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3339⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4733,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R (R Z1513 u85 85) u89 89),Z6656,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2435 112),(R (R Z7340 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3559⟩,⟨⟨(R u79 Z765 79),Z5431,(R u79 Z765 79),(R u79 Z765 79)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),(R Z6833 u89 89),(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨(R u119 Z2823 119),(R Z7499 u123 123),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3823⟩,⟨⟨Z1040,Z5800,Z1040,Z1040⟩,⟨Z1988,(R (R Z7042 u74 74) u89 89),Z1988,Z1988⟩,⟨Z3109,(R (R Z7655 u21 21) u85 85),Z3109,Z3109⟩,Z4078⟩⟩,⟨⟨⟨Z283,Z4498,Z283,Z283⟩,⟨Z1374,Z6348,Z1374,Z1374⟩,⟨(R u112 Z2280 112),(R (R (R Z7233 u21 21) u74 74) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3394⟩,⟨⟨(R u79 Z551 79),Z4959,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1535 32),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z7378 u105 105),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5459,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 (R u98 Z1858 98) 100),(R Z6909 u74 74),(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨(R u119 Z2872 119),(R (R Z7520 u89 89) u123 123),(R u119 Z2872 119),(R u119 Z2872 119)⟩,Z3858⟩,⟨⟨(R Z1144 u85 85),Z5861,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u119 Z2020 119),(R (R Z7083 u21 21) u85 85),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3156,(R (R Z7675 u21 21) u85 85),Z3156,Z3156⟩,Z4154⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u15 15),Z4605,(R (R Z322 u3 3) u15 15),(R (R Z322 u3 3) u15 15)⟩,⟨Z1413,(R (R Z6463 u21 21) u85 85),Z1413,Z1413⟩,⟨Z2336,(R (R Z7270 u74 74) u123 123),Z2336,Z2336⟩,Z3437⟩,⟨⟨Z618,Z5101,Z618,Z618⟩,⟨(R u32 Z1581 32),(R Z6782 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2681,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2681,Z2681⟩,Z3684⟩,⟨⟨Z967,Z5541,Z967,Z967⟩,⟨Z1892,(R Z6948 u89 89),Z1892,Z1892⟩,⟨Z2982,(R (R (R Z7567 u21 21) u85 85) u89 89),Z2982,Z2982⟩,Z3879⟩,⟨⟨(R Z1195 u85 85),Z6008,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2070 112),(R Z7125 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3210 u110 110),(R Z7711 u89 89),(R Z3210 u110 110),(R Z3210 u110 110)⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u100 Z186 100),Z4361,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u96 Z1245 96),(R (R Z6192 u74 74) u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2192,(R Z7183 u74 74),Z2192,Z2192⟩,⟨Z3320,(R Z7815 u123 123),Z3320,Z3320⟩⟩,⟨⟨Z382,Z4701,Z382,Z382⟩,⟨(R u96 Z1458 96),(R (R Z6528 u89 89) u123 123),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2403 48),Z7324,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3506⟩,⟨⟨Z692,Z5368,Z692,Z692⟩,⟨(R u96 Z1649 96),(R Z6816 u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2762,(R Z7473 u105 105),Z2762,Z2762⟩,Z3765⟩,⟨⟨Z1019,Z5731,Z1019,Z1019⟩,⟨(R u98 Z1951 98),(R Z6984 u89 89),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z3075,(R Z7632 u123 123),Z3075,Z3075⟩,Z4033⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4446,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1348,Z6272,Z1348,Z1348⟩,⟨Z2242,(R (R Z7213 u74 74) u123 123),Z2242,Z2242⟩,Z3355⟩,⟨⟨Z512,Z4811,Z512,Z512⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6684 u123 123),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2459 48),(R Z7345 u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3566⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z5436,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6853,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7504 u21 21) u85 85),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3829⟩,⟨⟨Z1114,Z5814,Z1114,Z1114⟩,⟨(R Z2001 u55 55),(R Z7050 u74 74),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z3127 u57 57),(R (R (R Z7660 u21 21) u85 85) u105 105),(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4098⟩⟩,⟨⟨⟨Z293,Z4518,Z293,Z293⟩,⟨Z1378,Z6384,Z1378,Z1378⟩,⟨(R u112 Z2287 112),(R (R Z7242 u74 74) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3412⟩,⟨⟨Z565,Z4996,Z565,Z565⟩,⟨(R u96 Z1556 96),(R Z6761 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R Z7397 u123 123),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩,Z3645⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5476,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u100 Z1864 100),(R (R Z6920 u21 21) u85 85),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R (R Z2942 u89 89) u105 105) u123 123),Z7533,(R (R (R Z2942 u89 89) u105 105) u123 123),(R (R (R Z2942 u89 89) u105 105) u123 123)⟩,Z3862⟩,⟨⟨Z1148,Z5867,Z1148,Z1148⟩,⟨Z2030,(R (R (R Z7107 u21 21) u85 85) u89 89),Z2030,Z2030⟩,⟨Z3180,(R (R (R Z7680 u21 21) u85 85) u123 123),Z3180,Z3180⟩,Z4174⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4614,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u32 Z1420 32),(R (R Z6469 u21 21) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2343 u105 105) u110 110),(R (R Z7281 u74 74) u123 123),(R (R Z2343 u105 105) u110 110),(R (R Z2343 u105 105) u110 110)⟩,Z3451⟩,⟨⟨(R u79 Z645 79),Z5137,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u96 Z1603 96),Z6790,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R Z2705 u21 21) u55 55),(R (R Z7428 u21 21) u85 85),(R (R Z2705 u21 21) u55 55),(R (R Z2705 u21 21) u55 55)⟩,Z3703⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5597,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1897,(R Z6957 u123 123),Z1897,Z1897⟩,⟨Z2991,(R (R Z7572 u21 21) u85 85),Z2991,Z2991⟩,Z3885⟩,⟨⟨(R u32 Z1209 32),(R Z6035 u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2076 112),(R Z7138 u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3235 u55 55),(R Z7720 u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩,Z4302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4322,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1218 32),(R Z6076 u105 105),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2136,Z7149,Z2136,Z2136⟩,⟨Z3264,Z7770,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z346 79),Z4638,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 Z1431 32),(R (R Z6484 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2350 48),(R (R Z7295 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3458⟩,⟨⟨Z652,Z5164,Z652,Z652⟩,⟨(R u96 (R u79 Z1608 79) 96),(R Z6795 u89 89),(R u96 (R u79 Z1608 79) 96),(R u96 (R u79 Z1608 79) 96)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7435 u89 89),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3733⟩,⟨⟨Z993,Z5679,Z993,Z993⟩,⟨(R Z1919 u97 97),Z6968,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2998 u114 114),(R (R Z7581 u89 89) u105 105),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3989⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4378,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1280 u9 9) u57 57),(R Z6216 u74 74),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2203,(R Z7193 u74 74),Z2203,Z2203⟩,Z3326⟩,⟨⟨(R Z405 u80 80),Z4714,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1479,(R Z6596 u123 123),Z1479,Z1479⟩,⟨(R u112 Z2428 112),Z7331,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3533⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z5407,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R u96 (R Z1658 u80 80) 96),(R (R (R Z6822 u21 21) u85 85) u105 105),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R Z2781 u114 114),(R (R Z7489 u21 21) u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3774⟩,⟨⟨Z1028,Z5744,Z1028,Z1028⟩,⟨(R u98 Z1962 98),Z7010,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R Z3099 u123 123),(R (R (R Z7638 u21 21) u85 85) u89 89),(R Z3099 u123 123),(R Z3099 u123 123)⟩,Z4046⟩⟩,⟨⟨⟨Z262,Z4466,Z262,Z262⟩,⟨(R (R Z1357 u74 74) u89 89),Z6320,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2255 48),(R (R Z7225 u74 74) u123 123),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3375⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u15 15),Z4900,(R (R (R Z538 u3 3) u9 9) u15 15),(R (R (R Z538 u3 3) u9 9) u15 15)⟩,⟨(R u32 Z1522 32),Z6735,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2475 112),(R (R Z7351 u89 89) u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3596⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5441,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u100 Z1850 100),(R Z6883 u123 123),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2853,(R (R (R Z7510 u21 21) u85 85) u123 123),Z2853,Z2853⟩,Z3847⟩,⟨⟨Z1137,Z5849,Z1137,Z1137⟩,⟨(R u119 Z2013 119),Z7063,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z3139,(R (R Z7666 u21 21) u85 85),Z3139,Z3139⟩,Z4118⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4542,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1403,Z6432,Z1403,Z1403⟩,⟨Z2312,(R (R Z7258 u74 74) u105 105),Z2312,Z2312⟩,Z3424⟩,⟨⟨Z591,Z5051,Z591,Z591⟩,⟨(R u96 Z1561 96),(R Z6768 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),(R Z7409 u123 123),(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,Z3665⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z5498,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1875,Z6929,Z1875,Z1875⟩,⟨Z2965,(R Z7546 u105 105),Z2965,Z2965⟩,Z3869⟩,⟨⟨Z1180,Z5930,Z1180,Z1180⟩,⟨(R u48 Z2045 48),(R (R Z7113 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3191,(R Z7697 u89 89),Z3191,Z3191⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨Z141,Z4338,Z141,Z141⟩,⟨(R u96 Z1232 96),(R Z6104 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2143,(R Z7174 u74 74),Z2143,Z2143⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7776 u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z365,Z4666,Z365,Z365⟩,⟨(R u96 Z1445 96),(R (R Z6491 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2360 48),Z7311,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3493⟩,⟨⟨(R u79 Z657 79),Z5182,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1639 32),Z6803,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2743,(R (R Z7442 u89 89) u123 123),Z2743,Z2743⟩,Z3758⟩,⟨⟨Z1001,Z5704,Z1001,Z1001⟩,⟨Z1924,(R (R Z6974 u21 21) u85 85),Z1924,Z1924⟩,⟨Z3018,(R Z7598 u105 105),Z3018,Z3018⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4402,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1314,Z6244,Z1314,Z1314⟩,⟨Z2209,(R Z7201 u74 74),Z2209,Z2209⟩,Z3333⟩,⟨⟨Z472,Z4729,Z472,Z472⟩,⟨(R Z1490 u21 21),(R Z6644 u105 105),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2432 112),(R (R (R Z7336 u21 21) u85 85) u105 105),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3542⟩,⟨⟨(R u79 Z762 79),Z5416,(R u79 Z762 79),(R u79 Z762 79)⟩,⟨(R u100 (R u98 Z1749 98) 100),(R (R (R Z6827 u21 21) u85 85) u123 123),(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨(R Z2786 u114 114),Z7495,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3800⟩,⟨⟨Z1037,Z5750,Z1037,Z1037⟩,⟨(R Z1974 u110 110),(R Z7025 u123 123),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3104,(R (R Z7652 u21 21) u85 85),Z3104,Z3104⟩,Z4066⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4486,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1362,Z6328,Z1362,Z1362⟩,⟨(R u112 Z2274 112),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3384⟩,⟨⟨(R u79 Z544 79),Z4920,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u32 Z1532 32),(R Z6746 u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 (R (R Z2487 u80 80) u110 110) 112),(R Z7368 u123 123),(R u112 (R (R Z2487 u80 80) u110 110) 112),(R u112 (R (R Z2487 u80 80) u110 110) 112)⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5453,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1854 100),(R Z6903 u74 74),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u119 Z2867 119),(R Z7516 u89 89),(R u119 Z2867 119),(R u119 Z2867 119)⟩,Z3854⟩,⟨⟨Z1141,Z5856,Z1141,Z1141⟩,⟨(R u119 Z2017 119),Z7076,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3153,(R (R (R (R Z7671 u21 21) u85 85) u105 105) u123 123),Z3153,Z3153⟩,Z4138⟩⟩,⟨⟨⟨Z310,Z4594,Z310,Z310⟩,⟨(R (R Z1410 u89 89) u123 123),(R (R Z6457 u21 21) u85 85),(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨Z2318,(R (R Z7265 u74 74) u105 105),Z2318,Z2318⟩,Z3433⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z5056,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R u32 Z1576 32),Z6774,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u100 Z2673 100),(R Z7416 u105 105),(R u100 Z2673 100),(R u100 Z2673 100)⟩,Z3675⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5505,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1886,Z6943,Z1886,Z1886⟩,⟨Z2973,(R Z7555 u123 123),Z2973,Z2973⟩,Z3875⟩,⟨⟨(R u119 Z1192 119),(R (R Z5981 u21 21) u85 85),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2064 112),(R Z7119 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3206,(R (R Z7703 u89 89) u123 123),Z3206,Z3206⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u36 36),Z4353,(R (R (R Z165 u2 2) u3 3) u36 36),(R (R (R Z165 u2 2) u3 3) u36 36)⟩,⟨(R u96 Z1241 96),(R Z6180 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u98 Z2176 98),(R Z7179 u74 74),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7801 u105 105) u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z378,Z4686,Z378,Z378⟩,⟨(R u96 Z1452 96),(R Z6512 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2364 48),(R Z7318 u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3500⟩,⟨⟨Z669,Z5192,Z669,Z669⟩,⟨(R u96 Z1645 96),Z6809,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2754,(R Z7459 u123 123),Z2754,Z2754⟩,Z3762⟩,⟨⟨Z1016,Z5720,Z1016,Z1016⟩,⟨Z1934,(R (R Z6979 u21 21) u85 85),Z1934,Z1934⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7616 u105 105) u123 123),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4434,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1324,(R Z6252 u89 89),Z1324,Z1324⟩,⟨(R Z2237 u105 105),(R (R Z7208 u74 74) u105 105),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3341⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4767,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z6664,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 (R u79 Z2436 79) 112),(R (R (R Z7341 u21 21) u85 85) u123 123),(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,Z3560⟩,⟨⟨(R u79 Z766 79),Z5432,(R u79 Z766 79),(R u79 Z766 79)⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),(R Z6836 u89 89),(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨(R u119 Z2833 119),Z7500,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3826⟩,⟨⟨Z1041,Z5809,Z1041,Z1041⟩,⟨Z1990,(R Z7044 u74 74),Z1990,Z1990⟩,⟨Z3115,(R (R Z7657 u21 21) u85 85),Z3115,Z3115⟩,Z4086⟩⟩,⟨⟨⟨Z287,Z4502,Z287,Z287⟩,⟨Z1375,(R (R Z6353 u21 21) u85 85),Z1375,Z1375⟩,⟨(R u112 Z2281 112),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3395⟩,⟨⟨Z554,Z4962,Z554,Z554⟩,⟨(R u96 Z1546 96),(R (R Z6753 u74 74) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2515 113),(R Z7386 u123 123),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3620⟩,⟨⟨Z883,Z5460,Z883,Z883⟩,⟨(R u100 (R u98 Z1859 98) 100),(R Z6914 u74 74),(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨(R u119 Z2873 119),(R Z7521 u89 89),(R u119 Z2873 119),(R u119 Z2873 119)⟩,Z3859⟩,⟨⟨(R Z1145 u85 85),Z5862,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u119 Z2022 119),(R Z7084 u89 89),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3157,(R (R (R Z7676 u21 21) u85 85) u123 123),Z3157,Z3157⟩,Z4162⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4606,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1414 32),(R (R Z6464 u21 21) u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2337,(R (R Z7272 u74 74) u105 105),Z2337,Z2337⟩,Z3445⟩,⟨⟨Z628,Z5114,Z628,Z628⟩,⟨(R u96 Z1599 96),Z6784,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u49 Z2686 49),(R (R Z7425 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3697⟩,⟨⟨(R Z984 u115 115),Z5580,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1893,Z6953,Z1893,Z1893⟩,⟨Z2984,(R (R Z7569 u21 21) u85 85),Z2984,Z2984⟩,Z3880⟩,⟨⟨Z1201,Z6012,Z1201,Z1201⟩,⟨(R u112 Z2071 112),(R (R Z7126 u89 89) u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3211,(R (R Z7713 u89 89) u105 105),Z3211,Z3211⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z4362,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u96 Z1247 96),(R Z6200 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2193,(R Z7185 u74 74),Z2193,Z2193⟩,⟨Z3321,(R (R Z7830 u105 105) u123 123),Z3321,Z3321⟩⟩,⟨⟨Z389,Z4702,Z389,Z389⟩,⟨Z1463,Z6572,Z1463,Z1463⟩,⟨(R u48 Z2404 48),(R Z7325 u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3512⟩,⟨⟨Z694,Z5371,Z694,Z694⟩,⟨(R u96 Z1651 96),Z6817,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2774,(R Z7477 u123 123),Z2774,Z2774⟩,Z3767⟩,⟨⟨Z1021,Z5738,Z1021,Z1021⟩,⟨Z1953,(R Z6987 u89 89),Z1953,Z1953⟩,⟨Z3077,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3077,Z3077⟩,Z4034⟩⟩,⟨⟨⟨Z247,Z4450,Z247,Z247⟩,⟨Z1351,Z6276,Z1351,Z1351⟩,⟨(R u48 Z2243 48),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3357⟩,⟨⟨Z522,Z4812,Z522,Z522⟩,⟨(R (R Z1518 u85 85) u89 89),Z6688,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2460 48),(R (R Z7346 u89 89) u105 105),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3572⟩,⟨⟨(R (R u79 Z773 79) u80 80),Z5437,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,⟨(R u100 (R u98 Z1845 98) 100),(R Z6856 u105 105),(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R (R Z7505 u21 21) u85 85) u105 105),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3830⟩,⟨⟨(R Z1119 u21 21),Z5815,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2004,(R (R Z7051 u74 74) u123 123),Z2004,Z2004⟩,⟨Z3132,(R (R Z7661 u21 21) u85 85),Z3132,Z3132⟩,Z4102⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4522,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1379,Z6392,Z1379,Z1379⟩,⟨Z2295,(R (R Z7243 u74 74) u89 89),Z2295,Z2295⟩,Z3413⟩,⟨⟨Z567,Z5001,Z567,Z567⟩,⟨(R u96 Z1557 96),(R (R Z6762 u74 74) u123 123),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2628,(R (R Z7399 u21 21) u85 85),Z2628,Z2628⟩,Z3647⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5478,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u100 Z1869 100),(R Z6921 u89 89),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2946,(R Z7537 u123 123),Z2946,Z2946⟩,Z3863⟩,⟨⟨Z1154,Z5868,Z1154,Z1154⟩,⟨(R u48 Z2032 48),(R (R Z7109 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3181,(R (R Z7681 u21 21) u85 85),Z3181,Z3181⟩,Z4178⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4618,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 Z1424 32),(R (R Z6471 u21 21) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2344 u105 105) u110 110),(R Z7284 u74 74),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,Z3452⟩,⟨⟨(R u79 Z647 79),Z5143,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 (R u79 Z1604 79) 96),(R Z6791 u123 123),(R u96 (R u79 Z1604 79) 96),(R u96 (R u79 Z1604 79) 96)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R Z7429 u21 21) u85 85),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3704⟩,⟨⟨Z989,Z5624,Z989,Z989⟩,⟨Z1899,(R (R Z6959 u21 21) u85 85),Z1899,Z1899⟩,⟨(R Z2993 u114 114),(R (R Z7573 u21 21) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3886⟩,⟨⟨(R u32 Z1210 32),(R Z6036 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2084,Z7139,Z2084,Z2084⟩,⟨(R Z3236 u55 55),(R (R Z7721 u89 89) u123 123),(R Z3236 u55 55),(R Z3236 u55 55)⟩,Z4306⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29545 ok29545)
