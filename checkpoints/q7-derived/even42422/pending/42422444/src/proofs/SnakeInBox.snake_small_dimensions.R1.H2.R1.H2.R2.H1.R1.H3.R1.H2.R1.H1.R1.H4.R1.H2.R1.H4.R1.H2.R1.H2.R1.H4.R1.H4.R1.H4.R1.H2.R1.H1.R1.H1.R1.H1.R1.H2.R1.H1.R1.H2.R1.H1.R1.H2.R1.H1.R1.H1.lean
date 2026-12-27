import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s14109 : Store4 := (node (node (node (node (node (lf 548875) (lf 104466222612656) (lf 1121531563521802424) (lf 115462009143366)) (node (lf 14161240211) (lf 114363102445710) (lf 3309863) (lf 14161240211)) (node (lf 57727112241189) (lf 16711885015) (lf 3252619) (lf 57727112241189)) (node (lf 7852171301) (lf 16577798375) (lf 135249326424076) (lf 7852171301))) (node (node (lf 84122371432581) (lf 7822338331541218279556) (lf 2089087) (lf 1998964)) (node (lf 12416393353) (lf 1728595) (lf 3350935) (lf 12416393353)) (node (lf 128105521160329) (lf 1126021967399051418) (lf 810731500307120152) (lf 128105521160329)) (node (lf 8120639543) (lf 136904835670185) (lf 137448483930126) (lf 8120639543))) (node (node (lf 42334217805837) (lf 44535120453701) (lf 3449251) (lf 42334217805837)) (node (lf 120958896808090) (lf 134704738771155) (lf 3195219) (lf 120958896808090)) (node (lf 846773498580074636) (lf 6376087639) (lf 9371900851529957670964) (lf 846773498580074636)) (node (lf 11585104751533025091610) (lf 16846332147) (lf 91270471270436) (lf 11585104751533025091610))) (node (node (lf 113260302041231) (lf 7969930299079227113608) (lf 3490073) (lf 113260302041231)) (node (lf 1026919682362613892) (lf 14564384979) (lf 3195235) (lf 1026919682362613892)) (node (lf 11879686313) (lf 122060556402896) (lf 137448081276936) (lf 11879686313)) (node (lf 12684992669) (lf 1684412239320891446) (lf 1359910) (lf 12684992669)))) (node (node (node (lf 13020315780) (lf 680003) (lf 68727732002907) (lf 137452242026566)) (node (lf 151738242203676) (lf 5436465169) (lf 3391789) (lf 151738242203676)) (node (lf 89464347826477860678565896) (lf 14564368537) (lf 3449251) (lf 89464347826477860678565896)) (node (lf 134153036538020) (lf 16577781927) (lf 9224110705267177717774) (lf 134153036538020))) (node (node (lf 110512261243017) (lf 1630279) (lf 140204511576254) (lf 137455329034356)) (node (lf 50029725442059) (lf 8929206034056162730178) (lf 3547567) (lf 50029725442059)) (node (lf 12550791341) (lf 6241869853) (lf 1080956277062393896) (lf 12550791341)) (node (lf 12416639157) (lf 9150634525732254580904) (lf 90170288537626) (lf 12416639157))) (node (node (lf 95118293049477) (lf 57729259986953) (lf 3211529) (lf 95118293049477)) (node (lf 12819095707) (lf 134705007206597) (lf 3342675) (lf 12819095707)) (node (lf 11879702695) (lf 14967038159) (lf 90169080578056) (lf 11879702695)) (node (lf 16845889723) (lf 16846315731) (lf 115459727441956) (lf 16845889723))) (node (node (lf 1187857) (lf 120960239378628) (lf 3293467) (lf 1187857)) (node (lf 161631296618535) (lf 135804116164807) (lf 3342691) (lf 161631296618535)) (node (lf 16174686377) (lf 1990885) (lf 91268860657676) (lf 16174686377)) (node (lf 12819325103) (lf 9372063017957968363702) (lf 9224416963235979001894) (lf 12819325103)))) (node (node (node (lf 11074117765) (lf 1613893) (lf 13946306040904549089338) (lf 1720402)) (node (lf 14429708435) (lf 16174948559) (lf 3277107) (lf 14429708435)) (node (lf 128104447402149) (lf 67626072694811) (lf 3219847) (lf 128104447402149)) (node (lf 7986405415) (lf 66528037642281) (lf 108861181181966) (lf 7986405415))) (node (node (lf 900812294652502148) (lf 118211393167559) (lf 3219847) (lf 137453047332946)) (node (lf 10404369013426366930954) (lf 8929206034056095482002) (lf 3293509) (lf 10404369013426366930954)) (node (lf 1523886) (lf 14832853197) (lf 927848737702264884) (lf 1523886)) (node (lf 12416622761) (lf 8523751531) (lf 107762474844186) (lf 12416622761))) (node (node (lf 918828892453707908) (lf 128106595147973) (lf 3211535) (lf 918828892453707908)) (node (lf 1351717) (lf 1098999269854716100) (lf 3391835) (lf 1351717)) (node (lf 12819226767) (lf 17114587295) (lf 108860778528776) (lf 12819226767)) (node (lf 8389107771) (lf 9298276040563618513108) (lf 135250937036836) (lf 8389107771))) (node (node (lf 79724190736521) (lf 5436465223) (lf 3195173) (lf 79724190736521)) (node (lf 100067236446375) (lf 14967038151) (lf 3342697) (lf 100067236446375)) (node (lf 20535754804) (lf 133056343867586) (lf 108861046964236) (lf 20535754804)) (node (lf 12819226783) (lf 9372058511608756486326) (lf 127556503011396) (lf 12819226783)))) (node (node (node (lf 1122313) (lf 117111747322053) (lf 1711436586065559612) (lf 1900648)) (node (lf 117659959279768) (lf 14027432081) (lf 3522871) (lf 117659959279768)) (node (lf 97318121808009) (lf 138003676356819) (lf 3441021) (lf 97318121808009)) (node (lf 16577388711) (lf 1621361844068098088) (lf 127552879132686) (lf 16577388711))) (node (node (lf 1812062219) (lf 1035941177416278210) (lf 3293443) (lf 1812062219)) (node (lf 981886983952621714) (lf 7852433491) (lf 3260743) (lf 981886983952621714)) (node (lf 11879686285) (lf 16980353237) (lf 1117024657037197379) (lf 11879686285)) (node (lf 16711622825) (lf 16175136944) (lf 115459056353306) (lf 16711622825))) (node (node (lf 113810124972175) (lf 119310502125705) (lf 3277077) (lf 113810124972175)) (node (lf 95119098552453) (lf 65426781003847) (lf 3440993) (lf 95119098552453)) (node (lf 11879702701) (lf 1827025) (lf 134149546344456) (lf 11879702701)) (node (lf 12685107357) (lf 2023543) (lf 107763280150566) (lf 12685107357))) (node (node (lf 936845489248256136) (lf 114912858267791) (lf 3162407) (lf 936845489248256136)) (node (lf 1384489) (lf 8120901705) (lf 3277173) (lf 1384489)) (node (lf 4094074917) (lf 16443547845) (lf 134149814779916) (lf 4094074917)) (node (lf 1564857) (lf 13872496543862660726840) (lf 137452107808836) (lf 1564857))))) (node (node (node (node (lf 17314627594) (lf 1597507) (lf 1121531562716496056) (lf 127556637229126)) (node (lf 5704491033) (lf 122059751022734) (lf 3326247) (lf 5704491033)) (node (lf 57727112241161) (lf 14564384921) (lf 3277175) (lf 57727112241161)) (node (lf 134702591025317) (lf 15638257863) (lf 137448349712396) (lf 134702591025317))) (node (node (lf 110511187370117) (lf 8412634141899923931268) (lf 8523833463) (lf 2015350)) (node (lf 14563877001) (lf 1522263958689046594) (lf 3375425) (lf 14563877001)) (node (lf 8560081976655523119240) (lf 6241869909) (lf 783712101566103580) (lf 8560081976655523119240)) (node (lf 8120639541) (lf 9150666052579048063176) (lf 115458251046926) (lf 8120639541))) (node (node (lf 9887652997286160605194) (lf 57729259987013) (lf 3514795) (lf 9887652997286160605194)) (node (lf 120958896808076) (lf 121510330785989) (lf 3227987) (lf 120958896808076)) (node (lf 1433647) (lf 14967070935) (lf 76974940848136) (lf 1433647)) (node (lf 12685107355) (lf 16443662547) (lf 9002758795676143108132) (lf 12685107355))) (node (node (lf 113261375783055) (lf 8560262142083443769480) (lf 3162395) (lf 113261375783055)) (node (lf 1026919682631049348) (lf 14564384967) (lf 3228003) (lf 1026919682631049348)) (node (lf 11879686289) (lf 876611) (lf 78074720927756) (lf 11879686289)) (node (lf 16980091053) (lf 1684415537855774774) (lf 134151559610406) (lf 16980091053)))) (node (node (node (lf 9463472261) (lf 1614019) (lf 68727731871803) (lf 115462009143366)) (node (lf 14429659283) (lf 5436448841) (lf 3440941) (lf 14429659283)) (node (lf 97318121824421) (lf 16711885001) (lf 3506553) (lf 97318121824421)) (node (lf 1499191) (lf 15503777959) (lf 91268994875406) (lf 1499191))) (node (node (lf 756688309946753156) (lf 1468216364308684866) (lf 140204243140798) (lf 137455463252086)) (node (lf 50031738724379) (lf 8043744303020015894674) (lf 3178821) (lf 50031738724379)) (node (lf 12483674284) (lf 6241820749) (lf 1116985074618228776) (lf 12483674284)) (node (lf 12416639145) (lf 9150666052579047833768) (lf 90170288537626) (lf 12416639145))) (node (node (lf 112710479093893) (lf 57729259970569) (lf 3293449) (lf 112710479093893)) (node (lf 12819095695) (lf 1098999269854716114) (lf 3359063) (lf 12819095695)) (node (lf 11879702671) (lf 17114587351) (lf 91268592222216) (lf 11879702671)) (node (lf 16845856923) (lf 2007157) (lf 127554355527716) (lf 16845856923))) (node (node (lf 9346855575561) (lf 990906280989720716) (lf 3375389) (lf 9346855575561)) (node (lf 161631833489447) (lf 14430134471) (lf 3178857) (lf 161631833489447)) (node (lf 16174686353) (lf 1876163) (lf 91268860657676) (lf 16174686353)) (node (lf 12819325087) (lf 9372063017957968232630) (lf 137450094542886) (lf 12819325087)))) (node (node (node (lf 13221601413) (lf 1459208065542299714) (lf 1144052860663513306) (lf 134154512400466)) (node (lf 14429905055) (lf 14027448465) (lf 3309875) (lf 14429905055)) (node (lf 101716168335497) (lf 12765696389844770185242) (lf 3244411) (lf 101716168335497)) (node (lf 11437512784544570728486) (lf 62129453998121) (lf 108861181181966) (lf 11437512784544570728486))) (node (node (lf 900812294652559497) (lf 127007486189767) (lf 3227907) (lf 134155988795496)) (node (lf 120409073901723) (lf 1744981) (lf 3342661) (lf 120409073901723)) (node (lf 1417261) (lf 16980353243) (lf 954862082686738484) (lf 1417261)) (node (lf 12416622745) (lf 7583948847) (lf 108861986488346) (lf 12416622745))) (node (node (lf 43431850270731) (lf 110514274869385) (lf 3244303) (lf 43431850270731)) (node (lf 160531650773029) (lf 1761367) (lf 3318163) (lf 160531650773029)) (node (lf 105015105872015) (lf 1585318752055656528) (lf 115457848393736) (lf 105015105872015)) (node (lf 8389107741) (lf 9298276040563618513076) (lf 137449960325156) (lf 8389107741))) (node (node (lf 114908697059465) (lf 6375989319) (lf 3260709) (lf 114908697059465)) (node (lf 126455515512999) (lf 16577650887) (lf 3244399) (lf 126455515512999)) (node (lf 20535787572) (lf 16443580645) (lf 115458116829196) (lf 20535787572)) (node (lf 17114325167) (lf 2039929) (lf 1605700) (lf 17114325167)))) (node (node (node (lf 40134926082057) (lf 112713432342661) (lf 139105067245757) (lf 134155988795496)) (node (lf 117659959279762) (lf 16174948553) (lf 3359035) (lf 117659959279762)) (node (lf 101716168319113) (lf 122610245066907) (lf 3506557) (lf 101716168319113)) (node (lf 1107989974287311014) (lf 1621357445551554600) (lf 1163278) (lf 1107989974287311014))) (node (node (lf 1155085) (lf 1035945575462789314) (lf 3318163) (lf 1155085)) (node (lf 1286173) (lf 5973385285) (lf 3293511) (lf 1286173)) (node (lf 12684992677) (lf 14832803997) (lf 1144050653250650179) (lf 12684992677)) (node (lf 1531963) (lf 16174940336) (lf 127553684439066) (lf 1531963))) (node (node (lf 113811198713999) (lf 128106595147913) (lf 3293461) (lf 113811198713999)) (node (lf 125906229502117) (lf 12618104422856315822162) (lf 3490145) (lf 125906229502117)) (node (lf 11879702697) (lf 1810649) (lf 135249057988616) (lf 11879702697)) (node (lf 16980091067) (lf 66528440148023) (lf 108862791794726) (lf 16980091067))) (node (node (lf 936845489248239752) (lf 122609439662223) (lf 3211559) (lf 936845489248239752)) (node (lf 26940786663461) (lf 8120901657) (lf 3309941) (lf 26940786663461)) (node (lf 434213) (lf 16443547813) (lf 135249326424076) (lf 434213)) (node (lf 1564849) (lf 13872496542763149099064) (lf 115461874925636) (lf 1564849))))) (node (node (node (node (lf 1204357) (lf 565315) (lf 2056315) (lf 1622086)) (node (lf 5704687645) (lf 122059683840142) (lf 3424553) (lf 5704687645)) (node (lf 57727112224777) (lf 14564368585) (lf 3309943) (lf 57727112224777)) (node (lf 134702859460773) (lf 15638257831) (lf 84671925010446) (lf 134702859460773))) (node (node (lf 110512261111941) (lf 8412670170696942895236) (lf 140204310257855) (lf 2048122)) (node (lf 118759605084296) (lf 1522266157712302146) (lf 3408193) (lf 118759605084296)) (node (lf 8560118005452542083208) (lf 6241869901) (lf 810733699330375708) (lf 8560118005452542083208)) (node (lf 8120639529) (lf 9150666052579048063144) (lf 127552879132686) (lf 8120639529))) (node (node (lf 9887797121270329483274) (lf 40136939708425) (lf 3547567) (lf 9887797121270329483274)) (node (lf 1302559) (lf 134704470319301) (lf 3277139) (lf 1302559)) (node (lf 3288719399) (lf 14967070927) (lf 78074452492296) (lf 3288719399)) (node (lf 16845873339) (lf 16846348531) (lf 9224119724561060380708) (lf 16845873339))) (node (node (lf 927837191354318991) (lf 8560262142083443753096) (lf 3244315) (lf 927837191354318991)) (node (lf 1368103) (lf 122609976631495) (lf 3260771) (lf 1368103)) (node (lf 16174686381) (lf 23757406274) (lf 84671790792716) (lf 16174686381)) (node (lf 4228341815) (lf 136905775308983) (lf 135251071254566) (lf 4228341815)))) (node (node (node (lf 11074084997) (lf 1630403) (lf 69827243630683) (lf 137452242026566)) (node (lf 14429905049) (lf 14027448525) (lf 3162419) (lf 14429905049)) (node (lf 101716168335525) (lf 14564270233) (lf 3539321) (lf 101716168335525)) (node (lf 4228309031) (lf 1908841) (lf 107761669537806) (lf 4228309031))) (node (node (lf 900803498022609028) (lf 1468220762355195970) (lf 3162371) (lf 127557442535506)) (node (lf 50031738707979) (lf 8929188018558074372242) (lf 3195205) (lf 50031738707979)) (node (lf 1425580) (lf 8389369885) (lf 810743594935025710) (lf 1425580)) (node (lf 12416639129) (lf 9150666052578913616040) (lf 9224110711864247484442) (lf 12416639129))) (node (node (lf 774704907479523460) (lf 114912455614661) (lf 3178765) (lf 774704907479523460)) (node (lf 14966579343) (lf 1098997070630109380) (lf 3424599) (lf 14966579343)) (node (lf 12819226791) (lf 17114587343) (lf 9224119709167897591816) (lf 12819226791)) (node (lf 1126004373065261210) (lf 1675405039931916340) (lf 1343524) (lf 1126004373065261210))) (node (node (lf 26939175854089) (lf 120960239378572) (lf 3490077) (lf 26939175854089)) (node (lf 161631833538599) (lf 16577650899) (lf 3211625) (lf 161631833538599)) (node (lf 3959873589) (lf 1990887) (lf 107761535320076) (lf 3959873589)) (node (lf 12819292335) (lf 9150697582724241866934) (lf 108864805060676) (lf 12819292335)))) (node (node (node (lf 13221798021) (lf 1459212463588810818) (lf 1144052860663513274) (lf 135254024044626)) (node (lf 117658348617874) (lf 14027432137) (lf 3326259) (lf 117658348617874)) (node (lf 128105521160359) (lf 138003542139091) (lf 3309947) (lf 128105521160359)) (node (lf 12416639143) (lf 66527500509225) (lf 9076689875064563744782) (lf 12416639143))) (node (node (lf 1006739467) (lf 8486466157489772093634) (lf 3252619) (lf 1006739467)) (node (lf 837756402579759250) (lf 64327135158341) (lf 3162439) (lf 837756402579759250)) (node (lf 1351112876781576204) (lf 14832853149) (lf 1080973869248479299) (lf 1351112876781576204)) (node (lf 16711622837) (lf 1648386739964330030) (lf 108861986488346) (lf 16711622837))) (node (node (lf 9961593105863934074890) (lf 114912455614601) (lf 3293455) (lf 9961593105863934074890)) (node (lf 160532187643941) (lf 48934106587207) (lf 3375457) (lf 160532187643941)) (node (lf 855780697969049742) (lf 1827037) (lf 127552476479496) (lf 855780697969049742)) (node (lf 12685107381) (lf 9150688575524852891828) (lf 134151425392676) (lf 12685107381))) (node (node (lf 114908697043081) (lf 52232104501263) (lf 3309861) (lf 114908697043081)) (node (lf 126456052383911) (lf 5973401673) (lf 3285391) (lf 126456052383911)) (node (lf 20535787574) (lf 15638241477) (lf 127552744914956) (lf 20535787574)) (node (lf 17114325151) (lf 66528440393833) (lf 134153572876356) (lf 17114325151)))) (node (node (node (lf 1188989886728896521) (lf 117111747289221) (lf 139104999932092) (lf 135255500439656)) (node (lf 1253401) (lf 14027399313) (lf 3506491) (lf 1253401)) (node (lf 128105521160357) (lf 138003407855771) (lf 3539325) (lf 128105521160357)) (node (lf 1515577) (lf 1621361843598065704) (lf 134149948997646) (lf 1515577))) (node (node (lf 42332338626571) (lf 1035945575865442498) (lf 3326211) (lf 42332338626571)) (node (lf 1946378253) (lf 7852433477) (lf 3342663) (lf 1946378253)) (node (lf 11611185293) (lf 16980353229) (lf 7822230214356251344912) (lf 11611185293)) (node (lf 8254890043) (lf 132506722107568) (lf 134150754304026) (lf 8254890043))) (node (node (lf 113811198828687) (lf 128107132035269) (lf 3326229) (lf 113811198828687)) (node (lf 1026919682631073957) (lf 12618104422856315822150) (lf 3514795) (lf 1026919682631073957)) (node (lf 11879702673) (lf 1810641) (lf 137448081276936) (lf 11879702673)) (node (lf 12685058221) (lf 1684415537923154006) (lf 115459861659686) (lf 12685058221))) (node (node (lf 1269907) (lf 122059751022790) (lf 3227943) (lf 1269907)) (node (lf 31338833174565) (lf 14564384981) (lf 3342709) (lf 31338833174565)) (node (lf 7852171301) (lf 15369543845) (lf 137448349712396) (lf 7852171301)) (node (lf 1548473) (lf 136905775554793) (lf 127556503011396) (lf 1548473))))) (node (node (node (node (lf 1597587) (lf 581699) (lf 69827377979451) (lf 135253218738246)) (node (lf 151738242203672) (lf 5436465225) (lf 3522857) (lf 151738242203672)) (node (lf 89464347826477860678582280) (lf 16711885013) (lf 3424633) (lf 89464347826477860678582280)) (node (lf 134152768102564) (lf 16577781959) (lf 90169483231246) (lf 134152768102564))) (node (node (lf 110511187435657) (lf 8412670172895966150788) (lf 140204511772894) (lf 135256305746036)) (node (lf 1269787) (lf 1522266157846519874) (lf 3440961) (lf 1269787)) (node (lf 8560118009301034123400) (lf 8389369947) (lf 900812289283219496) (lf 8560118009301034123400)) (node (lf 8120639513) (lf 8855486620552901755048) (lf 137448483930126) (lf 8120639513))) (node (node (lf 86321394720901) (lf 57729796874311) (lf 3178761) (lf 86321394720901)) (node (lf 10671579279) (lf 134704738771141) (lf 3293523) (lf 10671579279)) (node (lf 3154436111) (lf 14967070879) (lf 84671522357256) (lf 3154436111)) (node (lf 12819325083) (lf 16577880275) (lf 107763145932836) (lf 12819325083))) (node (node (lf 113261375897743) (lf 1679437) (lf 3277083) (lf 113261375897743)) (node (lf 1324087980348211239) (lf 14967038163) (lf 3309923) (lf 1324087980348211239)) (node (lf 11879653521) (lf 1892581) (lf 90169349013516) (lf 11879653521)) (node (lf 12819325111) (lf 9372063017957968363734) (lf 137450094542886) (lf 12819325111)))) (node (node (node (lf 13221568645) (lf 1728707) (lf 69827243499579) (lf 127557442535506)) (node (lf 12282224787) (lf 14027448521) (lf 3195187) (lf 12282224787)) (node (lf 92919941079177) (lf 1794139) (lf 3187075) (lf 92919941079177)) (node (lf 7986470967) (lf 66528037642313) (lf 107761669537806) (lf 7986470967))) (node (node (lf 900812294115631236) (lf 1468220762757849154) (lf 3195139) (lf 134154512400466)) (node (lf 10404224882845128286218) (lf 8929206032956583854226) (lf 3260741) (lf 10404224882845128286218)) (node (lf 1523884) (lf 14832853205) (lf 954858784151855150) (lf 1523884)) (node (lf 16711622839) (lf 1007723) (lf 107762474844186) (lf 16711622839))) (node (node (lf 918828891648401540) (lf 119310502125765) (lf 3244301) (lf 918828891648401540)) (node (lf 999903581552459918) (lf 1098999269653364932) (lf 3359067) (lf 999903581552459918)) (node (lf 11745419407) (lf 14966972575) (lf 107761266884616) (lf 11745419407)) (node (lf 4094124077) (lf 1675407238955171892) (lf 134151425392676) (lf 4094124077))) (node (node (lf 26939175837705) (lf 1695823) (lf 3178789) (lf 26939175837705)) (node (lf 127005875364007) (lf 135804653068487) (lf 3309929) (lf 127005875364007)) (node (lf 168229171806260) (lf 1892547) (lf 108861046964236) (lf 168229171806260)) (node (lf 12819292319) (lf 9372063017957162926262) (lf 115461874925636) (lf 12819292319)))) (node (node (node (lf 882795696314450053) (lf 1459212463857246274) (lf 1144052310303523002) (lf 137453047332946)) (node (lf 117659959230610) (lf 16174948557) (lf 3359031) (lf 117659959230610)) (node (lf 128104447402121) (lf 121510733439131) (lf 3416479) (lf 128104447402121)) (node (lf 12819292327) (lf 1621361844068098120) (lf 115458251046926) (lf 12819292327))) (node (node (lf 1812045835) (lf 963883583378350274) (lf 3260675) (lf 1812045835)) (node (lf 981886983818403986) (lf 5704933445) (lf 3211591) (lf 981886983818403986)) (node (lf 11879686309) (lf 14832804045) (lf 1117002666804314179) (lf 11879686309)) (node (lf 12416524441) (lf 16175136976) (lf 1261594) (lf 12416524441))) (node (node (lf 9961593105864873598986) (lf 128107668906183) (lf 3178773) (lf 9961593105864873598986)) (node (lf 160532187676709) (lf 52232641470535) (lf 3408225) (lf 160532187676709)) (node (lf 3288703017) (lf 1827033) (lf 1114120) (lf 3288703017)) (node (lf 12685107373) (lf 9298262528114529304756) (lf 137449960325156) (lf 12685107373))) (node (node (lf 936845489248256140) (lf 5302181903) (lf 3326245) (lf 936845489248256140)) (node (lf 126456052433063) (lf 5973385289) (lf 3178869) (lf 126456052433063)) (node (lf 1482805) (lf 15638241445) (lf 1146892) (lf 1482805)) (node (lf 1441185969646010416) (lf 13872496543863466033208) (lf 135253084520516) (lf 1441185969646010416)))) (node (node (node (lf 1188989886728962057) (lf 8412670172896167502018) (lf 139104597278908) (lf 137454523727976)) (node (lf 1261056277933662216) (lf 16174948497) (lf 3522875) (lf 1261056277933662216)) (node (lf 128104447385737) (lf 999920078253867162) (lf 3383707) (lf 128104447385737)) (node (lf 3825655849) (lf 132506789159081) (lf 135249460641806) (lf 3825655849))) (node (node (lf 42333143932939) (lf 1646665) (lf 3350935) (lf 42333143932939)) (node (lf 10478164998020038606860) (lf 119311307530437) (lf 3162451) (lf 10478164998020038606860)) (node (lf 12684992653) (lf 14832738461) (lf 8855392017465150701620) (lf 12684992653)) (node (lf 8254873627) (lf 16577896691) (lf 135250265948186) (lf 8254873627))) (node (node (lf 95668115996815) (lf 128106595131529) (lf 3424537) (lf 95668115996815)) (node (lf 1026915284316102788) (lf 119311441748167) (lf 3162467) (lf 1026915284316102788)) (node (lf 16174686383) (lf 1777873) (lf 115457848393736) (lf 16174686383)) (node (lf 16980091061) (lf 1684415537923153974) (lf 127554489745446) (lf 16980091061))) (node (node (lf 1728659) (lf 999913480378695822) (lf 3260711) (lf 1728659)) (node (lf 22542605918217) (lf 14564384969) (lf 3211639) (lf 22542605918217)) (node (lf 958517) (lf 1099005867796758692) (lf 115458116829196) (lf 958517)) (node (lf 1515697) (lf 1121531563521933528) (lf 134153572876356) (lf 1515697))))))
set_option maxRecDepth 524288 in
private def p14109 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc74040870a8d13083c344473183ba05641004401882e1054199840081cf0644073472f856a0f3a396c19102e11cae0b283ba8e5305dc0704707832203ac07c870701c11c961c287248e4f0b641164725822203ca391c1b1024d047608e8183830618f2390c2a30e3f08fc169823a883f0d9c11c42b184be0ac2209c2eb0d1608ec147823b0e16095c38a41db882e104c0ed841e8803077c20f41af835e100233bc2af0552001416986768e3b050c076471b820603aa38cc379058a089a38bc70d055d1c5618a831906c11c4e32886f48e230b14387c2ad0e1b0014113470b879207da384c385022a065407a470782ee05c2382c29107751c0e15c82a28e030f0437fc37306e11bf6007802e8df7003c12984da8df3093411c46f78706094411c46f581fe034a158c00f05611bce14682228de30e0c3784503861e1af2269c50309a51bc6128823a8ddf137c11646ed86021002375c17d02e11ba611f82b309b51b6611f86d909b51b9e121822c8dcb092411646e3831603e407a46e187ea0f3227bc4f706c91b7e1118227047e0acc11684b7896e0a8a36ec49302e11b6e063805e8db30acc15146d78306043431e46b582fe05c227ac37d09e919ee14c80788cef136c11f822c8ca709141164639820a034a31bc4c708e9113e0bd8516808b01ac324844f0089147e0be851782e2144632980d68a1f082c004450984160f0431c450786fa0054113450187ea0ae41e644f98412000a27bc4c7054513d600a80e289e70f0433b44ed841a1a62269c3e3054e10841878416895305b406b44a1841e141a10bc205042d0856102821484270814109422d840e08b224fc4a9093d000e2508002892b128424a445d8942117222dc4d308b5112e269844a899b142426644d18a2e1342267c51f099d13ae27a84f888cf13d4233445989ea1162227c501089d139e28884ec8893144422444d98a1e13da26bc50f09d50d96273836486a713641a944d589ae0d4a21ec4d506a5000e21e80028547082415142a784120a9a253c20b0cc108be103822e890b012435a4225802a0892130c30504c10ac6105867a8447082c111422184160882113c20b044d0ab610782ac8557083c15542a9841e0aa210fc20b043d08ee106823a846f083411b4239841a08e2157c20f055d07de10782b0820f041c0fb84a70a121212251c4a303ed0a161b2863709e50a06142835905011aee1d786ba8dab050c09846d3822e03d2368c63b08e11b3e0dd86cd826604ba365c14f00cd1b260a780f68c83072c0984435875e108c21a422b8c8208aa22ac4d308a91b1e169809a8d8b0fd41f0450389ea140a346c207045511be1b2868d08dd1b0e00a80de8d83140427945138c6a12b2208c423082110d620884350a2510c60a184308d7f01f4063809a8d7b01f406380b88c87081c32146bb88460ed235cc0c700cd13a627483648d6f0dbc1b3801304451ad60f080c28d670a5419883608d630a7403b46af83a61062285c3c50d5113761aa835904d910ce17f8349051e0d82057c003086602ba0d2c14f026104260d2810888c3142c26e8461013d1ab600580088d570efc1b986a987020dc2353c20d001e094c111446d89ba11b2352c38304c91a8e1df83708c730de41b8421b8436002224cc20d00fe0f0c31c402d84a600b2112c37d0449117e284845e888b14340c984450931125e28f84968d43137423044ff8a2213fa31ec37b01c1137e31e8364875b137c1b243ab875a0d9c1d5469f8022002234ec00d0011121e22284868d37047c06f469980fa002234bc64709691a5601180088d2711d4258c4d309611a4601280088d1f084c255c36509561a3628784de888f143c223468b85d608f2344c08100111a1e0c080d6847b083411e4261852a0982342c3350cfd1a0e0f382008d030f041b842618432098233fc34506c119f610583450cfa09fa1dec29b077919f61978331044d129625281f684ff0a3c13f83608a0f0aac15683c90641136e105822484ff093c13f43ef841a00221f5c3eb06da0fba220c4410a0d122628b84888887110c26d83528987130c232c50108c919ee1ba82248cf30f141b84515860a0a5410c826488d311a4269851488fb11f4229c50108a5126e28f849a846b083411a467786f60dc2265c51f099519d623d80e889c313841b244bb89a612ea241c65108f110ce2198464887f10fc24144518a221142339c2eb013510c621880ec8ce312ec2698480886f10dc001466f801e0022336c07f001112de25b8511098110b6216800288ef10fc23b42a584120a92322c647097d118e001864501ad02c601b80bd0162022423184578a1e115a335c037017a02c2263c4d3098d13961b282a509ca131627a84c48cd309441d1447b86ca11ec28884e08ccf131c26984928ccb051c07646638322192e1b2864b02e919860098008886311ec218848f02e9197e05e80888cbb05c432dc48f0cb310c423d80ea8caf06440ba465589ca0d92329c48d0ca3143c237464f8c9a192c1b2464d82fa05ca226c50f0899192e272849189ea1242219c5010865192621980028c8f143c255463f8c7e11ea21dc36509ce10e621d843900051916237850f0859190e1178641896e18fe218842f885e000a31ec4e10c77144425b4435886a138e27183648c730bac15846378a02138a31ac51108f5) (q (ReplayFast.packedGroup 6 0x207623b881c9067041412488328fd31fa404347f980061fe426482a48f3b09143ce484388ee1d7a420c2b704290cfe122868c81830d541ae827c809f02a4044404d809a013c19f80c0907f04e409741af868a1d220afc301022e03cc07a81af02bd20f6175823a8cf7013433d80509077092c0828692907313641d64837889611d241ac6cd01ad20ce06a871d8da21a3228bc1710a2e123c09986350e3a04b2418c667054520be1228692905b12f4116482986d20d9c414482b83b20302414c2df0fae0ab23b5c76b02e50b461aa835705a1044e08980f4904f12cc10a43ab855a209c0fb415f8462057c11887050755209e19782d08edb03543b68472885307cc214415f82be0eaa412c477092a1cea411c47509261cee39d80d49043035c367864c8e7703e439d8170903f12fc2648651103b12543f8481b848a0852171c25705c608ea34bc243042a1a5c393481986d61ab237ac0ff0dea03a440bc1330ed12056197836090271944246864c9023096c11d42cf85e608ea166c2cf06b60b32407c79b09d1203621f864b10131f9407647dd8ca212443f743f387e60fb23d3c13f0f4d1d460df83110ea11f461be87d089ef082427b44138706104a018c10f006110ce1be8432851f0a34147479b840e000a1b1c03506c50f960a6879a82c7058c1f247a38f461eba3ccc1490f311c461bc8710874b0bec40443a387020e8a092c3810749048e09281ff02451dd603f87748f170e2c11e430187061f7214fc38b047506be18081ae82d70a7c0b54745867a1e2a242c37d0e890cee19d8484896f0ad439382d9096d1f061258214867303d407b810d02161f020f1c1e306721072147c35d06be0a3c111822106f20b2a405c389033203da404c1a707f1147632f845708590f861fa83e0893f127c28e44cf878e0ba40fb446b899e11aa357c32708160c4a1d1c37307fa0e8a1d2c37307fa0e92266c32d0d5d0d4e22e865e85b70d4c26682da8d77069c17d86bb07f1201e16c8702900b05640a04645847208f411f82d30c891f2e3ff87ca8ddf081c12186ee90070c240524801829e03ca0b1c16300f50b2601c8002858f0b1c16483608fff08ec147823c8ffb003c11047fb866209b23fcc43708b2124404487f7815605ca3fac25304751fce0a8814b04011a961ab8359047a1a9411b47f182f61fbe06b86cf02e51fb612784da8fd70adc1524225841608923f4c45908e5139610484e4874f0e0c1288375074d1f9e07681750fcb050c3c247e3837605ca338c6710d19144628881728fc305ec0b946ff870a1bfa3efc3730f8f0ff41d4476b8ed6124a03bc29300ed1af60d887c6866b0c4415340c3818e1af403e80b5816a0cd406147dd84b608e23edc27704861a323ecc31105491f5e18282fd04751f561aa835d05051f4e15a86458546191410a47d184f209ec2198361049e08ea219c20d046210cc3a2833704491f3e1c486788f9b111c00e4197832e03da3dbc0f503da06a439841b386fa0382018c00d006206cc0d687b701c11ac609e812e806300ac35880308f97099411d47c9852601ea3e3c1a901e91f160ca80f08f8704bc098813b026e1f060a6820082bb04f40ae478786ee142a351c37b0d450576096812f0f0e1f0203bc15d00b601da3cac2b50f291ece0f987b2886710cc1a4822505fa0d8217fc34305fd1f06008813d0ece1ef407181d502b608023dfc00d02360382109c24b04251ef609e80110ece06c407141dd801a043c0ee47bb866e0d820eec0df03ba03823dcc2f3012d1ede1b380f48f6b0a3414147b3869a10aa3d8c11301e11ebe1c580f680530c3401447ad8262075c09647ab869a10a20f0c1c3016a078409747a9822e03ca17fc2ff0d651e9e0e2812e8f470e2c3d147a5825a079c0d5879e8f4703cc0d5813103ce1e863d0813081270d3c140828307160a3c049823a8f4304b43cfc16103ae08023cec2bd04291e6e07881e702611e6609b812c8f2b1e5410b4797829e017a3c4c3870f111e5632282a48f2703fc074871308f11e461c5823886c70d8c21743b785360eda3c7c2d3013a062c04b43e580f6057409641af87ca06ba201c30108051e3603f82ed078e0ab23c5c1e3083905ae0b5807a8eb3040c1ce875901d51e26179823c8f0f04b40f4812e83130cc419b82ae830f06240fe81868f0b06ec0984783806a10e23c0c63705491a4e10a869301a91dfe07c80e08efb081421d477b84da004c13446e3839604ba273c0f907390f8627384ff073a1b8c1f04779820603a23bbc00b0d111dd617581f68ee70dac00446bb88820d4a142c2850d751dc615a82148edf19543b6c49102e11dae25882148ed3050c096447b88f619923b3c13d0022037a018c00d021e00c23b0c00d0ec11d961e483708ec704040744761821e037a3afc18101a91d463a881728ebb0404069875b890603a23acc43f09e11ca607c872887bb0fd41ee4757828e03a23aac03908711c7e38f82148ea712ac10a4047816a011c02f4045806a01123a8c66705491d3e06986598cb211c23a6c4e707391d2e08780f28d1f090c3474749865e0c823a3c05d036d1d1600a82228e87057c1dd41b783e2033a014c029036e02923a0c30505fa08d239fc3c9063a0204157439987ea0e6239ec2d9045d1cee0c580f48e730644075473785a61cd615982ac8e67) (ReplayFast.packedGroup 6 0x186434b8622898316e401d80070982142c15080a90076057415b86190aee090c2c4882689830a8405482b700760014311816d0bc10a8615086048153173415b820502f602a224dc4b9097a124421f870682db0b640b6445f829e0694400812d039204543cf41dd83ba043c3b0813707c905b632b82a30982132431a849502da1cb20e0c49b038105b60bb816d08bd195e16c88310cad16e62dc86668c130bf41f643e587ca08021ddc1690775175616c82a28b7318941d782b70eb91626102886888130e1420445418f36209a29fc3110c110a8615080408a2f03e43e344318322145a16ec431025d010602086108593081443040eb82ee03e432e405187061872020c2b705920014075817b05ba0644396844f09261254099845b096213342418089042e0e0c08080bb0082099c028857485bb08a40bd82b7108e132425987eb0546085c10a82f506820c9414582dc81d703ac2e645199012195a241c5190cae06ec09781310266050c069848301cd1466247848d0c6a19443f780e683eb07d421544d9875e18aa166c4930e590b262f080eb059a136428c82c888230ebc208451987161aea164c38b0c5e0f5c2c482b705911366166838b0c5e03ac35d8518859b0e2c07585b900760844003837107820b340c3838b0c5e0adc2ea87a302fe052426c87050f66127429f83b10a8118c615a86310885130e261866a87a7064433242c9840a0f4a075c5b900760b241c585e10c46199c0ae8577006e03aa164c5b9000e0b2426684950c46199c0c886570d6a06fc31084f30c49199e03e85b68593081426685e107ae01f42cd82c90b6d16fe03e85be887b06fc3ec86670cad0b7621e82dc81d7064401d8205000a10e4240849301d517ae1d785ea8e5305ec0b8849509991c7e01c85968d7b0ebc312463182fa209216bc2b505ad18be0bd8825099916e61c3803b000e0b3c11f86bd06e20f141df85b90c6206fc3b5862e8d7b0e1c01d800706e20f141df807d056e16dc312875102fe188235dc3af093902661c3807d01311a861c380070cf1191e3f480d48c8b207426645bd800a21522d6c82509d112a625480ec8b5711dc39d453d82ba15ea075c0eb0e521cb228dc7ff0f960d5c141451980fa16b226cc2b70c89133615b8442897f04f407143e787fa0f9a24ec2b707ab081438f836487a70b2422141e387fa038c1ea81e307a511b60ee874b021e1d8407a80e102b207b435e820088bf1dfc07544098e4a044407087b701bd100e35e873087af053c3d141b583221f9a06dc3d707a206d420140998132202c06d8789069e06da203c13302550cb61c38678807700ec056860483e7123426c86e0815317f440f845b01521faa0d3c1330dc5036e3c4809900ba202a04fc10110cd00ee01d8817097d00ee22f8367042212fc15082b70a361024322845d092a13ec26683cb02fe1ad439782cd0112021c0b983cd034e079417d81bb065a0744098812f01b600ec0e08405080e1504037c1f30f5500ee24e849b0d4211b4251809f017e01bc01d80770a79036e06d8186899b117c03e85bd0b5512fe22f85b882270654089445f893e102427d851b092a117440e82b708c21aec0bf872f079a1d44043808902e6069c17d80ab099a1fac28c84bf08be191c3e0809e8133066417982cf01ea00a404c451b856e146a437c3af0c610dfe1b3815f06fd21b60bf876e90d7041442e47f1807210e43f848678c7e1d5a419c27b04f20d8240bc4090bf91c7e27b84b10e3d1fbe40b80d28ebb0c442724285875e0a122b1c0370ac51c8609981430eb9057e0af8810886304b40dd84308a370d9c221c4c909660b5a204c2b706ce0ca625884c705af1c8410a424785720a92056c0ad048e0a220edc36903b50a262f9837d0b99091e24f80ad048e0dd42f9424782f617f422d881d09fa112c40f82070fde0ae40438089054a0a8c1e783cd06520b5416b81a70c3213a420484cd0a32146c22f8443013e091c082801d051220ca3f7c7ef0ff30de431047ef815a17ca054c08901521fe2230c5cd06f618821d2c461074916f61bd85bc8b7301fc2dc47e580fe18b2056c0ad093f01fc3084241893e0702056c2b70482090c10a84af098a1fac25984950fca01f42e685b706f618840bf879b015a05ca120c68f04821aee30c83770b9909060bf82b7103a207c3f285fd096613f440387eb0546090422d8217079a0d0419286bb010d1a3e30c83730c41132e103868e887b132c21e47e5856e20744134763857a219a2dcc07d0b710fc60bd820707e118ce42e847108e618d424887630fca1932210c42106f20dd431945fb8c5e0de42fd43f188721fba1dac143076a0fc228ec03703021472434c03700051f9e24084930fcd16ee03e85ba90cf05fc32f4865806e1e6a42dc23f10b5218e02787ea9083090c4204861806e10e242fc49302e51dae15e876a8cb3196442e476b82fe1daa406c80d09d121760bd80d490b701a401747ef88ea124c3f7451782f6145a42cc47108e618d424887630fca05ca3aac2070ea9215e07681430c811fc60bd85ff86ce208a2fec49308ea1fc2210c5fd06e617fa1dac42107692156038802a90a7081c1644851827a1b8a427c0f90e71213604e8086909709dc346484986ce1e960a786c910021e940d2484788ee12543f745d7875e175a422c14f0259))) (q (q (ReplayFast.packedGroup 6 0xf842ab449f8412127a1f0c80f06ea18641b38239047e08f440783790f5e11c423a84c70c420b4c056836707c21c0c38b86108bf70404404403b807601fc2fd482f8ea204ba2d6c3670b592026404885c9057050c3d1446f88de21721f9c2d307e5203e01d85f2901310e423a407990560d7403c465b8cb61baa397c473092211d422d82b908331cbc04441e983d204ba205c17d0f5d0906205824108310c7e1a283a9063e0cc4250447b82621e9c3f9432f865e1f5c23d476d8716003c3fa82530fd21db411c47e9851e1be23d7c10501a908be103822e86d700441b547ab80fa1eaa3c0c2b90f01009604c80248a7f0df429f433b800a0cea1f3c3bf07cd19a616286688e9700343a543a180fa0e82185c00706150466006811888db0034236441380fe104a3d4c3c710110eee19887e8873301fc1cc43a9860a1eba1a8c3850f5107d61a881f48747081c407434b87da0d2c1f44359800a0be61c182f8852f088c1c0829707460ff41ac83bb07510e960c883a4905b0acc27b41c18382128a0f5c7150e1502ce1a381eb0166033a26fc58d0152165a18fc331068a0c7a117c277075e137c11745178a2e209e18d83608fb3002c1f742d78962131c16b44c38622130c3ec47818f021a1a40fc20d0082002209fc1fd027e070a079c38b01e508ae103822a85f3094417c43dd86f20f7240bc1810dc2040442184fc902b09e41268236902308241d642e18f120bcc1c383c710121e3403f83990eea0fac1704711858a1c4228bc1f7055e0b9617284ef85860d82232c03708c902ee04480bb0fc602da243c089017602da14bc4db07460a5c16342f986ea08ec11c84ef06ea1db2170c7d70f9603de03f80f6834701fc17080a3012d04261c083730a2d03d61ca82f90346121c08440ef86da0da407a80e101e603bc06f415382a6065a190c343064119fe121867e86d705741b5803b00111b1e06286c690130014400c38705d207dc3fbc2ad047a1ffc1a2832f0fae0d823f7c3c705d20eaa341c1d50d051fa61a2828d06c107fe0ad81ff03f61e823b6c3490d7518261ba800f059e0ac4353830105fa0cdc1a484ef06c10c1e183860887cf0e041f341f382fe07cc39646f385661db2077c0ef0de51c6e0c8871a8e3b092438e86388f2320dc00e47218dc61c8432044338f220a7c1468432888b092c0c884448f8f0b4c39a821486771cfc18e86e303960cec05b41c3825e04b40e381c30f8d0e6617583988f8f052410047bb90720f3238bc2ed05d6181a1ccc369073207da386c6a704a6107a376c345050507a60e681e9025919a61bc83c30e2d08c616183fb0cd208c406046698442087c0028369055d0fee15482ab06d21c320dcc3750cd20e9c0dc86ed0de1075e0eb83bd839208021cfc169073e0ef20d1c1a307f51ede1a380ce8f6702941b081ad0692026a3d7c337052a0d823c2c2e500fe12641a380948ea307540f48200836700541c580f301ea06cc3a886f383da100a362c20709be1c9a352c0cb018e017409887ad039919fe26f868c83df07bc067467d84b607c2290c3450d4911ee1c5878b0ffe19fa1f5c345065e0afc41983610cfa1bca1e2c36d05590c2604a809b06121e121d0c0c701290c2e056837081ef0e0c345877505d6104c1718345035e1ffc18b8360804b0664179802480df0ebc23d4025870e08343c5829f01ee03d4004802506161f2c1d083c500de0faa185c35706160f1421483ea8a0b0b640568005091e124c31d84c70a4113be146825d0445139e1a48223051a1aea0d7c2ad035e07da1eec3c3058a0bfa1d8c25b005d0bfe17f82ac87330d9c11e83450ffe0ab44148814872f0e2c28284ef07ea0f741d88399072e03e411f80f5053e062c16986c487bb0fd41c5850509de0f741ef82d3031608ec07a823f09cd1eae06386bf0f3f02543c2c1ad014901960f68064831301fc007825305d608dc11d836706da1dfc26d877503120a3415f867e8eff0d9c11982228d870df436146d987920aa226ac00d09a9148636c87268107020c290476d847e08923b5c1330a210f161e283ec8ecb214c25e884a8c7f081c31f80e888cb19ac23286488dbb10e436e476182f61db22d9c2070b651d7613b864288fb015423e80e88eb70ad441747598f0a05ca332c4390cc91a6e00a80088b67000c416444587ea1d621fcc44507f1049e1298251024d0ea61ba83a88a7f00540d9879f01c501de03b803286070c0c18482ac8a1b059c03d44d586ee1a6a0f7c1ef012d13462d9853f0c010c4e26a84d10625121e243850c8ea30df406f412b827a04aa08cc1370232037a3a5c38b08d91a0e0d486828e87082421c473b81fe1d6c06a472f8fee0a922d7c5af0bde0c442fc45a98b52174c18885c8836f0a04049834f036e1eba0d9c01503651cae14887428e230f0c15746d387860b14156422b849208aa17fc4db044e0bfc15746bb89b6088c17e87ba82ab05640aa46658902199235ac3870d451a5e10384388cbb081c1154047800a011a018c1ff0061195e1078764805b003c01645b987861c42171c38305c50b3e1c1881083e30e1c1674155817207c40aa40eb81c603ac06f45898e36144c3e044c185361caa0afc37302bd10261bb840882bf0e140af445f870a1b4a150c38508bd02a63338005000e00ec2dc80a9098210243e782b70542) (ReplayFast.packedGroup 6 0x1dba0f7c65b0bfd07ae00087ba830f000433241818f82144c3bc416b86f605720b4c2b3061e02420b2c17b0c8d0246175818080c3018404880088173000433a40b5816a02e208ac0010ea502fe0f78094810b09243388778809716bc3b684d0805f000421d402985061bb40e94001840a17cc397853b009600a401782e1009614ec014802f0436045400082eb02461bc42dc83ff028209bc1a7808506c220cc13f82910ffe121414f838f0d6e15542cc85df0aea02fc2e540858a76012c10d8029005e048c0a082eb0b7204541ae82c30faa08c4283805d0d0a061c297852d010a148a0a0c07f05d61a2c11b839b06da09341a384ef0559048e175807f0431024e05281ad04d500a6025839104ae1bc40a082350a76048c3c58029049a086c03f809703d608643528092828314ec025821b07221214283824d0586095c0b2409b85e6026a093c1bf02e504563978751022a049c1d3804b0a76086c0a081690446087c3d482d082d3012c3a881410a76049c017824d05d6086c0b5836d079205a411383fb000a08f437686a5043105a629d804b0ea2049c017824d05d6086c0b4416b80961d440a0853b024e00bc12682eb04361c3c0b4c2c302cb093c1b04141873214ea017c21b001e1a9c3868253005e1dfc1b4803b05260874110412790561d44025839104ae1bc40918485049a0df40a081670a1a1ef409341418406012c3a8839104ae0504004814304120594031807f0bba051c2cb41658ea2012c1c882570de2048c104816500fe17720b2c1470ea2012c242823302ca1f442cd416580961d442838209058618420a0c0150de2048a08ac1150ea205a4009800f02d6059414d81410286081c2ed81470b22018c13e805e82831d440a08165851a1d440b48015022a059437b8239046e0e1c17586e882cb0594382428d8ea205a4007801302d604540a182070bb6051c2c8806300be0a4413ec34f04f905a63a8804b02d2088c1ba83b902cb05943b441698ea21cbc0a0c251076d04560a1811501e61cba08ac75100960e7c242816902860ee41ba81150446004c0a0426b80fe19ca134c35506ae0b2a12bc6a706ce1fd2127c07f06120d3c1a3839a846b0e4414f8122843b0b0c17281eb0a2e06bc11a421b857e093c3988829043d08663cf809a82a30df40ae408386fa1d9a025c2090c221cbc025875107220304397804b01021d4416f8083057e054428b836d04750546397828d046d030604082df052a086412788270555020e04082df05560ab418d836d06d21be41b0877b0fd9012e103860500961d44175807f05fa01fc175828d0106086418f82aa810708ec1b686ed0ee9012e10282070a7603042f682eb0a7601fc10280c10a760ccc10385ed04f6086c1d4828d04060b7c15684a104d6095c1e186890d3e05442fa804b0b8e061c041421b840a081c06085ed0a760ccc146829f047617641b68387070617dc2f8821b05520cc4134421b8666081410380c10bda09ec29d828d04060acc19b826b06c20b042fa88170b8e01fc34f40c18a76080c060821d0cd90306060853b06660a3413e834904360d12060c2af06660a3412880c10de10abe30c8333051a0e4429d839504321cbc13d824f0d660de415782a9078e109c310862307ea18921cac333072214ec1038345066e0afc4198604868b0a3439882ab055a0d141dd836d03b609f2199c3330a750de638a86d886671d7c3a8807f0e5e0bf637b8189046e08f428a83c485bf0cc419b82aa843701fc101821a85a30b141ff838f0c31077e3a2841d03be13d2157c2c507860aa20e9c1f705560f0c168418180fe0aaa05fc06b01fe11f2055c1d3064e02ac357846b017d030606082fd0e5e0b9429d40c181821cc439781810ff614ec157836d04710606060872f0026107c26d40c18a760b7c17580c08107060429280830a650b7e1a4836105be1cba0a0c7a1025a1eb40fd814081b70de41e180db067a0ccc3344393807600221c8c2090ebe18421c7c38f0a7214dc1c9852a871f0e44293838f0a510e461ca83910a691be612686f9043d1d7e175872e8df7093437d87fd06ce1be614686f88ea308142f94731800a00ec26d472f840e1812381c3830e0114ee104861087eb108c1c683f507fe14ea2b4c5670aea15a42bd88170af11ba610485c90c1e177430a86e58202120a362c4f70dd21b12368c20b0cdd0b9e1e483610e2a0b9c0fb439b8eea0bac1b6823c865f0e2c156832f03ed095e1c187ff04ae08ea132c1030735095e12b83608217042c086820082a3008c18682648297052c0a88731105d1a4e3d786d10dc9196e01d8369097612c43e3822c8c6f003401d87728b031a4c2c0823f03e10fe61228770879b0f340f281a107f118ce01d88188b5b217423b84cc8b2711d424086f48a3305ec06b41b183621d4224fc81308150fce13b865c87c3064428c41db849e0b7c11d403b901e0df401d85cc815b1d7c31b8702807700ec3fc880e807700ec0ed80ad0202196c0c5819102fa0da41b382b910ba11d423984c709d61cbc38183cd07e616fa0edc80f06ea186201dc80f06ea02b43f2803b020218ca056c0ad0bc2076c1f0820900fe182a1f0c0ad1092164c03e87f10b69076e424880f06f205ec1f0849f0faa0d9c00285ad0d7a01fc3f482830dda0d340ed43e182f6203c1b3823904a6)) (q (ReplayFast.packedGroup 6 0x73c0dd812f026204cc0a187930aad073e3f0848f091a18d432886f50aad002e2db809f039e00dc0058576839f1d0c2fe41b9837604bc0988133028612a2015c2b70007000c221400b801600aa0c6c37304be0632084c23f021106360078296827310a432940718962206a015c7a700e2013409c818d014200aa0c6c7a7077a11ea04fc09f0b6e01f407e4155806a15b207ec09f0b6e063410881b9031a03f404f85b702aa027c2db820b06ea072c32086e30a16050c099859f03220b64076851f08fe16740e78680837306e404f85b70e4206342d242118e4216620dcc0fd031a027c2db83fb04220e0c12883750416190433c868103721cac11c4211873616520c6c09f0b6e03f40c6820b0c821b8c390814302661e4c2168554831b027c2db80fd042206341fd83750416027c2db80e50a160c7430a418d831a0dd4105850b041609d4216855a84eb1b8c099864102861e4a0c6c40505b2063425d84c70e4e1cf42ea82a7050e09d417b832306250636240818c842303f404f85b7074a00d420c83250422109c14542118422082c1c386410e4219e40a18575084218cc0be873b0aa9109e0c886410dc61c840a181330aea03b43ec84790e26155220cc09f0b6e03f41d2803506ea082c1fd8419070619e41ffc4a70af50fee0c6847f092205ec39643a582f60e92192c7210c050a2e390861c831b064442b415581ee168a07ec5f3013e16dc07b861102f61b8c09980d708ea131c07287eb061e055207dc17b056e070423a849310ba035c07e80fb0319070625884c7051506360b88173031a07020d3c475034d0bd640e82b7099212cc145c7eb0546085c10a8341064a0bd41458312874b0e9437141a7834e035a18ec31d02a90cee0f080b48563082c2164155839619040aa86e281ef083c19d8008813f0ac404f80f6865b00ec350409f865a027c1198598813f001401c831b08a6027c1a28277028e03e432e885b00a90cb61fd85910b32040401d800709060cb42cf43fb8076001c01c829b090210ec196846a856303dc03f80f705620fec26f85970076001c0bd83ff0a16167a1ffc5050e590fee01c829b0bf90ac607b800507f60ac42c682f90b210ac601c83ff07f60ac220cc50b0c0d0ac601c80050536000c18f84930992115c21382f90c02154415882b30831109e01c829b0902153c2f682cf07a60bcc2fb43fb815218421d8c245000616cc259838f85a61cd440d435f857e0b9a18cc3c90eea0bac18c82ad017e0c2440181f90f6d03de07b859a813f0ffc04f855481ef03dc01c846285d30ba426787ef055a0d7c376874081ef03dc1d84187871e109c30e40f7830e03dc01c846508d60e1c1fd446b813e180a232c039064218d421d40f7879200e417e8459041e03dc356817b0ade197c15982ad083e1c5a228c5ed0ada1f642a7443587021f7a1d8c59b086a061e01c832108a209dc0a381870c86015c0c586c680eb002c18082cf07620d2403a8282886b166c21a860500721f6423144358b3610d4219860508ca027c30c44658c12118e1ff855687230e4438d443b813e0f4c30e44078286101a21cc23f003910d621a85f2886f083438144358c0a10d42bf8433041a0e3c316833307061c04309443588660bf4262831f08ae0a6c24982b7083305ec20c44338072158a217c7cd063d08ce0bd8232885b01f4337435583220d52214c4bb0b25033e0fc80ce87731e9c00580710d5a0134099851101ae06ec238813108f618d40a180a1077203a2027c04f048d08ce0808232884f05ec20fc19106c110760a1806285230a6c249817d052219321cac0f9047e01a437e434580720d12152c3950549102e01c81b4830f00e40c341b5853606d2199c2bd06650ffe07f834587221d5a0e7c36d098a134a0e0c1cf0381027604e816485cf01fc17342f185be05ec3ee82e481370efc04d41b783b61a2c0c481b702450a463678344849b14240dc86f10dee0a44178828281370ff412640999016066404c878901360d3c3a343fb879209f21fac4c505c90fa614d8822808b04cc02243c582f60eee17282ef092216aa048c2eb0d1620f43ff86ed047e02421dcc0f90b790ede141882d0df50eb6007803b0a1d0ea6205847705dd0e9e31d82c2874b04cc1a2439f8536217a1cdc3750416142a1cac4c505f90e4614d84808003000433f438f800217ea1bcc00108dd0d96000846480df0004037436180021b721aec00110c10d5e000878286ab0004406409f8002027a1a3c00110d90d1600084628667000428e428580020a12198c00108690c86000842e863f0004216431b8002192217ec001086d0bbe00084e885cb000432a42df80020eb2168c00109c50b2e00083648587000427040038002000a022c001008902be00080ae855f000432541218002198a015c12100550aae17d83a481b70b14369871101b60c82154c00f0fea094c27382388537000421c428d8002193a048c1150566024213ec2eb0eea01fc3fb425781320022127c433090909361c483e9069610a4405423585b21b12119c85910b9088e007838704a608ec3f482ef0d75088639d8473028612443ac416d802a0df424d801506fa05b43798726843f00040c886dd087205dc240884f0c79087609b82008437091425b4209878e0ddc3544207800212ac3ce42058786083c37f42038002) (ReplayFast.packedGroup 6 0xab40d78749046e03343c2826b0142009c032819a8043031c34c83a10d7e0284010819b03da017a02ec6a50245008e175829f0f1601fc014820d00121a4401180f300ba0252049c03300fe0bac01483c309320ab40f18749018e0c22031c2eb00521e2c03182e30e4a0174091405b85d61bc401985eb00b60b7c17286510922049c2e285e90f5e153202dc2eb00fe1b4c02d406380fe0bac014838b0f160a7c3e5827b06b61f5c18683a1094101661eb8028806700a403f81b105d608341e484130e661c2c19782ad061e0acc11085b700b2024c00580630066028c34f83ab06120c0c1828097046e062c02e81310376032c2ba861b02fe02c2065c5890ab607cc2ac40a38ba2172c2e784450a9100ce019806381260834014807f0362104c17583c9065e0ab411087330b6e0164159870b062a0b041738833046e08fc12a829d00c6050c10a84ad0c6a155c0c080ed0322187202cc5f70bb217c400585c70d3e1a742b6854f006e0e42019c02900fe0bac1e482ad04420cbc0d883ab0346028c12c8095046e032c02c819b035600ca073c5d10c4e0ccc2bd4051822e0d44046805081b71a7c069c03b02b9033e35e8354817f004425f40b9887e11dc08080e7080e034a059c17b0b8102960df80b2812700a41eb85e080b705ec067405180b600ca014c59b00a20294014406f85c218aa014c06f070600a2037c0bf0172036c049862b073201441d7806f059603e43b383570af5036e05c8623079201441068387065a1a8c17440b9812602e41e986350d7a0b0a05cc093013e102c2db40b3868e18a2049c05105d60e642f0838b08da015e1c5851b0f1501462cd85cd00a2036c05c800b00a202fc07282eb00fe062404986d306da0ab43ba82b3057e0c2406281410166129c1378569006a1af416584550daa015a05cc5cd017202fc2f2812500a102e602880b90706094441e40b98172027c040805103a6179c2ef83af05d60624369854b0752178a05cc05101b601fc05c40db8706024a05cc5b707b2014405c80db03a6179c2f180fd875e024205cc23300a102460df828c80df051c1d780b880a301442c3805103ee1ea4002859f01fe0e0c1c585990dca162a028c5cd03ee1ea4002809101fa051c12b83af00de02e40c8810100a203fa12bc4310c55076e0df8330812307dc3d4800503a617942ec82eb03b6179c1d7809106da1dd4156830f05660cc408a81bb047e04c411b814304de0a120edc1f7000a076a120c1730433124417241f780fe0fba0edc0fd0bc1033e0bf85c2818306fc09040bf878e0e1c13e40a5873201fc17580150312024c1b681f704320bfa049c18900fe0bac3ff868b0126076c3ea834f0f660252049c68b107a01fc175818903b6030405f8093019e029211ec6bd005d08661f582bf028208620e9c38b0d160bac3ff807f05061bb40e981258716049211dc1b3049e03e421c423385d601fc0c48733063108c61938240836f0efc0db4211841a095a0efc33d03bd078e1a1852083bb18dc0ee41b1878e20020adc15b036106de1bb81e283430dcc14b416f83420aaa09cc2df04220a32092c2eb047a08ec06081b680530bac03f802881ff0bac014c23d0ffe00a2060c2eb0312076c0608123069e09fc18b823081f7083434c82f303e20e8401180f7861a1eaa04ec5cd001703ec005809d0c1e027c04e800b01f6183c2db807f04660f24107817b01ee062c0c8861d024a116417e80370aea05bc25381390be103de0bd865901ee03fc01b816e84670f24301880108621872092c2ed0f1a025c159884c81ef0a6c092409f810203da04ec09f04660f24080885d08e218ec372817b0cb2062c04e82d30e2e0bb434986e70ab61b442fb409d855a025c159809c846703ec308422187921dd418a82eb102a0d7a07dc0fb013f002c04f8007046616ec11080a7046605ec2fe835d077215d207dc23301f61b4400582218aaa03fc0bd822110b909d60c5827481f7002c07d82330be103ee202817b056e17f407d845b098e218c14d427583e2008c3dc41f5820205ec15b84830b0106e60bd82b7107505be2ba86ad0aa9049623a8481092606e40b7400b8016001c01d827481d307d420a400b824a0dd4105850b00161b8c32080e90266050c3c982dc84eb142c17b412581d2002c320814301ee04942a9817b0e75049637181330c82050c053840505ea1e4c2a740e98016027c07b80e903961b8c09984050c221b4405380fb0bea140c3c040e98396190413a86d101ee029c20280e9050d042621a84c1024903a61e086e3026619040a1817b0bfa113c06b82f70976062c238838107fa0fb431a82d301d2042411642f78862188a143c5ed01f6180213ac3010fb2017419d400b8b6e002c1ba820b0a161b4413a8037050e03fc32c819107fd0a1e36882dc84eb082c14d859305ed002e2db800b04ea0f2410782870a9e03fc1078659031606442fb83810d560bb43c6830707550a1e1c686ad0ada00dc0bd8291083e108428585f684eb002c13a85b7079204e4143855685ef0a6c1488481092615641f086ab0ab504e62c9813909620e3a16ec4310ab50a1e10786ad050e0a2e01b8576850f083c1488431071a1a3c28586228017002c308427580161814209861084bf064416e81330a3e1d3c07f8558842306ec3288834839f00dc2b6400b8016)))) (q (q (ReplayFast.packedGroup 6 0x6e42cc40178c0a002c024820d0f4600240a480170f4e01ca024c00b004208340128039001216dc02b80170dc6072c16981330092146405b8475061e131c153861081331c7430c409785b21a4a04ac3af05e1024e2e6814f02f606940dd876b025902461b787a4811b090c1228554811719ac2348410810b108c0c88739040603b41ef814501e901ee26d8077852a1fea03ac6cb0f2e0a4c0b140738e120e14028406f802601a6105869880cf0914032c2c30c7608b439b8114808f09140234059837e0162031c1990135018613b873c80bb00dc17e405986220d92025c243008f0adc08a403384de01a420e402d806e00a2015c277028e0212014c10304921e6c32e863f09e20ecc132402786ea0e0c10682a10f9e0932012c38b003305ec1f4400f801e08342db80290017002c00782b10b6d002e2e68019004a009c218800b005618741c186448017002c080802d070e16b2016c62b075e0de2013c00f0b6e006401280270bee00b433e85f0805b08340808761031607c403e86950f71009e0bd8019001617e407283d903221cb4032848f09260b3c27f84c705a60f8c153840f081a0482012c021041a17bc2e480410012009430a80270cfa183a013c10104ea1d82012c17b0042002c30b8191075e080a00cc047001e006401280270bb217042f2802b870e1912013c20d0716009c02c85d10cf20adc2eb83d4804f01cc1c5820d0bee05ec33c86bd0775009601285d90b820adc2fe82f1075e0702012c20d0716009c01280590b960adc19482cb072e175c34085ce804b01cc2f94019808e006401580250bee01cc2e8401987b2003c2db8047003200ae1b385d90c8a170200cc20d00761ab41b4836706fe006435e82cb05e201742e34029801a1a62011c7f3026100660e586410dc620140f0841b01d1003e00c800f0c12094c0238021041a00a40118033001200ec3988223056600b4005802b09b200a40108047003218240118033001e0834004803b0446094c39882b3005a002c21e8094805b174421e809d0ba5008e1068019001e008401180190052012c1d68061005a1732025c0190052003c12980470096136c1598063008e0064014804b001e094c26d82b300ce01ba016c6a702ba003c12984db066e0084106826d051e0a6411b802d01160022037c00f04a6136c15982a906da1a9c17784f709ca1254169830f046e1ed41a684170376072409081730ba205dc3df853e80cf002c031c2ef09ca10fc18885a107a618aa025c25306ce1fd411c82d306920eda015c00b0566139418880950c5500a600c800f00420834004803b0eda1782011c393044500660238019004617cc025802b041a0e1c1b883bf0052018a015c67d041a0e1c01080410d5a00ac0fa85748097011c01185f30096019c106802100821ab4005807507061ca40c8862b00de15ea03ac20d0042010435680750af600dc0c340758016025a025c047004617cc0258067841a0084020869d0b99018e010804100c6173a025c20d00420104356800b00960e0c16782d300ce18ac1fa833480cf0644394404b80160b941778467009618ac2bd81bf062219aa025c00b024206ec0df80b90c3d008e2f080190096011c02c80a707161d2c3d2809900ce008c2e882b505ae172c27d817f0dc1012e02585e1008e01ce1c5862e8097029c2ec80990bb20e2c3d28019008e08342fb80230be2012c34085f500b705f441284fd0a01012e2ec80a7004208a402585f9037e016a037c2b7037e130a033c021014e08341c5874b0ba2173c34085a903b6174a02dc5f9066217da013c027004501662ec874b0b8d006602383670076016400c806100b6118431b8063856a08343568567088611743b1405b80b20064030805a805700dc015406180161af200cc0610031000e15a800280c300ec10686ad0aee00dc3be40198076006411482cb06ba114202cc0590bc201840af8367008e029c14486370b96026423085d105ae0e5a030c0470be600ec10686ad06ce15dc15b84cd02f60d4a02cc059008e016c1b3849c80bb0adc194405b8c6e171a02cc5e106ce0f12028c201029a065a023c0210c2100ce1be8253044a121419b800f041a05741368279102a01cc030402980420834020869c804f0b3c12d830100a2117a011c2cf04b60c0422f811706a2023403a80768043008401185b68043008417580290742011c07b829e804701fc10680230d36009c1c182e30d160084019805d0051009e03f81b10042008c03180330126083434f80270d7a0b2c03d85f7059215ea013c07f036200cc2ec85df0a9617942f385eb049606fc08a81690661008e010802300fe0bac37886d30066016402d80a1006601fc0d8861d0ab6009c2e840238042019c011405f80d2017a033c07f0362024c01980670ba2189c07e806e80cf097c2eb80c10ba5009e313806f075e0ea2011c021012600cc02c85e70bd6170404885e2804300a403f81b105d6083401180210b6e01fc106869d00fe06c4019802700460bac16787d90312019403380e7014301ec2eb8097875e0256372861e80f706440528120804f083401482eb00fe06c40118021004d019e2f385eb037e02cc12040658bee17642f886e50b8d011e014807f03620bac10680c70d320e8435f81ad033607ec0f681e700ce017c023827900f5009e01983c30932) (q (ReplayFast.packedGroup 6 0xaec16d403f8d7a0b2c01f800d0d12012616584b10c322104308403f8aee186401e855680671af41d1402b8be6007630280150aee00cc308816d0c4600fc30c80690b6e01643128037002a01a42db831b08a600742cd827700560d143b2814700aa0e542ab401d8536120400b837b003a00c400f85568067005400b83dd0066020425e88650b6d00ce00a801706f60f0c38c82c500f619da018c031026e07fc06f401d86421124124810304561de4019801c806300c4011c13b004500fe00b818d007d00c601880e2807f005400b811d04160dec1df81a107021e1c1fe825d036e013c0c282270dbe0b1c169834b07ce062c212821d01d5007e08d8182802f005c1b585f302a2005e310805b00ba007c2f982bd0c2202a40bf8577009216dc0318605041a002400b8035007e166c04480fb08b60b34311401782fe005a00fc05d0be60af403080a902fe15dc02485b700c6007c01a803f0b360224063845b03c2124c3f180b4803f1e6c1cf8361054a13f40f2801e80c705fc05482bd042e1e54259830f08ba125405d406180b6184202ec62100b60054105817f0aee184415c80490d3216da00fc01f079d016e02d8011041e0024069805b8c42016c04f85b700ba15dc0bf80370092107c15982bd0f1a17da02ec05b013e16dc1e4817f00420df400a85770c0a00dc3cd8049097a0acc26d822700ee19da02dc05b0b6e15dc01b823c80b7017401085f30c0a1af402d405d802a1a2202dc17f057a0b7c1a381eb022a081c22b824302de021a02bc01505f1014e13484dd044d0126024805c80a3047c08484d48097012c2ba4017873e06ec002831f08ae005c15c8056809f077c13083d0807b040c01e404988b2197a022c20f0411010621985b68047075c0114031829604b200fc1d10461002e018800a8037008402040198126002a00bc4f90992091a009c2670089002e2e6859b002e002c00983f1007200d42db8777013e02542be40178c22005c009804f007216dc01a801906de17cc2bb80a90d59006601a83c50d7a1b8c32081590aee04fc02840178b36016c15880138b36005c02480190016007c13b801301ca0f0c04083af045e0b9416f82cb05a61164248865109760ab434682b302f61f8442e80d702e2021c0f281bd02ae067c00d854f0002041a00fc2770786004c04f80530aba0f2c102801f0c3d014e04085f907621572009c0810da60b1400982d30e7e08bc2be80350eb9012600580170032012435e80530aa60b2c01784bb006a026c2b9806f0bdd014e35e806d00c201cc017803500a602ac03185f100de15d2039c0a7059600bc25d8035013615ec2df84a70bed018616584bb00c101b62ae8277045e0b4416982d90d82156c405819907120efc1da4053859612ec2258052803f00d4082824900e61a3409984b50972070c09784470ca2135c248819d0376007400f87af073a05d403682fb02f204d42458489088212940c783f68093002c00b80490031014e0828249003a014c346404984520a042ab8049070a1c043718641029a100c13b817b0a6101ce38e8639020a0924029879080931b8c09982770131005e02480170032167404f80970b41012602480170032027c0be86bd0271012600b8019013e18a42ac800b003202041d782c3005e18ec01a809b0af2129c2fa40178016006400b80e50b2e16742a280a10b1a082c03e80490bfa0e141ba84c7078a201c1d7859f0f9e168200bc0a5001600640568621002e01cc2f7855310de02ae1d3809a80e703940be807308ea124c410407384ee05f425d80610d1a01c41d78811051a080c32881e5037a035c06a8157033e064c24b84a2802f02ac25d82770d1a005c2f7809b0aa5005e2588405014e005c1fc82490be21e9c0e5883f00e5005e00b854e815b039431080ad0d2e02ac190863b04ee1a3401783af00e102b601a81550a8602842b940ab82fa069a052c0a500de0062052c6210522028e01a8576814309140be875b07f20ad410d87d3020a12cc25782d5092a13ac32683cd0dd5026e13b833e812f0ebc177828d08ee06ec366868680e3157412285f88033025400c804f0b4e00e42db404f87e2002a00cc05b001605ec027801907120e142a2859f0b32092443581050d2611c43b083db0e9900660bd85b700321c7c2198545041e0f2432b830b0cc2163412281ee809f016c2c2817b00b6002c0278389070a15142cf80970b31013e02d800b0032013c2ce85450a12163415b80710bf9013e0bd82b90bfa116c263804e80b7002c2db87550bf9002e2e680950015015e18784868017015c005860c80a3044c028403d8496112c258801d007a084a012c0350049015e00586bd07160f12013c1d90cf5004e00983dc804b01ac2174017856a0702005c5cd001618140128021000a207c2c780250042001440f807d0716005c00c402580421844003803b0f9e0d641c58681004a167c2cc805b0b3900961c5866700720062005c00b0b99005e01c85b0801718141c580210016005c0138509004a01262ce85970a8a166415c810502ca02b43c78760804b155c1c58509004e05ec010820d004a00d401c80090b6e004c37185730af215d409985fd103a0ae424f878108b6131c27e8089079e0a8c1a080aa802f18140058017009210dc1c580210b3a16343188596809300842a2858d0b2e) (ReplayFast.packedGroup 5 0xec01982b3044e1cc414a826306b600ec010826c803701f42db8019003600ec01a802d0a7900d601b8035000500de03f807d0b6e00ac01b803b004215ca014c03b000a038c0708161021a00a200dc00700761f3a001c03f003602a403f860b00fe00640028409000500fe00c807d0076057401581cf0b6d00f601d800b021e1d9a01ac005007600d2017c0dd02ee00bc0b940038006012201cc00305e100d600182348067000c272403180060aba017c003043100b601b802b800600ba010c15d00310076127801880271ae43e486da801b004409e86b10cf601e402640038062007435e85e10006166c424814f034a0574320812d037615dc2db81330059000e006801300060fcc302401380621af401c80350b6e21442bb400d8042000c3028031001a08fc12285f30106121436180130aed00860018605006200742f087990d7a003407c810d022200ac3588577004a092430c4003803a178401886bd001a083401083d7071618442cd80db09e615dc310803500d6000c1b185f3089208ea018c00f003b1af4000809c801b007435e400b821e18dc0ee800d01c2002c0d4814f01e100b605e8037063e02bc22680c500be010a011c14f0f89007e3cc8028803b0074011801e805300ac3e14023803a008c0148556805707141de40298c6e07740ae800a8047007401487991092053c0d2812d0046155c3d886830f7d00a600e801f8002178200ec09d001d005e09486c302b613d200ac0d1001f00642f040018002003c0148383002e0dec1068681019d003e0148015003e0644000800f0fce06d42bb85570be600f430c40158002015c00a8001001e005c072801d09da00aa00ec0150002005c014820d043e002403e801c8053188c0148000805700441bd813d017e1d9c0c2872302ce0132014c20d0d6a005a000c001003f05ac00b40018c0a005c1bd802b000200a42bb802d001a007c0288031007e005c10f8622805b00b414d848109260f842ab8623048a01142a082b70c2100a600b800100560dec2bb8029001a007c0188033007f00d42cd40338f3612f42cd87db0c3100a62bb8029005b00dc01a85b703961b8c2cd813b018500a604680290a8216dc15b809f0c2100a60148619005a155a014c5750052150a000c0330002007614585b68003005c019802b0002029c35e837b05de10fc24a801d001a046400f84d500a21c1c09d85bf040203240e380b4803b0074019802b00021af401f8557008e184201fc6bd058613fc177843f002e0f2c06883c30102011403280670c46021403840018d7a00fc2db80370afa15d40df824309960004377827104e6012c09081150656))) (q (q (ReplayFast.packedGroup 3 0xc01d815d005a15aa000c00100721732001c003003200140108007002e08441c5801d036608fc07c8033006a01fc00c803d0052006c2bf855f004a168a014c5830b4e00942b0401b8622188c0df808b0aed005e0018007004201fc00c801b00761834305815d00b215c2003c00500fe006401d80070f9e0574014801f03f2043436b819500a610ac07780f1002e100201ac0d3003100ce00c803d0076053c3648153011e042c03a80bf03aa04aa010c019007a006c001807d007616d42a3838b003a06cc11f80f902ba1594012858500ea023c364401b8036189400c803d00fe184400c80050812199c18882290006) (ReplayFast.packedGroup 2 0x1d9c0118040801717840fe80090f32212431b800d008100262f0800900160d9c0e1812f021a06ec017400b8bc2002400581fd0672062c09781bb0061002e2f081c3001317843cc813d001600240a78012801304f4051859a8007000c0044007908a036409d83e4800b1f0c00c4003800200542e680010cce)) (q (ReplayFast.packedGroup 1 0x14020813d0022009c0f4400382ba178400980090f32010404880070005004e00680090bc207e40fe87bd039a0694020400d8012178400f810d0016) (ReplayFast.packedGroup 0 0x802b001e17843cc8009001a000c42486370016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14109 : (runProg 6 (evenMask 217) (s14109,get4 s14109 0) p14109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h54 h55 h57 h67 h69 h74 h75 h85 h89 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6609 u37 37) u54 54) u101 101) u118 118)
  have u80 := (R (R (R (R Z6610 u37 37) u54 54) u101 101) u118 118)
  have u64 := (R (R (R (R Z6611 u37 37) u54 54) u101 101) u118 118)
  have u128 := (R (R (R (R Z6612 u37 37) u54 54) u101 101) u118 118)
  have u10 := (R (R (R (R (R Z7267 u37 37) u54 54) u74 74) u101 101) u118 118)
  have u25 := (R (R (R (R (R Z7707 u37 37) u54 54) u89 89) u101 101) u118 118)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s14109 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z3101 u128 128),(R (R Z7769 u37 37) u101 101)⟩,⟨(R u65 Z450 65),(R (R Z2026 u101 101) u119 119),Z3505,(R u65 Z450 65)⟩,⟨Z993,(R u112 Z2274 112),Z3854,Z993⟩,⟨(R u10 Z1327 10),(R u113 Z2603 113),(R (R Z7029 u54 54) u118 118),(R u10 Z1327 10)⟩⟩,⟨⟨Z178,Z1760,Z3211,(R (R (R (R Z7809 u37 37) u54 54) u101 101) u118 118)⟩,⟨(R u75 Z599 75),Z2083,Z3613,(R u75 Z599 75)⟩,⟨Z1035,(R Z2345 u101 101),Z4071,Z1035⟩,⟨(R u32 Z1420 32),Z2674,(R (R Z7151 u37 37) u101 101),(R u32 Z1420 32)⟩⟩,⟨⟨Z267,Z1819,Z3333,Z267⟩,⟨(R (R Z720 u74 74) u80 80),Z2165,Z3699,(R (R Z720 u74 74) u80 80)⟩,⟨(R Z1147 u118 118),(R u48 Z2402 48),Z5637,(R Z1147 u118 118)⟩,⟨(R Z1490 u21 21),(R u113 Z2924 113),(R (R Z7493 u37 37) u101 101),(R Z1490 u21 21)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1866,Z3437,(R (R Z348 u67 67) u69 69)⟩,⟨(R Z933 u81 81),(R u75 Z2219 75),Z3767,(R Z933 u81 81)⟩,⟨(R u96 Z1238 96),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z6877 u54 54) u118 118),(R u96 Z1238 96)⟩,⟨(R u96 Z1559 96),(R (R Z3023 u51 51) u57 57),(R (R (R (R Z7607 u37 37) u54 54) u101 101) u118 118),(R u96 Z1559 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R u49 (R u1 Z1679 1) 49),Z3113,(R (R Z7775 u37 37) u101 101)⟩,⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R u48 Z2039 48),Z3528,(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨Z1015,(R u112 Z2281 112),Z3861,Z1015⟩,⟨(R (R Z1358 u74 74) u89 89),(R u113 Z2616 113),Z7094,(R (R Z1358 u74 74) u89 89)⟩⟩,⟨⟨Z187,Z1765,(R (R Z3261 u119 119) u128 128),(R (R Z7816 u37 37) u101 101)⟩,⟨Z627,Z2130,Z3620,Z627⟩,⟨(R u85 Z1070 85),(R u48 Z2352 48),Z4299,(R u85 Z1070 85)⟩,⟨(R u96 Z1440 96),Z2678,(R (R Z7403 u37 37) u101 101),(R u96 Z1440 96)⟩⟩,⟨⟨Z290,Z1828,Z3352,Z290⟩,⟨(R u75 Z762 75),Z2179,Z3706,(R u75 Z762 75)⟩,⟨(R u85 Z1175 85),(R u112 Z2432 112),(R (R Z6798 u37 37) u101 101),(R u85 Z1175 85)⟩,⟨(R u85 Z1507 85),(R u113 Z2936 113),(R (R Z7539 u37 37) u101 101),(R u85 Z1507 85)⟩⟩,⟨⟨Z353,(R (R Z1971 u101 101) u118 118),Z3447,Z353⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2229,Z3774,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1245 96),(R u113 Z2508 113),(R (R Z6963 u37 37) u101 101),(R u96 Z1245 96)⟩,⟨(R u96 Z1600 96),Z3047,Z7622,(R u96 Z1600 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1712,(R Z3131 u57 57),(R (R (R (R Z7798 u37 37) u54 54) u101 101) u118 118)⟩,⟨(R u75 Z551 75),(R u112 Z2064 112),Z3559,(R u75 Z551 75)⟩,⟨Z1019,Z2314,Z3868,Z1019⟩,⟨(R u25 Z1375 25),Z2646,(R (R Z7137 u37 37) u101 101),(R u25 Z1375 25)⟩⟩,⟨⟨(R Z191 u67 67),Z1796,Z3320,(R (R Z7826 u54 54) u118 118)⟩,⟨(R Z643 u9 9),Z2135,Z3639,(R Z643 u9 9)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R u112 Z2376 112),Z4440,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u96 Z1450 96),(R u55 Z2789 55),(R (R Z7448 u54 54) u118 118),(R u96 Z1450 96)⟩⟩,⟨⟨(R Z298 u69 69),Z1847,Z3384,(R Z298 u69 69)⟩,⟨Z883,(R Z2188 u74 74),Z3735,Z883⟩,⟨(R u85 Z1188 85),(R u112 Z2437 112),(R (R Z6848 u37 37) u101 101),(R u85 Z1188 85)⟩,⟨(R u32 Z1523 32),Z2993,(R (R Z7544 u37 37) u101 101),(R u32 Z1523 32)⟩⟩,⟨⟨Z380,(R u55 Z1983 55),Z3489,Z380⟩,⟨(R (R Z983 u67 67) u81 81),(R u75 Z2233 75),Z3800,(R (R Z983 u67 67) u81 81)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z7004 u54 54) u118 118),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u96 Z1606 96),Z3051,(R (R Z7742 u37 37) u101 101),(R u96 Z1606 96)⟩⟩⟩,⟨⟨⟨Z141,Z1749,(R (R Z3182 u54 54) u64 64),(R (R (R (R Z7803 u37 37) u54 54) u101 101) u118 118)⟩,⟨(R u75 (R Z563 u67 67) 75),(R u112 Z2071 112),Z3579,(R u75 (R Z563 u67 67) 75)⟩,⟨Z1027,Z2333,Z3876,Z1027⟩,⟨(R u75 Z1406 75),(R (R Z2650 u50 50) u51 51),(R (R Z7146 u37 37) u101 101),(R u75 Z1406 75)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1814 u67 67),Z3325,(R u1 Z205 1)⟩,⟨(R Z670 u69 69),(R u10 Z2146 10),Z3647,(R Z670 u69 69)⟩,⟨(R u85 Z1124 85),(R u112 Z2386 112),Z4711,(R u85 Z1124 85)⟩,⟨(R u96 Z1457 96),(R (R (R Z2888 u118 118) u119 119) u128 128),(R (R Z7469 u54 54) u118 118),(R u96 Z1457 96)⟩⟩,⟨⟨Z335,Z1853,Z3417,Z335⟩,⟨Z921,Z2203,Z3760,Z921⟩,⟨(R u96 Z1229 96),(R u112 Z2474 112),(R (R Z6860 u37 37) u101 101),(R u96 Z1229 96)⟩,⟨(R u96 Z1548 96),Z2999,(R (R Z7589 u37 37) u101 101),(R u96 Z1548 96)⟩⟩,⟨⟨(R Z404 u80 80),Z2010,Z3498,(R Z404 u80 80)⟩,⟨Z989,(R u48 Z2259 48),Z3847,Z989⟩,⟨(R u25 Z1312 25),(R u113 Z2556 113),(R (R Z7013 u37 37) u101 101),(R u25 Z1312 25)⟩,⟨(R u96 Z1644 96),(R Z3077 u64 64),(R (R Z7747 u37 37) u101 101),(R u96 Z1644 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z1659,(R Z3103 u128 128),(R (R Z7770 u37 37) u101 101)⟩,⟨(R u10 Z472 10),(R (R Z2027 u101 101) u119 119),Z3506,(R u10 Z472 10)⟩,⟨Z999,(R u112 Z2275 112),Z3855,Z999⟩,⟨Z1348,(R u113 Z2604 113),(R (R Z7030 u54 54) u118 118),Z1348⟩⟩,⟨⟨Z182,Z1761,(R u55 Z3222 55),(R (R (R (R Z7810 u37 37) u54 54) u101 101) u118 118)⟩,⟨(R u75 Z600 75),(R (R Z2107 u9 9) u57 57),Z3614,(R u75 Z600 75)⟩,⟨Z1038,(R u48 Z2349 48),Z4135,Z1038⟩,⟨(R u32 Z1426 32),Z2675,(R (R Z7153 u54 54) u118 118),(R u32 Z1426 32)⟩⟩,⟨⟨(R Z268 u2 2),Z1821,Z3337,(R Z268 u2 2)⟩,⟨(R (R Z723 u74 74) u80 80),Z2167,Z3701,(R (R Z723 u74 74) u80 80)⟩,⟨Z1148,(R u112 Z2428 112),(R (R Z6723 u37 37) u101 101),Z1148⟩,⟨(R u85 Z1500 85),(R u113 Z2927 113),Z7498,(R u85 Z1500 85)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1869,Z3441,(R (R Z349 u67 67) u69 69)⟩,⟨(R Z934 u81 81),(R u75 Z2224 75),Z3769,(R Z934 u81 81)⟩,⟨(R u96 Z1241 96),(R u49 Z2500 49),(R (R Z6893 u37 37) u101 101),(R u96 Z1241 96)⟩,⟨(R u96 Z1560 96),(R (R Z3025 u51 51) u57 57),(R (R Z7609 u37 37) u101 101),(R u96 Z1560 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 (R u65 Z1695 65) 113),Z3115,(R (R Z7777 u54 54) u118 118)⟩,⟨(R u75 Z542 75),(R u48 Z2041 48),Z3530,(R u75 Z542 75)⟩,⟨Z1016,(R u112 Z2285 112),Z3863,Z1016⟩,⟨Z1360,(R u113 Z2617 113),(R (R Z7099 u37 37) u101 101),Z1360⟩⟩,⟨⟨(R Z188 u67 67),(R (R Z1788 u3 3) u51 51),(R (R Z3262 u119 119) u128 128),(R (R Z7817 u37 37) u101 101)⟩,⟨Z628,Z2131,Z3632,Z628⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u48 Z2359 48),Z4303,(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u96 Z1444 96),Z2679,(R (R Z7406 u54 54) u118 118),(R u96 Z1444 96)⟩⟩,⟨⟨Z291,Z1834,Z3357,Z291⟩,⟨(R u75 Z767 75),(R Z2185 u74 74),Z3716,(R u75 Z767 75)⟩,⟨(R u85 Z1177 85),(R u112 Z2433 112),(R (R Z6810 u37 37) u101 101),(R u85 Z1177 85)⟩,⟨(R u85 Z1512 85),Z2946,(R (R Z7540 u37 37) u101 101),(R u85 Z1512 85)⟩⟩,⟨⟨Z354,(R Z1972 u101 101),Z3451,Z354⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u75 Z2230 75),Z3793,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1247 96),(R u113 Z2509 113),(R (R Z6966 u54 54) u118 118),(R u96 Z1247 96)⟩,⟨(R u96 Z1601 96),Z3048,(R (R Z7626 u54 54) u118 118),(R u96 Z1601 96)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1735 u2 2) u50 50),(R Z3152 u117 117),(R (R Z7800 u37 37) u101 101)⟩,⟨(R u75 Z557 75),(R u112 Z2065 112),Z3560,(R u75 Z557 75)⟩,⟨Z1023,(R Z2319 u37 37),Z3869,Z1023⟩,⟨(R Z1385 u11 11),Z2647,(R (R Z7140 u54 54) u118 118),(R Z1385 u11 11)⟩⟩,⟨⟨(R Z192 u67 67),Z1797,Z3321,(R (R Z7834 u54 54) u118 118)⟩,⟨Z660,Z2136,Z3641,Z660⟩,⟨Z1095,(R u112 Z2377 112),Z4443,Z1095⟩,⟨(R u96 Z1451 96),(R u55 Z2797 55),(R (R Z7453 u37 37) u101 101),(R u96 Z1451 96)⟩⟩,⟨⟨Z304,Z1848,Z3385,Z304⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z2189,Z3756,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1191,(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z6856 u37 37) u101 101),Z1191⟩,⟨(R u32 Z1535 32),Z2994,(R (R Z7545 u37 37) u101 101),(R u32 Z1535 32)⟩⟩,⟨⟨Z386,(R u55 Z1994 55),Z3493,Z386⟩,⟨(R (R Z985 u67 67) u81 81),(R u75 Z2235 75),Z3821,(R (R Z985 u67 67) u81 81)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R u113 Z2550 113),(R (R Z7009 u37 37) u101 101),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u96 Z1607 96),Z3052,(R (R (R (R Z7743 u37 37) u54 54) u101 101) u118 118),(R u96 Z1607 96)⟩⟩⟩,⟨⟨⟨Z161,Z1751,Z3191,(R (R Z7805 u37 37) u101 101)⟩,⟨(R u75 (R Z564 u67 67) 75),(R u112 Z2073 112),Z3589,(R u75 (R Z564 u67 67) 75)⟩,⟨Z1029,Z2334,Z3878,Z1029⟩,⟨(R Z1408 u89 89),(R (R Z2651 u50 50) u51 51),(R (R (R (R Z7147 u37 37) u54 54) u101 101) u118 118),(R Z1408 u89 89)⟩⟩,⟨⟨Z247,(R Z1815 u67 67),Z3326,Z247⟩,⟨Z671,(R u10 Z2151 10),Z3649,Z671⟩,⟨(R u85 Z1126 85),(R u112 Z2387 112),Z4727,(R u85 Z1126 85)⟩,⟨Z1466,(R (R (R Z2890 u118 118) u119 119) u128 128),(R (R Z7474 u54 54) u118 118),Z1466⟩⟩,⟨⟨Z336,Z1854,Z3418,Z336⟩,⟨Z927,(R Z2212 u11 11),Z3762,Z927⟩,⟨(R u96 Z1232 96),(R u112 Z2477 112),(R (R Z6861 u37 37) u101 101),(R u96 Z1232 96)⟩,⟨(R u96 Z1549 96),Z3009,(R (R Z7597 u37 37) u101 101),(R u96 Z1549 96)⟩⟩,⟨⟨(R Z405 u80 80),Z2021,Z3500,(R Z405 u80 80)⟩,⟨Z990,(R u48 Z2261 48),Z3848,Z990⟩,⟨(R u25 (R u10 Z1315 10) 25),(R u113 Z2557 113),(R (R Z7014 u37 37) u101 101),(R u25 (R u10 Z1315 10) 25)⟩,⟨(R u96 Z1645 96),(R Z3078 u64 64),(R (R Z7749 u54 54) u118 118),(R u96 Z1645 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u49 (R u1 Z1669 1) 49),Z3105,(R (R (R (R Z7771 u37 37) u54 54) u101 101) u118 118)⟩,⟨(R u10 Z478 10),(R (R Z2029 u101 101) u119 119),Z3510,(R u10 Z478 10)⟩,⟨Z1005,(R u112 Z2279 112),Z3856,Z1005⟩,⟨Z1351,(R u113 Z2605 113),(R (R Z7077 u54 54) u118 118),Z1351⟩⟩,⟨⟨Z183,Z1762,Z3256,(R (R (R (R Z7811 u37 37) u54 54) u101 101) u118 118)⟩,⟨(R (R Z617 u74 74) u80 80),(R (R Z2108 u9 9) u57 57),Z3615,(R (R Z617 u74 74) u80 80)⟩,⟨Z1039,(R u48 Z2350 48),Z4139,Z1039⟩,⟨(R u32 Z1431 32),Z2676,(R (R Z7158 u54 54) u118 118),(R u32 Z1431 32)⟩⟩,⟨⟨(R Z270 u2 2),Z1822,Z3339,(R Z270 u2 2)⟩,⟨Z724,Z2170,Z3703,Z724⟩,⟨(R u55 Z1155 55),(R u112 Z2429 112),(R (R Z6740 u37 37) u101 101),(R u55 Z1155 55)⟩,⟨(R u85 Z1501 85),(R u113 Z2930 113),Z7500,(R u85 Z1501 85)⟩⟩,⟨⟨(R Z350 u69 69),Z1870,Z3445,(R Z350 u69 69)⟩,⟨Z936,Z2226,Z3771,Z936⟩,⟨(R u96 Z1242 96),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z6941 u54 54) u118 118),(R u96 Z1242 96)⟩,⟨(R u32 Z1573 32),Z3035,(R (R Z7610 u37 37) u101 101),(R u32 Z1573 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u113 (R u65 Z1701 65) 113),Z3119,(R (R Z7790 u54 54) u118 118)⟩,⟨(R u75 Z548 75),(R u112 Z2058 112),Z3553,(R u75 Z548 75)⟩,⟨Z1017,(R u112 Z2286 112),Z3864,Z1017⟩,⟨(R u25 Z1371 25),Z2628,(R (R Z7129 u37 37) u101 101),(R u25 Z1371 25)⟩⟩,⟨⟨(R Z189 u67 67),(R (R Z1789 u3 3) u51 51),Z3317,(R (R Z7818 u54 54) u118 118)⟩,⟨Z638,Z2133,Z3633,Z638⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u48 Z2364 48),Z4371,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u96 Z1445 96),Z2680,Z7410,(R u96 Z1445 96)⟩⟩,⟨⟨(R Z294 u69 69),Z1845,Z3372,(R Z294 u69 69)⟩,⟨(R u75 Z768 75),(R Z2186 u74 74),Z3719,(R u75 Z768 75)⟩,⟨(R u85 Z1185 85),(R u112 Z2435 112),Z6817,(R u85 Z1185 85)⟩,⟨(R Z1515 u89 89),(R (R Z2970 u50 50) u57 57),(R (R (R (R Z7541 u37 37) u54 54) u101 101) u118 118),(R Z1515 u89 89)⟩⟩,⟨⟨Z359,(R (R Z1974 u101 101) u118 118),Z3456,Z359⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u75 Z2231 75),Z3794,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u25 Z1255 25),(R u113 Z2512 113),(R (R Z6993 u37 37) u101 101),(R u25 Z1255 25)⟩,⟨(R u96 Z1603 96),Z3049,(R (R Z7733 u37 37) u101 101),(R u96 Z1603 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1736 u2 2) u50 50),(R Z3153 u117 117),(R (R Z7801 u37 37) u101 101)⟩,⟨(R u75 (R Z560 u67 67) 75),(R u112 Z2067 112),Z3561,(R u75 (R Z560 u67 67) 75)⟩,⟨Z1024,Z2327,Z3871,Z1024⟩,⟨(R u75 Z1394 75),Z2648,Z7143,(R u75 Z1394 75)⟩⟩,⟨⟨(R u1 Z195 1),Z1812,Z3322,(R u1 Z195 1)⟩,⟨(R Z665 u69 69),Z2144,Z3642,(R Z665 u69 69)⟩,⟨(R (R Z1119 u21 21) u54 54),(R u112 Z2378 112),Z4575,(R (R Z1119 u21 21) u54 54)⟩,⟨(R u96 Z1452 96),(R u55 (R Z2813 u51 51) 55),(R (R Z7456 u54 54) u118 118),(R u96 Z1452 96)⟩⟩,⟨⟨(R Z323 u3 3),Z1851,Z3388,(R Z323 u3 3)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2191,Z3758,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1199 u119 119),(R u112 Z2472 112),(R (R Z6857 u37 37) u101 101),(R Z1199 u119 119)⟩,⟨(R u96 Z1546 96),Z2996,(R (R Z7558 u54 54) u118 118),(R u96 Z1546 96)⟩⟩,⟨⟨Z392,Z1995,Z3495,Z392⟩,⟨(R (R Z986 u67 67) u81 81),(R u48 Z2247 48),Z3823,(R (R Z986 u67 67) u81 81)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R u113 Z2551 113),(R (R Z7010 u37 37) u101 101),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u96 Z1608 96),Z3054,(R (R Z7745 u37 37) u101 101),(R u96 Z1608 96)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z1756,(R (R Z3208 u118 118) u128 128),(R (R Z7806 u37 37) u101 101)⟩,⟨Z565,(R u112 Z2074 112),Z3595,Z565⟩,⟨Z1030,Z2340,Z3879,Z1030⟩,⟨Z1413,(R (R Z2652 u50 50) u51 51),(R (R Z7149 u37 37) u101 101),Z1413⟩⟩,⟨⟨Z251,(R Z1817 u67 67),Z3327,Z251⟩,⟨(R u10 Z676 10),(R u10 Z2156 10),Z3651,(R u10 Z676 10)⟩,⟨(R u85 Z1127 85),(R u112 Z2388 112),Z4831,(R u85 Z1127 85)⟩,⟨(R u25 Z1473 25),(R (R Z2892 u118 118) u128 128),(R (R Z7480 u54 54) u118 118),(R u25 Z1473 25)⟩⟩,⟨⟨Z346,Z1856,Z3420,Z346⟩,⟨(R Z931 u81 81),(R Z2214 u11 11),Z3763,(R Z931 u81 81)⟩,⟨(R u96 Z1235 96),(R u112 Z2478 112),(R (R Z6862 u37 37) u101 101),(R u96 Z1235 96)⟩,⟨(R u96 Z1556 96),(R (R Z3020 u51 51) u57 57),(R (R Z7605 u37 37) u101 101),(R u96 Z1556 96)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R (R Z2024 u101 101) u119 119),Z3501,(R u75 (R u65 Z443 65) 75)⟩,⟨Z991,(R u112 Z2269 112),Z3849,Z991⟩,⟨(R u25 Z1316 25),(R u113 Z2558 113),(R (R Z7015 u37 37) u101 101),(R u25 Z1316 25)⟩,⟨(R u96 Z1648 96),Z3080,(R (R Z7754 u54 54) u118 118),(R u96 Z1648 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u49 (R u1 Z1675 1) 49),Z3109,(R (R Z7774 u37 37) u101 101)⟩,⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R u48 Z2035 48),Z3515,(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨Z1014,(R u112 Z2280 112),Z3860,Z1014⟩,⟨(R (R Z1357 u74 74) u89 89),(R u113 Z2615 113),(R (R Z7087 u37 37) u101 101),(R (R Z1357 u74 74) u89 89)⟩⟩,⟨⟨Z185,Z1763,(R (R Z3258 u119 119) u128 128),(R (R Z7815 u37 37) u101 101)⟩,⟨Z618,(R (R Z2109 u9 9) u57 57),Z3616,Z618⟩,⟨Z1040,(R u48 Z2351 48),Z4275,Z1040⟩,⟨(R u32 Z1432 32),Z2677,(R (R Z7166 u54 54) u118 118),(R u32 Z1432 32)⟩⟩,⟨⟨Z284,Z1824,Z3351,Z284⟩,⟨(R u75 Z761 75),Z2176,Z3704,(R u75 Z761 75)⟩,⟨(R u55 Z1167 55),(R u112 Z2431 112),(R (R Z6788 u54 54) u118 118),(R u55 Z1167 55)⟩,⟨(R u85 Z1506 85),(R u113 Z2933 113),(R (R Z7523 u37 37) u101 101),(R u85 Z1506 85)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1924,Z3446,(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z958 u17 17) u51 51),(R u75 Z2228 75),Z3773,(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1244 96),(R u113 Z2506 113),(R (R Z6951 u37 37) u101 101),(R u96 Z1244 96)⟩,⟨(R u96 Z1599 96),Z3046,(R (R Z7611 u37 37) u101 101),(R u96 Z1599 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u113 (R u65 Z1705 65) 113),Z3121,(R (R Z7797 u37 37) u101 101)⟩,⟨(R u75 Z550 75),(R u112 Z2061 112),Z3555,(R u75 Z550 75)⟩,⟨Z1018,Z2295,Z3866,Z1018⟩,⟨(R u25 Z1373 25),Z2645,(R (R Z7132 u54 54) u118 118),(R u25 Z1373 25)⟩⟩,⟨⟨(R Z190 u67 67),(R (R Z1791 u3 3) u51 51),Z3319,(R (R Z7824 u54 54) u118 118)⟩,⟨(R Z639 u9 9),Z2134,Z3637,(R Z639 u9 9)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R u112 Z2375 112),Z4395,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u96 Z1446 96),(R u55 (R u49 Z2692 49) 55),(R (R Z7445 u37 37) u101 101),(R u96 Z1446 96)⟩⟩,⟨⟨(R Z296 u69 69),Z1846,Z3375,(R Z296 u69 69)⟩,⟨(R Z774 u80 80),(R Z2187 u74 74),Z3733,(R Z774 u80 80)⟩,⟨(R u85 Z1186 85),(R u112 Z2436 112),(R (R Z6840 u37 37) u101 101),(R u85 Z1186 85)⟩,⟨(R u32 Z1521 32),(R (R Z2971 u50 50) u57 57),(R (R Z7543 u37 37) u101 101),(R u32 Z1521 32)⟩⟩,⟨⟨Z365,Z1977,Z3488,Z365⟩,⟨Z980,Z2232,Z3799,Z980⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u113 Z2513 113),(R (R Z7001 u37 37) u101 101),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u96 Z1604 96),Z3050,(R (R Z7741 u37 37) u101 101),(R u96 Z1604 96)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z1737 u2 2) u50 50),(R Z3157 u117 117),(R (R Z7802 u37 37) u101 101)⟩,⟨(R u75 (R Z562 u67 67) 75),(R u112 Z2070 112),Z3572,(R u75 (R Z562 u67 67) 75)⟩,⟨Z1025,Z2328,Z3875,Z1025⟩,⟨(R u75 Z1403 75),(R (R Z2649 u50 50) u51 51),(R (R Z7145 u37 37) u101 101),(R u75 Z1403 75)⟩⟩,⟨⟨(R u1 Z199 1),(R Z1813 u67 67),Z3323,(R u1 Z199 1)⟩,⟨(R Z669 u69 69),(R u10 Z2145 10),Z3644,(R Z669 u69 69)⟩,⟨(R u85 Z1122 85),(R u112 Z2385 112),Z4579,(R u85 Z1122 85)⟩,⟨(R u96 Z1456 96),(R (R (R Z2887 u118 118) u119 119) u128 128),(R (R (R (R Z7463 u37 37) u54 54) u101 101) u118 118),(R u96 Z1456 96)⟩⟩,⟨⟨(R Z326 u3 3),Z1852,Z3412,(R Z326 u3 3)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2200,Z3759,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1212 32),(R u112 Z2473 112),(R (R (R (R Z6858 u37 37) u54 54) u101 101) u118 118),(R u32 Z1212 32)⟩,⟨(R u96 Z1547 96),Z2997,(R (R Z7560 u54 54) u118 118),(R u96 Z1547 96)⟩⟩,⟨⟨(R Z403 u80 80),(R u55 Z1996 55),Z3496,(R Z403 u80 80)⟩,⟨(R (R Z988 u67 67) u81 81),(R u48 Z2253 48),Z3842,(R (R Z988 u67 67) u81 81)⟩,⟨Z1307,(R u113 Z2552 113),(R (R (R (R Z7011 u37 37) u54 54) u101 101) u118 118),Z1307⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R Z3075 u64 64),(R (R Z7746 u37 37) u101 101),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z1759,(R (R Z3210 u118 118) u128 128),(R (R Z7807 u37 37) u101 101)⟩,⟨(R (R Z590 u11 11) u16 16),(R u112 Z2076 112),Z3596,(R (R Z590 u11 11) u16 16)⟩,⟨Z1031,(R Z2343 u101 101),Z3881,Z1031⟩,⟨(R u32 Z1418 32),Z2673,(R (R Z7150 u37 37) u101 101),(R u32 Z1418 32)⟩⟩,⟨⟨Z256,Z1818,Z3328,Z256⟩,⟨(R Z695 u16 16),Z2164,Z3697,(R Z695 u16 16)⟩,⟨(R u85 Z1129 85),(R u112 Z2389 112),Z5634,(R u85 Z1129 85)⟩,⟨(R u25 Z1485 25),(R u113 Z2921 113),(R (R Z7481 u54 54) u118 118),(R u25 Z1485 25)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1860,Z3434,(R (R Z347 u67 67) u69 69)⟩,⟨(R Z932 u81 81),Z2217,Z3765,(R Z932 u81 81)⟩,⟨(R u96 Z1236 96),(R u112 Z2481 112),(R (R Z6864 u54 54) u118 118),(R u96 Z1236 96)⟩,⟨(R u96 Z1558 96),(R (R Z3021 u51 51) u57 57),(R (R Z7606 u37 37) u101 101),(R u96 Z1558 96)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R Z2025 u101 101),Z3503,(R u75 (R u65 Z447 65) 75)⟩,⟨Z992,(R u112 Z2273 112),Z3852,Z992⟩,⟨(R u25 (R u10 Z1317 10) 25),(R Z2574 u118 118),(R (R Z7017 u54 54) u118 118),(R u25 (R u10 Z1317 10) 25)⟩,⟨(R u96 Z1652 96),(R Z3099 u128 128),(R (R Z7760 u54 54) u118 118),(R u96 Z1652 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14109 ok14109)
