import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s43103 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 3441021) (lf 16509747268) (lf 141841429446666)) (node (lf 134153036562613) (lf 6346436649659320827928) (lf 134153036562613) (lf 134153036562613)) (node (lf 103366625961301253300994070) (lf 17248600134) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136904835801273) (lf 78070829056014) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 82209907429036952849072140) (lf 900809546141335580) (lf 135247849734194) (lf 82209907429036952849072140)) (node (lf 8389107771) (lf 8043591156435308150824) (lf 8389107771) (lf 8389107771)) (node (lf 6241755165) (lf 675614713446580232) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099197104318) (lf 891795194289471510) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14698111123) (lf 900827139535339566) (lf 9076861061328427384936) (lf 14698111123)) (node (lf 1630279) (lf 9371909854331165917228) (lf 1630279) (lf 1630279)) (node (lf 1117024664621220008) (lf 8560199052099731406856) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3227941) (lf 9002920919765170602010) (lf 3227941) (lf 3227941))) (node (node (lf 59926403915789) (lf 963880282359513160) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 1080973869248528456) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846348531) (lf 1125976880844259340) (lf 16846348531) (lf 16846348531)) (node (lf 3457359) (lf 1099009158747635748) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1188989886728962057) (lf 810737552788455440) (lf 137452510462026) (lf 1188989886728962057)) (node (lf 93696104730989123407757334) (lf 7822239225953552613400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 135247849472033) (lf 1777753) (lf 1777753)) (node (lf 13946297033705294348346) (lf 1071934784022396942) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 936845489248256136) (lf 783718705078321192) (lf 1126010965704917060) (lf 936845489248256136)) (node (lf 16980091037) (lf 7896161319033439420456) (lf 16980091037) (lf 16980091037)) (node (lf 1056863) (lf 891787497707962376) (lf 1056863) (lf 1056863)) (node (lf 3252619) (lf 7453376400973216923670) (lf 3252619) (lf 3252619))) (node (node (lf 14966546575) (lf 918833290969448500) (lf 14966546575) (lf 14966546575)) (node (lf 99135754527527676485877828) (lf 7822239241346715402292) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13429788193594314408012) (lf 8707502790911056789516) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3359023) (lf 13556596772) (lf 3359023) (lf 3359023))) (node (node (lf 131404458745999) (lf 116559171977294) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465358) (lf 1144050653250650190) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664461525) (lf 1107962482066604044) (lf 139104664461525) (lf 139104664461525)) (node (lf 3408225) (lf 111055640870950) (lf 3408225) (lf 3408225)))) (node (node (node (lf 5033385995) (lf 734172511369134104) (lf 134156391448686) (lf 5033385995)) (node (lf 3825541145) (lf 6641602571436743295004) (lf 3825541145) (lf 3825541145)) (node (lf 16711885013) (lf 1157554860163170378) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658419772) (lf 10066624534) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 152837888065559) (lf 981877088682983464) (lf 9224281872839343685702) (lf 152837888065559)) (node (lf 1564847) (lf 7822230229749414133804) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 1107960283042988040) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 84665751076890) (lf 3244301) (lf 3244301))) (node (node (lf 29140078370853) (lf 900827140072210486) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044953874766045320) (lf 9298113875234985246772) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 61030076637231) (lf 76971317166092) (lf 61030076637231) (lf 61030076637231)) (node (lf 3350935) (lf 135247849472036) (lf 3350935) (lf 3350935))) (node (node (lf 7583703057) (lf 1135023665269669972) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 9396297740) (lf 16174948553) (lf 16174948553)) (node (lf 1684412239320891446) (lf 909805195020763150) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3244399) (lf 1098987168514752550) (lf 3244399) (lf 3244399)))) (node (node (node (lf 112711552835717) (lf 954852741401444376) (lf 1044943972181000242) (lf 112711552835717)) (node (lf 67624059232307) (lf 7379535384781250838556) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003676356811) (lf 630578717978099720) (lf 138003676356811) (lf 138003676356811)) (node (lf 69826975227967) (lf 1044917583901671446) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 118757524684936) (lf 918841537910636588) (lf 1098989367538106442) (lf 118757524684936)) (node (lf 1515697) (lf 7896107278036934131756) (lf 1515697) (lf 1515697)) (node (lf 1621361844068098120) (lf 1044909887320375304) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3326231) (lf 127553684439066) (lf 3326231) (lf 3326231))) (node (node (lf 57727112241161) (lf 900827140340645946) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 9371900852629469298742) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192107217) (lf 108861046964236) (lf 132507192107217) (lf 132507192107217)) (node (lf 3293511) (lf 111056177938468) (lf 3293511) (lf 3293511))) (node (node (lf 1482805) (lf 1135039055815114787) (lf 1482805) (lf 1482805)) (node (lf 7852433477) (lf 8657453092) (lf 7852433477) (lf 7852433477)) (node (lf 2039929) (lf 9530130446) (lf 2039929) (lf 2039929)) (node (lf 3342711) (lf 13288128562) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1335443) (lf 3359103) (lf 127556637229126) (lf 1335443)) (node (lf 31339772698647) (lf 9371702677753190219800) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 671777) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302006923448) (lf 891790797048430606) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 97316511015053) (lf 107212853329948) (lf 1108013059601662002) (lf 97316511015053)) (node (lf 4094009373) (lf 7896026211044618059816) (lf 4094009373) (lf 4094009373)) (node (lf 6376087631) (lf 7305586267904576503816) (lf 6376087631) (lf 6376087631)) (node (lf 1056893) (lf 1062931982679687190) (lf 1056893) (lf 1056893))) (node (node (lf 1946378253) (lf 954858789453594670) (lf 1946378253) (lf 1946378253)) (node (lf 1468220762757849154) (lf 8855337970971087274030) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 8255299691) (lf 1044909887320637448) (lf 8255299691) (lf 8255299691)) (node (lf 3162407) (lf 3355754532) (lf 3162407) (lf 3162407))) (node (node (lf 103365905588364) (lf 1135017068199903304) (lf 103365905588364) (lf 103365905588364)) (node (lf 130306155323533) (lf 1135019264605536332) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727597867061) (lf 1062926485121695756) (lf 68727597867061) (lf 68727597867061)) (node (lf 3227987) (lf 557094) (lf 3227987) (lf 3227987)))) (node (node (node (lf 110512261177481) (lf 918823943845543952) (lf 16375513170) (lf 110512261177481)) (node (lf 135252682408119) (lf 7822257240352062128152) (lf 135252682408119) (lf 135252682408119)) (node (lf 5973401625) (lf 8657715268) (lf 5973401625) (lf 5973401625)) (node (lf 139105067229403) (lf 8781695092272004923406) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 3557007385) (lf 819747502097350696) (lf 1062977062656868420) (lf 3557007385)) (node (lf 4228341807) (lf 8043744278822639026216) (lf 4228341807) (lf 4228341807)) (node (lf 761889) (lf 1071931485487136776) (lf 761889) (lf 761889)) (node (lf 3318163) (lf 9076689879462610255894) (lf 3318163) (lf 3318163))) (node (node (lf 14966841487) (lf 954870335466537012) (lf 14966841487) (lf 14966841487)) (node (lf 128107132035271) (lf 7896044232040197341236) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104396091565) (lf 675616914483101708) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195187) (lf 15972810788) (lf 3195187) (lf 3195187))) (node (node (lf 1071961176731410574) (lf 119857706909774) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465225) (lf 9298239996915272777818) (lf 5436465225) (lf 5436465225)) (node (lf 9298276040563618513076) (lf 8781713105571002810380) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3514795) (lf 134148203626534) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42333143932939) (lf 878296495538143256) (lf 137455329034356) (lf 42333143932939)) (node (lf 12416639145) (lf 7822194192156302082076) (lf 12416639145) (lf 12416639145)) (node (lf 16711884953) (lf 141304022384722) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245805) (lf 909809593067274262) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429659287) (lf 1134999476013858856) (lf 1098987168514850886) (lf 14429659287)) (node (lf 499761) (lf 9150395803058917769260) (lf 499761) (lf 499761)) (node (lf 1990819) (lf 111059801817096) (lf 1990819) (lf 1990819)) (node (lf 3408145) (lf 1098962979258662938) (lf 3408145) (lf 3408145))) (node (node (lf 1315079681179164706) (lf 954870335600754742) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 43435877294091) (lf 9371927873127721943092) (lf 43435877294091) (lf 43435877294091)) (node (lf 17047617775) (lf 1107962482066227212) (lf 17047617775) (lf 17047617775)) (node (lf 3473729) (lf 5503483940) (lf 3473729) (lf 3473729))) (node (node (lf 16174686383) (lf 1080981569252753494) (lf 16174686383) (lf 16174686383)) (node (lf 50033618231379) (lf 1157554856002420748) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775538359) (lf 9529769998) (lf 136905775538359) (lf 136905775538359)) (node (lf 3441009) (lf 1098989367538040870) (lf 3441009) (lf 3441009)))) (node (node (node (lf 918828891648401540) (lf 1080953530968047640) (lf 1107994367903711282) (lf 918828891648401540)) (node (lf 94905178124558541550665754) (lf 7822338307344378200092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122060489179290) (lf 9076428662987640897544) (lf 122060489179290) (lf 122060489179290)) (node (lf 115457138711704186097745982) (lf 10066739222) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1269787) (lf 963864889196724268) (lf 9224434997425697816650) (lf 1269787)) (node (lf 565315) (lf 7822338316140471222316) (lf 565315) (lf 565315)) (node (lf 136905372803301) (lf 891787497708224520) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473689) (lf 135250265948186) (lf 3473689) (lf 3473689))) (node (node (lf 57727112224777) (lf 963872585778118714) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 9372080996614564446262) (lf 1679437) (lf 1679437)) (node (lf 132507191877809) (lf 129751768203276) (lf 132507191877809) (lf 132507191877809)) (node (lf 3539273) (lf 1107996566926999588) (lf 3539273) (lf 3539273))) (node (node (lf 64324987412517) (lf 1135043456478969976) (lf 64324987412517) (lf 64324987412517)) (node (lf 1999061) (lf 141302814277668) (lf 1999061) (lf 1999061)) (node (lf 113643749955258445950812216) (lf 134149948997646) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3449251) (lf 15838576690) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 9396355205) (lf 3506559) (lf 135253218738246) (lf 9396355205)) (node (lf 65425170161715) (lf 6715425574329711493144) (lf 65425170161715) (lf 65425170161715)) (node (lf 135804653068439) (lf 17248911468) (lf 135804653068439) (lf 135804653068439)) (node (lf 69827377979451) (lf 9076689875064563744782) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 114910844559503) (lf 963877533110681628) (lf 1108016358136594482) (lf 114910844559503)) (node (lf 12685107373) (lf 900812289685913640) (lf 12685107373) (lf 12685107373)) (node (lf 8523604047) (lf 9076473698983914684424) (lf 8523604047) (lf 8523604047)) (node (lf 2105597) (lf 891795194289618966) (lf 2105597) (lf 2105597))) (node (node (lf 10537353356) (lf 1116988376039227438) (lf 10537353356) (lf 10537353356)) (node (lf 1646665) (lf 1116988373153202222) (lf 1646665) (lf 1646665)) (node (lf 62129722712109) (lf 8781695088973470040072) (lf 62129722712109) (lf 62129722712109)) (node (lf 3309863) (lf 5503238180) (lf 3309863) (lf 3309863))) (node (node (lf 129754989961356) (lf 954875284275494988) (lf 129754989961356) (lf 129754989961356)) (node (lf 129756131049612) (lf 9298113888429124780108) (lf 129756131049612) (lf 129756131049612)) (node (lf 1675405039931916340) (lf 7453376395475658784780) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3359063) (lf 15570108454) (lf 3359063) (lf 3359063)))) (node (node (node (lf 900812294115631236) (lf 963859940119330832) (lf 130857453863016) (lf 900812294115631236)) (node (lf 1515577) (lf 7896107267041817853976) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 134148203773985) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663513306) (lf 9003074035555431710734) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 151736094523416) (lf 900812295390167080) (lf 1108015258624950340) (lf 151736094523416)) (node (lf 8523341871) (lf 783720898397323308) (lf 8523341871) (lf 8523341871)) (node (lf 1827025) (lf 74770146443272) (lf 1827025) (lf 1827025)) (node (lf 3449251) (lf 1071939182068908054) (lf 3449251) (lf 3449251))) (node (node (lf 122058542596238) (lf 981891933230809140) (lf 122058542596238) (lf 122058542596238)) (node (lf 128106595147913) (lf 7896107282434980642868) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135039063399366828) (lf 84671790792716) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3326259) (lf 4563812388) (lf 3326259) (lf 3326259))) (node (node (lf 3288719401) (lf 139648916504654) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 9372081028500401651824) (lf 7583965261) (lf 7583965261)) (node (lf 9298276040562678857908) (lf 9076897039547911536652) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3228003) (lf 127550328700966) (lf 3228003) (lf 3228003)))) (node (node (node (lf 42334217707533) (lf 819744752580083736) (lf 5503483954) (lf 42334217707533)) (node (lf 12416622745) (lf 7527082315773431414812) (lf 12416622745) (lf 12416622745)) (node (lf 52232909905995) (lf 1157555961956515948) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153060609606975724) (lf 1098960780235407382) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1253401) (lf 810742501865848876) (lf 9003056051943247773766) (lf 1253401)) (node (lf 96718788214909369626001440) (lf 7527091331768779194412) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16443580645) (lf 130851011411976) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 84667898576922) (lf 3522833) (lf 3522833))) (node (node (lf 1324083581899038754) (lf 981891933365026870) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 58829979639883) (lf 7379535399074901999670) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 909804095509151756) (lf 1974385) (lf 1974385)) (node (lf 3178821) (lf 137447141310500) (lf 3178821) (lf 3178821))) (node (node (lf 11879653521) (lf 1135024766928781398) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157846519874) (lf 909805195020738574) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 140204310421719) (lf 1062927584633077774) (lf 140204310421719) (lf 140204310421719)) (node (lf 3539313) (lf 1071984262045827110) (lf 3539313) (lf 3539313)))) (node (node (node (lf 25839664226315) (lf 1144003925751349272) (lf 1062960569982206002) (lf 25839664226315)) (node (lf 104466222637210) (lf 8043735265026314502172) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241869909) (lf 639585917232857096) (lf 6241869909) (lf 6241869909)) (node (lf 140204578889919) (lf 10067001366) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 50031738707979) (lf 1116987276527599660) (lf 1062977062656868434) (lf 50031738707979)) (node (lf 1630403) (lf 9298077842039919706156) (lf 1630403) (lf 1630403)) (node (lf 136905372803273) (lf 1071931485487398920) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375389) (lf 1062934181702942746) (lf 3375389) (lf 3375389))) (node (node (lf 128105521160329) (lf 1116994973108994106) (lf 128105521160329) (lf 128105521160329)) (node (lf 42336231399437) (lf 9371900854828492554298) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789224625) (lf 137448349712396) (lf 132506789224625) (lf 132506789224625)) (node (lf 3293515) (lf 134148203888676) (lf 3293515) (lf 3293515))) (node (node (lf 64325524299813) (lf 7822122127965194256400) (lf 64325524299813) (lf 64325524299813)) (node (lf 65426915254355) (lf 311329) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775554777) (lf 891790796242960398) (lf 136905775554777) (lf 136905775554777)) (node (lf 3187075) (lf 16778215474) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 40134926016521) (lf 734172510832263184) (lf 129755928952906) (lf 40134926016521)) (node (lf 34638307581975) (lf 7822230218754297856024) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568621101206) (lf 17249026170) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 69827243630651) (lf 8781559984283183562766) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 114910844559497) (lf 1134996726765027356) (lf 108857154650180) (lf 114910844559497)) (node (lf 12685058205) (lf 7822338313941447966760) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 74769341120520) (lf 17114587351) (lf 17114587351)) (node (lf 3187075) (lf 1071939182068793366) (lf 3187075) (lf 3187075))) (node (node (lf 10403111055) (lf 878301994975412276) (lf 10403111055) (lf 10403111055)) (node (lf 40136939708425) (lf 9298239972726016966702) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930637) (lf 9003083039456151584776) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375405) (lf 137447141064740) (lf 3375405) (lf 3375405))) (node (node (lf 61026184060967) (lf 1080976071694614604) (lf 61026184060967) (lf 61026184060967)) (node (lf 43435743043599) (lf 9372062994310682837068) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028069) (lf 9076707888363561631756) (lf 139104933028069) (lf 139104933028069)) (node (lf 3490139) (lf 16509747238) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1812045835) (lf 1080953530431176720) (lf 130857722298476) (lf 1812045835)) (node (lf 8120639543) (lf 9371864807339775852568) (lf 8120639543) (lf 8120639543)) (node (lf 14564384969) (lf 1157554859894734918) (lf 14564384969) (lf 14564384969)) (node (lf 1144052310303523002) (lf 9076897040647423164430) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1237015) (lf 92369916117032) (lf 909835981883523142) (lf 1237015)) (node (lf 17114325179) (lf 6862999537914772619308) (lf 17114325179) (lf 17114325179)) (node (lf 2105553) (lf 74772293926920) (lf 2105553) (lf 2105553)) (node (lf 3178761) (lf 9076870023447705403414) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 1144013272338382900) (lf 1335331) (lf 1335331)) (node (lf 972891882211819656) (lf 8855355988668131672116) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 69826572574827) (lf 9395535884) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359035) (lf 127550328553508) (lf 3359035) (lf 3359035))) (node (node (lf 3288702993) (lf 1080980469741125716) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 1157554855733985288) (lf 7583965201) (lf 7583965201)) (node (lf 66528440148023) (lf 675618014934253582) (lf 66528440148023) (lf 66528440148023)) (node (lf 3178857) (lf 108857154650150) (lf 3178857) (lf 3178857)))) (node (node (node (lf 95117487743109) (lf 900809545872900120) (lf 134148203774002) (lf 95117487743109)) (node (lf 16711622809) (lf 6863008536317934354460) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694811) (lf 1157562559697469558) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609204256956) (lf 82467935797270) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 119307280507017) (lf 837764099630121004) (lf 9076870049835984470086) (lf 119307280507017)) (node (lf 2105535) (lf 7527109346167288709164) (lf 2105535) (lf 2105535)) (node (lf 66528037642313) (lf 74771354501128) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326229) (lf 10335322138) (lf 3326229) (lf 3326229))) (node (node (lf 26940786663461) (lf 1144014369366392867) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385855918146) (lf 8043681236124437119030) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 111225898279995991998988336) (lf 1071933684510408716) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3293509) (lf 1071965570347876388) (lf 3293509) (lf 3293509))) (node (node (lf 32439284441139) (lf 1080983770423492698) (lf 32439284441139) (lf 32439284441139)) (node (lf 5704933445) (lf 294945) (lf 5704933445) (lf 5704933445)) (node (lf 1144050661371822262) (lf 9529868302) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 3342709) (lf 1126030756914511910) (lf 3342709) (lf 3342709)))) (node (node (node (lf 11678122127) (lf 783715955829489692) (lf 1126010965704917042) (lf 11678122127)) (node (lf 1548349) (lf 6641602578033813061672) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 8707502788712033533960) (lf 6241820749) (lf 6241820749)) (node (lf 140204310388927) (lf 134150485868566) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10537361555) (lf 878300895061114926) (lf 1108016358136594514) (lf 10537361555)) (node (lf 11953868503918762827842) (lf 7896161321232462676012) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1117024664621449416) (lf 8781541966586139164680) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3490077) (lf 7453376403172240179226) (lf 3490077) (lf 3490077))) (node (node (lf 127555698237576) (lf 918844288233209928) (lf 127555698237576) (lf 127555698237576)) (node (lf 59929625468997) (lf 9371927876426256826426) (lf 59929625468997) (lf 59929625468997)) (node (lf 9445818464106941382832) (lf 1062926485121548300) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3457357) (lf 1071984262045827108) (lf 3457357) (lf 3457357))) (node (node (lf 134153036562613) (lf 7526974227183351070744) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426781003847) (lf 2105394) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775325369) (lf 1098956382189010958) (lf 136905775325369) (lf 136905775325369)) (node (lf 3342715) (lf 15570108484) (lf 3342715) (lf 3342715)))))) (node (node (node (node (node (lf 1204357) (lf 3473789) (lf 16778215492) (lf 1204357)) (node (lf 1499191) (lf 6715371531134182948888) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 13556596769) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812360920) (lf 1044913185855406094) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 82209907429036952849072136) (lf 900827138327379996) (lf 1062977062656868402) (lf 82209907429036952849072136)) (node (lf 4094074925) (lf 9371756729744811786280) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 82472499068936) (lf 8389369885) (lf 8389369885)) (node (lf 9445881518900173848766) (lf 909809593067388950) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 14698373275) (lf 918829992434565166) (lf 9003083092232709718120) (lf 14698373275)) (node (lf 47834058006599) (lf 9371927868729675431980) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449976939) (lf 8707773004689676255240) (lf 7449976939) (lf 7449976939)) (node (lf 3260709) (lf 9076707896060143026202) (lf 3260709) (lf 3260709))) (node (node (lf 11068532865974057410572) (lf 981894680869027912) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306155323595) (lf 1144024264971239496) (lf 130306155323595) (lf 130306155323595)) (node (lf 137455464251635) (lf 891789696731480076) (lf 137455464251635) (lf 137455464251635)) (node (lf 3490127) (lf 1108016358136594468) (lf 3490127) (lf 3490127)))) (node (node (node (lf 110512261111941) (lf 819744752043212816) (lf 15570108498) (lf 110512261111941)) (node (lf 135802102669463) (lf 7896026202248525037592) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401685) (lf 141304022384690) (lf 5973401685) (lf 5973401685)) (node (lf 140204713140467) (lf 1098956382189273102) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 936845489248239752) (lf 878297596123529256) (lf 127550328815684) (lf 936845489248239752)) (node (lf 9298010295745849426076) (lf 8043735271623384268840) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 778273) (lf 909801896485879816) (lf 778273) (lf 778273)) (node (lf 3260675) (lf 891795195094941718) (lf 3260675) (lf 3260675))) (node (node (lf 14966841499) (lf 918841538447507508) (lf 14966841499) (lf 14966841499)) (node (lf 99135164195684672269221896) (lf 9371765743541136310324) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13429788193594314407980) (lf 8781289767206029213708) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3408175) (lf 671780) (lf 3408175) (lf 3408175))) (node (node (lf 104465417232526) (lf 116561319460942) (lf 104465417232526) (lf 104465417232526)) (node (lf 100949364644900102929432590) (lf 1144052852273938510) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664330421) (lf 8707908114877520871436) (lf 139104664330421) (lf 139104664330421)) (node (lf 3440993) (lf 5503336486) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1155085) (lf 756694357796782104) (lf 135255903092846) (lf 1155085)) (node (lf 8120639529) (lf 6715389547731715719196) (lf 8120639529) (lf 8120639529)) (node (lf 14564368537) (lf 1157559258209747018) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658288700) (lf 82466727821334) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893331) (lf 981891932425502760) (lf 1044943972181098566) (lf 10268893331)) (node (lf 17114325167) (lf 7896017206044386557996) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 9127215112) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 909811792090529818) (lf 3293453) (lf 3293453))) (node (node (lf 10773132750418941878306) (lf 918834390481076278) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1663051) (lf 9371900851529957670964) (lf 1663051) (lf 1663051)) (node (lf 69826438094895) (lf 1044912086343516172) (lf 69826438094895) (lf 69826438094895)) (node (lf 3375425) (lf 137447141163044) (lf 3375425) (lf 3375425))) (node (node (lf 11879702701) (lf 1135023667417153620) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 17248124940) (lf 14027399313) (lf 14027399313)) (node (lf 1684415537855774774) (lf 78070828793870) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3285391) (lf 1107994367903711270) (lf 3285391) (lf 3285391)))) (node (node (node (lf 112711552966797) (lf 954870333587488792) (lf 1062958370958917682) (lf 112711552966797)) (node (lf 34638576115739) (lf 7822257242551085383708) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245001371) (lf 8559919828922833928200) (lf 122610245001371) (lf 122610245001371)) (node (lf 115457138711704186634747998) (lf 1071939182068547606) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 118759605084310) (lf 94568939372588) (lf 1107996566927065162) (lf 118759605084310)) (node (lf 2105529) (lf 8043681230626878980140) (lf 2105529) (lf 2105529)) (node (lf 1621361844068098088) (lf 1071931485487251464) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3375385) (lf 129752707727386) (lf 3375385) (lf 3375385))) (node (node (lf 26940786647049) (lf 918836589504331834) (lf 26940786647049) (lf 26940786647049)) (node (lf 13691871426) (lf 8043744286519220420662) (lf 13691871426) (lf 13691871426)) (node (lf 132507192107185) (lf 111060070252556) (lf 132507192107185) (lf 132507192107185)) (node (lf 3342663) (lf 1044946171204288548) (lf 3342663) (lf 3342663))) (node (node (lf 31339638579237) (lf 1135039058432458864) (lf 31339638579237) (lf 31339638579237)) (node (lf 16376332501) (lf 17247535140) (lf 16376332501) (lf 16376332501)) (node (lf 66528440393833) (lf 127552879132686) (lf 66528440393833) (lf 66528440393833)) (node (lf 3375481) (lf 13556596786) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 129755660517446) (lf 1597587)) (node (lf 65424767508519) (lf 6641602569237720039448) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 1056850) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854496202495295672) (lf 8560181040999756775438) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 114908697059469) (lf 954852741669879836) (lf 1071986461069115442) (lf 114908697059469)) (node (lf 8389107757) (lf 9371765736944066543656) (lf 8389107757) (lf 8389107757)) (node (lf 8523604059) (lf 675614716399370248) (lf 8523604059) (lf 8523604059)) (node (lf 1056889) (lf 1098960780235522070) (lf 1056889) (lf 1056889))) (node (node (lf 4093878299) (lf 963865988708352046) (lf 4093878299) (lf 4093878299)) (node (lf 117661167575234) (lf 9371846805035894243374) (lf 117661167575234) (lf 117661167575234)) (node (lf 7449960523) (lf 1098953083654389768) (lf 7449960523) (lf 7449960523)) (node (lf 3211559) (lf 4563714084) (lf 3211559) (lf 3211559))) (node (node (lf 129754989985965) (lf 1144024267454660680) (lf 129754989985965) (lf 129754989985965)) (node (lf 129756332400842) (lf 8043735291414593568844) (lf 129756332400842) (lf 129756332400842)) (node (lf 66528305913909) (lf 1071933684510654476) (lf 66528305913909) (lf 66528305913909)) (node (lf 3277139) (lf 13288128550) (lf 3277139) (lf 3277139)))) (node (node (node (lf 110512261243017) (lf 89619861979152) (lf 16509747282) (lf 110512261243017)) (node (lf 1107989974287310998) (lf 7896044216647034552344) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973385289) (lf 141302814277700) (lf 5973385289) (lf 5973385289)) (node (lf 139105067229371) (lf 9003056021156922195982) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 5704491033) (lf 878301994170105896) (lf 1071984262045827140) (lf 5704491033)) (node (lf 8523341883) (lf 9298239969427482083368) (lf 8523341883) (lf 8523341883)) (node (lf 663585) (lf 1098953083654012936) (lf 663585) (lf 663585)) (node (lf 3326211) (lf 9224263832052555104278) (lf 3326211) (lf 3326211))) (node (node (lf 122056126677134) (lf 963869287243235380) (lf 122056126677134) (lf 122056126677134)) (node (lf 114912455614601) (lf 9297996781644673400884) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057627309) (lf 8781325796003048243212) (lf 132507057627309) (lf 132507057627309)) (node (lf 3227955) (lf 16375513124) (lf 3227955) (lf 3227955))) (node (node (lf 130854635823246) (lf 131952334995534) (lf 130854635823246) (lf 130854635823246)) (node (lf 7583965263) (lf 9372063002007264231514) (lf 7583965263) (lf 7583965263)) (node (lf 9298276040563618382004) (lf 9003074034455920082956) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3539297) (lf 135247849472038) (lf 3539297) (lf 3539297)))) (node (node (node (lf 42334217674763) (lf 783715955561054232) (lf 137455463252086) (lf 42334217674763)) (node (lf 12416639129) (lf 7895981168451274506268) (lf 12416639129) (lf 12416639129)) (node (lf 9150562459341049888920) (lf 1157554862176436328) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139105067245757) (lf 82468875304982) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 118209782161559) (lf 1144006675268616232) (lf 1126008766681727046) (lf 118209782161559)) (node (lf 499745) (lf 9297969755648862617644) (lf 499745) (lf 499745)) (node (lf 1597603) (lf 9127477256) (lf 1597603) (lf 1597603)) (node (lf 3440913) (lf 1125984577425539098) (lf 3440913) (lf 3440913))) (node (node (lf 1315079681447600162) (lf 963870386754863158) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 58829979623499) (lf 9298239976024551850036) (lf 58829979623499) (lf 58829979623499)) (node (lf 139654084812974) (lf 9395552268) (lf 139654084812974) (lf 139654084812974)) (node (lf 3506497) (lf 127550328700964) (lf 3506497) (lf 3506497))) (node (node (lf 11879686313) (lf 1080981571400237142) (lf 11879686313) (lf 11879686313)) (node (lf 12470404365078758056002) (lf 9529729038) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 140204444672215) (lf 909805195020779534) (lf 140204444672215) (lf 140204444672215)) (node (lf 3457393) (lf 1126010965704917030) (lf 3457393) (lf 3457393)))) (node (node (node (lf 918828892453732493) (lf 1116982327987077144) (lf 1126008766681628722) (lf 918828892453732493)) (node (lf 11585104751533025091610) (lf 8043699236229295472668) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 137453853434010) (lf 639585916293333000) (lf 137453853434010) (lf 137453853434010)) (node (lf 115457138711701987074490430) (lf 10066886678) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 32437539397643) (lf 981879287706239020) (lf 9003083075740035301450) (lf 32437539397643)) (node (lf 581699) (lf 8043699245025388494892) (lf 581699) (lf 581699)) (node (lf 132506789388457) (lf 909801896486141960) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490073) (lf 137449289236506) (lf 3490073) (lf 3490073))) (node (node (lf 89464347826477860678582280) (lf 981886984287633466) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535388921925) (lf 9371846811632964010042) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057856721) (lf 130851279847436) (lf 132507057856721) (lf 132507057856721)) (node (lf 3162443) (lf 1126010965704917028) (lf 3162443) (lf 3162443))) (node (node (lf 7852171315) (lf 1144050655733727352) (lf 7852171315) (lf 7852171315)) (node (lf 16376332501) (lf 141303082745892) (lf 16376332501) (lf 16376332501)) (node (lf 113643749955258445145505848) (lf 135249460641806) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3473785) (lf 15972810802) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1122313) (lf 3539327) (lf 137452242026566) (lf 1122313)) (node (lf 30239992635415) (lf 6862999526919656341528) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 17248927854) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732002907) (lf 909805195557945358) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 97316510998665) (lf 981874339434151964) (lf 1108019656671526962) (lf 97316510998665)) (node (lf 12685107357) (lf 7822320299542938452008) (lf 12685107357) (lf 12685107357)) (node (lf 14967070935) (lf 84671522357256) (lf 14967070935) (lf 14967070935)) (node (lf 2105593) (lf 82468875567126) (lf 2105593) (lf 2105593))) (node (node (lf 12617752730) (lf 1135002774548742190) (lf 12617752730) (lf 12617752730)) (node (lf 44535120453701) (lf 1135002771931119662) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478797) (lf 9003056017858387312648) (lf 68726792478797) (lf 68726792478797)) (node (lf 3326247) (lf 129749620146212) (lf 3326247) (lf 3326247))) (node (node (lf 1062952877965025420) (lf 963882481382768716) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 129756332400780) (lf 9150666036628746534988) (lf 129756332400780) (lf 129756332400780)) (node (lf 1675407238955171892) (lf 8781541968785162420236) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3424599) (lf 15838576678) (lf 3424599) (lf 3424599)))) (node (node (node (lf 900812294652502148) (lf 963877532305375248) (lf 134155988795496) (lf 900812294652502148)) (node (lf 3825655861) (lf 8043681219631762702360) (lf 3825655861) (lf 3825655861)) (node (lf 5973286937) (lf 141303619682372) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663513274) (lf 9076861011850404134926) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 151738242007064) (lf 900827139132686376) (lf 1099009158747635780) (lf 151738242007064)) (node (lf 12819325111) (lf 8855220876281263800364) (lf 12819325111) (lf 12819325111)) (node (lf 2105567) (lf 74771354402824) (lf 2105567) (lf 2105567)) (node (lf 3482023) (lf 1098960780235784214) (lf 3482023) (lf 3482023))) (node (node (lf 270365) (lf 1080962877555081268) (lf 270365) (lf 270365)) (node (lf 128107132035209) (lf 9371846808334429126708) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080994217999302828) (lf 8559982881516640485388) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3424565) (lf 108856349179940) (lf 3424565) (lf 3424565))) (node (node (lf 3288719377) (lf 963886879429279828) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 141300800765985) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 82472901722126) (lf 2023543) (lf 2023543)) (node (lf 3260771) (lf 134148203773990) (lf 3260771) (lf 3260771)))) (node (node (node (lf 42334217805837) (lf 878301993096364056) (lf 127550328700978) (lf 42334217805837)) (node (lf 16711622837) (lf 7822230220953321111580) (lf 16711622837) (lf 16711622837)) (node (lf 52232909905947) (lf 1157559260491448428) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445872513900345131196) (lf 1107967979624366102) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1677910025) (lf 810742495423397932) (lf 9076843028238220197958) (lf 1677910025)) (node (lf 1564861) (lf 7822239236948668891180) (lf 1564861) (lf 1564861)) (node (lf 16443613413) (lf 134149546344456) (lf 16443613413) (lf 16443613413)) (node (lf 3178773) (lf 1071941381091803162) (lf 3178773) (lf 3178773))) (node (node (lf 1324087979945549858) (lf 1080963977066709046) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 50033081278475) (lf 7822257256844736544822) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129856946281) (lf 76971317182476) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195205) (lf 909835981346619428) (lf 3195205) (lf 3195205))) (node (node (lf 16174686377) (lf 1144031964036055126) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 909805198712061966) (lf 1744981) (lf 1744981)) (node (lf 140204310421687) (lf 1071934784022036494) (lf 140204310421687) (lf 140204310421687)) (node (lf 3178869) (lf 1108013059601661990) (lf 3178869) (lf 3178869)))) (node (node (node (lf 43433863553039) (lf 756694358065217564) (lf 1071967769371164722) (lf 43433863553039)) (node (lf 137451705696443) (lf 9298113862040845713436) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869901) (lf 639585918440816648) (lf 6241869901) (lf 6241869901)) (node (lf 140204578824415) (lf 127553416003606) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1270064574820999178) (lf 1135001675037114412) (lf 1099005860212703314) (lf 1270064574820999178)) (node (lf 1663171) (lf 9371864818334892130348) (lf 1663171) (lf 1663171)) (node (lf 136905372803241) (lf 1107960283043233800) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391773) (lf 1062934181703090202) (lf 3391773) (lf 3391773))) (node (node (lf 101166882300040) (lf 1135009371618508858) (lf 101166882300040) (lf 101166882300040)) (node (lf 51132458688525) (lf 8043744288718243676218) (lf 51132458688525) (lf 51132458688525)) (node (lf 9445818464107210014928) (lf 76970377756684) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3342667) (lf 135247849734180) (lf 3342667) (lf 3342667))) (node (node (lf 7852171301) (lf 6641602564839673528336) (lf 7852171301) (lf 7852171301)) (node (lf 65426915254343) (lf 1056806) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775554745) (lf 909805195020877838) (lf 136905775554745) (lf 136905775554745)) (node (lf 3219847) (lf 13288128580) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 40134926082057) (lf 756694357259911184) (lf 130855440597066) (lf 40134926082057)) (node (lf 65425170161703) (lf 7896017195049270280216) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108004270018969750) (lf 17247535154) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 69827243499579) (lf 9076707889463073259534) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 792713258540826760) (lf 1135014318951071772) (lf 1071965570347876420) (lf 792713258540826760)) (node (lf 16980091061) (lf 7896125290236420390952) (lf 16980091061) (lf 16980091061)) (node (lf 1827031) (lf 9127100424) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 1098960780235669526) (lf 3195139) (lf 3195139))) (node (node (lf 12819062935) (lf 837768497676632116) (lf 12819062935) (lf 12819062935)) (node (lf 57729259986953) (lf 9372062977818008420398) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930605) (lf 9076870015751124008968) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391789) (lf 409636) (lf 3391789) (lf 3391789))) (node (node (lf 61026049777679) (lf 1117004868713644108) (lf 61026049777679) (lf 61026049777679)) (node (lf 61029271330891) (lf 9372081008709192351820) (lf 61029271330891) (lf 61029271330891)) (node (lf 139104933028053) (lf 1044912086343893004) (lf 139104933028053) (lf 139104933028053)) (node (lf 3539291) (lf 16778215462) (lf 3539291) (lf 3539291)))) (node (node (node (lf 5033271307) (lf 1116982327450206224) (lf 134156257230956) (lf 5033271307)) (node (lf 3825639465) (lf 7896161310237346398232) (lf 3825639465) (lf 3825639465)) (node (lf 16711885015) (lf 1107994367903711265) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 84672461881366) (lf 2072701) (lf 2072701))) (node (node (lf 47832447000599) (lf 954855490918711336) (lf 8560199086184591867974) (lf 47832447000599)) (node (lf 12819292335) (lf 7379508371979579588652) (lf 12819292335) (lf 12819292335)) (node (lf 140752388292816) (lf 1044909887320277000) (lf 140752388292816) (lf 140752388292816)) (node (lf 3211529) (lf 9076897045045469675542) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 1144021519816441908) (lf 303139) (lf 303139)) (node (lf 1044949476249747592) (lf 9371864822732938641460) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826572574799) (lf 76969169682444) (lf 69826572574799) (lf 69826572574799)) (node (lf 3391803) (lf 129749620244516) (lf 3391803) (lf 3391803))) (node (node (lf 7583703085) (lf 1080980471888609364) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 76968364351500) (lf 14027432137) (lf 14027432137)) (node (lf 69826975031351) (lf 9076473702282449567758) (lf 69826975031351) (lf 69826975031351)) (node (lf 3211625) (lf 1044943972181000230) (lf 3211625) (lf 3211625)))) (node (node (node (lf 95118293082253) (lf 900827138058944536) (lf 137447141310514) (lf 95118293082253)) (node (lf 9150418326558640242840) (lf 7379517370382741323804) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 67626072629275) (lf 630578717038575624) (lf 67626072629275) (lf 67626072629275)) (node (lf 2089087) (lf 891795194289373206) (lf 2089087) (lf 2089087))) (node (node (lf 119309428007063) (lf 900814494413422636) (lf 9076897071433748742214) (lf 119309428007063)) (node (lf 1548473) (lf 9371783753541599313964) (lf 1548473) (lf 1548473)) (node (lf 66528037642281) (lf 891787497708077064) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211543) (lf 108861986488346) (lf 3211543) (lf 3211543))) (node (node (lf 31338833174565) (lf 1144014371850010678) (lf 31338833174565) (lf 31338833174565)) (node (lf 99739700883462732043010058) (lf 9371846809433940754486) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 111225898279995991730552880) (lf 1107962482066243596) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342661) (lf 1098987168514752548) (lf 3342661) (lf 3342661))) (node (node (lf 1378131176279400482) (lf 1135026963804553306) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 7852433491) (lf 1056804) (lf 7852433491) (lf 7852433491)) (node (lf 1117028513516011702) (lf 9530015758) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 3211639) (lf 1108019656671526950) (lf 3211639) (lf 3211639)))) (node (node (node (lf 1187857) (lf 810737553593761820) (lf 127550328815666) (lf 1187857)) (node (lf 4094124085) (lf 7379508369780556333096) (lf 4094124085) (lf 4094124085)) (node (lf 8389369941) (lf 8781289765007005958152) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099734106334) (lf 135249997512726) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12550643867) (lf 819750800632234030) (lf 1108019656671526994) (lf 12550643867)) (node (lf 1459208065542299714) (lf 8043735273822407524396) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1117024664621449384) (lf 9002902895471056437256) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3522845) (lf 891797394118197274) (lf 3522845) (lf 3522845))) (node (node (lf 1044936280432255112) (lf 109962102161480) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 59928551661581) (lf 9298239979323086733370) (lf 59928551661581) (lf 59928551661581)) (node (lf 9445818463007429755056) (lf 1071933684510507020) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3539277) (lf 1108013059601661988) (lf 3539277) (lf 3539277))) (node (node (lf 134153036562613) (lf 7822122132363240767512) (lf 134153036562613) (lf 134153036562613)) (node (lf 47834326425623) (lf 557089) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641238745) (lf 1107963581577969678) (lf 136905641238745) (lf 136905641238745)) (node (lf 3375485) (lf 15838576708) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 1335429) (lf 3506557) (lf 111063962566726) (lf 1335429)) (node (lf 31339772796967) (lf 7822176175558769311768) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215052822) (lf 13557047370) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302812360888) (lf 1062927584633323534) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 82209907429036952849055752) (lf 918823944650850332) (lf 1071984262045827122) (lf 82209907429036952849055752)) (node (lf 4094074909) (lf 6863008542915004121128) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 675614714251886600) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 82468875419670) (lf 2105473) (lf 2105473))) (node (node (lf 981886983818403986) (lf 95668451000366) (lf 9076870068527682142312) (lf 981886983818403986)) (node (lf 1468216364308684866) (lf 9297996778346138517550) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 8255283307) (lf 8781559980984648679432) (lf 8255283307) (lf 8255283307)) (node (lf 3309861) (lf 1098962979259039770) (lf 3309861) (lf 3309861))) (node (node (lf 130304007577741) (lf 1080973872671359048) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 7896161336625625464904) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007157) (lf 76971317428236) (lf 2007157) (lf 2007157)) (node (lf 3162451) (lf 1126034055449444388) (lf 3162451) (lf 3162451)))) (node (node (node (lf 92919001391241) (lf 837759150552727568) (lf 15838576722) (lf 92919001391241)) (node (lf 135802505322647) (lf 8043600154838469885976) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401673) (lf 141300800766020) (lf 5973401673) (lf 5973401673)) (node (lf 140204713140443) (lf 1107963581578231822) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10403111059) (lf 810740302842593320) (lf 135247849734212) (lf 10403111059)) (node (lf 1564735) (lf 8855392010868080934952) (lf 1564735) (lf 1564735)) (node (lf 761937) (lf 74772293910536) (lf 761937) (lf 761937)) (node (lf 3285391) (lf 8560181045397803286550) (lf 3285391) (lf 3285391))) (node (node (lf 12819030159) (lf 98966985883700) (lf 12819030159) (lf 12819030159)) (node (lf 99135754527527676485877768) (lf 7379535397975390371892) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104396091621) (lf 9076437672385918910476) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457327) (lf 15570108452) (lf 3457327) (lf 3457327))) (node (node (lf 130854635831471) (lf 117658683621454) (lf 130854635831471) (lf 130854635831471)) (node (lf 1712209) (lf 9298239993616737894484) (lf 1712209) (lf 1712209)) (node (lf 134705544077493) (lf 8781695091172493295628) (lf 134705544077493) (lf 134705544077493)) (node (lf 3473761) (lf 127550328553510) (lf 3473761) (lf 3473761)))) (node (node (node (lf 15944059559947) (lf 878294296514854936) (lf 137454926381166) (lf 15944059559947)) (node (lf 8120639513) (lf 7379472334386467536924) (lf 8120639513) (lf 8120639513)) (node (lf 16711885001) (lf 141303082745938) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672121417788) (lf 82467935780886) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 118207768879251) (lf 1080956280485314600) (lf 1062958370959016006) (lf 118207768879251)) (node (lf 2089151) (lf 8043591158634331406380) (lf 2089151) (lf 2089151)) (node (lf 1876131) (lf 9127362568) (lf 1876131) (lf 1876131)) (node (lf 3211535) (lf 84667898560538) (lf 3211535) (lf 3211535))) (node (node (lf 10773132750418941878306) (lf 100066497511478) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 50033081294923) (lf 8043744285419708792884) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503521126143666798638) (lf 1062926485121433612) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3408193) (lf 108856349327396) (lf 3408193) (lf 3408193))) (node (node (lf 11879702697) (lf 1144030864524427348) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 76974471544844) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672243) (lf 1044913185855143950) (lf 140204444672243) (lf 140204444672243)) (node (lf 3375473) (lf 111056177938470) (lf 3375473) (lf 3375473)))) (node (node (node (lf 774704907479523460) (lf 963859940656201752) (lf 1071965570347876402) (lf 774704907479523460)) (node (lf 67623924949019) (lf 7822320292945868685340) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003407790235) (lf 8707493781512778776584) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711704186634747966) (lf 1098960780235423766) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 972878684850667656) (lf 954857689941966892) (lf 8781695125257353756746) (lf 972878684850667656)) (node (lf 2105521) (lf 9371846803936382615596) (lf 2105521) (lf 2105521)) (node (lf 1621357445551554600) (lf 1098953083654127624) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3408153) (lf 130852219371546) (lf 3408153) (lf 3408153))) (node (node (lf 57727649128485) (lf 102265520767034) (lf 57727649128485) (lf 57727649128485)) (node (lf 119860459299010) (lf 9372026953419035902006) (lf 119860459299010) (lf 119860459299010)) (node (lf 132507192074449) (lf 9395912716) (lf 132507192074449) (lf 132507192074449)) (node (lf 3424585) (lf 1071967769371164708) (lf 3424585) (lf 3424585))) (node (node (lf 33538661834789) (lf 1135039055815114819) (lf 33538661834789) (lf 33538661834789)) (node (lf 1769685) (lf 141300800765988) (lf 1769685) (lf 1769685)) (node (lf 66528306077785) (lf 129751902421006) (lf 66528306077785) (lf 66528306077785)) (node (lf 3408249) (lf 671794) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 106663500726404) (lf 3441023) (lf 130855172161606) (lf 106663500726404)) (node (lf 34638307680295) (lf 7822194189957278826520) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804653068487) (lf 2105426) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056315) (lf 8781541969884674048014) (lf 2056315) (lf 2056315))) (node (node (lf 97316511015049) (lf 954870333855924252) (lf 1099008059235991602) (lf 97316511015049)) (node (lf 8389107741) (lf 7379535391378320605224) (lf 8389107741) (lf 8389107741)) (node (lf 6376054863) (lf 8559964864919107715080) (lf 6376054863) (lf 6376054863)) (node (lf 1056881) (lf 1107967979624480790) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663781805736280076) (lf 981880387217866798) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13423403202) (lf 8855355985369596788782) (lf 13423403202) (lf 13423403202)) (node (lf 8255266891) (lf 1107960283043348488) (lf 8255266891) (lf 8255266891)) (node (lf 3227943) (lf 108856349081636) (lf 3227943) (lf 3227943))) (node (node (lf 129754184654988) (lf 112161125417036) (lf 129754184654988) (lf 129754184654988)) (node (lf 114362968260748) (lf 8855392030659290234956) (lf 114362968260748) (lf 114362968260748)) (node (lf 68727329169461) (lf 1107962482066489356) (lf 68727329169461) (lf 68727329169461)) (node (lf 3293523) (lf 13556596774) (lf 3293523) (lf 3293523)))) (node (node (node (lf 756688309946753156) (lf 954852740864573456) (lf 16778215506) (lf 756688309946753156)) (node (lf 135252279746710) (lf 9371783742546483036184) (lf 135252279746710) (lf 135252279746710)) (node (lf 8120901717) (lf 141303082745924) (lf 8120901717) (lf 8120901717)) (node (lf 139105067032763) (lf 9076842997451894620174) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 5704687641) (lf 837761900606865448) (lf 1099005860212703300) (lf 5704687641)) (node (lf 4228309039) (lf 6641611587432091074604) (lf 4228309039) (lf 4228309039)) (node (lf 106390194915959185433296928) (lf 1107960283042971656) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3350935) (lf 909809593604456470) (lf 3350935) (lf 3350935))) (node (node (lf 122058542629014) (lf 963877534721294388) (lf 122058542629014) (lf 122058542629014)) (node (lf 128107668906183) (lf 9371783757939645825076) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127393965) (lf 9076473701182937939980) (lf 139104127393965) (lf 139104127393965)) (node (lf 3277107) (lf 16509747236) (lf 3277107) (lf 3277107))) (node (node (lf 1450033) (lf 136350381572174) (lf 1450033) (lf 1450033)) (node (lf 5436465169) (lf 9298276037806919712880) (lf 5436465169) (lf 5436465169)) (node (lf 9150688575524852891828) (lf 9076861010750892507148) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3162467) (lf 111055641018406) (lf 3162467) (lf 3162467)))) (node (node (node (lf 24740957921293) (lf 810737553325326360) (lf 108856349327410) (lf 24740957921293)) (node (lf 16711622839) (lf 9371720694350722990108) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 1108013059601661985) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 1044917583901655062) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429905047) (lf 1144021519011135528) (lf 8707908146763358076998) (lf 14429905047)) (node (lf 466993) (lf 9371756731943835041836) (lf 466993) (lf 466993)) (node (lf 133056209371298) (lf 127552476479496) (lf 133056209371298) (lf 133056209371298)) (node (lf 3457297) (lf 10335076378) (lf 3457297) (lf 3457297))) (node (node (lf 30239724216359) (lf 963877534855512118) (lf 30239724216359) (lf 30239724216359)) (node (lf 50032947060747) (lf 9372026952319524274228) (lf 50032947060747) (lf 50032947060747)) (node (lf 16108085422) (lf 76970377658380) (lf 16108085422) (lf 16108085422)) (node (lf 3522881) (lf 130849266237476) (lf 3522881) (lf 3522881))) (node (node (lf 11879686289) (lf 1117010366271782998) (lf 11879686289) (lf 11879686289)) (node (lf 1522263958689046594) (lf 9530515470) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 140204444672183) (lf 78070828810254) (lf 140204444672183) (lf 140204444672183)) (node (lf 3482023) (lf 135247849734182) (lf 3482023) (lf 3482023)))) (node (node (node (lf 918828892453707908) (lf 1134996726496591896) (lf 111056177938482) (lf 918828892453707908)) (node (lf 138001394393243) (lf 9298077833243826683932) (lf 138001394393243) (lf 138001394393243)) (node (lf 1126021967331803290) (lf 639585916427550728) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 140204578889967) (lf 108861718052886) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 50029725442059) (lf 981891932693938220) (lf 9076870052035007725642) (lf 50029725442059)) (node (lf 614467) (lf 8855355984270085161004) (lf 614467) (lf 614467)) (node (lf 136904835899561) (lf 1044909887320522760) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522841) (lf 84666959151130) (lf 3522841) (lf 3522841))) (node (node (lf 89464347826477860678565896) (lf 981891933633462330) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 51132458688581) (lf 7896125300132025040954) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507057856689) (lf 134149814779916) (lf 132507057856689) (lf 132507057856689)) (node (lf 3195211) (lf 127550328815652) (lf 3195211) (lf 3195211))) (node (node (lf 64325255864357) (lf 1144052854756982908) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 141303619682340) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 137448483930126) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 3506553) (lf 16375513138) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 22541666230281) (lf 734170311808974864) (lf 13556662346) (lf 22541666230281)) (node (lf 65424633258023) (lf 7379508360984463310872) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568621101254) (lf 17248977012) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727732002875) (lf 8560199055398266290190) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 114908697043081) (lf 1080953531236483100) (lf 1126035154961088562) (lf 114908697043081)) (node (lf 16980091067) (lf 8043681228427855724584) (lf 16980091067) (lf 16980091067)) (node (lf 17114587355) (lf 8559982879317617229832) (lf 17114587355) (lf 17114587355)) (node (lf 2105585) (lf 1044917583901917206) (lf 2105585) (lf 2105585))) (node (node (lf 103364630364300) (lf 1144009973803499566) (lf 103364630364300) (lf 103364630364300)) (node (lf 48933166964805) (lf 9298140893534214635566) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792478765) (lf 9076842994153359736840) (lf 68726792478765) (lf 68726792478765)) (node (lf 3424553) (lf 130849265991716) (lf 3424553) (lf 3424553))) (node (node (lf 1433647) (lf 981896879892283468) (lf 1433647) (lf 1433647)) (node (lf 61028331806795) (lf 9298239989218691383372) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104933028083) (lf 9076689873965052117004) (lf 139104933028083) (lf 139104933028083)) (node (lf 3359067) (lf 15972810790) (lf 3359067) (lf 3359067)))) (node (node (node (lf 900812294652559497) (lf 981874338628845584) (lf 135255500439656) (lf 900812294652559497)) (node (lf 3825655849) (lf 9371846792941266337816) (lf 3825655849) (lf 3825655849)) (node (lf 8120901657) (lf 135247849619489) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663316666) (lf 9003083042754686468110) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 151738242203672) (lf 918826693899681832) (lf 1108016358136594500) (lf 151738242203672)) (node (lf 12819325103) (lf 9297942734051098345516) (lf 12819325103) (lf 12819325103)) (node (lf 1777873) (lf 891787497707978760) (lf 1777873) (lf 1777873)) (node (lf 3514795) (lf 1107967979624742934) (lf 3514795) (lf 3514795))) (node (node (lf 270361) (lf 1116991674574110772) (lf 270361) (lf 270361)) (node (lf 128107668906121) (lf 7822338320538517733428) (lf 128107668906121) (lf 128107668906121)) (node (lf 1135037413527748780) (lf 9002704739286475030540) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3359031) (lf 111055640870948) (lf 3359031) (lf 3359031))) (node (node (lf 7583703087) (lf 981901277938794580) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 141303619682337) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511255) (lf 675618012786769934) (lf 69827109511255) (lf 69827109511255)) (node (lf 3309923) (lf 135247849619494) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9887797121270329483274) (lf 837759151089598488) (lf 129749620391986) (lf 9887797121270329483274)) (node (lf 12416524441) (lf 7896017197248293535772) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694859) (lf 1108016358136594465) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606975676) (lf 10066640918) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 84628054252200188107210760) (lf 878300894926897196) (lf 9224434995226674561094) (lf 84628054252200188107210760)) (node (lf 1564857) (lf 9371765739143089799212) (lf 1564857) (lf 1564857)) (node (lf 134156258181349) (lf 135249057988616) (lf 134156258181349) (lf 134156258181349)) (node (lf 3277077) (lf 1125984577425555482) (lf 3277077) (lf 3277077))) (node (node (lf 1324087980348203042) (lf 1116992774085738550) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 58829174300683) (lf 7896044233139708969014) (lf 58829174300683) (lf 58829174300683)) (node (lf 111225898279995991999184976) (lf 1044912086343532556) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3227973) (lf 108857154650148) (lf 3227973) (lf 3227973))) (node (node (lf 16174686353) (lf 1144031966183538774) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369477) (lf 10067386390) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204310192311) (lf 1098956382188912654) (lf 140204310192311) (lf 140204310192311)) (node (lf 3277173) (lf 1099009158747635750) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1216014783430647818) (lf 878294296783290396) (lf 1098989367538040882) (lf 1216014783430647818)) (node (lf 137451571470490) (lf 9371900838335818137628) (lf 137451571470490) (lf 137451571470490)) (node (lf 8389369947) (lf 7305550239107557474312) (lf 8389369947) (lf 8389369947)) (node (lf 140204578824383) (lf 129752439291926) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10404369013426366930954) (lf 1144008874291871788) (lf 1108013059601662034) (lf 10404369013426366930954)) (node (lf 46734412161093) (lf 1080958476085739564) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789159081) (lf 8560181037701221892104) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440925) (lf 1098962979258925082) (lf 3440925) (lf 3440925))) (node (node (lf 127555698294953) (lf 1144016570873266234) (lf 127555698294953) (lf 127555698294953)) (node (lf 59928551710733) (lf 9371909862027747311674) (lf 59928551710733) (lf 59928551710733)) (node (lf 9445818464107210014896) (lf 76971317280780) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3375437) (lf 137447141425188) (lf 3375437) (lf 3375437))) (node (node (lf 93091568025198314593337380) (lf 9371765723749927010320) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641470535) (lf 2105382) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775456473) (lf 78070828908558) (lf 136905775456473) (lf 136905775456473)) (node (lf 3244411) (lf 13556596804) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 1188972293469110281) (lf 774708755769425936) (lf 134153975529546) (lf 1188972293469110281)) (node (lf 65424633159703) (lf 9371756720948718764056) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 141303082745906) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 67627146502203) (lf 1044913185855520782) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 936828446616682632) (lf 1144003926019784732) (lf 1107994367903711300) (lf 936828446616682632)) (node (lf 12684992669) (lf 8043699242826365239336) (lf 12684992669) (lf 12684992669)) (node (lf 2089183) (lf 74770146426888) (lf 2089183) (lf 2089183)) (node (lf 3219847) (lf 1107967979624628246) (lf 3219847) (lf 3219847))) (node (node (lf 14966546583) (lf 900818892459933748) (lf 14966546583) (lf 14966546583)) (node (lf 57729796874309) (lf 6863008549512073887796) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722466349) (lf 639588115450806284) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457325) (lf 557092) (lf 3457325) (lf 3457325))) (node (node (lf 11142328850567662002190) (lf 1135019267223158860) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 61028197556239) (lf 1117024657037197390) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104933028021) (lf 1062926485121810444) (lf 139104933028021) (lf 139104933028021)) (node (lf 3318163) (lf 4563812390) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1812062219) (lf 1134996725959720976) (lf 135255768875116) (lf 1812062219)) (node (lf 3825639449) (lf 9371900836136794882072) (lf 3825639449) (lf 3825639449)) (node (lf 14564384921) (lf 1157562556476244038) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084845) (lf 693636810550755350) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 152835740336151) (lf 954870334661230632) (lf 9002920943954426413126) (lf 152835740336151)) (node (lf 1564855) (lf 7527082324569524437036) (lf 1564855) (lf 1564855)) (node (lf 876579) (lf 1071931485487153160) (lf 876579) (lf 876579)) (node (lf 3293449) (lf 9224480004834669281302) (lf 3293449) (lf 3293449))) (node (node (lf 319523) (lf 837769597188259894) (lf 319523) (lf 319523)) (node (lf 1044953874296258696) (lf 7896161325630509187124) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 69826572574767) (lf 76970377641996) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473723) (lf 130849266090020) (lf 3473723) (lf 3473723))) (node (node (lf 3288670225) (lf 1117009266760155220) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 76974471299084) (lf 16174948557) (lf 16174948557)) (node (lf 1684415537923154006) (lf 84671925010446) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3309929) (lf 1062958370958917670) (lf 3309929) (lf 3309929)))) (node (node (node (lf 112710479126669) (lf 918823944382414872) (lf 909835981346619442) (lf 112710479126669)) (node (lf 1531963) (lf 7822239228152575868956) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 630578717172793352) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827243729007) (lf 909809593067290646) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 119309428007049) (lf 900827139401121836) (lf 9224471024023693590598) (lf 119309428007049)) (node (lf 1548465) (lf 7527172396562072010796) (lf 1548465) (lf 1548465)) (node (lf 62129453998121) (lf 909801896485994504) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277079) (lf 111061009776666) (lf 3277079) (lf 3277079))) (node (node (lf 22542605918217) (lf 1144014369366499382) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 9371864823832450269238) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 111225898279994892218925104) (lf 9395650572) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3162439) (lf 1107994367903711268) (lf 3162439) (lf 3162439))) (node (node (lf 1378133375302656034) (lf 1144034163059310682) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 7852466261) (lf 2105380) (lf 7852466261) (lf 7852466261)) (node (lf 1144050661371592886) (lf 108861181181966) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 3252619) (lf 1126035154961088550) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9346855575561) (lf 819744752848519196) (lf 129749620506674) (lf 9346855575561)) (node (lf 4094124077) (lf 7527082322370501181480) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 9002650693891923230728) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099734106302) (lf 137449020801046) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14698127515) (lf 837765199141748782) (lf 1126035154961088594) (lf 14698127515)) (node (lf 1459212463588810818) (lf 8855392013067104190508) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1080992018976014504) (lf 9076689871766028861448) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3178789) (lf 9224263834251578359834) (lf 3178789) (lf 3178789))) (node (node (lf 1417261) (lf 954873083104755784) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 8855355999663247949896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577896691) (lf 1098955282677383180) (lf 16577896691) (lf 16577896691)) (node (lf 3359055) (lf 1126027458379579428) (lf 3359055) (lf 3359055))) (node (node (lf 16376070325) (lf 7895909108658213191704) (lf 16376070325) (lf 16376070325)) (node (lf 65426781003799) (lf 1056836) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641238713) (lf 891790796243107854) (lf 136905641238713) (lf 136905641238713)) (node (lf 3391869) (lf 15972810820) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 1597573) (lf 3539325) (lf 13288226886) (lf 1597573)) (node (lf 31339772796951) (lf 7895963151853741735960) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415303) (lf 17248632906) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 1071934784022282254) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 79724190736521) (lf 89620667285532) (lf 1099005860212703282) (lf 79724190736521)) (node (lf 8389107765) (lf 7379517376979811090472) (lf 8389107765) (lf 8389107765)) (node (lf 6376087639) (lf 675614715459846152) (lf 6376087639) (lf 6376087639)) (node (lf 1056895) (lf 1044917583901769750) (lf 1056895) (lf 1056895))) (node (node (lf 1286173) (lf 107214061289518) (lf 9076897092324469669996) (lf 1286173)) (node (lf 1468220762355195970) (lf 900815588220796974) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 7315742795) (lf 9002920909869565952008) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 311332) (lf 3326245) (lf 3326245))) (node (node (lf 130304812884109) (lf 1117002669690388552) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871693) (lf 1080976068271784012) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727597867093) (lf 1044912086343778316) (lf 68727597867093) (lf 68727597867093)) (node (lf 3195219) (lf 409638) (lf 3195219) (lf 3195219)))) (node (node (node (lf 110511187435657) (lf 900809545336029200) (lf 15972810834) (lf 110511187435657)) (node (lf 104465954168982) (lf 9371765728147973521432) (lf 104465954168982) (lf 104465954168982)) (node (lf 8120901719) (lf 5503483937) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140411) (lf 8707908115977032499214) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10335994003) (lf 878300894658461736) (lf 137447141425220) (lf 10335994003)) (node (lf 4228341815) (lf 9371900844932887904296) (lf 4228341815) (lf 4228341815)) (node (lf 1056861) (lf 1044909887320260616) (lf 1056861) (lf 1056861)) (node (lf 3293443) (lf 8707754997987748134934) (lf 3293443) (lf 3293443))) (node (node (lf 14966513807) (lf 954862087988478004) (lf 14966513807) (lf 14966513807)) (node (lf 99135754527527676485861384) (lf 7822257255745224917044) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139104396091597) (lf 82472767504396) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162419) (lf 15838576676) (lf 3162419) (lf 3162419))) (node (node (lf 130853696299150) (lf 117660831105102) (lf 130853696299150) (lf 130853696299150)) (node (lf 5436465229) (lf 9372081013107238862932) (lf 5436465229) (lf 5436465229)) (node (lf 9298276040563618513108) (lf 9076842996352382992396) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3490145) (lf 130849266090022) (lf 3490145) (lf 3490145)))) (node (node (node (lf 24740957888523) (lf 774708756306296856) (lf 135256305746036) (lf 24740957888523)) (node (lf 12416639157) (lf 7527046286976412385308) (lf 12416639157) (lf 12416639157)) (node (lf 14564270233) (lf 134148203888673) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792886373586534460) (lf 891795194289356822) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282175639) (lf 1116985077504344104) (lf 1071965570347974726) (lf 12282175639)) (node (lf 516145) (lf 8855247897879028072492) (lf 516145) (lf 516145)) (node (lf 1990851) (lf 108860778528776) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 1044919782924910618) (lf 3375377) (lf 3375377))) (node (node (lf 1315075283132653602) (lf 954863187500105782) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 58829174317131) (lf 9371909858729212428340) (lf 58829174317131) (lf 58829174317131)) (node (lf 140203907735727) (lf 1098955282677268492) (lf 140203907735727) (lf 140203907735727)) (node (lf 3440961) (lf 111055641018404) (lf 3440961) (lf 3440961))) (node (node (lf 11879702673) (lf 981902377450422358) (lf 11879702673) (lf 11879702673)) (node (lf 1080978823225868432) (lf 141296639967244) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 136905775538391) (lf 1071934784022020110) (lf 136905775538391) (lf 136905775538391)) (node (lf 3408241) (lf 1071967769371164710) (lf 3408241) (lf 3408241)))) (node (node (node (lf 918820095555379332) (lf 981874339165716504) (lf 1098987168514752562) (lf 918820095555379332)) (node (lf 11585104751533025091634) (lf 9371846795140289593372) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 137453853434058) (lf 8781280757807751200776) (lf 137453853434058) (lf 137453853434058)) (node (lf 115457138711704186634616894) (lf 1107967979624382486) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 118759605084296) (lf 954870334929666092) (lf 9076843030437243453514) (lf 118759605084296)) (node (lf 1153025970829459632) (lf 918828887218683948) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 1621361843598065704) (lf 1107960283043086344) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3424537) (lf 134150754304026) (lf 3424537) (lf 3424537))) (node (node (lf 57728185999397) (lf 954865386523361338) (lf 57728185999397) (lf 57728185999397)) (node (lf 14631395522) (lf 9372062982216054931510) (lf 14631395522) (lf 14631395522)) (node (lf 132507192074417) (lf 127552744914956) (lf 132507192074417) (lf 132507192074417)) (node (lf 3457353) (lf 1098989367538040868) (lf 3457353) (lf 3457353))) (node (node (lf 3557187621) (lf 1144046257687216240) (lf 3557187621) (lf 3557187621)) (node (lf 16376332501) (lf 5503221793) (lf 16376332501) (lf 16376332501)) (node (lf 113643749955258445950943320) (lf 130851414065166) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 3424633) (lf 15570108466) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 9463472261) (lf 3473791) (lf 134153707094086) (lf 9463472261)) (node (lf 34638307680279) (lf 7895981166252251250712) (lf 34638307680279) (lf 34638307680279)) (node (lf 122609976533143) (lf 17248878696) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827377979483) (lf 9002902898769591320590) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 114908697059465) (lf 963859940924637212) (lf 1099009158747635762) (lf 114908697059465)) (node (lf 12685107381) (lf 8043618178033072422952) (lf 12685107381) (lf 12685107381)) (node (lf 8523604055) (lf 9002686722688942260232) (lf 8523604055) (lf 8523604055)) (node (lf 2105599) (lf 1125982378402398230) (lf 2105599) (lf 2105599))) (node (node (lf 103914386186381) (lf 1080959579020197934) (lf 103914386186381) (lf 103914386186381)) (node (lf 14362927298) (lf 9298077843139431333934) (lf 14362927298) (lf 14362927298)) (node (lf 1941613) (lf 8707908112678497615880) (lf 1941613) (lf 1941613)) (node (lf 3260711) (lf 111055640772644) (lf 3260711) (lf 3260711))) (node (node (lf 1062952877965025420) (lf 954875282128011340) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1062963875027697804) (lf 9150539935839179931724) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1675407239156768852) (lf 1125976880844406796) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3342675) (lf 671782) (lf 3342675) (lf 3342675)))) (node (node (node (lf 900803498022609028) (lf 954870333050617872) (lf 129757942218856) (lf 900803498022609028)) (node (lf 135252682399894) (lf 7822320290746845429784) (lf 135252682399894) (lf 135252682399894)) (node (lf 5973385241) (lf 141303216980036) (lf 5973385241) (lf 5973385241)) (node (lf 140204578660539) (lf 8781713106670514438158) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 5704687645) (lf 878304193193394216) (lf 1108013059601662020) (lf 5704687645)) (node (lf 8523341879) (lf 7379481350381815316524) (lf 8523341879) (lf 8523341879)) (node (lf 1827033) (lf 9127116808) (lf 1827033) (lf 1827033)) (node (lf 3416479) (lf 9076707893861119770646) (lf 3416479) (lf 3416479))) (node (node (lf 122058542629006) (lf 981883685752750132) (lf 122058542629006) (lf 122058542629006)) (node (lf 119310502125705) (lf 7822320306140008218676) (lf 119310502125705) (lf 119310502125705)) (node (lf 1135039063399366860) (lf 693631310845132812) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3309875) (lf 16778215460) (lf 3309875) (lf 3309875))) (node (node (lf 3288719405) (lf 138549404860494) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 9372063014101892137072) (lf 5436448841) (lf 5436448841)) (node (lf 9298262528114529304756) (lf 9076870017950147264524) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3195235) (lf 5503483942) (lf 3195235) (lf 3195235)))) (node (node (node (lf 42333143965709) (lf 878300893584719896) (lf 111055641018418) (lf 42333143965709)) (node (lf 12416622761) (lf 7379508363183486566428) (lf 12416622761) (lf 12416622761)) (node (lf 51133398278171) (lf 1071986462344200300) (lf 51133398278171) (lf 51133398278171)) (node (lf 139104664527037) (lf 1071939182068531222) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 963870386017198226) (lf 783720904101576748) (lf 8781695123058330501190) (lf 963870386017198226)) (node (lf 401441) (lf 7379517379178834346028) (lf 401441) (lf 401441)) (node (lf 15906709733) (lf 129751499767816) (lf 15906709733) (lf 15906709733)) (node (lf 3490065) (lf 909811792090546202) (lf 3490065) (lf 3490065))) (node (node (lf 10846928735012546469922) (lf 981884785264377910) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 58829040082955) (lf 9372080995515052818484) (lf 58829040082955) (lf 58829040082955)) (node (lf 17047609518) (lf 891789696731234316) (lf 17047609518) (lf 17047609518)) (node (lf 3547567) (lf 134148203773988) (lf 3547567) (lf 3547567))) (node (node (lf 16174686381) (lf 1135024764781297750) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157712302146) (lf 141296774184974) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 136905775308983) (lf 1044913185855160334) (lf 136905775308983) (lf 136905775308983)) (node (lf 3506545) (lf 137447141425190) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1171471) (lf 1135014318682636312) (lf 1044946171204288562) (lf 1171471)) (node (lf 138001528610971) (lf 7896161312436369653788) (lf 138001528610971) (lf 138001528610971)) (node (lf 137453651968154) (lf 78074452492296) (lf 137453651968154) (lf 137453651968154)) (node (lf 140204578889951) (lf 111060741341206) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 50031738724379) (lf 1080958479508570156) (lf 9224471026222716846154) (lf 50031738724379)) (node (lf 680003) (lf 9150503889449974857772) (lf 680003) (lf 680003)) (node (lf 128108474212521) (lf 1062924286098440200) (lf 128108474212521) (lf 128108474212521)) (node (lf 3277083) (lf 1044919782925025306) (lf 3277083) (lf 3277083))) (node (node (lf 128104984289417) (lf 1080966176089964602) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551710789) (lf 9371864826031473524794) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057660081) (lf 135249326424076) (lf 132507057660081) (lf 132507057660081)) (node (lf 3244363) (lf 129749620506660) (lf 3244363) (lf 3244363))) (node (node (lf 4094074917) (lf 1144052856904466556) (lf 4094074917) (lf 4094074917)) (node (lf 48934106587207) (lf 135247849357345) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554793) (lf 78069889384462) (lf 136905775554793) (lf 136905775554793)) (node (lf 3539321) (lf 16509747250) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 40133852274697) (lf 878285499884830736) (lf 127556905664586) (lf 40133852274697)) (node (lf 65424633258007) (lf 7527082313574408159256) (lf 65424633258007) (lf 65424633258007)) (node (lf 999917878962077846) (lf 17248993398) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 68727731871803) (lf 8707773007988211138574) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 114910844559501) (lf 1116982328255512604) (lf 909835981346619460) (lf 114910844559501)) (node (lf 12685058221) (lf 918826688195428392) (lf 12685058221) (lf 12685058221)) (node (lf 1827035) (lf 9224065665972369047560) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 1062931982679834646) (lf 3162371) (lf 3162371))) (node (node (lf 12617752716) (lf 819754099167117364) (lf 12617752716) (lf 12617752716)) (node (lf 57729259987013) (lf 9150666020136072118318) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930564993069) (lf 8781713103371979554824) (lf 59930564993069) (lf 59930564993069)) (node (lf 3522857) (lf 134148203528228) (lf 3522857) (lf 3522857))) (node (node (lf 26941189316623) (lf 1080976068271767587) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197556295) (lf 9372026965513663807564) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664576213) (lf 909804096046317580) (lf 139104664576213) (lf 139104664576213)) (node (lf 3391835) (lf 16375513126) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1006739467) (lf 981891930814890000) (lf 137454523727976) (lf 1006739467)) (node (lf 3825655833) (lf 7822338305145354944536) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 1157536168196784198) (lf 14564384981) (lf 14564384981)) (node (lf 1135045111048782010) (lf 9076870019049658892302) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 151738242203676) (lf 918841537642201128) (lf 1126035154961088580) (lf 151738242203676)) (node (lf 1564859) (lf 6715425585324827770924) (lf 1564859) (lf 1564859)) (node (lf 2105561) (lf 909801896485896200) (lf 2105561) (lf 2105561)) (node (lf 3547567) (lf 9076843001849941131286) (lf 3547567) (lf 3547567))) (node (node (lf 270353) (lf 1135006073083625524) (lf 270353) (lf 270353)) (node (lf 1044953874766045382) (lf 7896125296833490157620) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1957999) (lf 76968364376076) (lf 1957999) (lf 1957999)) (node (lf 3424567) (lf 5503336484) (lf 3424567) (lf 3424567))) (node (node (lf 3288703017) (lf 981901280086278228) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 630578723279699976) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511223) (lf 7305586271203111387150) (lf 69827109511223) (lf 69827109511223)) (node (lf 3342691) (lf 909835981346619430) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9887797121271134789642) (lf 878304192119652376) (lf 130849266237490) (lf 9887797121271134789642)) (node (lf 16711622825) (lf 9371756723147742019612) (lf 16711622825) (lf 16711622825)) (node (lf 50033349713947) (lf 1108019656671526945) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606910140) (lf 82466727837718) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 101715094462601) (lf 819749701120606252) (lf 9003083073541012045894) (lf 101715094462601)) (node (lf 1564849) (lf 7379535393577343860780) (lf 1564849) (lf 1564849)) (node (lf 1908841) (lf 137448081276936) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 10335174682) (lf 3293461) (lf 3293461))) (node (node (lf 1384489) (lf 1135007172595253302) (lf 1384489) (lf 1384489)) (node (lf 58829979607051) (lf 7822320307239519846454) (lf 58829979607051) (lf 58829979607051)) (node (lf 111225898279995991999184944) (lf 1062926485121449996) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3260741) (lf 1044943972181000228) (lf 3260741) (lf 3260741))) (node (node (lf 8855234388183685070992) (lf 1080983768276009050) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 64327135158341) (lf 17248239642) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050661371822294) (lf 1107963581577871374) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 3309941) (lf 1108016358136594470) (lf 3309941) (lf 3309941)))) (node (node (node (lf 11745239183) (lf 774708756574732316) (lf 1107996566926999602) (lf 11745239183)) (node (lf 137451705688218) (lf 9372080982320913285148) (lf 137451705688218) (lf 137451705688218)) (node (lf 6241869853) (lf 7453124191697502322696) (lf 6241869853) (lf 6241869853)) (node (lf 140204310388959) (lf 130851950936086) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1270064576834265098) (lf 810743601377476654) (lf 1099008059235991634) (lf 1270064576834265098)) (node (lf 11953868503918762827842) (lf 1135001672419491884) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 136904835670185) (lf 8707754990291166740488) (lf 136904835670185) (lf 136904835670185)) (node (lf 3473693) (lf 1107970178647883802) (lf 3473693) (lf 3473693))) (node (node (lf 127555161366664) (lf 918844286085726280) (lf 127555161366664) (lf 127555161366664)) (node (lf 59928820162629) (lf 8855419042361449857082) (lf 59928820162629) (lf 59928820162629)) (node (lf 9445818464107209818288) (lf 1044912086343630860) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3391821) (lf 1062977062656868388) (lf 3391821) (lf 3391821))) (node (node (lf 12617973941) (lf 7379400274593406222360) (lf 12617973941) (lf 12617973941)) (node (lf 52232641470487) (lf 409633) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775456441) (lf 1071934784022134798) (lf 136905775456441) (lf 136905775456441)) (node (lf 3309947) (lf 671812) (lf 3309947) (lf 3309947))))) (node (node (node (node (lf 1188989886728896521) (lf 783715955024183312) (lf 135253487173706) (lf 1188989886728896521)) (node (lf 93696104730989123407855638) (lf 6863008534118911098904) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 141303619682354) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13946306041455445885018) (lf 1062927584633438222) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 936845489248256140) (lf 774711505823563816) (lf 111056177938500) (lf 936845489248256140)) (node (lf 16980091053) (lf 8855355982071061905448) (lf 16980091053) (lf 16980091053)) (node (lf 778333) (lf 74771354386440) (lf 778333) (lf 778333)) (node (lf 3227907) (lf 1125982378402545686) (lf 3227907) (lf 3227907))) (node (node (lf 12819062927) (lf 900827139937992756) (lf 12819062927) (lf 12819062927)) (node (lf 57729259970569) (lf 7379517383576880857140) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 78074720927756) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522861) (lf 13288128548) (lf 3522861) (lf 3522861))) (node (node (lf 131403519221903) (lf 1144026466477916236) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028197523471) (lf 1135039055815114830) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905641074869) (lf 1098955282677645324) (lf 136905641074869) (lf 136905641074869)) (node (lf 3375457) (lf 108856349179942) (lf 3375457) (lf 3375457)))) (node (node (node (lf 5033287691) (lf 1144003925214478352) (lf 137454792163436) (lf 5033287691)) (node (lf 8120639541) (lf 9372080980121890029592) (lf 8120639541) (lf 8120639541)) (node (lf 14564368585) (lf 1157552661139882058) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658419804) (lf 82465922514966) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1252047979033067543) (lf 963862690173468712) (lf 9076707920249398837318) (lf 1252047979033067543)) (node (lf 17114325175) (lf 810742496161595436) (lf 17114325175) (lf 17114325175)) (node (lf 194620672196642) (lf 1098953083654029320) (lf 194620672196642) (lf 194620672196642)) (node (lf 3326217) (lf 10335059994) (lf 3326217) (lf 3326217))) (node (node (lf 417827) (lf 900819991971561526) (lf 417827) (lf 417827)) (node (lf 8560262142083443769480) (lf 8855392017465150701620) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129856700463) (lf 909804095509135372) (lf 62129856700463) (lf 62129856700463)) (node (lf 3522875) (lf 134148203626532) (lf 3522875) (lf 3522875))) (node (node (lf 7583703081) (lf 1117009268907638868) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 9395511308) (lf 14027432081) (lf 14027432081)) (node (lf 1684415537923153974) (lf 9529753614) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3244397) (lf 1071965570347876390) (lf 3244397) (lf 3244397)))) (node (node (node (lf 112711552868493) (lf 89620398850072) (lf 108857154650162) (lf 112711552868493)) (node (lf 33539064487963) (lf 9371765730346996776988) (lf 33539064487963) (lf 33539064487963)) (node (lf 104576584825608357357895706) (lf 76974940848136) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69827243728991) (lf 82468875321366) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 101165338640520) (lf 918828892922937388) (lf 1044946171204354122) (lf 101165338640520)) (node (lf 2105533) (lf 7822320301741961707564) (lf 2105533) (lf 2105533)) (node (lf 66527500509225) (lf 74772294025224) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293463) (lf 10335436826) (lf 3293463) (lf 3293463))) (node (node (lf 57727112241189) (lf 900822190994817082) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233316286277107722) (lf 1144014369366589494) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132507192107241) (lf 9395798028) (lf 132507192107241) (lf 132507192107241)) (node (lf 3211591) (lf 1126008766681628708) (lf 3211591) (lf 3211591))) (node (node (lf 1378133375436873762) (lf 1117024659922944112) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 7852499029) (lf 3355738145) (lf 7852499029) (lf 7852499029)) (node (lf 1144050111280234678) (lf 111060204470286) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 3309943) (lf 557106) (lf 3309943) (lf 3309943)))) (node (node (node (lf 82209907356971112272592904) (lf 837759151358033948) (lf 134148203888690) (lf 82209907356971112272592904)) (node (lf 4094124061) (lf 7822230227550390878248) (lf 4094124061) (lf 4094124061)) (node (lf 8389369933) (lf 675614713312362504) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099733975230) (lf 82467935895574) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 120409073885339) (lf 900815593925050414) (lf 8781713156148537688168) (lf 120409073885339)) (node (lf 1459212463857246274) (lf 9371900847131911159852) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1117020815994978472) (lf 9224263824355973709832) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3195173) (lf 8560199061995336056858) (lf 3195173) (lf 3195173))) (node (node (lf 59927477723173) (lf 954873085252239432) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114947084) (lf 9298077857433082495048) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846332147) (lf 1107962482066341900) (lf 16846332147) (lf 16846332147)) (node (lf 3440975) (lf 1099008059235991588) (lf 3440975) (lf 3440975))) (node (node (lf 16376103093) (lf 9371648634557661675544) (lf 16376103093) (lf 16376103093)) (node (lf 65426780905495) (lf 2105412) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641107641) (lf 909805195021025294) (lf 136905641107641) (lf 136905641107641)) (node (lf 3416479) (lf 16375513156) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p43103 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a643a882fb18591ad625b83e48d5b064c00991eb0d1e1a545b2869116d212e425b851b17722b5435689f507260d04021806309ae297c3588b610d6a47f435746b58326004c347869316ce12dc171843517d11abe348868f16d20a34241869516ca0ee40e081370d262d9c34286ae8d631a443478b69051a120c34a8b650772070409b869316ce1a142c3842d0d5f17b43f287e70d5e1ac437986cb021a0204074806f2395064e25c84b70326135c1a0868f0d2a2d943498b670326136c545869116d21a148fc802b0052289c4fa8135086a0ee438d8b5d08fe14645e48043010a1b2436686cf0d5e1acc35a87770f4a1f3c1bf84ad0ab20e6c5af4bc98d1e1a545b2869116d214648f58bc9009e30e238dc68f0d2a2d943498b670326136c545802913ea00ac513920123f247ac25c871b072530e68ee8a5e8e371a3c34a8b6507721a4c5b38435026a1a445b48043010a1b2436586af0d621bcc38d86e701aa30e452f806315aa146c1458182987302e4348868f16d212cc16c8483051a0434074812c832712dc5dc83e503252ee6347869316ce12dc171824524022fa20c9c68f0d262d9c5b0842d0d222da42c3869516ca2ee428c8b5d0a362b548f5868505ca0b7c2f687e70d621b2c8fb86ad13ea070461c8192a3ef1a3c3498b6716c210b43488b690b0e1a142f687e70d621b2c34a8b65177214645ae851b15aa47ac25c91f9072630e6021805f13ea04dc8fb4bb9a3d61a3c3498b670d2a2d943488b690d0a2ee48fc91fb0f921ac43f3920118722d842c3842d0bd930e6347869316ce47ac5dc920118960cc46168c39062225741e991ff084e0c1c17e9203a25e1d72900c243048a2a2c0158a26a3ff47ac5dc868f0d2a2d948fc91fb0f921ac43f3869316ce1a1425b85ed23fb16141f551fb8d1e1a545b286850aba0eac5af51f9837e0704545802913e947de1dc8084a3eb07041dc855ca3e71f943fec7ff0ff947a6348868f0d262d9c8f48b68a3e31ab44fa801517d3039c51346ad89720b9402f80a285ef0bdc3ad91670295050e5f48c2b0d5a050a8f7c7050eb31e743ac470784022c8a356c7070d5a0bfa8f6c537035147ae8f591e68ddb1adc37651eb89a612dc1f286930d220b8c16f81f70b61008e011800ca3d316142c3915116c1479e347869316ce1a445b482e305be080459191e58b122fb65f681e7183d478e17d91e1897e1d448efc7f10f59477616f8116a3b70bb401f835c8f170f44351c0010f161f0c35151d9897212dc0078340a2f71c2435cc7f10d711c4e389917b060d475e0f9814aa3ab13cc30551d3839605ca8e8c2d10bd6473e8da8746861f0bc418751cd87760ce28e5c2d9096604ba8e4c4ad2312468c3cf48099012202c3fd51c785c2471616a81a2a38715fc26651c1887e0f9a2bdc695078215ea5e3cbc705cd46fe25982e6a37b1a542bd47458e8a0b428d2d1a505a146ee178800ca37316042eb51b78d6e1eaa8dac6b10fcd46ce25686f30ffe1e828d8c745235f1ffc38d51ad80c604523d3c6b50f4e12b28d5cf5d07f63dca8d4c2330b76469e1689189234b1d0c8d1c80b10111b6e3f986da9eeb3dd422b8f6aa34311143044be397c60b9a8cfc1cb052e0622399c7e90e6546762c084cca3370a5c0fc5199899e13328cbc29703960b9a8cac3bb0681464e5fc82e697eb2fd41735191856609c28c7c76f0f1119ae343848f0cd5463633685de8e73202c39c430b85e20c2a8c5c687092219aa8c4c6870cd5461e346855b230b0b443e587cd0e911fd63ee87f4a30712b43ca880b0f3d1e464058790a3031f143bec80b0ef91aa63c685930d521f5a5d1c70b02a11ebe3d784be817b02f4387c70f0dbb1f0c36e4b0f8d2a1a443478ba30a7a2e7a559c69115662c3a3b0c79d0ec145fe8a287088d5b1ab43ad517d8d5a1c4a8bdc6ad0ec51a7634e82eb0ebe0c22396c2ef22e51b163f986c48d4b1cb435291798d4600028bbc4b308d145d634a868f0a9145ce18483d122e31d7c3f987868edf1f743b7516f807245b617f916b8ea21a6434bc697000145a63a887f10e4d452e09e914aa2cf1ab438343cf85de0f3a8b2d12f0f09449e000912702951b4e3f886d282ab04f40aa5163842a0fe48ac51618f3a1e323d9c7b3097d457e25f83cf0f671ecc8aec7c30f151c2e25f870b0fe61eba8adc2710c65456617783d103be455e3c6879d0e5d05560cd8154a2ab057c0a95153827a085489bc4bf226e077a8a8c4b707d5453e08480b6a29b444c394514b842a077a8a4c7b3097d451e39391458fe21bf28a1d13f226e12fa8a0c1f70b5144fe0f481dca27b0bb428386a0a22f445c3b7513b83d644e625f81dd226f1ecc89ac7c30e5944ae0438078a237446c1b04ab38d2a1a448958ab28ee31e743b8513385da0dbc1af46a186be1dbc350869f8d3e000288dd11b0edd44c63b5912f8fe21d42896c2ed097d44ae34a86910a3a147c58c512182aa2ad6890870a95672ad428c8ab2a25312fc3da86a78d521a9c00051278dfa1fc434b40578212015a892c30922471d7c890c69d0d371a6c000511f8f5e44763f9875ea22b4454600511b8d4244663d884bea22f1f743d85115872e301a889c7f30e1530de17582ed186d444609e8bf4a21f140c608510d827a0552885c13f03b50f2e17783caa2130ed40df84dd0ab5) (q (ReplayFast.packedGroup 6 0x1dda39dc7ff0e751e5640587948f731f0c3ea46ef8f861bba36ac7c30da91ed63ee87be8d831f7436047ab8fe61eea35dc7f30d751e963f887d28f471fc43dc44bf8f6a12fa256c7ab09591e863d284ac8f3f1e8c256474b8f4212b23a4c79f09590b463a582d08d571d2416840018d5600021e6c2ef07990f4617783d0810704dc041513f827e44fa0eec13f03b9054e09e8152829f04f40a74151827a0542184c2eb061144de2849136a3cf0ed48f351178936445a8e5c68f239529de3488a76a3431a4c8d051b18d2246c2625c137189547d634691f4a3af04ec8eb51cd887e47328fcc3bb07192c3e5bf8b0e86c70bcc1b145798d2a15e22bbc6950aed15d634a85748ae71a542b951098d1a4422186c2f106190d9e179836686cb0bcc1b246598d221962305c6930c151a0e34786828c131a4c30446078d26181a302c6930c09180e34986028d031a3c340467f8d1e19fa33ec68f0cf919ee347867a8caf1a4432b46558d221952329c6910ca519463488650a35b0a748d6474782d60b443a387158fd21c528dbc63b0c6d1d3616884ad236e1d323a1c74305a147de168874f0e9947ce0438068a2ab04f48aa51f18a1a141480c51378a0640fa0d5c2eb07f244da0d3c1a705ae06aa8f5c041227b0dbc89e4c418a16140c620471385d61c4a390c80b0e4145ce88e86fe8e2704f43895159827e456289bc45522e51e3609f86930d1e176410184bf0f6a44dc3ce8b830f192d3e348868f169d3146282850918a11ab600786aca3d31a4434784650b0218c2896c13b1751052e09d814a98b311943184c3d987a44b462c51df8c7a03e2896c3f91891077e09f81de8ebf1fcc3af830585d60c125d4c14b0dfb12fc8ef86fc92b304ec4ac4b778d2a1a445a68ba90c222dda892c5032291447e02086a295bb1a543478adc8f831f743e04bf5a2261d4a5d0c5190de52e7609f913696232e84588853d17392e8e1759124970f1ecc1e8478d8f1a0f42385c70b02a5050e60b82e505b20b8c16f8bf50286464a3dbc7b7097d2e0e30d861701f12dfe2a1853f16991ec63d8912c96fb04f45d14b07897e447c1824ae78de61a543488b870a762b9c28d8b8895bb2c1c5c1853d170116865bf8add0a362df22cbc5970b4213328f3c68d037e13742ae51dd8532045a8e7c1cd013d472e24a8682a367126420a433d878a0754050433b867612d419e51b18542195a8bbc3bb0975156e346855aa22f03240984c458786027a5d3c1b50ab129de2d18654947f0a3432249ef89e213cc018438185ea0ebc1c049ed88560bd419141fb887a038a07ccba7147e1a4434789ed13de00340fd80f914ed28fe0078a3e974f1a4434791dd03f629da5a7c5810c6507ee62286910d1e12dc17182df07d62e9c05781fa8e271c4c0a94635a2ee18d251fcc450d221a3c25b82e305be080407383eb169e28fc0568ba68ed3090c0b641fb83f62d3a368c6d10e9e1da2629c7cf0d9f1ea43674c4b83820ee40404c458d221a3c6228707169d31160f087ca987305f40364c2d8afa307626884cc97f30f942d34bed900a1be63d486f897d70ba48f14be98afa13325ebc2e905ef04ec17b4bc985e20d9a5dccbd7183209945fc46358d221a3c31a4bb189a614c25d7c4db04862e6e8c2855c973306242984b97851a120c32191f30bd12da616880d50e8e1b9e3f486e6969b1a54347869117621a4c5d782e305be07dc5a685890f962fb207cc2df01f2044a5b3c7070f952d968d882d096bf473c1684b5d8dce1fa4365473590161cd25add1b302192a2e3f686eb8f521baa52fc1b50ab91b365ff8c01062e303a359c6b30d991f6e3f987da93eb13e40ba495d895a17b48da87a28de71bcc3478695172e1a445cd895d0a361ac4579495d8de630745f5868f0e0e079c59d495985fe47bc0a446b78d6e1b423f3d11f097d1f2e3498691096e0f942d547ad8d261a5427d4767841a461a0a1c229042a050a3a8d1e105fd1c6e3d684be8e2f12fc88b835c8de71bcc60a86950d22134c297470785c60b7c0fb46f38d261a3c5cc869117360b8c16f85850b12080459d46b58d661f2a358c2e505be062a357c6930d1e176234cc7eb0b631f343b345ab8b6213042d541db801e00320c9c6b70e2d050e8f386950d26064c34c858503b60f4c347869516ca1a4c5b3819316b6136421891eb12b21a445b4895d0972312c28d851915aa2d741c9804300be018c4fa8a5f0d5e090c11f814283b71a443478b690d262d9c5b085870d2a2d940c98b5b09b247ac25c82e305be076c5ae839300861bcc35a8c530a362b5402f806313ea297c358823f0e0d1bce25c91eb0d1e1a445b4869516ca064c5ad81db16ba0e4c021869316ce136417182df1896146c56a805f00c627d452f86b1047e07dc59146b58d2a1a4c34cc4d109f1076e28c82f51859064e8f5868f0d2a2d943488b6903262d7428c86b516c230b41ec8c448327064c00986950d2612e425b869903b60d0427d84d107d5076e347869516ca1a64545819300261a445b484b705c6076c28d91f115a9076e348868f16d21a4c5b38b610b0e1a545b286991516136c1b491eb1896314c26881da8d33064c00984b9096e1a6426b83408d5b029400646998d5a47ac8f48c5306d2312c27786b503b70c448f5868f12b2257434986910b62078460e81db0e4e) (ReplayFast.packedGroup 6 0x178c0a180610d221a3c16f8b0b0a12305c60c86af0c6647a48c84b0b80c2178c5ee8bff05d204ec349868f097e458460b85d7181a0fb48d445e3a57e304c58d84cf181e178c5854b1b82861a54348852f070e2c6a96cc72f03bd4b5e0cd8150a5ab00f435352d3a5020bf2968d1e105f94b3e46288cb0a7a22820a1c68f0d2201840a186330c6212cc966c10308d12eae48a853b121d050e60c92bf0286304a5bbc7fd0e952c568fa8c531895050e3068b150d9a050a58ac2d905be0b8c1729193180e183413980610d261a4434784b30d5e175c2338c0d04060fb422a8b7722b20f443c787312216078458a8bab182a134c2d44b158a7a2c52588c13f097d2c2e58586950d261a3c5884b6788aa0f4258cc53b16312c563088b14962f30541eb8c0c8f5b183c3e94055806e0152030c4c10d221a542978061070e2c5a366cc190cba305a030c6cd09821a4434a852f09720e34298805f09660b6403085830c6b01e4098458388260c3a030c6cd09821a4434a852f09720e34298806105e213240068b6705be0b642c187ad014a09c431a47ad8d9a130434886950a5e12e41c6853100be018425b84b305ca0b8c20c830b0f5a05d41a080e3005914e629c84be97571a4c34780f9175616242c3910b251f455c1e74c37828e300637f8b07a226054a3d6c4c105ca0b8c3d6833102e51b3695f86cd18252b76889928e8d9b1b3426786950d2613e41888add186e4b3460083970a162c1a3afc75f0ed92c1e5ee813b160d4b3656e8c0697331ad44074b1b8d2a1a4458bc2e505be2e62585cb7f0d2a1a4c3478b170a762c6a584c38706c52b7696686cd896e12e419b92bf18261b3434a868f15ba2dfc584853b16154b3634a869105ca0b7c26785310a5e0e1c0c452cb87f64802964c2fb17fd4b1e18b92c2a58b480c18252c3860a49843ae52c1862e478a95fc6950d1e152a95ec24d0c114aee160812e979f2f3c25d52b9862213f295bc24b045117062f085c0a56b45841e852b387f20c22958c7fd0e894abe0398082a55b08540a952ab856e09c2954c20317394a9e10e8152a54b0a3c13852a3842e077a3a0d1bd05ba1962168c74105a149f6176927ca3030e8c8c0855aa5430dbc900529f8bc6139a94ec57f0b4618da94dc3d70b254a6610a910aa52f055c0a85295877a46f2949c44301c54a462a884e4a51f080c0a9525d87fa4972946c3f9060d46968d28668a5171dbc1af5289a42a1ffa943c54d250b075403c516b85da45ac90c5283879a4a0618883ed061549fe2f085a6a4fb481c3d85169a2d2077293dc6370c660afc8e552798c7218c414a8658a4ef003c019527585361962939c24d0c0d49b69368066a4e30ca4186526f85f608be8f78146845b08bc16a822c87e70c5c17d4315862a0fcc183526d853a062a935c3ed060d49a60b081529b6b087410a8db4a4cf0854642526589fa13e412b8606a4c702240325261a25e0bea3d8d16b05f50d761ae876f0f61497e1ed83cc983b15fc60e525d843a030292dc27b0e9949660e381a4a4af05740a347e78fce0e5c18452558db60302929d1b51019082e10d820b0e9949463c087a0a49f1f9c183471785da0dbc38b524d8876181a925c44d07a149268ae87fea48f07a40a5524583d2442a921c5c109be054a920c317060d465e8cb8668a47f021c018523d8bc6164291dc26f24612e9e5d384bea47345c41e652378d4e48d6397910aa4671ad42ad426f84da09ba918c57f0c7218dc33a864b05cd48be88580ad079948b60f5910aa4570efc050426f84de0b9a914c6230999489e1508116a44b19cc2a452238fca1ff4321405580fa0152910c3991745487e0f081dca43b0fe41fe8e46a4370f647a7521986de0f6417f521782d2051a0a2c157028948561f6830ea42745843825211853e1962907c1e723f948361ed81eb24170f34904d1572215481e188830ca40b06542a8854ca4030f6452f51ff83d247f688591fba28e052a898d13105f547563ed85c0a3530f5c1e651978f4e20428b1c63b0aa21482392c7250d5544ee1778000975f0dbc17f4ba7a2c20f325cbd18f06bd297e1e68a3fa2ca0bfa4f6c36f05f5202e32d85bc8fff115c1e847f387320c223f8c6b50f411fa615791a88fbb06fc5d747d5827e44ea3e9c689172d1f3609e91628f871a345d347bf875e27b21c0c47907011eee3448a3e8f531a3452f479d8d2647523ccc24f232d1d3e124822685ff0ba417f45ed8d1617b22f5c68b0bd5179e34585e6821b04cc08646678d0e199a334c6870cd1198e34386628ccb1a1c332407f826e01fa17cc2e905f10bf617482fc85f70ba417d45e98d1617a2320c6890c81051e09d8146860f0bac1834149827605220a2c13b0289021609b8084810304dc04045578d1a155a2aac68d0aa91576346855c81ab04d406a46438d12190a323c6890c8d18fe344863e8c8b1a24322435d85da0d721afc2ed06bd0d6e176835a86b30bb41ac436185da0d822acc68d0ab11cfe3a7873e8e3f1d3c38f46fb8e9e1bea3c1c7a90f311d063d4878280031d0400047318e821cc2370c7410dc11b663a086d88d7f1d0435f46df8f3a1b7a36bc79d0dad1b0e3ce86c28d7b1e7435e47818f9a1e023bcc7cd0ef11c963e687248e3b1f3438e47938fd21e4a3b2c7e90ec91cde3f487368f2f1ffc3cb47778ffe))) (q (ReplayFast.packedGroup 6 0x8c607855313c22eb43db84bf0e6245848c9910b0b160f3a011c6cd0d1e1a4c2ee84b705ee2c145dc82d909920bcc0bd869505ca0b8c27d84f9044e02940118172960b304c16f82d904e61a5434882e516f614f40d28b0495fb00dc35342f780c20bdc6084af78d1e2e0c3088b0295eb1d643eb4af18b260f3c577d1610fad0bde17b91a895db2e642ad42f798322bb4577863d0c1e2d345c385530a3605ec34a86930d22305460785a70b5213e41e981e106222ffc17482f717b92bbe29b82e505b206945878b1295db14dc60c86930d1e0b9417182df05b22bb431e80f90d9a464c2eb8aef07da04fc60c8505097e45841e88c0c95df0bbc6064aed85be05ec349869105c6450460a4ae785fa1f2e8f781488e0f0ba489444b7a5c212dc1f292dd180e1a5434887070f962c5c573836f1866306c0f58b3f0a322d02573c6930d222e445c791e516692ace46488c50a36227a555c3d714bd1c2e38582fe954b0bc42664a9fa34619a24f2c4c90c62040c3194997810e00ba4aec34d22511e360868c4b0d661bda385c13b23c11bf612284350bd61bce2ad86d18d6a1faa358c13d0e151abe0b081508d0b0bb48af466186de44c41af45a58ab6314c04144b98426442a259c2e90f6d05ee34786950a9205ea100c63d182105ee357817b180d05fe00791f282f7304c0bd92dd09a22ffc60a836f05be0b94030818b09721abc1c582ed02fe055c349869104022bc457784b317b9080625c86af00c20e2c37982df05ca062c16c82010a7a146c0d28ab287371b44192420189721abc030838b09a20b8c16f82010735140609d85890a0112ce2c4858712b105ee0308c1102f612cc617417b8b4a154c0bd45a5896630aa0bdc4b90d5e01841c5878d25b605ea280c6fd029112ce609878d06de12e4357806107164b9c0bdc17f05ca0b8c0bd80610d2a0b645768bc3001e47cc0d48ae716fe2c321cdc6950d261a445ca8b930b122ce21bcc457079d05fe96e817f25b64b74259817f0a3a304c2a980610d5e31045f28c3f027613446128c4305d21edc8b391d682ff0de40bf869107362e22259c37902fe1a543488b9e87371abc970437982fe2bd21bbc04106c105fe60986af00c21a5434884b9071605fc37983790a762e520bfc37709721abc030838b182605fc1ce8af725ba12dc25982e505c60b7c16c836f06ea2f3c5e3830d23b20d0404386b100d10de660992dd09721abc030838b174205fc1768af718820c3418884b90d5e01841c586952592265c8f0437789721abc030838b02fe4b7460986950d26135c268850106220ddc5d084b90d5e01841c583950736310434a82e505c60b7c16c837917c60dbc4cb8bea86f312e4357806107160bb4620869522a2169454f8aa506de0de22d2c0610d2a0b9416f85a5171a147c0c58afc8b4b0bb434a86930d0a11ec1bc836f17262c2c121842d176a2572291d1b50f3d0de609d8c331616163428f8ba886ef1a5434880f90a764b6c5ca417f98262bdc96e86af0d2a1a445d98be518b203e429d849113ca2aac1868311184a05fc61f84d118860ddc1f08ba486ef1abc5f28c25027601846098c4125c905fe34a869109721abc030838b172a0ddc1bc8693175a090c62084d702ca13540bf83d30b4a0bf45a5875502821ed4291417f8b0a1a443498695175a279407c8685174a16ac21681e10f4e12b43f685e90cc244b40bf91f698b34b7460986af00c212e41c58c59174314ec5d04c598d5e2f94612806102764b746098c410d2a1a4c62c8c4309aa14041888beb0a3e0ba409d87b70e36459c897814b0b1a0bf262ccc130d5e2f9461282e9097201841c5813b25ba310434a869309a230fc62c851f153e2e4c26f91e298b31abc6128be515ee01846098c4105d204ec34986910e3644b489781e10b560f4c90382fc95ef1abc609911505be0b94030818b0d5e12e496e86950d222bd457b8b9f0a3a0e2c5c44af585be0b94030818b0d5e12e496e8c1315ea147c62c4af585be0b94030818b0d5e12e496e8c130d2a2bd428c8c5987162b9a624c31105f930f61eb82fc9847452458cd13522152c2e34a86931726161c5c6478d80c21ac2357c6950d1e1abc585854a8d5f1abc609422f845e0bf2357cc0d0d5e4b7428184c10d261a3c17282e305be0b64177878d0d5e183429b91de8f1b175c1f6878c962703e434a869116322c4a3c6c78d23252e1e5a6851901f11abe260868f0d221abc3188c188d5f1304348868f09660b7c16c86af22b611aa357c6af089a4b742818c591892308c177813f229245741e883ed061e30f2357c44d25ba140c26086930d1e175c1f686af18920bbc611813f170d316626086910d1e3162975d14502954ba631e8c14a3bf01846088c130d9a477c5a684d125cf154c60751df98321b348ef8c1489df00b4277802e8ebf0e643af91daa5cb0f4c96852e387a60bf25e1cc1117ba06045e152e180c212e41c552df8fc6468c3334b5b82660a240298b5aa5bb018460852db86de2ffa95fc15f02a14a3e0f98148a3d34a3c0ee51a9a2ea304a8bfc15f028e45fc0a84c1785da1a825a7c4d309991b363668c12963704ec96840619616018258bcb1717fd2c2e34a868f05ca0b642a481a48d5f0b7c16c8b4f23d209c22f1c15702fa051a0a1c36905f5018658d806109a63052030d2bf1826) (q (ReplayFast.packedGroup 6 0x120c8c9417782f20b840bb5073886a41ca3ccc24b0f3146362c0918c968316045a047bb89061eea3cec2570f391d3e15d874ea5f30af497c52c3858a4b0a830c2c520c114e612c8538960b10ec582468f878a1a3a2eec2590bb9304e15c8c12961f0c5c58784e6a4734a341fc9238a6a70c7c17e42f9827a0ba418b81530e22444c3b087590f5e0c141a382f8a6a30954071534f853e195a9a6c55f09f54d2e0f38148a6930b5c1708226a68f11e41bf534587720204629931ca6870f6c8af5341886213642f5533f8536195299ec1c3034518ae14a862b0ca91c660ce871903054cee13d82330d554ce629f855aa66f382c71483971c294cd60e293338576068a998c2e105ba07da371c2b1085202ec2dd814d01aa088439a86e2a65f09142f5532d84fa06e48fb532b88260c2a5b4c435048a2da2994c52509992e6e0e083b917351fc61dc87f123e94c9e8a68152a64b453c36986968d5307a435483cca647149c2a453218e7e201a98fc55f0a954c760e08558a6372fb40865319870e0d9298bc4d10bde13e298ac4d10bde13ea5cccb9906bd4746122843523a14c4e2839128a447488c2f6531180860212987c36707154c363a18735043d100e3cf879308054c2e3458245086a148c2f553098d661aaa983c3f924bd4c16978876306094c0e05782fea6030c34187831107da314290dc3db24354bfe35183cea5fb124c20b524f85d60c5c9274c218886039a5f7cc2103d22fba97dc0fd02294be6066849b02594bde212848d095949de04f927701414bd60e680a2a5e700f400052f1827a000288dc50b007e446a977c13b23ae07cc25f92ed8a2a164a974c29703ed2d3e2be8b4ea5cf0a7c0e18188a5cb15fc3248636a5c345e436a9135016e4b7607781dca2370bb41ce911aa5b71dcc1b052c9831a237a961c49d0cfd4aee1eb923ca5530bec1a38304a4e70f641e7523b8daa1c0a385c2e90e15457e177915e8d3b1a743c352318302051a8fdc66d0a9147ce1f285aea3df0fec109920ca3cb0c440ab84fea3c747ec0ee51df83ce44e28ecc1e703b946a62f785a8a3270a3432146a58d4a077a8c7d12f228a0bf40568148a2ef130414b829b0a6945d617486a6a2cb124c234419186620c320c6c18d05ba06428adc033005a454621c83c303fd45060e881c500f144660e083b90ab5445626384c30b4e16b414d824f03f92d76160849d0a8e1a0a20fc245086a03545ae80828837107c257841aa2230bc41b6c43908290dae1b5836d0f3d443e09d81490e0a45143ac86a70e360d3c17d5073848a17a2830c49d026137ce22c83ce98b310fc21b830a98a30f34621d16505f908ae066822a94ef0a6c53b4c41978e15e41e28030987f1ae400f4c3387f60f3260ccc19185f30bc1ce839f20b930be839839920c930ae1628c25893a04ba60fc3192585306e32b85ae983337dc6f883971be530561eb8b8298271254317867e98230afc33f4c0f8a92153c606c1c92379301e186830f1743124c5d04bff89364aea5f5c6d9016d2f96577923c97c70c7c17d4bdd80fa007a5e7c3c306812f1e1e0857897871afc00f4bb9a0c20c64829473d8826033a38ec71d0e792ed614c806c976704ec09f8f1a975b17642ef843b0c151afe35f875a9753034c0104b9f88aa2e7a5d2c31705f92e8621c8274973f0d845ccd18f07a12e5615e80cd093604c25c9c49d0a9d1c663908718971f072c14881fc971b0f8417e4b898db21e3a5c1cb8305fd2e1e1b482fe970745941e7472d87f61cb25bfc31709ca0c143b087bc96f70ef42bc4b4d893604aa5a5c0c106121b843b14b418cda175a59fc003223a1aec88983070042054c1f68b3981a2080c0674b17856e125c081812c96270bb488d4b0fa226447418385b902a52c36043800f02fe2c2e033829d02252c162e792728d2b146c34a4af7887618224f0c2a704661d123d9c48300a6147c0868bed0c891e6606380e28d9b08fc2c485e88d2b06ec2ac45d589320afc2ea867e8d271124348c25901cd1a3e0ea80a28c1f10e422380ce8bbb112407145398892182a290c4c509f512ee2af84f90b3a14c225bc55f05ca0b9e161854885cb157c2a642df80da019c0e680a085b3157c2994023804648ea13bc023246109be011826e84eb008c8bb420180461e620ffc023097507f601182e682f709d4169827681f307fc16d81fc80c3003c06c8996804712dc17b8061004603e42bf8c15181a444417791751826443c25f9161028b0f6c1e740f9896e008c348868f05be0b64318863308ca09c2011d1751826444460682ef1832018462887b7097e459c8b092dd0402008c07c8b4d0d261a442a9851b05ca0f4c2d581e102f61a543498c0f17ba051427d42e580462d3407c851b05be0b641398c0d1832018434782e503160f3c56d844d15ed0bde22683668403305460c802301f20184100402380c230448888c0d05de30640308c510f66303417b86cd0afa306401185210c7a307c307861105de018462886930d1e0f441f692a90bb9008e8888c13181a0bbc60c8b0b160a008c5c189e10a712c2e17b86cd0afa4ba460c49e187da4ad2290c4b7181a0bbc60c806118a21a5434889e122321ed429082e386d20d8a011c2f70d9a2c142be8c1518322e0c6098c0d05de018462886950d261a4434782e505c60b7c16c85dd0406) (ReplayFast.packedGroup 6 0x4f029c6d38d1bbd4f060b48ae687d710dc1f553bf851e07e2621cc330632310a9c9cddf0a0e379231ec63d0c414e1e18b82e925a138562608e14a5db4e4c9c392eca2af455c1e653bd86322b9a9ddc04105d231dc89487630eb64aa29dcc763060d4ede1998030a76b0e2c03653b3856607f29d8c38503fd4eb616a8130865f0cbc18553ab8526044a9d4d10b017602d29d3c4b507d54e8626085490a4a18c29c7c2c10a9d4e16033829d00d14dde1608130a6c737dc0f48e34a6c307cc0f38df8a5a705249a581f31bf12c6658c8702a58b0b0c34052bb820e01b294fc187030a07f293cc7852497451489787a50292478617e84df0b21443e93983171885388e8858e218e5e387e3ac91611c3b0bfc9b083ce9c2b19b42ec4e0f88ae0d7a354c1e9079a1aa43c29145225e052c28f82fe9bab0a9c3a34dd1a25e4e8417f4dcd97662f2e174850723c24862585c2570c152b76336927883334e9c0cc495d86560c32117cb0b00d107b618c82fc833308bc6e4813d03322b744ae8e211c46384c28581ec92bb2f2c4ae4bcd86224eb41854bcb9bce2f2c09e82e9097e2e9c3ac92d292bb2f345e5895d1bbd2f461fc8ba6979b04f470c8e351c1a4e0c71784cf1c524df40f48df69797142c6ef4add827a0ba46e38dc31b82142c342c4bf0f6e1d6434282ff069a44ea51fc32d08120c2a0f8c705029106666e48dbf033237820f6c2e9229212fc3db87b90eb2459c17e81f3272616440a48e1f09be133c70e41999bd204f411793631bce140c6f284cf263211341e787870f0a444c8a28de3179a2f2c0af92bf0292054c0a38199055a07b40f88b65030508be9d38add1b7e2f441178a3f1bb9372e220860298ef01040004a3f947e37ac6e58de907da31dc9cd8dcd099e0c2c18882fd0ea61eac6f1815f253d373e22b92729b9b0ba426a93a518f20c2c0ae831103e6443a63bc30b062207cc5738c7702be38526e5c3ed1baa372c185831105fa1d5c3dc81f3247a373c267939b1ba128fe7078dcd1bd228fc709939b1c3e133c70e8e3982be07cc9479385247928fe09d8ba7147e133c1e687850f4a2f4c71c8e14947f04ec5d38a3f275137366ea8dcb1b9a0f343c2912f0f4a2ebc6e884cf1b9e38e60f992ba9c1f386c712813b17a62e9a5e8c22f17a22c3c1f08e0e97a308bc5e883ed061e37726ebc1e925312fd624a854897a34d745878e08947f48040f99386879728fc1e54b0f86ce301c1b1422f9b7e2b749d3822e8e33145c0a34315a2c20be69258366845f375c18a84cf16122f441178e2b02be0c5c17e87530f562c3a117c4cf1bbe143c29b8de302be0c5c9be8bf5045e0be40f8821b0e312f4671c8e2d03e64df2289d2c505f90c566f48537062a4e3c5e885131c3d4dae17e9203060d38ce26284c303b5144e28982e927612f4609d82e926d612fa18ad3771c660fe418a8bd12753385c5e9c13b05d24eac1e64bd1a736377a18ac3f902760ba48a484bf0e1645743b083cb062a4a34184847306260d1424483a117a62f449284e339c364e6c7195377a7520ba471993772762144e3ac82ff03e6144a9d8c7050fae4bba6ebcdd71baa4ec46e884cf1b9e0c5c17e87570f7207cc91e53b19b9a4e6c6e593a987f24d729b5c75926b52b769b593a91b7e2b746f053af888a0c2a56ec3d9099e372456e8dde98931d646244adda75e378c0af813b05d2257428693891bda0bfc8c68add0ea5257609d82e90e1625748af53af82760ba41f683cd0f0a44bc17f9389174d4eb61f68ba6a7571e14897938905fd4ea69b58dbf271e4e9e1f08de8a74b0cc418546a188ae010435053a385fe0d341e744b983d212e263bc31106622b9c0ae8c76a74307cc8a287a523ae147c94d539f80821a5a9cec15f03d205225fac317257e2fd417e539b8a0e0dbc38553998426308a9cbd3930a264bb617f875b0eae459c3dc92ed0295144e28b851302964e569c28592a72704ec17491490f6e1c2c3dc91670b26147c0a55391a5e21eda9c7c13b1bbe4e0c6f2538d8a1a37b29c5c35718294e261a5834f25fd4e1e28b851302964a6c9c2c7b90e054e0e17493818a0e1d461b78750a6ff1154286915ea6d74dac6f0537d82be0c5c573537b87da080c2f085daa6ef2ecc9b1536ba6d60f649bb5379840646329bbc66d24f211346df8dd926ba0f3c1f6878f231a1cc410181e7221549e698c9278a6d70f646df936b06c549e62609278a6eb0c640ae8ae6a2b3099422c9158a6e707a49b6537195de16429b7c3fb26b94db6132845923d14dae1b483870e1637b42828de4a6d307240d15367895e11aa9b2c36306ce0da42268b82a6b30d8c9ac8366a6c7457c3859361889a0da41b2535f87c207cc17491490f6e1c2c36a916706d202dc8eb810718714d761e68785225e4d6e17182fea6b311341b48c148e3306bc38c4c23827e308a5d3c2ef174d1ec617487b08fd31a1c3f447f18d1a1fc25b4c13516d12e6e09b8b9aa3a304d48e8478b827e1e2a910c03f2441450e09d914296b712045ad47178a0e1c5a3eec68b0fb94cee153933a8dc708d4371532d826e4cb2985c13526154bde1d492f693c309ec4f05357827644929aac13b0d4d25661748958a68b07049a25339836a4ce2978c2eb25e11ece14587b2932f003c4cb532f8b3a4cfa98ec435265d464e1dc931c82f3)))) (q (q (ReplayFast.packedGroup 6 0x30c6ae5325807204ec0f99324a89f39a40528ed6a2df0dec8b7544d80720002a25c1f323ae011c05b54498302475a351c13f05d61a8a8b8d3e322e230caa23c6d30e4d50d679593591e39480e18b920281db4fa40768f1ca28f451c0ee543187b630ca5ebd109171305ac0c987d081db2f5c5c491610dae04fc06182eb03ce1a9c01c8d5f07b203b4939542989a63ffa5c4c72f0e0a0baca1481e7269607740af943103ce04fc1ec84ef01d603c45c454298fae1cbc38280c303ce4d2c9fb814b03ba442c7c48bf117e6352c11a850f09a609f40db826504c60f640848f970e8a164c5c487fd08ea19125d2c3d717494fde382814b272f3e4c0c08d4a9dcf3b842688ee697af2f5c26984cf272e3ffc7fc8ed9014a39ac8a68f88a72f079c1ec936f1a4e0294770937d1d99349e0f38e7326fa39525ebc0c317ae134407c83e91a4e029476c81e707b234c40c693971dc5349e0618d271ffe39aca1485149a4f079c1ec936f031a349c73a939783022b025ebc36301860da40f393971dc234c476c8bd71dc54e5e0f380c3014a4e5c9fb8e6b1a4e39d45ebc3d9062e06045eb53f787f650a4900871128694e5e7fc92cb1ce5453625c914d2839450e21f8443132d449639781dc8a2b3c7439791248187030c28a8ff6a24b12e47c440c38a2a030c7f244e18eb24492080c7ab09c1030e0809143018614548148f2303d24fda8dbcee1099e3b8a8a1c5151e461454080902903d60f849cb91b7228651128dbc515020240a41f081eb272e02948db9445a046133c812544382ba3006600934a960f2c1c3a954418a0644a2a1fc3e103e64e5a9fcc3e1272d4de6232836682034de408085151fee134c28a836306d20fcc3ac8bb305d6409c9fc84bea87b079ca1dc2132867057496acc010291370e12381f68a230c5c3d841018a2a3c8c18092d51b860d8c9bc8bb306d2134c28a81011fee0bac18b83f30eb212fc8128ccb02d21442a16d1391fed4de628a941ea5ab4b5428a8f22a5ab14549bc941f22863f7c0f38bb31db22b7438292d4a2872ecc18b91431dbd507e2689022a6f3134405290231fee46de89c917d1fca39c4a0e8f8ea28700f417187b0a2731d6c892c2e307e51f562f084e68a2b44e49bc851517664fa417584c12866450c90d8f4d1e623d3ca0f8503224a07ac3ea93431ea21ee412e844d236e164a8a1d43326f2143c26a84d70a2a2ecc9f482eb2876079ca1b8fff285a0f6c8a193430dae03bc05b543b9766415c82c850305ee4d0aa19d433014a4f869f48ed8a6f34fa478e93e91fbe134c268851517664fa417581e7286e3fe43db916725ab05240af8f888a2b145489cd3e906c60e1c7fd4add85d64b5228ad3e91e3a4de428784d509ae50cc5d980a527d20baca159139285a0f6c0f991610a2a4c1c2268add20014de69f484d31ff64fa478e93e91fbe0bac9f49433014a44e42688ff903ce4fa47c4815f02921bfc9f0911307da0fe40a99379200144e65d98fdf03ce400c89c8ed8a873057c0a4542787f2509a18ac3f9042a0c540a95437a82a3feaa19d3e91cd64fa4a1494331e3a50a43888fdf286b50747c4543385d650c6a168ff9285f133c7fd542d8fae1c1478e942b07b64bbaa15cff909a23ffa18ac3150e2150760af941ca8530fec18a5427a5320c543975255a4aa1ca2a12c08700594bce17592f2a847021c0325421a23a0c22a0fc4590a0a457aa0ec21302a5506e05c80a6a7631e3c17c4ec1a7623b02a0cc2150e2549be1fd941127c5144617d87530f56144493752ed87ae07a49765417a3f613a45a053ed862e329a9d8c0a51c85040604384d1070a0e1c00183672256125c0808c0d033e4ec49f6846b0a92018406c8625087e111401685ab049e05d2784cf3902c23c22a0ac5031ff91aa61eb86a89b87370c6ee53dda4aa1e1a6e1d4131c024f741b1941306d2370ca0a83f30eb6459c6fa81e70292057c6e4541589a2378aa09d3e91bb544e6132850522712e261ec927303ce2e2405b5411a2e20f42061c0c302020d9a4acc3d903ce2562a05c50327314fbe0f983db281548ee91d80b4a5d707ac05a40c3a7ba030c05341998086066470052e18e621fe228ac3cf22be2bc43c2851525d513be00092e10f1e0f3a061c087161a4fbc061800309dd503e1b78755243150369aa81f0a427484c947540b816a48ec947540986322e32288c51109c9501e18c920387ae480aa02c31928070f6490153fd810e000c9fe540186320c1297fc45700824bfa9ffc45700820f6c97f53fd932e4d469a88030a7f74f6401653f98a0640929fbc3e11f1e4dd466553ed892e4fb29f9d3f319f94fd622c850922bd4fce1ec93f182d2034c18f93530d7e0082184c3fb06114fbe1c384d481db03b405b469d87f61a7461953eda2564fae160812ca7d30f649b2528b86d22e0a351c6a318651d569458754a7cf0f6418b920385fa480c9f153e5862e451489787a3028e0fcc28e84e4a7c70fec18353e1862a1c129efc1cd03154f7602181991bb54f6e1ec936ea7b3037c071844700614f5e21b83e4a7ab044c03253d3808236f29e8c75922c24a0e94182fca79f4ec41b14c7986de31e29e6c36f24f92bd657a8590a797073c0ea8068a7930d9c9e3c49308d548ae032922b00d94f16001833100654f0e14b818a8fcf142c3f353c1863e) (q (ReplayFast.packedGroup 6 0xf5c5e983089ddb415426790529a6734cc061851106a641c426984cf20ea413c901906e86a70d4c28880c31e6a141c7768ec100823cdc22b940f1e613bbe0ea81d300613bb628883531e6e030c1a985111e6a0fec9508f308ea30dbc3a84e7f80820e6497992da9557093430546a1856e04b21a9c0c30a220d4c350904f155635de73f80a51dd91a866bb836f0a0e3bbc28886a11fc93bbe288944e8d4304ec17586a09d0f3a1c0528eee86a70d4ca10c5111fbd0d4e6bb8353243314447f24d778a22030c7f14aab827635da1e5c3fb15550c261fd830886a70dbc09d83fb07b248648b583cb0ea60d4ca1050eba1d61344872542d9d8a0294725539b896a4ed228ac36902fd144628885151e390c2617584bf0ec2458418483d126270d4c89452498e921df41d04515a6264e6c09f82eb24924ffc28a539ba73614449c1542b8ef21e82a14ce9709a63a6aa0dce6f014a3b7228ac5150a224eea9cdc5150a22030c9cd93bb9cd6029476c539b827e0bac7fa8f890a0e01049c85383a8523fea9c0cef509a63bca271c68d0d16138a9afc0e9014d3b9e7739018a64349540ef52c187f61ffa28ad2c10a2a4c4e2888ff68a2b1444a1891610a294b46281901aa59703a4a0d52c1a58250fc2888f88a5831444a1552498a22030c7fa4e499c92029476151b7827e0f64968512387b22e9a782c133026a02c2697d31d15172a2c06a4d27862e4f8a288c5111a4e34bc8db8f0501da0c5c09f82eb07c207ac17e875b0eae1d6436c87310f7212fc05b910b03ba164c286828d0f760a9c3fd8739277609aa782cd2f1e0a46dc18b813f27753c1689184d303ce46dc69392491e0a0f849be8f8ea49346dc693943f1f1d46de89184cf1a4e408a891cd270a224092780d1b5263934be69380c31a5e3d8277fc6d90e624232697cf0109a63bfc06181e7203a0f84697508d816e03ac0ee4d27827e0bac1ec908d1a4e39d618b82fd0eae1d648ae84bf24e60d442894d27a11a0f6409f82eb1cea133c8918f25236e349c05293ff1dc146de8f78f90a24739d4878c4cf09a640ca73ad08d0a2204fc17590f1224639d405293ff236d448e8f78f92a1e31444870d02f09a240ea846c3d90a2204fc06182eb1dfe0c5c17e875b0eae1d6436c873122ba1ee425f92731e02134c80e81eb016e442c0ee929b051a0a9c30e80ef0f763dbe990826a9e03144406190189dff14440618ec89b37366c26984cf21e5366e6cd90f09dcf134c80e4ec9a032133c80b4ec7862e0fec9378ec706ae493a763c2eb22464f8a6cbcf2509a23caa5cbc3fb24911d460208457172e0de61eb83788a2304fc28887511aef01047b74d4185d64b023a8c75101864fe47904d3f8d861c123a8c0c326261d4269ac6ff26951d463a88d33818640523a8c0c307b21d4479081e71a5f4df47c647518186405a288c13f01860bac3a88d330a223b0c69785071a7d144628780c3072204fc17580a51a6a0dbc288858507d235dc6a083e1007645b26bbc58501f20f6c0f58b348a23030c0528d3506de04fc6bb8d41211a00ec2884d778186029469a813f179534fe01d91289a6b34fc7b08e4906f64b2a699c7511aee4fe409f8d972892365c77f803b1a6a13446994d9781863b726bbc50f01860e446bb858503d20fa407c8d9706de0f8459a4d978b0a0fa40f4850f01860e441f08b3506f64bb46cb4d77827e3b1ca248ec7027e50b401d8bcb1aed3b1e061941f014a030c80a831709ae0f64a018d268ea304fc06182eb1dce3c04761850706de3b1c2688ec907c21d42763c13f05d64b047634f019dce04fc06182eb014a3c041f093811ec239248f78f0e9e030294773813f01860bac87083171e023d84a018e48a1c33b9c09f80c3211a0f649c18f6709a23d8a773c13f018643849af8ee728923b729afd0e1027e030c0018edd0a0e4d7a870d0e127364fe60f493f8a8970f845d750e1862e029409f80c3289239bca019014a1bf437c26890e0a73704fc06182eb283e141c9cd84bf0eb2512c26883d92051512e90c9022a8930bac780c50706de4b0277fc0c31dfe04fc7b74eff9e02134477f542d827e030c7b7941fa02e4c4e268901c9edf0bac98940ed9ee2134c7b740c381da030c791508d9ee213447b6508387c2492a782ceb3014a3c12270c4e109a6133c84344e1a106134484640c3a8ba516407684e11ce2029476f8039018604ec17580012859030ea2c80ed0186507c2c281e920463fdc2679025031a0fa407c818107c22b02a1fd41d02be4fde38491452695138607684e11fed43de39781e71b3f442c1098f8e9b37134487b4d779b3e13446cd44e189c235dc9fb813b01da0baca1f8705289244e436c800107c2512aa1fc13b0dae1d6435381f3287d512683d9449099e41f29fbc4e101da4fdc8a68f8ea7ef35dc27080ed018651449fb84cf204551460f4813b05d61b5c3ac86a7287f0f8405b804905fd35de27080c31aee51448a68d4a9aef030ca2f943f099e35daa1fc0c309c250fc6bc545f8186517c2678d66a8bf13840f480c327f235a2a2cc0ed018635929fbc1e90e5e12e49fb44e1a83e1384a2c945d81da3f92a2cc71101da507481480c309a65162a0fd41f01da40a2a0fc0ed283d516e2698d6ca8b3079c9fb5457887200ca076d3e901da3f7aa2ac1f32119514e1eb8c32a8a3) (ReplayFast.packedGroup 6 0x29476d475581861d540768fe08eab03b4061875516ca402c267900896cb03b40618b6517d64bb43a84beb81da030c9fc8d9a8eab03b4061875516ca079c80383d917d63a1c925878506f24012760c1eb1eb51d5607680c30eaa2d9480383d917d7387c7c587051d112d9606180ed1e3d1d565b280410a0e0dbc3aa80ed20651d561ec84570ea92d9606180ed20091aa607686a9018639b2076cb6501da44cc5f580ed1fc939ce1ec935322761d6a699d16728392fae1ec93a117d52ad609d815f15692fae07686a91d8203b479b83d917660ba458792ff1e692d9607686a9289d03b60768b6503ce2fac1ec941d0db2459c05a934b01a234cc0528e732696055c766815d20f63b82739c15f1d9934ce5b281e717d650748b3934b07b21b6405a80d10d5234cc7394b698d162da2739c1571ce639549e2815d190534ce5b28beb283a459c9a586a902be39525f5c0ed17d61aa47384beb814a3b7a260c4c10826176a5b2d08d01da1aa4a1641998a0e0dbc0cc40eda84203b45b283e103ce2fac69984cf2046492c174813f273d3a260af934a81db03b46998f2281db2fac2879421008204fc07683d91d112faea108beb16cb2d9484690d097d72fac699902497d707ac1f080410a0e0dbc9ff8baf0eaa1d6c0778bea96cb5084020813f2799098e0c1826317e62d92699c3d9027e0ba40f58d32a8432c3ca0fd015211b0f649804d3389de34cca0e872f0db24232a0ec3d91c1d45be174916ea46f084c91b51e18e521cbc39391130eb21e948f08152a81f01941c946a584261a929ffc3e103d645a45d746998bd61a641924d0b83d6308a354cd0b0d523c8a901c38903fd14560be8514a2672c3c8784d0b8d523f9468592030d5244cc25c872922265074a2253f18a161eda901cd0b240644cc25c872f0eb22c3c354944b20294b4606980b4a1e301047f14ba9863e2ea2870d0f121c14aee020901ca433486480c511f8082406287bc50725a1437e1b492ba9d0f3a1c8054ab5956a4b5a864c36f008249f26cdd0c909a2430a685c6a91fca44cca1f86a92266366c86f836f01864fc40f382130d52000c88590f70e4e1b7c3ac914505f64d2c188815702ba0c2c1f680bf01a200cc68484d11a15366e6cd943f223d437e89986a90186437c82f8b0f20d9437e35480c304264fc40f3910b0e52444ca0e8b0f21bd4fc686484d1287e430a9e7c16927531c149a55207a40e0bea868d0d120494e8e5879014a5b7119498c511fa23e41fa901c6a9206544ce3548f8ea1a3134c81450338186401a354cbb320660f5c35482e921a24e2c90184bea1a32ecc81983d721a140ce89984d31e561aa481983d725b64e2c38293a32752057c94753a98d524b6c899903307ae4e2c39784cf274612e47f353a387ae4c040618f8aa5b740cc1eb813b21a34b6c3545033a266133c26986a921a23e5c1ec938b0e2240cca0e8feca1a304ec89984d301860f6486893a3287e3a2483353a387b204ec89984d301863a247e050d1827644cc26784d301863a2486852db85d24b6c8b653a182763a261748e88a7171d648b093a2a5b700049c487b6a4c30b5c0c547558eaa0bfa899c3d9260244ca90cc50b2071480e9c4938aa3d704ec38351b7976600028b5c40d061d3b9e28584be9ceb19b49d046a99cea4fa479083d90d52383c7f18ee70e62443e25c8f8c9ceb030c73a90049d0f134c8074e7581863f841ec86a9221e134c73a80c31e3e030c70f872f1d0d44ce354910f8186402a7dec2131f791aa61ec93010d5141ee9e28c928d531aa483d507d807e45aa83dc0c31fc13bc638881529d8f0ba469984be9c1738342a98e0a88c30d9c23093ce9d13000470746a9827e2f2c3544dd185d245b23b5c45723d506660cc830d0ed60c449304dcfa4020bfc3ad86d90e624ea2197c407065d2f4e0d1854c8d53373c0f58dd11a661cbc885821704263c1c1eb86a907da2f4a6e8c0c31e3e0f5c0618dd10e4e3a1e25c8f8a9ceb030c8074dcfa7d2373c7904e0f8f1e1d6c9414dcfa7d2030ca0f90051a661c149a5815f1f1934ce1ec93d0979b0f6409f82e9179a46da66fc3fd174d2f4e0f484c10e5e1f5c25c910b0b22080c2f085db1f312e9613290128ea3403c26890088a230cb4203830a89c3141c3a843538082115c28391328333010470740c38a22066479b84e103320d4c28880c31e6a3cec76084d3099e3cfc7988f3917a62e92270d21903320d4c2888f3b09a6133c79f8f3124063ce20ccc3530332144483e84d3099e41fc83d905103e60f849be8fa2833306641a984e097a71d5c8ae8dce89c304ec28880c305d61384763904f27fe35da270c13b0a22030c17583d917a6134c2678cdf1cea2f4c267851105d63a1c9ff84e099bf0f64837907503e64df47d04bd387b2144406190711d120294778845717a6443c2704bd38a22030c83882eb27fd0666a108bd31a6604ec1a9851105d6000c96d8317281e134ca1883e103e64fc417e85130eb60e6436c9167000202dc8eb803b020e05f46ae80650332021c66f54318a2241faa07c51120f94b6e288907d099e41ea88fc4d320f92f4e699813b06a614445e9911f1d8d4b062348638a23f0bac1ed943106121a743c7835500013b1e82a84d320b12f4e5e98d3302763b1a776d11f25812f4e1a98d3307f604ec28884e11dda))) (q (ReplayFast.packedGroup 6 0x1a761ab834f170518763e6861d26be187434e8e7c99bf0fec899469d8c3a1a741ec908d20d60fec5d982e914be2e9c9b7938920f11a765d98cdf07f60f643518c3322ba45c418883190f0a1b4c8a293ff0d3a1874174914926de0d547b553ff87b2478452f51578bc213fa66fd48b0c3b1f3466f861d289d02ce09981350165387e1fc91572295187630e8cdf07b21f345d9937f2835187630e87cd19be4ffa30ed49b07b22ecc17481e72922387c36c91670e62077425f861d24e61e1489782ff05fa0c4418c91e0a937337c3e69499a11a3b6c0528e6ca68710dc2ed513397662e9a66fccdf07b22ecc17491331866458425f936f245b14347f15133a11a3f8266fcbb319be0ba41fd83d9186645743c387db0f1e1cc49a19133245a3e629a1c2172546170c30c9148a45b4f9c5d9922d001600247cb8c2d1f2148b61ec8c330f0a1e3c39887a503d6164c0ee86170c2a4d0a8f0c3690006079c9a5814b016a02dc0ab817d00a60344083806d0066317a899c3d919be30cc3c3911322ba4f9c5d982e904264dbc8a4910d23e214340ca947305ca405a66fc3d9176642348999011042e0ff466f9499079944ce899908d1f1544ce1ec908d01da002c004913317d2084c80781eb23c248b2899c2130b664234005800907ee403c616900887ef0f640f5920d226648b41fb872f0e4e1b5c3ac87a5016e02d417e859109020ebc9855497877a525aa4cc7870f1e1f6c39885c30c324a8aa4bc1d30aed52561fc83cc8f9b1f341ec8ff117660ba497f90211e5e3bfe1ec82e903ce524477f84eea9270bd4181835aa9231d6c3c78e1ca91f010422b878aa917423480947cda91614343e693e91fc5522e22c946b9766523a3e6c7cd28d63c1a3e6d48b08b209943e6949101da002c004946b17d23cb2a48cbb329220f5c0f5936ca89b0ba4a26549185d20f6497f93e92039523e1ec915e9f7b15f42f785a68c7b141431e4ea79f7a3a9a5facbf508d55236282900aa9171164939915d1766423417493e9290e4522a44c4572041521e80994858a1a4012a41d01328ff142480650c188b243029b3d36707c95076324852ea5130f64174878f0eb61edc939834b05fd0dde22b8376a3972c3c7f1507b8f1e4a22787c2d723952f362868e7c81d7157c27e40c5a83a2f3407580c528ba02e40768f2303ce3c3c88587292226054c0ab815d20f6332a062d41d01d62f348158e71042a3c8c0f3910b0e4e45149a5815702ba057c66580c520454d3e324934ea83b03ac7c752b982ae4ae291ec3e124793c0e285902682173abc0528f0281d70f640858bcd01d6084ca0e947d1e5950761fe83cd0f0e1b6c92e40eb87b204fc174947f03ce507436c8731016e4a640ee800101d6520673d80a51dd151fe076800b00123cb410a84cd27fe5074398914b245a3cac2bf8754a8cb07dc12985a6a8bf092411453c5858a1a0a36fc6df24b94e665c38534a69f16bca3285a89e0b00cc01781d102e91b761fe821704c704fc36e410b979a042c05c8f0728c251f20ccc00b0012470a062c0c52749042e1ec8199288a3c1c0f3941d0db2459c398914f1e0a02dc05a934b02960774885810b046e06dc1315033a5fe3c827c2c64920664b927b3c6490b5d055610a8154817f034c05f4e5d9d9e029472e40c5818a4f1278cc4bf22c24a22763c0f122512f365878bcc9aa33e6c2848f94979b2f34076800b001235445e68ec705d23c8c0f393991f1d3c3e7c7943f2045373e2be92069aa313342c09474979b3b1c076800b00122f3426685810afa373c6a88f671e1d373ea0e87310a1a373c0f3945f2215373e7c2934f1e3135461ec81e7283a373c36c916706d202dc0a580531aa13d9e9a78f66a8fb079c8858731283951eea23910aa8f340b42849026a8ef010401e8e12a8eb4054286902ca8e74084284901aa8e347c481f46a5827e1a92a37c265207d1f560f087d50b594a0e1eb9282a8db1e44202537387ae4dcaa35c1e707b24db2763c5831d8d4d7e0528eea9d8f39c49af9467161e04fc73e8ec70a1a506aa34c3d722bd519e076800b001246727e5c4571f95519622083e4a843091c2d4523b839a4f0a864cb5f0bd1367e91d814883332c3c0cc94210276367c8648fe2a8c7126434054619caa085c7cc545f84263e6a0cccb0f28be367ca10813b0332432480a4199a842367c0f38199283a407c7c687312531517e6cf80e90b06029a6cfcb0f1b3d517610982171f99367e8468d9f1fc9481e1f2939e9eb7000ca124b1996324d2a6cfd08d202a42347ad836f2842481c0f387311b3d481e3ad92069aa3079c00186d922ce1cc405b814b2216041c0be821300da35427adcf5b284204ec5e5941aa8b3113495a46dd8dba45e2a28c0e92495512e2d3829b03ed1b7636e80c0a89317bc2ec54459caa0294766543187fa455c951542d807e3722899c3d92265347601f803b1a3950868468f22a7ff3afc0528e40a7f315f49cf53cd89ee46829d0c50520894e7e2f785aca6a7002c0048c2ca69f084ca0e87312459492e9e4830ea27717bc2eb513383d6373a83dc33120f64f12890d34f0b5143461f285aca0f7177427f50338c620ae43414f5b9dbe02947384e87807e37826cdc25315ed2fae020870696cb141c81041438622050a3aac2651e5d1aa6109912081db030c07687550d52) (q (ReplayFast.packedGroup 6 0x97c7c84207840e13ba0c7c1cb053e063a277c4ef0d511b761e081fe8d531aa47c646db852209c2354c1df202e50fc79046a58c9218c209fc13f0d51178e26991c287970c7c0b48bdc840f2c3c1038f1e85ef00f46e44207961e3e2c0ef943f2011077e10381df04be0ba492a8f9884bf0ba41fb420783be04fc1748eed07ee3e3417481df07ee081ca028cae840f0ba40ef83cb05ee0fdc01c8d4b007a37245f88bf30afa13441fd84d700263c1c2f183d3273e07849d886e122ce1cc40a4814b018207740db8207041e097c3a342f787f60bdc3c545e3810e003c1fd8c3314be31443c28369062245140bf85e300610fde1fd821307ee4d7c078932087ef084c1fd82628797077c1fd83cb0d4a514ca03878707ee32ba352c6a505d204fc77683fb0db6514ca03878707ee32da36dc2e9027e3bb4a028d0687970ba40ef813f1dda0fec1e5901d28a61e1c7c683f78db6084c06043cb87ee1a941fd83d728a60f2c35187870f0a0da401e86db228a03041098d4b1b9205fc0be92471e0d1a967cb8213097b0bdc9af43f780720f6435141df87ee077c1748751097a0ff43528b0f291e3e32352c3fd0dbe1b7439792a324ba03c436d878707a112f67cc84d1027e0ba4587901f1be6010463b83d30a221a943b981e104ca0d4c82584bd20791d461fb81df017208b420d901107fa085c4a691591296307480943f78ea20f5c0ef84d705d20fdc6f983fd042e48321fbc3d707ee0ff49ae4df3827e3bfa1fbcf9904260fda3a8c1df201e0ba48238b0f25761b720efc1df09df0ba41ec84ee8a2304fc91b44ef827e4bfa0efc1df09de1d4479084d70a22134480e83d703d2443c39787270eb245143d282ff02964a6c28f8ec88a2316042888e0f07a60f5c80e939f03c23e34109910b0e4e45140a4815d03223322288c7310a22443c80e45118e6214447c6821322160784903475183be13bc802469d87ae07a42c883cd26f6442a31ec5ef168113be587858101d202e427785ef0c7a19b45a085d926921a7421b92fd06cd1a762c085ef0cda17641018b4107da13449cf8fbd03c20a6c123910b232209dca2c872e8c7b3c7c27784d10b020ba431e83d3273e3ef40f08649201a3e2ca05900a8c7b13bc05c82e90c7a40347c5900b0426140c724463d8bde13442c086491f7a042c0f0863d040617642ed866f086e105a31ed10b23fa1cbc0be8759273113be80783d71f163c7c71084b883bf077c81080e92496404a0efc1df09a23a9c26784d109ae514413284590c7a37cc1eb875083bf099422c84ef01d21a742378ea70afa077c17884cd02f625aa0efc5ef0afa099405c8fb7042645640ef83ed0e5e176c2eb91610cf237cc11383d3048e4e7a753cf5326020f5c7e482131d4d1a76132845901d21a7492582f317d205ec4b593671d8e52345fac55f17e91a76a28869c9d4f48548ac463d81721e243c787f50e62077c1098ea70c7a3f0234ec2651e1a084c0ef872f22c20f646f944ef8d3a13bc26784d11ebe43bc7b592ed21d13d7e26784d101d2492c86e8f5f25da435234ec4ef09ae1a7481990eb26e63d92819cb0f20193d4e7a9937321791a761ec869c9e1b3c349b98fc089df13bc82284ef04ca11648198fc70426077c835c72f22c249ca819c26508b203a4179903307a60f5c835817b208230b44b593c7061d41ae86b947f1d8d40ce1328df30f1e1cc40ef82131f2913be1ec84ee9d8f15f49cf8fbd03c218ec0ee92e10c413976179800c89df1a7427783ed061e404a277c69d204204fc2778ba69c9304fc8af8ec717391a7609f93f489df2c3ca41410b8afa46a2000c4ef0002513c09f800109de4fa4819906b07b2042c34e94448217042c72e83f9079a1e3c398929903ce39223f3c2e90fcd1a7694483d90d0a1a7497850798c9214d2837c55f09f140ce277800129313da619a806089df13bc5d993e907b20ba497f8fe29dff4bfc80f4e1d83d648f26c8c6490a6118762bf934e89df4fa427783d9027e0ba481944ef9b22079c77f83d90c3a03b4005800909de38741fc9201079a31443c2831106321b4c8f04e1da33a3e62277c1e71dfe052c0be8e1d07b204fc30e80ed00160024174937525fe13bc01e80391992377c6b1919d02fe407c1b483f92401364630e908d01da002c0048f8b1b2241e277fc3d90e0a1c0c36b9161226a02dc96e92729b2338740f383d9027e423400182152532483c397873102fa1b5c3ac9289229e02dc17f90df1b21387609f8efe9a4f447488983052572054266fc78f0eb60f5c70e44bd8afe3d9a000c2e907b2337c25e91d707f648049c48f69224618746198787223a349c83791610f1e4b2c0008f34a597002c0048c1d20e9337e8eb83d919bd448e9ed91d69ed3475c1fd82e9224641ac39683d9280a500c619936f06221e1c3c286db0da645149ff92cb1ed11cb61fd92ef06aa0d5c39652ef827e2e8c1a8878aa24704fc8eb83fb22454b2e10b80c0a3af42348eb8fe08d0b0ba434251d78c3a4234076800b001241ac80883fd042e48348e1900e80031f5c8b386d902760f64965861d0c1a0ba48eb81f325de4a6c05b828b0906191440286f9021a011c00053dd82e2096a92ac3fb042e1b749af80f124aa4a8a9afc3fb27ba0f428b8c1e1229d41e68ce9010a0d7519c30e469d87b21a723e6c73904d5) (ReplayFast.packedGroup 6 0x1dc409c435980760dc41af4139a2463e3a083c1391f363c1c7c381e7174e0d641b28f8d1f7a041c12e929d25ca24847c9836f1f11041e08386d70e5e3c1c8ec8f86820f3c1c7c381e7174e0f4c05b8bcb228e3ef45d38f071f0e079c083835913b6168c0a58c399e0e0014262817d00da14d49cb49db82723e6c7838f8703ce276c1ac83651f1a3ef42648005098a16a449086491f260dd461c4bcb820e2f2c004825d01de437a09ccf071f0e079c5d383d302721b5489a80b71ebe077209cc35906ca3e3428682ed027245225e5cf8917963e6c7de8ba71e0e3e1c0f3892f0b460d644ca83d306ca3e34262836f1f2614d40be829725d2052c16a870504e61b5c4b580b71ebf041c8744bcb9f7a2e9c7838f8703ce24bc1e9929d04ba47a47c74ba793b60d641b28f8d1f7a132426285a71f123e3c5e5836f1f2619247cd845521dd276e1ac8fbd1f0e276c1888f89174e07842ce8f5f132a267417d90d522d13d7e5d382531f7a16741ac84c51f120d947c6836f1f264ba429a4ba789922e9c7c78359098a3e241b28f8d1f7a3e1c78385af1ebe0dbc7c986491f36115430f4f5f974e2f2e7c783591f120f644c74ba786b23ef47c38f070b3e2e9c0f38920974f3ef42cf859b07a60d641b28f8d1f0e3c1c0f3892f126e43547c7845508ae077439787270dae451405b87b30295276e7c789db07da3e245d383d907992e9e1ac83651f1a2f2c22a8f9b174e3e644ed83ed0bc20bb47de84c902721e1c8ae87db229216f4283865b0d4a3e4a5e5cf871e0e0d647c48fbd132a260c17a89b50b3e187a5d3cf891f7a17bc7c88ba713060c5c1868f8a974f3ef44ed85cb06b23e241b28f8d099204e422a8f9b0c6219245e58f9293b70d647c483651f1a3ef409c830b1f1e3e2c4ed8f990bde3e4418b898312ee0d341a5870693b704e41fc89c71302264c17a834b174d0d6609c90d71f1e0bbc1ac8f9906ce3e341878f8b07f2271c7e089a48fef13fc3c6c4f903a605ca3b8c5ff08921cae067835d857a08a21acc78d1f7a132486b83590bbe080c7c38f8f05de0d7431c86310c9209747c9850717390d767de84c921ae0d642eb835d1f1e3e1c7838f9b08aa276c2ce861f83ce24ba1acc35d21ae3e3c1b4865b221e1cac1b38f8d1ebe3e6c30f84550a1a1fdc4e3877106b20c3c7c5839706063e544c1867704e93d7e7de86490cda19bc7c98f9503fe0eec1de830f262e3e2c7c883970aa626aa30fc4550a1a187a395d10f1f0e132486b8f8f05de3ef42f885db04061fd4885913522b23e6c3958f5f138d1cae86b84c91f7a17c42ed8f8f05de3e1c88782030fea442c89a91591f36196c39547f59f0e079c783472b86ba1cbc39587590fea46a430f850d0f1946a67c78369079246a28accfbd1e0e19243368f9326ae3e52887c35d0992435c7de84c522b225cc8878f9b0cde475c0ff85f10b52176c8edc28f1b85475e4e783bb061e26248eb89aea2b30d744ed84c91f1e097431b915886bb435c7de84c9098a18ec1ae825d21aa18dc4e38f9b21d218444ee92c3093a470c2f881ff07760c3c4c189a923af0c0c7c551c38b52176c14c8dc286bb18ec2648f8f06ba18dc4b591599f363d7e22a878d86ce3e321aec63b0992435c7c78fbd000a13148878f9b0c620ae41ae91230cde04b4098878d0bb617c42f785f303fe3e4413783bb077e0c3c03c8f8b038a00c47af478d844e1734a10435d8c76443c7cd9159099218c415c90d71f1e3ef4262835d0f1a08a4123824d0b511e3615c8fbd0992002426280cf093a1e342d4828f1f9309440fb478d9f320014262844904b207fc30483bb077a0efc18784fd1f162e3c1fc853100ca3f221aec63b221e3e6c8ac84c90c623e1c86b8f8f06d23ef409c866d0cde3e548e185db0be207fc1b383bd077e0c3c7c68f8b0a16392471083970e621dc44d4835d1356221c41581dd06ee476c23a803b050a1e328e1cfbd0992131411185cd21ba16a28d4c2ff1f114566264863105720a4c07d8270a24739547c38f99045a51841fe894aa21f18340bd8f870992435c7c78fbd098a0adc13982db051e0a442d785a907a611048878f930a620ef40ff811d093a395411385df28623e62887cf871f1e0bbc78381390a0a477a877c3d9136943ae15b8272a1d33e1c004825d04ca437e0828ecca1bb0a3c0fb50d79f120da47c783ed2401435612e84c90c76185c31b8f9aa17b09947cd50339f0e1324004824704a609444a580cf0bb651827e4cd4b1e0e3e4c0c6818111d13f061a893129f7b3e2407c8f871e0e3e5c0f48f6b07d2249a61cc14b1872352a7b5c3e11f2d3d96262824f04a613fa7afc4d71e0e05dc657831b02d222c27a9c91d124a0c0c4954f0d898a49923e5c7cb05f53bfe24b81049ddb3ff40cd8f889dcf243c467851b1225388e0cd8fea8c3b134c30e44bd842612f471182629d8f00dc69c4e238426079c1ec8e229d4f0c649374e738632057438947e9891e1fa209ec13d1ce5392617693f09c430bb47734e0f85d61a9a63bc2ed18ed1e2e177878a8fe304dc3f84b9b8d1a2e6a6f9c2eb260912ee26984ba97bb0bcc8ce410b89a2042a3a8c4d11f79066626981988e8f00fc9e946e187564ce236fc4cf26991aa6007923e89df09440fc4263961e3c7a12fc21304c5081e231836683bf081c9f381df040e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c16411814d103d4bfe174836922d94bf628184bea0f3134c83c52f385d246da5cfc50d173d4bbe8b387b695cf0c4457352e1815228ba96ec5810bb54b2e1b791de98a30f6462852c782ba0522951c2eb2546054295dc39d2573142c1bb52a38d4e1c4293fc2ef24fd4a6e8ae9148a51344743d7527fa4ba0f4291ac6a7246949f60d1854e9633079c58c525585d64952934c15d281949961eb93bca4170fb4905525da36e1e3a92ad1b72771493e18291b70ec5492e0b984fca48f001400384cc97670e64182471f97661c7a57ecbb315f93ef65d98fbca27b2ecc89e4bd197662f423f3cbb30fcd1a165d98684a4872ecca26523f97664e42383cbb30e0d12ce5d984b29e332ecc78c523d97664dfa5f5cbb317d51dae5d9876a9c932ecc7245237976651a2910cbb3288145be5d9916e9c432ecc7104e7f976639fa184cbb3061141f65d9907c9a832ecc6a051279766449a56ecbb315b948565d992f2a2db2ecc8b64e0f9766383a63bcbb318ed481e5d9924ea3fb2ecc9c45129976644a28f0cbb32441446e5d9911aa2bf2ecc8af4b1397662c4a60bcbb3182d477e5d9927c8e2f2ecc38b469b97661a6a34bcbb30d2d1a7e5d9869ea2f32ecc8bc47b797661eda8a4cbb322911c6e5d9871a897f2ecc25f47af97661eba5d1cbb3174545d65d99174a3b30c643d8cbb30f611a9e5d986a69ba32ecc6e851d797661d6c3ab87590e621ee425f81dd0c2a164a8e7c0011f1146a612a81faa34f1274341517b888603828b4c589208d456618b936aa28f00546665123825e0b4c089510f886e07fa877c2d505a607da874c2bd019e04aa86fc4910d0e070429d91a6a1af033c09650c18bb619fa77ec62725853bee12880e29013123c30886671012190a1cdc4310032137c1cd80829df33bec77c90c121713bee77e90cb08b63bea77ec45708aa3bf286ac34508e61e5e3a5879708bd429e1818324a1430c0c1d1509f838a00b2837c0fb022940ce0c987ee9fb3215442b800c9f9f0a740c44fcb877e0e327e4c1cd03113bc61e4845c988f0a7402d81149863016c8e74c2780ba04525fbc3bf00ba0e3a079c45701e52e861e28ba097b32f6461383e1188d2f661ec83db18612dfe0a08ec28ef70a640fb471f95fa3bc209dc29d03fa072c0e6802c816302c45fb81e717b102c61018bf7026a04cca3d80b080970bac0af813b062e4b1c5bf8fc9060a144c3ae911d08f245140a482831be6012c38f834f0f5d1c7e1d881bb06fe1dec38f81829f934b1c28e8b7e9f83091c9d94fbd85de1a9a7d9c64925ca18cc24a84689eeb1f6c889911d07f20854921928c975349a40b0917b17513dae1fc94189ebf12540ff4ecb813205bc19980349d8b3b1422b845921413b16853845b213d3b0e7af8ecb1d8a11547614f5f9eea116c22c8f609dab48741fd8f5c9da746ac7294ed19fb23b4c22d8fc69d9f3b3c7e78ed108b63f12767ced508b211547674ed59f963b526eacf6b1f5e0f6c7d94c398836106421c830c84cf1cec1334bf184f62fc25f9c3c50af12fc611d874297970b740894ba7822e04125d0c1d5013d27b635c815d231e00823fac2bb039207f22dec4450c0509fe267906e827304ec9c34107820e12d409c416582ca0522083cf5f020d04e61f28138820f041c09c83d30fea11345f88bf31f0e3c1c0ff8f8918b23e3c7c583cf23d21e143c786d3228a44bc39880b5016e052c0a482fd221608dc13f81b7062e0c646ea4391886e088624981fe8273041c09c8391092607fc083844d07220fb47c783d10f0a4514110849302721fd47de8f07098a16f40a4815709fe17bc39ac30d082916f6083844d07220fb47c783d10f0a44bc8a282210fea3c1c262831117420f041b18f890b7a3e344f68f928b7b052c0a4817d02ae14cc5d084fc84433e3c7838f91020e0e4424983ed0fea11347de84c9000a13141e88785228a08842d685a7053605240ab8169195e3f248ad42218fea3e1c083844d07220fb41e8878f0e62442c0ee8785228a3ef4110859d17950886153825d1e0e3e440838391092604e43fa8fbd1f0e132426285af04a618242d985cb0c663e6c13081ff02920e4409c810717e22fcc783816902ca059c65787430e6a088405c895d25f90e461c88f8f02721fd41878f8b0b7a39541fd892b2066038a2decf8f020e113461c80b9061e3e2c7af8f8709923e3c3fa8fbd0f0e1e143c787ab0fb644bc39881dd2216080c15385bd0b66176c2f085ef1f223f041f783f521aa2e9c7c4831712f94356783813917e22fcc188827509ce0d8c0b38f891f1a08841f9873706d53f065d389b28b7b13247c781071f7a13147cc83f91f82196c96185bd0c4a49fa7e0c7f5125609747de84c913a616dc4e6859d139e18cc3088f9a98730f3c5d3cba71f1d276e4ce92c90a3626621c8cf8f1796276c09c8005098a07dc974829905363d7c61c81ff077a0efc7c4853100ca4fa41c84c3998723e241ec88e49ebf125c0834bcb8fea249c5d3c3d91f11276e00484c91f1e3ef426289db0b5a17cc1268ba693b71324004824704a62f2a09ccfbd0992002426281390b4e16b414d81f7048e09447c789db1797176c5d3c0cf2245276e7c784c9098a3ef409c85ad0b4e0a6c0fb824f04a212bc002843922b63d946578f891f220c7c1ec897c82733ef4004843b0be2) (q (ReplayFast.packedGroup 6 0xb545e783bf00be07fc05180a100ba52aca59830f067e125c24e807702420d9c1388639112602a47334ef986063be2a61c8a9003624fa733c917114a247447b801b1ccd52ce24d81fea95707fc4268843108e050424d885f10a2002418780cf10ca0cfc42c83031eba391c10b8f32979f49bc2f985fd0bfe002412b8253049a096416d8bcf061a0f94a6080cf29662144426885910ba2184432885f05ea0c0ca558e9104264132a60c49b082952ce1868009019e52cca5b94bda9722472a5bd4b5297e006c65a8cdb194250fc67a54b39ea652e4a5994b1022e016ca5b94bb297a52fe45480bb117d52f600d8141194a327c9f38ca6a977238c18188e8a97302b44be54b7a9720c0c45c94b711c552e645f88e9296f006c0a08c7ea96b3a44752831f191152cea59830301562682a59c0ab136552c6440888f0606221aa57c0ad0152222a5e7d26f0bfa17fc5e74b7f91524ebc5bf894e9ccf053476789dd10ce1b8c4e34e5b9cb6399c1fc8e5ea95b210c0a6884aa9573c2c0f38f9ca95302ac42653af91ae016c43e5323919e016c43c526f8bfa09640028257006600b41e185ff066e48be91781fe912721dc43d887311260504a3d522f89360c3a550caa108f22a6a912c58b047e17a28bfc3fb21f13ba69b485489a4f4a24182425fa056097c80083d90d09301e18c89ec8edb33547968fef03ce041c1168e7b0426034c48b922f10a1187e99890ef034912de07c8f5286a3252c181893e84bf097c24b810706a2142c821830d20223cb4283903d0c3e097c226850d20960d0c26284b703fe15842a4854d0c4a0654297853106d2480c0be8d6f22fe00ec81a835b1a4e1db225bc30d202225ec2629001062e301c81a82e50abe12dc27e81c50345301e00284c5062e0c6481a8cd50abe09fc224802f132e15247e5878a86a3187c12f8507207a142c821850d20960c44a549011098a0c3c60383508c3f097c283903d0a16410c286904b098a187c808830f180e0c341a8c49308720d440ff478b8c4a14ba30fc25f1fde0bb41a183991bd640ac3968e7b092e046423443518ac214bc312854884bf141c81e850b208614348258fef1e5a0024815825f06a24044774834706aa265491286730cea4c8c3c5831124de39ec3078229048e187a3c5cfef13060c0c3c55323a36607fc4e383bb0606260a912c4c9264618c21a8c25f2056141c81e850b208614348258351244a26541a389a8a44b0c3426483bb03fe19cca55922486a313242628c59136a40041eb90470c92169c21d93ae84bf40ac283903d0a16410c286904b05da0d2c1a883571dd24044a5694af03fe097c18583110f62400212fcfef020e0fb4204825f1cf552be4c683bb061952b62648673244a2634a55c5270c613ba67f782eb0e5a39eca55803f008237ac08c8ee8a95752a417586a7236e45e45d187050f1e1dcc36a94ab079e0d6c17a9000a9573fbc7968311000a0f240f3934b016a055c00d80d100663352a54c3050eba44bca54834f05f64002a54cdf3020d529e1769128a94b004c00b8015123a2294364c4f702ed0ece1d9847f010219143fe86c8a94705dc45254a1815e02b44205467a8ce2342a4fc9e91382162c49b544b8992131407c82512895527626283bb077a13e23c6c177098a111c12a878ca9370ceca4c949d193e328418b949aa93b52640b08f0b063e526e4c384db1309526646288c709b222c2a45c005005e132426293c303160b6c14f8173107a26242d48937119200646555489935a0c0c4c350e9a1d204ba7bfc29504e53cee79d81eb1efd25d64ba854311f951ee004947aa8ff486c4c7547b9d8643ac082521ba4363d241f08f70a7bf00140c6829127bd51664939455a8b25154814547187c23fb2a34c50f03020dd4964546791ca02bc43b53dfa7be019aa30cfdf2006099476c545987c20f6c7fb545587b23ffaa29c1cb28a30a440c4544d804a05caa22c52b0319421e0f381f3210d510614f85292863073c0c5542183ce5152a0dc3a7068a0e82a0cc937015e2702a05c8f7015e2422a03c1c30349500e198932aa7ff0a4408253f5805605da9f8c8c90a3623129edc5630a994ee69dc8ebea7a7522481653c79dba115476f53bd800a508a5f6cbed02f141c614790eaa0ab41541b89070a07f357c1b78d629ae3258c4cf8611207e35c40c08f2ea77334c40c08ee2a76700ac0b9539f91ca014c4c75399931e02ac42e5391809a013c46f5389898a063429781cf03114e1e24490d5874e435291dc00500ce48ec036537f86f60dd47fa537ba0320dc47fd4617932a258c30b903ea6eb014c6b453739132147c442536f856e4a929b5ccbb1a2a0854670535f8486136c2f54ab180ee2ac2376c421096a04d405480ab158a2ae45608abb158e121c07784410d1a12b43cf8ac90df61bb48da8765048a1364086934100864d7c06a83ff06494d9e0e08082a6bf004c05180a91576005c4f9522f84a2037a060c213221a1c3c06047298e521e1c917535d8542044a655d35d193a07ac655535d83ce07cc6724d139a26329c0f48ce0a69f10dc20a51f188aa2c4a5b2d1f116ca51c25cfc03f07322e7a9a6c3c123f525e64bb897909994bd60768f1c9733143422a8b9880bf017c97a533985d20bfc990d12f0e354c4e22b8c169a7f34fc02a52198c221f4a87bd0f72431) (ReplayFast.packedGroup 6 0x4d412988a5049a22a402f823105b60b8416a926f1172496c2d985f726220f0c1dd83c1103622d446281c10d1a4d8c2e588bf297e10a4a6288ad03b20a9c13d930ca98b09c4139862f01d218349c388c0a6c7231440d88b91196152429d81a5114201e403993631b8d4c4642188b9026a22a418688b10866005c40d83c5077e231445a868d17720764456827104e603a430693870206230292dc25704b2210c93788b90962496c12988a5049a22a402f84c505c20b543018f0d034a1a0c45088cb0a864c4427e88b1078a5362988c8a111720f0c1dd8329103601e41b180731832374c10a8e369e1b0dcc26b84b1108604d445482db05aa14dc93885650a9a10744628f0d238e1a341e18119103609c40e09119115a1ad499d437389ae22e425883a5108604d4454800905aa033c45f94bf091a10a48f985bb11961a0c29b85650a9a231478691c70d1a0f0c1dd806f103622d40e091190f8a1f3c3be86cf0f4e0e841b98080a4df094c12b88a504b2210c12688a900be00249379311061e033c45f94bf23e6396ca5bc21526d73a041fc8e84a623496ca59526f849a496c0ff849b03fe132424e85dea4b7004c12b825910860024126843b088a180406794bf11620c2ca5b831906363a528f9ce8d1ca607a475d4f3990363c4e00b88b09cc322d4462881b000a1314034889f0a66014428e8c649827079c6534807842e084c66045ff8bfe32322fec5fd26d617fe63f815f190117f61a081631c7e12860b48e6082c70574323405f8be617fc26484c504ae094c16a805f090a058c45c84910912232c460867f0c4a47ca0b1c5ff00be12140ff84a30942127c2f9858504a6093411882d502c6245c4928491091a122449c892b125e19fc60986250c1a246c49b82a70502190c20a8807061a47dc1e181bd1041058e16a823104b2093412982570b0a17f42f9926f00be058c2ff848503fe3c4c79c925b12893ce62fe926f049a095c2f9805f0bfe12140ff82d504620964129858502c63c4c79c83c326213ce602f848d049a095c2fe85f30bfe12140ff82d504620964129858524de058c789830d24b610544a54f13803600541a08f090922122478983c32986262c4c181d91826257a789c823107e20d40ec8c1310493c264bd83c31055191e0b082151ef50d06784815d02d23e920b1c4a30942127c2428009000a2144426884310be1244244887110ce19fc60986250c1a3f6443681d9054e09eca6b86431e12201c0b191f680bf49bc2f985fd0bfe095c129824d04b20b6c170805f1e2621444268843102a217c1d6864710ba3ce4423818b03120e241a0925b232b006442c4f3984b23c4c02f885f102a0eb4323885d04ae210c129884d049a214493785f30bfa17fc0a09195061a216400c94c51e71496ea6e94d68c8f096440a82571086094c426824d10a249bc2fe8585000a08c416d82e105aa0da4323859b10c2496c03481172941496e004800503165104287864910d209cc7ec81d9054e09eca6b8b9b02d23c22323c815037a04dc11882db05c221b4344828708fe496c423818b0312143c02186471006201c35991f701020ab403791c71095496e1b48005098a05f40a080510a3e01a429a8d449e27017c93785f30bfa17fc12b8253049a0b6c17094c71e2622a440d925b0312227c8ca88b500a2538c2cd88c929ca147c6ab8d79042a36b292dc2571e2622e402f881b075a531c93785fd0bfe496c8ca88b4a4b7095c40d8253114a0934454813524de17f42ff800504620b6c17082d506d201a40c594e50b361924a2088bb04e623142178479115a1a340e0925aa9cb0da426294e89e275394a63805f24de17f42ff8005098a094c126823105b60b8416a8015104620ac7899195105201a41d3818b29ce166ca74c52f07820d02a73c821026a132426285af105a1924a20842f08f209cc41c88250d1a06fc92dc2a724b53c4e4108189103a050478481d9104a09c413993791e2647e44144f13903a0da483c857b107214747bb81611e25539602f93109ae3237c6b8899ca9a7253c49781d912d5328e0af8ca2a62349bc2f985fd0bfe095c129824d04620b6ca69859b2622538e45280ad11754c46a6b931129ba53860568946a623535c48b8821124a535449383ad037a330421782170156035443d86e9022e1acc98854df914a02a443954dda9ba08540f38caca9bb079c64c4c9d82be3272a6cc01710351ca66508cad194e329410a83f91eea1ca2a6ac917114a4dac10a815f1959531e186805f24de17cc2fe825704a60934a6a94c729b222a440d801727da4dac0f38cd999b20c5c66d54c7922e2294a6694cb27da536ca638cbaa9b7057c659831719695366a6694cb03ce4fb665093ed193d535e7338c9ca9ab094c48e85ff29a6166ca5c54d3899213148f954d184ca335aa67c8b911620c0c45f54cd802a006c41354cb9e722ee473354c990f652a6a548926a95709cca558917114a247400d8c9b1cce041c0af94c7842a3452a55d4ab115222c445681d9209b2ee466c8cdb062e33825dccbb906360c7c8264f39993a3ccc18d8f38a95752ac46c893d12be050400d8c9d298b32b410a8c98a95752aca61801b03b2236c0a08f08a957326c0a088d703b2399e658815f19c12f3e4508141119d017e93785f30bfa17fc264825704a6093412c82db05c2))) (q (ReplayFast.packedGroup 6 0x3cf41098e4e96ff2dfc0af910303d242125bfcc6b1fa918060b68163041e017c002825704a6093412c82e105aa245c4a2860118fe00b401984450b7a07fc5bf8953179e069447d853f1faa3c54635c1e91f4d180612c824d10a22514129816d02c6083c1b9805f000a095c11882db05c20b54300802d006611142de81ff16fe254c5e781a511f631c40af853f1e512f3e33b854896ff0b84371c5790cee153c03b91c68c030934129891702c634620b6c163041e017c002825704a6093412c86010bee07fc64186e302da13c401989dd1956245a4eecc6b24ce32420b6c20f13ba0964126825304ae017c1b981630c021b8c0ff84d704620b6c17082d516fe05b238ac1bf036e23ba0b6c1a50d962434638814d121e06fc1d58bcf02da1c543e4855d0a1e19640c58ee6979f053447b8bcf02820624054932298e3245c4a988fb037e1b843e8819302da050446b818901524eba371c4d702c60dcc02f800504ae094c126825904620b8416a86e3122e251463f803309e2254c0df83ab02d61c543e4855b0dc214dc0d288fa8dc72774107860103fe17dc0b1837300be001412b825905c20b54638803309e21b8a761c905135614f44d84dd3983207644ba4ce786ce26a4a698c188dc707fc24d849d0a9206941f18dd510c2271448486e31365320e004849b019d31c60508cb1100e31c24eec20f0c0207fc2fb816306e6017c002825704a6093412c802d13ba32c463f891729b2201c8e38c71824e32024eec259000a095c016820f0c0207fc2fb81630992093416d82d513ba374c24d849d024e048424b84f1061e09c41b38639190631ac4a2893f12963be44a74c6b900e087467349dd86e609348e39305049a0dcc8e3890d04b2095c002802d02c6017c12989dd122e23ec0398c7d18d607a463849dd99565362486c945029a2412365d4ad10a1058e107837300be095c12682590026058c0ff86cb121a214442f88150032216419f84f110d2374c8e394ad13b9374e17082d500f206945bfc49d0a9127768e3854d24de14fc0398dd2921b083c0b181ff0d963c34009837300be093412c94cd067e17dc24d8015104600240678831017647cc2dd849d107d058e786837300be093412c85f9088a11043008163003652e20b1c34110a221840b18dd48d970b8410780130142095c126825905b60b54a7482e1041e004c05086cb09360dcc0df80a31e1a017c2648257049a0b6c16a8135093a048424b807704e20d9c31c865529ca2dfc76189a9138e24344ee853f0fd13b0e767815d1d852dfe0548b7ea9cb09ec14389728d970b84107801301420dcc02f8257049a0964a7286cb29d6006c4c28579093a01dc2a754eb85b60b54a7454e585c2083c00980a104ae093412c82db05aa5394a74c851093a1324090849700ee09c41b38867295a18e476754e58bee0b84107801301423c341b9805f04ae093412c801b29ca13c4a6194e90176126c4c054e9861a01dc47f849b024e053472d8980a9cf151c0d254e58012254c24d830f019e272405d91f31cb60574a52c2151c853c36009820f06e6017c129824d04b20b8442694a50036208448e80a1088a07fc3658f0d09e224ca786c925109a245c00485510936033c49580bb00ee23dc2a6814d0a7e398a365c445067f180c8b5833e841f0dcc1298259041e3c3442694a5003620841e1891c841f096412b94c5096a0dcc02f84c504a63464a72891d041e0f141df893309fa248426e8ced05ea0f8c493420f84b2094c12b94c51a322134a72891d086624941268917096a0e941b9805f04620b8416a882129b206f48e381a500de14dca6380830c06535c36386cb0d9e16cc8d186e70f9e0354884820f1266462c2a38938a9cb09641298257298a3464426824d122e12d41d2837300be002417082d507860f044108933037a53640d285a50a92135c30185cb019e24ac05d85fea9b3208449288f700f205340398c6c8b4b0b8416a91c7034a01bc29b85a4a98b001401683c300653c361b98257049a096492d8f0d298a53642fb810702ba3c6c10a8f2ca9b30f0c12c824d04ae0dcc92d84b500be002400282db05aa180c1a0934d03b209cc41280151fb153167868259049a095c1b9925b096a017c16d82d5298e180c1a081d92989531e262856509f95316a62801b299a257c1e291fb04e55316004800510b23f6400c8273102a0f148fd53118036533447f83c50a7e2612986c85f003625ea937c84b002a207a7e8cfd102d23c52786c25904ae0dcc17082d5034a093492d8f0d020d496e42894c3002a0f0c4114f0da95a053400d801511fe0f0c40f4cbf92a62c544114c858aca153263fccb1197e07a464c44298aca15221b9c05f000a095c129824d04b20b8416a88a50852321463f86031172496c25883731e1a456c0d286831142232c2a18c8f9952323c671525b84ae321402f8c7f04b2210c12988a5049a22a400481ff0936033c45f94bf23e616ec24e88ca98ff10a41298257114a017c002824d04b210ec222803318fd32162fc8257000a0964642925b00660f0c0ff849d0bf2321412c800504ae496c01983c303fe17dc12684c90bbe103419b525b8852094c12b88a51a33017c6554c8f83d23462642c2570852094c452805f000a09640168caa98ff210c00480cf297e31fc64281e9191d10a612b82591086) (q (ReplayFast.packedGroup 6 0x282c26c867f0b6653a498541a9853e0a6c0248ac707e2011455d81ff0352110456484d9064906a61f881ff08420a7c14d80451576012456383b50e7e0a8452085d31592136427581a9091e17420d4c50f02660b7416987a70fe21f3c4f985550f5214dc29d8aad156206a22e9c44914e113ae1f881ff053e0a6c192829515720aac0228abb0862012456383b507e21cfc1508a41026613ac2e8d229158513ae24785b50f4e20443f686670bce18342c28650864b0a7c14d80451576012456383b507e2443c0ff8ac30886123c2da930b141508ae14f829b008a2aec0248ac7076a0fc41508a41052a09e416e910f1586110c3768a0a80930fc439f829f0536011455d82a1148204cc16d82dd0f062b242188049159a0c8429b8547155a2afc11584eb237a135c1928ac314e2149606481fa86fb189433f8c2d0ca10c961d48303091a1e7c3a487650efa0c94786801300de01cc1be44eb853e0a6c5608abf1576234446a82d30c9a149c292867f157a133417a85d115860c2c1818ff284570a7c14d80451576012456683f106422afc1d48783159210c439f82a1148204cc46888d505ba0b4c88781ff1586110c5058245045646f4246864d0a4a1e7c33f84cd0f2616cc2e98e65156d0c8616e82d30d0219342bb422b85420a7c14d8a410266234414a8ab911aa09e42a382e50b2e2ab455f865105524bdc31191f7099a06c42758a7880930b7414f829b00922af429385770a6e46f426b83f103fe199414a8ab90556011455d8783159210c439f82a1148204cc1158ac3091e16d437891c884570a7c14d829515720b6c169843d14160c842db822b156d0df619e89f286430aac98e87e32346462c55f4049853e0a6c3cd829f0536011455d83af07e207fc14a8ab905561e0c56484310e7e0a8452081330e92468c024853706410126a6c82a1053e0a6c520813307e21cfc0228abb0f062b2421883af0e92468c0ff829515720aac16e85770af2143c26b804906434ebc8c44049853e0a5414d8ab90c320a84520813307e21cfc0228abb08620ebc3d087790f3e1d948fc865d26164d9c5058ac308862b0417a838106420df4024830316255366150829f0536290409983f10e7e011455d8783159210c41d78749234607fc14a8ab90556199c9d7c5b5275d47e609980ef0c364e1c55f51978916465a332c3f103fe196c3c183f1008a0a6c8fc94d90cca13449fc857d221e175aa6cd1f909ae16cc14f829505362ae4155804515761e0c564843107e21cfc1508a4102660b742bb850f0c9a149c55e83af26ce2b0c24787490f424c2c8d187791416199c221861b15822b1417a846706860df29b3c29f05360fc4150936714814ebe5619367a21e48a621e8a708ccb135c2d9829f052a0a6c55c82ab0cb62b2429b827f0ca218348dc8665087a20347808a0aa3f316cc14f829505362ae4155804515761e0c564843107e21cfc1508a4102660b742bc91bd0a6e149c55e83af23921e6e2488abe8f070a7c14d82a114820b6c16e879b237a193c30585390f051e6e16e84e9053e0a6c46888d5099a0fc42ca879b11a717d40ff479b853e0a6c1508a4105b6181c7d38783888229c239fc29b053e234446a82dd05a61a34343868b158e2b3456481ff09d21cfc2fa92290cfd1cfe16e84e905b646f432784cd0b8a1812274c4e90a4a46f2378c3a9157d0fc614d829f052a2ae41508a4129b2011455d813304f2125c24e849b158a2b3455f8ac30c361a1c15592f70e7e09aa022c27905360a7c14a8ab9054229049d789f326ce07fca6c83f1021a01140278abd008607fc24288d3092e127424d8ac5159a2b0c155861b0de21e6c3c1873f102209a479e92348de3117c1a191f887e307fc378879523461bec55c8a4129b21214099849b1586125c24e8ac5159a2afc34382ab0c36199c1d6845d07e212b29b3c29b053e0a849b38a40971703a45c554e9891a2afa9d7c2a1053e0a6c5209367275d5366077849715894ebe14d829f275e282c1508a4101560f9456054b983fe126c1878338a75f0b6c223802701cd4d9e21f844714e14c8e2938576a60b166c30352898b360f9a5c5c0ef158a125c0974a7194e2282c0558ac094e302bc0548a0c94d72e2c5388a6908e229aa538c47308f229c25c5c47d090211dc5c55225885a4892933c3c9090e100a8cac40f061d440e12c844901c9428615b81309bfb37f41ec8e08a10b031c7eac49d025905fe007817f053a019a7d3c44904b2181a79ec5bb0ccd0ec61d885589e1b12348504ef9826a10d43d34e65860602ec2024e578b964932727c68d055614ec3088491234934661dc936698e33c7c80581811ac131ae0cd8dec982f0a3c15a81fc96ff115460b46e38abe1522300c2eb25124a32075c4cf01d50dce2dd890a867f396c71f8e571cca07a4495420f829a23da0b6d4cd232a20520b1c80729ad017e1b98009049a0964107816302da180437194d700be07fc2fc843b100e033c2ff405f82c605b41b986e329ae1804107805f04a6093412c84af19060cfc2ff830d042631fc65a849b1ea51b8e300816d041e0dcc02f800504ae094c126825905c200b401984450b7a07fc3718c8305c20b545e781a516fe2134492893311ee14fc0a68e630176126c4954b7f979e06945bf8107029a2434487853b093a24525bfcb7f1e2a) (ReplayFast.packedGroup 6 0x149654e847115310df634387a706fa0ebc54b44ab85560abc54244a9891e1a1c2c78669102212a42928a8114fa11cc1d787a6895304d425484ab1422285c50c82f5149514960db848f0b1e19a4409868723ee09f4509801b0a49163e15582af1639149624786870cd2203440986e723ee035413e80bb1639122e343858f036e14945a28b3714362ca42458473075e04d4155827d0e99163e3438a8915362a845038aa9055e0ebc09a91968a4b0a0c0db81410b1e2d545b18a230556122c09a85248b1f1a1c157858f16e62db4515848b08e60ebc09a874c8b1f07647988f3f1e6e0f5c1e68aef0b1d283e5078b31170a02b45184a0f8d0e123c5078b1f164a29ec50a82af04fa06dc09a91a4941f283c5468a871526291c54a4a0f850606dc0a08a33141e2d5c5218a2e94672d645198a43826a1fa2507c48f07923dcc5f385bb16a20aac2924a0d941e28345388a42941f2b545668b0316022bcc56d8ae515fe07641e482f520a128365068acf15be2aec5708ad7148e2b8a506ca0d141e2be40568ac2941b28345244a4b891e1a1c15785bb186a4722506c11700862832524cae915d62b4456c8abd148f0f242dd81d9210128362478687075e29145698a0d15f60abc2dd813508e64722522c3af17b20e0423c942a9487290c5238a45149a29ac5258a49055e0ebc5ec8687091e16ec8e451d18b3213a417086048b3b094c2ce81f897db2fb408651c5887210ec13f5189896212d420b5181877a07fa8bbc03b294d45b618b8b8c98a30c5c6284cc7998e326c0838ccd02ee0cec0af831711613d9e2bf84d31ecd40ce34980ce8b57193c2d391770b551a962bf86a49fab0bac25f4fc18ec2388279ec331198930260598c0881e704cc0794bfb898a030c00644b38d26176a059c0b317f50d2e286839923e102ce1ec80b30daa1d5c17f836901661b4c3c286d907b212cc1e7834b089a0d9460140b387b202ca786d1fb0a9e0724999476989be10c403590330ed1349e18b8d268e7f141c39f4e65862e4a32613c33d01422f1e1df8532978b116422d901489c3402c80290071db6403c2708ff29717125c2354b8983ce41fc1ec90588e7709ec0ec89e10e7609a2564cdd502ba486a563c4b507192b161478fc0958311049a14abfa4ba0f3255bc457079e0104177925c9563442ca2392d0955b0bb492e4a7985a60b740d14a41838a47140b946b78d6e0542505c1d1013527ce33691fb181e15a494a48d580be088c2ed47f1866600ba3e5c033005a0f0c19b47a5a14204123cdc50d20911e4e16e82e103f11e0e18c815d0f951cfe1b7875e8df70c7c0b487ca8de31d6417182fa8ddb16443d2871a8d6f01cc00f4665858a3f5232ec48f1e79186606381308ba7074c12481fc8ba319b42a5459787523c32292c68704f6186c8d244eda3ce006426e8b8889d709540b944ad87564602253c48b055e16dc33392530bd50436241828d0219129600b82370866035224fc2c30cfd11de29792e70a6510be10a8c00880344646298d1887e300ec8b6437d89220ea43d343278266120c5bb87ba864b074c27a8bc6864713c48d042cd8542309a035c23f0bd901262cd860a808b0a7c14d82a105b629040998045074a12d40248ac108fa0b3403589f3078a0f0c1df8ac715762afc55e868d05ea29c407180e706fa004c01287a114f216c426e832684570d8c234406b8092011414d829f05420a5403d82d304f20b6c55c8a41059a2b0423e84b5074a04cc53880e301ce004c1918ac707820ef455d8abf157a01ac17a837d009e2f1411584ac864729c416d84b501ce004c07180b905a609e455c82cd158211f41d281330d1a0c940278abd07762aec55f837d0e921e843c885b101922b0c181832307b210021bec48d01922b0a192c68d158211f41d28133045612b406494e915850b36560842f0846282c2928ac284571bec35b810d00fe01bc5c541a98b364e9a024c049053e0a6c46a88d10b2d01269d3804585360a7c46882a114820a5455c88d505b60b74022849f094a11f42408ac1157a06a456682ab00922b24220859b260a182c2d984d7157e08ac563853b2312203c35a85550ab6143c0df865114f213b48ce422b8a4e13a48ce865080930a7c14a829b157206a456682ab054229040228477158a11f456083911586120455e84a7093e234446a827905ba0b4c2da849703fe10fc2218a0b04562b1c29392950092135c30692df263908ae1228abb158616d455c82ab09b24d048e887e3038206d48d189f3155a462403b91ec8093149c02441a9853e0a6c1508a41008a11dc5628481157a11f456088d111aa0b7416984951ebe10fc220844315762b2450581a9158e149c1be929483530914169829f05360a845208477158a125431286810cfe16cc29b847d1582129446888d509b24d043f586b50aaa143c024c5970ca101161f881ff053e0a6c1508a410456174c14f829b04562b0421081a9159a011455d8049158e0ed41f8873f0542290409982d31592136419287a70e921fb43e7879509d62b0c2e886810cfe14dc2d9855b059a17aa2e8c2a1053e0a6c5208295157218343128ac501de3bc2275c2a1053e0a6c9148a40864b0a7c14d822b054229042e8829f053653a2115c29f053606a456680451576012456383b507e20b4c88784410456110c5618ac90c4a)))) (q (q (ReplayFast.packedGroup 6 0x131c26182f311660d0442491bd0a4e14a44bc88dd03fe05042428f3117be07d479b8f3517c20f54399836a909322cc00381c903aa2404018814d1961089601a82f10e820cdc2ce891f000e093495e860b009225fc2ca88b3109208940e781d511ba00c40a08f251e0e058464d4225849a281c11285dc90930bc419b88488e8300d42208449088a213c3a0897f109302b442d4741909e1d0450d8035000e111422484410b2a00cc49688af144a46f42948848944b22bc0e788499442288c0a080ad1091288e0568844915f0bc44fc93ed115e2112510c2f111ce224c45e492d925a00d2427c7411436213c2cac1d30b29213e01a84490b3a213c222891f08760bc40038033114e006c9f68857125b10ec00587710459215e42788a7003624b400582f1019e246405d94db19191d0650d859d006a002c00384450892110421d86050e82095c12685270066033c429891f125a24a442789231232229c17a80bb1592321a429c00700660bc46558a1d177222bc42981d910ad28764bf8811116522be1788bb9003622bc0ec88aa9437167401a8007089211042f885f90e82287450d85290a4e0a84913865500d24f2c3368bf2943b1d042938a1d0caa0a8450d4a1f83ce07cc7454a1d898e2eb432687f5000e153c2bc93cb244e286ea2a8a19911a218c0548928942f1a1c8e44035806a167614d859c8ae7149c1c5404592fa224c4724035808a017c5049441000a00d42b98a0508761124222884d108e210c18588590066224a2b9c573140b12740ff457380be2824a20844129c6034400284450066110421d830b0ae625f44728927112705044fc457381a200142228033088210ec004805f0ae618143b88893003652f2449c22d29ae17fc0568807122d15ce0688005088a00cc2208009087617342f880cf102228546ea85ff122e084ca6b4035808a017c5048005006a28140688a110ae6110422285f1061600cc4498a151956249c48e921b29b633b41ec8d08942b006c564897c9127515445d4573899200d450885df00be2824a20860b009207fc50a82dd03924d245c9811d092e15cc9ae83670d4a283c4494a158992177c2bc8a0714270aec2a74a11887652ca507c0a90156249a502c045006a283c22485390bba07fc2088a04941f011402f80350992283c5018bad0bbe17c4a594a0f808a00d4507805f0992320c5d685f103fd283e01a805f0b9e28143058441141b51544304a0983a605d2502c4c9006a177c02f85f11406089450381c9140a1e644384a05940a1e644254a058f322812503d1bd0c9e07f2502c1ff000a2e4c08e84970af215cc187885f26ba0d9c352886705ba074c3e5854328f63b441be88429407017c4ffc2bd044d00d602f80090b3216f457b86090c0a0c8c2578771006927f64be891d015a216201ac22d099213144fd85270c920d8c2338035130625e44be893f12f621644c08345079202ec756403593f6149c1b1830b006a2184432886710ba217c1a282f50606425a4fdcc0f0ae500d6116830b2882193c32489fb05ae07540e98035295527ee2bc938f03f927e63f493ed063e0c647ab41b7836e06c455749f78362005495747e9993e3d2c0b08f0a8e9b1d3453280ad13ed1d3605792e08e6f0b7408b466b98b6318c0af8c5c8b931a1c8d245c7885610cc50245bd8b36372a2ccc44904b218222cac25702e9163e23c842b0f421de41c044e982ba057c66644a986fa3f4465e437d82ba057c688421f98322ee41a08a90808b0df40228581043e0b7425493290cb112a6022837d0b32467210fc04506fa13a48ce404586fa16cc99784a90afa171c2e285c90a72165428785270b7a15e429b865505b60a54150860b08421104222866b008a087c05780ad13f9087e5ec80af043e163c05689f8843f299c52d8a61043e27da2c7c479075e163c05689fe8b1f1a1c24791c905560abc52c404597b20a8414a80450b1e1fa2335c5370cd61d3459e466b8a6e280c52e8a6f14ea27ec531821f846619ac15780bb03b2203439b821e940714dc50180a9026628bc51e8a3714520ebc343848f09020aac8e44a03815228ea3f4ca550156286a2c7ca0314ae29445278687091e163c3f44a03940602ac50e4a038d0e123c0558a17142a014c522474d94322cd45298b2116862cbc09a8481055e1a1c247874c9023486c843815f1ba91fa623c874d875e4722335c2af0cd518ae0a08cab1a86058469b46298282486a311cd4703ce35f22dec2dd0ca912a625493290b2b46f416e865289531664266448b83b235721bed1d106fa18142ca84cc86fb474431d85e105c20b6c118825904a6095c12691bd0af2143c29385290a6e13342ca85bd0c06108421d84410caa18ac30686230c5228341be848b09522cb45418b3316762d245918b43168e09f415381b7075e11cc17a8487079230a43a644a98fd212a45b080ad144d1fa655380ad141112a60db814109521fa45b88b6b16f22dd45b783c905ea3d223f4c1d9054e2f847988f3f0e760f8407480a926ba29d2254ca35147228b451e81d905ea3cc2245c135144e28745048a2d028207645ef437d941e122c254837d0fd216ec5f78c568fd304d45018a21144a05041e48be686fb0a0c247837d036e1fa42558b53015a287a255c68705562a7c5f8437d895619a4408837d0a4b149423984791545) (q (ReplayFast.packedGroup 6 0x18dc1c681ff08d2010c2108449088a03a408c80fd0b2a02c431f8bed138602ac437463f911a226c448888311121a2423d863f091a0ea45bb48afa0f2066417988ab058a127426986490a621bec2bf85a7077a0bc433a800b000e3d9c129828f03fa15b42b181d303aa19cc9e280310b9a40ca455c6490afe18cc352849725991bee324857f0df618cc58b86a48df7134c32485310afe169c7b382530cca418437d826f10b7072494246fb8cca03a42bf84d30c92169c83c8531077a0664178867505e61614306863701fa0e3402186fb13a22fb444846fb9ece15fc26986490b4e418483c8531077a0664179838d000e199431b80fd00ca12740ff80870be217ec178836903c21bec47046758876088435285cb236519ce222833685730ff410e894a833306647b386490afe18cc14784d328c90666339907909a6192429883bd06d215fc2d38f6704a6078415c849503fe17ec2248445087617c446e8199248e133433a8563061e05d40fe877100660a6445586fb8df60fec1fe8ed5213a4fcc86946fb8df60fe490e8c891d4a3a04748816912b11bee6488e531d6e1bec74e42b9a0f2134c3248531077a094c2bf82b88ce741e426986490a620ef42bf85a71ece094c42d86a505734b9415c828f03fa15b42b1867303fe17c47c24673895e19ca42dc4d30afe216c32485a71ece094c47088ae9203097c87148e187da15fc0cc84d3248e41e43248531077a0da42d38f6704a6078424a81ff0bf6112422285f1141200cc1858771120223841ff8d0d1ee643d437d90a49203392c72f8ea31d261e0c64548e1a0be3d54861943f1f7123767878578919b3aa475783991b7522de1d48326914f12341d48689064d216e83c84d30c9214c41de857f0b4e3d9c129885b114e07fc24a88afa1ba18ca453c4d30c9215fc2d38f67089210ec4538299099a22ae4d988650156223a453cf670afe134c324946490b7094c35292e505720a3c99881fc90af006c429c7e919da057c65947518ea2458c98b484985d2493a422c00f2375205e0f586229023173460847c184a24a4a171c2e31a811e7602093128e9b0e5c927474b89ba2f5a3a0c21317511c4e0e282bb03491c362f7913b25ba19c411346b98c920e3a2a2c39f25ae066c38687c10a8908260b0831b07f64f8c389875d0432082435c91450f46007c90b814909ca06e4625828326111cce3248bb08d234fac03c462d9ee207ac79b46038c063a6c1ec8eb28c070f6c1f08e928be705a484345bd9ca207ac7214595819e02940974287850e2b2c13e8b2a850f0a2c1438281157114a61db874a8a4b0c0ca5a4485826e04cc4f8436b86d6121423d847d14d912161b58a6909062e421b5c47908fe1204539422584da18ca0fac07717fd00d62ca8035000e0894222844903ea0bcc2b9852900660dac0ea80a300da03ec9ae436b844a11242228035000e167422082f30ae614a40348525244e28642428007006617ca112c1f5006a0bcc2b980070b3a14a417883370b2a4a24112836b006201a42de8691244e286424285f38be6211405588748be70bc44fc85f329b633b22f9c0190036205a2dec00700620a5432a92890b7a17cc0738525800e01a401882f10a4916f6003806900624a2417885990a4b489c242879d115e27e2242c74d123d0dae0fa8295044a0dac30482d504e50dae0ea8bf303fe07d414a82250caa17cc33b8a07056a153a112c1ff0ce6089432489fa844b07d431681ff0ce6121401a92890b2a0bc419b82f30ae6001c2ce85290c0614e430585b30f960b8412685790a6e0dac48f8929124624ec48c8bd908560ebc23c822486d72874510881117b210ac45b8525119a22ac1d78225855e285a0fac74103fe00d417985730e824a243998ff910a61d042ca8035000e0bc419b81f5006207541b5860917e619dc5038a130b7907d63a0803505e615cc94487330b2a07d42ce82f1044a3fe4424885b27d92126662816903ce229a1b5c0350e8216540fa859d05e2001c12c824d10921f2c24d836b03ce215a429c03505e615cc3a092890e66165417883370b3a001c29c860b0f96093442985bd1252229c5648cec8e671d042ca81f5006a0bc419b80070b3a14a43ce88af1092182c39981d5006227e2424c259049a2122399c741237a07fc324864f0af200d42ce81f50b2a14a445786090cee1ccc3fa854e8e67165401a859d098e0bcc1b585bd0bbe3d8c7b68f7d092611543994529839e14a48de48af8f3a22bc0a0892905ea248a457c8e705ea23823cec8bd05ea22da2dec035000e16740fa82f10e820cdc0ff85bd1092166442d93ed006207545f986770f39216e178831b063e3d12424c00705e21f2c4fc88af114d16f63a081ff006a131c2de849d09362e4c424484f80163bfa424c5df109119ce33786731093182417085788b7b07d401a87410b3a072460685790a52151c0ff800705e21e742cc85bd0f96126c42b8a21144605a4a6d479d898e126c2ef4733926225b40ec895086d700d400381f505e21d0419b84c7044a1f2c01882590a7216640ea8bf3140e19e4a5985de844b0bc482641f5806a0bc43a083370b3a001c4b0891f044a25040ec81f50a721e743e588b30682344c64e8c7e83eb00d41788741066e167448f8961044a25040ec827b0b3625fc2ca858505e20cdc48f89410466) (ReplayFast.packedGroup 6 0x12d40048005042241840678219078a0f0450486ab8062039a121c8bf117222d4439889f091a2d6a10cc009058a08a41089061019e30ac07484b50c1212c49e2830f074a183446e82190e96090c4a989df107208e42dc8427026e15340d1933d13560714477848d118a1aac4c283bb13324e1c5ad89d701fa2252355c4270606006426f869884871d2c25a860904862a442a6414d8382053411a86aa952320ec00281a3267a07144638a910776261ca44803109ba006467a4a9191e220ec00284c5133601a42998a8780a214746388a699b5a0fe46ce474b94a61532121c4b50c1208a412184db09b21d2c2dc8a69293205d4542c1c50a9929a600284c5077615340d1933d038a227c0348533103622d4028851d1b591d2e45493f5127d090e11485370e96208c88c87c9236a153421381a314f24cf40e288d71152090c9af85ed0b0a07e448b81411eda0fe47ab474b8b7240d210cc8dd001241840678537129627344e48239043222fc0bb8175039600ac01281ad038a23a499889811062242c49584d9026e446415682832309086611c89c90a6e0e9426d81bf0ab608642a646ab80321d2a10cc7c70ffa1f4461582c503464cf40e388e9106208644b4821b854e4cb210cc60d0c4e03ec4e7888f0a361eea108c4b50c120864162822909624f1429b830f074a01bc53a817503fa09e45408b5d00ee2a1410d894b139a22fc4e48831047228c426d8a8d026e084210dc8dd074a29a45488955135a277c41d8235091a06fc09b8a87043608468c3840104220d0210dc137037e08d44d683a509ba261c1dd899b152e1aac10d8106952f1acc3c086b501020e841ba9192950f2a1c0838137037e08d40af81611e82346454ac20d26112a461d28767152a251454889aa8ecf090c41188390b72136c0df8c4d1fa61d9c8444a95874a2a541dd8a97127e2a444c24a97837a0c0c1cd4a9586c62a544a18a9113312a5609b848d084e12c41d28a8908d2253c4eb8a918b722a3626d8a879fa63dec0ae840094d323741d2860d1152231c45c88c51036109c2dc848d026e2a1c1dd88b514d22324544862511812a26a0d847324a12a1e45894990606434a542c06f096a1824187811915062a1452588a8950b12d425080e329892a0e4e688bf139220c425084db00261002540c079078a153210cc4b1278a0b1418784b50172418410c860914e229f60fe8a75833e024403c4a71858a08a416e817514e228bc4a54a7384263d040af908894e302e452887fb142529be83483fb21011fee05c82b907fe293c7aa90c302be22a210cc4b1017204b41148537096a183426b8565190a01dc0cf81fd04d2181c2c280230c9603f410c8739939220c44e79119111e1f1c3fe817884d3159426284fb09f20ccc0b94219861e02e4528827904de159426b80e90a6e12d400284c50c1a181c2c280230c9603f453683bb066614bc0339103031a0a8c2cf836b14de190c3fd88030e721ad410c89532232208a10cc0bb04260864134885494df255c05d886c94db001426284fd02e617740174a6b838a0692534c47f0d1a14645bb86448a4b22c429288b894cb017c5324a67878a017c0028a6313de2822532c4f31411298e00283c514c30f040184a5d86061a6252dc0190cd5296629f80731c31295e37d887294a7071c0d14a07899211242ed830b0886281c7468e531d6a294c74e4a55863222c2529d44b07b2079c4934a519cb629447e183fb1f9929461fe83ff1f71293e10a821d26d5293612f8e1a9497396ca5b8e7a9493161c9114a479d16085475d4a4383a205ca469ceb5042a3a12337c4c90cde234c2ed45ff800a3c12250c5ff148605742504a4590d621a426d8f24948717fc71f81611c9928f626284c90b5a28f490d89f912f928f626284c90b5a28f448e85f3195528f626284c90b5a532c45781e7124e24d41f083d909be43ca51dd45512fa249c45d89f903ce532a51cc4e9193628de0b08f24946b131427f83c10a4128ce0838e231bb128c60d881bf1216539c4e44a2f820e13241018213043a176c7f747cd8f9a1d0a516c3f907fa39b2515c1e71d8128a60f3862c944f24e42da8934944b16d42dc895a944727ac2dd8954944300fc7f14a1d85de3ef45884a1b8426041a509c25f203e2c3c503d02b07f640424f8c2d503ed274622083e6925b108c4968980938b14b4031818c923f01cc6f340ff81fe247a3a4c42506060ea4a36874892ff147428f89e292c3508479d4893918a26144778893126525467618bab0a8614fc4f349419c5e348c1bd8e0692770ccc34946299196271447a8629127124b621584251365248e36d829101fe4e2494f93de923f0a4c13848e188fe120444c48dd8d1a1a2c4ef48b7a89616b2457c9f9115e05a40ae8fb0915f33b4455d4db27d9226e1db83b9075a2e02448c497056e040c097488d8c6e125431942b3856608a2444c01b048213748f38d09192a338467687cf03be1bac06a488398c6042464a46a5891a22da31fc48d0ffa14a2232c16d0bfd094e35286490afe18cc7b3863f09a6169c129846504de0614563486f98da32f41cf8cb48df72254a58888110f2221c29f84dd219d14a609b84250a5119d632484d30afe169c7b3825325d218fe2bf84d30c92169c28785850c1a41e429883bd03320bcc17886750df622ac24e82c5115e))) (q (ReplayFast.packedGroup 6 0xb2c16284b1278a29a4035821100be0b6c29b830f074a18340dc83b1077652742a691c700de02040418043009a004c0bb87fb0592046408a8873003222023fdc981003222fa164c22d02ee0b2434ac8b90b2e22c223ac0fb0c6d0ec60be8005098a266403485330cb2267428d828b0f761914442847525f626521cdc2cb058a12c49e28a6900d6084416d82e10a6e0e6c4e49119232613642878981031619641dd88e912fe264a1cdc2cb058a12c49e28a6900d6084416d82e10a6e12d421383b107361a540c581890a1e480c8c989988d2b23bc46f91190776136446d439b85b614dc1d281b9073644648c9869509b2143c32c899d077626221cdc05f074a00144cc83bb293a15344d58985238e0c0c037839b118a1f0e12a802f02ed0ec6165821100be237416284b1278a29a403582db05c214dc1d887c306d20b6c170878b23261464287818b0cb223ca3c5c2db05c2131447789d70f16062a3e1c369000a13140be805100d214cc32c897f1ad10ec61b48137061e0e9400284c5089a121c23983670f421de41d8817d00d214cc3fd8c7087630ec4287818b0cb21d9e477851911e50ec623983a5232623bc0c4804306fe0b3e1a289aa8597084402f88dd058a12c49e28a6900d60b6c1708537096a0e94262860d106220e441d842714da20740c581890a1e480c29788290c4a20d4243847305961f3c1d887c30aaa0b3c40f84d9238e3c240378a888597017c41d842711ba0e943d38ef9059620541258255146a1d9c40d4a6d80be20ec41c82db0a6e0e94262817d037629b441e86590a1e14cc2ac83bb0f8a153441588270efa471c037859694db146c14586950f8e1ff4320858901f22082534c3c5153d01ae10882db09624f14187800500d60ef41e08b5d0ac250c41b1806900f21ca449d88e913262694485897380a201cc81f8d20927724ec46d88e3119e52ec0398ddc927713141b184c918e21fec4bc830313191fee028903f14d11ca6418881d1056209c379c30318e101ae2c2821100be08c416d82e109624f1429b830f074a00243fd8649031601ac41888391076207421381bb083e136c40d824904aa208c06788150ab702ec525441f8de617b2035c2110ff6192426486251dfa017c2c284b5098a01ac27d821b849e4342035c21105b60b840c5800900be12c49e28537058a0c3c306893b00d6091c128824f019e5314830806f0c7d01ae306853705b60b840c5893b026e017c46e8231061e01ac3948427083e086c4a9896f11de24cc2dc827b054e06e4864421b927608c402f8729084e04dc46e83a5038229b42dc85e90fd61fbc35a855b232613644b988d10436246a4b9c1c1026e25cc46c827b054e47da4b9c9730a3a258c1dd895e94db017c46e84b1001200144a788a904aa05dc86b802f01d20eec54c938712851ca646e895513be25c447889731269107e368895312de23bc49981d90b7205047a0406b85b60b840c582490496531403588c511de24cc4348141002a326a035c22d0172092c12482db05c2062c02f82310a6e070420f86d1126a23c40a0806a8da3109c26d86d10bd9107e02f82e1074a231c4608843084e121c394841f13c301bc5e94729826e017c46e8537074a1ca2035c2490496531409b805f11ba14dc1d2806b118e23044218427090e326c394c0170a9a22e445891c7077601bc54488b480d701ac435801529ae1ca464c406b884e136c03586d18da2446249dc13700be23741d289cd139225a447481c104fa24ec49589731296092412588bf298a219426d8141002a329a4b9c27d038204dc15381d904ce278249dc05f139a08c4123824f129622fc15384db230d1fee108805f09624f1429b830f0992002426285a9048e094412780cf298a28d4830806f058e18fc4a58a83117e219400a81628c7f002406782c9118e22a442185b9017639ea164ca5109421fec5398955151a254a163c009019e20c4411881b102a02ec250421189624f1429b82c50012183411482110aca2a7c1648585058e30ac86b806f14ea07f4134864b1276135c18783a5098a0eec27e8173002618fc8d6811105320a4c0218739080201fc4e489ab130a1b1c3be85968e7313142988831104620e441e882b104a209c40e88210606146c0ec90628c7f1ce431f8839103220f441588270d1a04cc2418179091a10945bb463f880222544f189ab130a120c0bc86890c7d1cde40c8bed10790b1e25893c504220b142b28a9f098a0b1c1dd949d0a9a13f40e281a3023229b2163c4b1278a084416482c50aca2a7c00284c5058e1cdc0fe864b053a14bc033818c8e6f070c64242c789624f1410882c9058a159454f800500d20b1c07e8737004524ee49d83c690ff250c4cc896315222482163c4b1278a08441648585058a2a74163436b8aca131427d81c519090b262b284b5098a181c27d8a8504d10b1e002806d098a159429980e9153e135c29b830f074a183439c8a87058e0b24442881910ee4dcc4b942c997da05e49c88803246620e2163c0e9096a18340d682c7059207f41378269054621fc303859f06d63dbc3214a9f8e9601dc2a64a9d80123bf43128104950f131429989e3107a267454388f292e731c40288a6890ff25cc4b1887f0f66236254dc937124223443d9887a953325144d58965124a2a463468219854e1cea108c2c50452) (q (ReplayFast.packedGroup 6 0x3192084c0050c1a01ac336878b0992176c086814d00da06cc187836302120c441e18aa30a3e206443b8887113231c4028828b1ac60e641d9451f86c62a8c002806d0b2a2a9c1b18aa30b2a0014036860d0c5e31c46b187b30a3e0bac88f874d1b5118be1b18aa3000a01b43068879103916569c8805310390426002860d00d619b43c584c90bb604340a6806d0366055c02f830f096a002426283c709fa1bdc548860b051a120c2c286431002200c3b286b507de0424009808f185603a44f083e5273e18bc4cc859511bd18be3d994bb0f7d04263068009099201ac2ed805f0cda1e2c086814d078e0c3c0d9800500da1bdc54884b502ae131427e860b0b0a0fbc073810913c222bc1f2939905ea4e7a2cac0530a36479c4bb43ef858a12d42588bed01d230ac86b8179811e039a0a6c1b302ae017c18784b5074a001426283bb077e13f4018860b0b0a053438a80650e522a4437b8689090605e440187fd0d660fbc026808501ce05b21f7c8e9153e238a0a6c157098a13f41629407031a01e437d8043185603a45f6873713c626bc4c48957122614fc0a641b382ae017c16284b509620014262852f0a620eec1df940707dd0436264806b0bb6017c3c5866d058a12d42588005098a06cc086852f0a620eec1df9407171e0fbe03c8031150904360d9862f06ce132403585db00be1e2c33685b3058a0c3c25a84b1000a18341f783bb077e2a3403c8c2b20c21654074826f017206b4086806503961aaa086c30f074a0634548872902661bdc3448483021a23a447188db0df312343a4410d98e201340868d628def063453689ae821b013408686f70df21acc40280810f760e6428d89aa87df017c18783a5000a4f7c0368a0b107a20a44cc8993133a22144ca92c90d1a146c9c8848718e236741f78326907b017c002806d14160d9c41e805f000a01b45058367078e00ac45c887311820d149c88d628057017c00484f70d9205d401581c5019e0842505c2c5061e12c41e185290f4e41842ca8025141520f641c883d103220d440e851900a6358c3d984571b3906ce035878b0cda0c3c00284c50c1a06cc1e183bb06c614bc03387a995461ea443cc4c50a5e063443c8877110e31c44bf8051150d21e6262852f031a4e4443c8aa791e626bc638897f150d21e6262852f031a21e403781a7185603a43d988e300e6233a551c4c50a5e0014033818d105226644c6899d110a4b2428d939118e22a1e6b183971b5121e60c69391051a0ecc47785191ad10ece0dc897f07651ea60c68839107a206440e851926e91ce640e8017108d06ce264806b0bb6017c3c585b3058a12c426281b3077e14bc29490610b2a02e437a88c5117e22d445c88b110e61a3424688e102661d2237ac1d1289914a61878091011e022c0b9818d0f4d06ce18782c500d619b43c58a8d00f230ac074830f058a01ac336878b151a13242ed805f096a0e94002860d150e004c018873903fa05d426b85ef01f20f9c15187a90a52143c0c6804310f21bd437b87650d6606cc418882b104e2a8621290a6836702140e081b3121d21e608694188f532064443889510f201cc29f84008a53506434487bb0906200c3fe86b528161ea44e48839135614a44c24739800a00c402f830f096a13140d6816f03964cc4305853100ca1ce42c28137153229b43448a9117da120c0bc804d0ffa23a454fc8db0a5312342944a9190ee52c46384a8d800a13140d281a7280e071493185310f4d2a1e264806b0bb6017c16284b5096201e4542d06101ce1652536c9cf11e61bcc4c4478b80d619b4162830f096a12c426483c5059601e4830897311aa1e2c2ed859514ce039a3c5c3c5058a19b416580790962173430c878a91ab132446a49e18992131446d897911021ecc4c44973878a01e400283bd098a0f041b1830f09924f2c0e7856f03a615c43948a630f4e278446d897912f625cc47f49e18032331c45747c789be33323d3c8bf113e22e437988b08f170f1400283c1005e0ef426284b5099207f40b98a350aea193429a8297053a16a41f1842d947a22ec43980af11490b2e0e481a485930b141708223034a084603c906080d70b1418784b1000a4f1410882db00be29a403583bd078215945ae856128621f0c03c806914c61ca449d89cd1326260445f88e90ff6137c0288c6280d70b1425893c504220b844f0821100be01ac4ef82cb05b60b8425893c50a6e0b24478818b0312143c1d8c04326890b26108805f00d6277c16582c509624f1453485370736266c16483bb293a44644c387c3221252621cdc0510a3a4d12035c21105960e6c3e786cf07621e9c03787c709624f1454083690d6a04dc02f88dd058a29a403582db05c214dc18784b5074a00142168a6d008601a4625817d13561e2c2468a8894db0da409b84c508ee062432c8a8708fe1e8424688e31356014462547c785b60b844e48c4b008601440c488e8885b109c21683e713651e9e16284b1278a08441708bd287630e6c3e782cb026e084402f88dd058a12c49e28a6900d60b6c17084b5074a131416483b111be264c0c584270a5e18944ca84870f4e11c41f3898e87631f3c36787c50efa017c29b83a5077652742a691c700de0ec43e18695117d1f0e00287c287630b6c17081bd0102020c02180190312236a164c7c70ffa1f3c36787c50efa) (ReplayFast.packedGroup 6 0x5314015804502761bce0df89df09ba261a0dfc4db09be261209dc02b298a01140b68521199901ae43288710b6a21aa022c5210992175c46588c7103622fc4219499116216d400b8d1480570b1403585b30cda1e2c01585cd008a04ec3328c2b210a23543df86f3037e0fba37dc16d06fa1aac1cb8cb519ea057c65046ab9a02328c65b437d99520df465e41bfa98a148418783a5099213141e183bf0116024403b8363022a3f3c14c82a10a66224c2d4852902f206fc35586fb1ea633241cb8c8e8f7f13143898079078607444fa46f390be53143d983ee82770114035802b0cda0b140a682a10276046437982268f67148403d8f09135a22e400d87c68de70b2404581168d57006c988898709b61bf20bcc86510b21bcc423413b808a0534150878b00d600ac2e682c5061e12c400290610c3223540fe8179039a271409d81cb078e148419d44a3918e206c42188b5118210d42514179808a053415082c500d6418446a81fd0056173425a84b1099200142628179012e01a4901865903ee43420bcc0450213489c0a6404580d600ac2e6878b0cda0c3c262860d008a04240bc949d146a13e419982490e26474c03c853318561aac3d4c0090c4a189c08242cf898a14cc2ca8d69059e1e8643b88d10152211a167c3630df2358c28e82ce8f27231428e889e8ecf0d8c262853315460ecc2ca88790516206a0bcc04500d600ac2e6878b0cda0b1418784b5098a18340bc83bb06760b241b18227018e5314389817500f20b740e58c2b0a6603a43b387930cb22a6c55183b312c11d9e26484c5266243422cac5a10b2a21da3a6ce171c0a0dc469046ab86c61ea20bcc04500d600ac2e6830f096a05e41f180f9000a1e640178177147a206c45888a51086005c655417980d600ac2e684b509921314868806b0056173425a824703ee1324262864b17f10426022806b005617343c5866d058a0c3c25a84b1000a183403280672406501c1dd949d00f20b246158619005e05dc52b810925d2132426290d0821305dc0748043233648441f18a3d118e2324452858917d90116035802b0b9a1e2c33682c5061e12d42648005098a0f0c1df84f9021218940bc85a9008a01b404a940702ee295c1f18a3d114a02bc45d4045898a01ac01585cd021218943c58179077e14bc1e184f9031a01120bcc3bf06c6131429783c309f20b1425882472476089c06385ff08d20464998809a82131e2c262806b005617341e184f9000a0efc26481090a5e18dc9ef806d23b6011618784b5099213142d483e30f320114a6282490bfd01160bb8044821300243c584c500d600ac2e683c309f20b1418784b50c4e04143328c2b11aa022c048808f03fa05d4325864d053e0a6c1f18045947a1e9a015c06b058a12d425884c90012176c02f81090c4a189c01581051856435c0bc82c50012042431286270056041461584c900d6176c2ce878b0cda183402286ab0e76221c41589ab12ca25144d48925026606e434680ef04311cee47788d710ee236440e88d111d61a340e082a7026603bc39d4199898a14cc0028065001204149dc85a103311be64ca89d70a3a35a20cccd631aba359422b94d2808b0b14258800902121894313802b020a435c6158367099201ac2ed859d00be19b418784b50996001403c81a5280e071493181a901ce00c419983bb0c160664a338c71008a168637c804d0b411be640c8051110901166b183971ad500ae084862506ce132403585db0b3a189c02f878b0cda0b14187860d054207f40d68045034e30ac0748ce70aba1a3401581cd03521cdc60c89c50df21c3409b887f270e0d1452c890b08462422386c82303b2209237cc92b104224844938423094704dc9c3402b861e01ac336878b0212189c26485db0b3a18941b380450aba30ac07482c5034e017c15081fd035a183437c81d1005606a439b84a30a1e19642f7870d10423d4c47b80731c15128e306878b0212189c264806b0bb6167402f82c5054207f40d6862506ce0c3c3368045185603a40d38ce70df2074439b81a90056157425a83a50996128c26b860b03321c344958f53124e0f248624737905604dc54c470d834e306439b81d91296208c49f88fb0e1a251a39bc82512d223f44af89670e1b01cc1818dfc8abb26ac4a9896f1266076460c44a38d1a15743e286b50f2a128c3868926894711c44968737026e128c77888308e6f2a6424487a08e1b20b44b38947026e4cea37cc05f058a0a840fe81d7012e045a022c4c900d6176c02f82c502120a840fe81ad0b3a189c3c5866d061e0e94002806f01224d7408c81a9022e1774021862f0cb21c3437c83bb00c601e401781c5058e224c09b80810d66190c0b694d70df63d4c02280ad03ce27e442c46fb99f233dc2a98cf48df3024400280690d57501c03c4643918a22a445688a50d1a4cea317c00507124a7c0344475863205747dd410980d619b41628109029a30ac1f7808b02210fbe03c81b3979606920a6c4c901fa11d2086d0cd0632343a084c4c900d6176c02f878b0cda16cc162830f096a002400284c50c1a04340ab81b3029a0424a03818d0086019c1e1808b09fa1bec830860b026602e42c283ef139e278c4ce89af13121a3447086f88b431654414451f82ae001401884c509fa0a2c1d985a114b620a21d9c97f0ecd0a2e6ab8d4502ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175c44c878b09de14a416a8255034a298c03c812f206a03a41f783e30c5216544078a3d0d0e36c42f282428a5300ac022856b078a15840df8649009214e426485d711321e2c00283bd288201a4326856f06c612d450481fd14c60adc16080e50c7201e4821811b089a04542ca8d9922363492024c02b008a0f142b081bf0c9a19242b784b1001201240fc82d5048e06940678634837f132431982b7037d01260028045078a19242b583c1005e05dc18784b507c628ea022c02b061e12d42588009098a011402f804907860efc294859d12de13f437a81d102e6023c04a90e907de4a240c785330c9a06220c7c18f13172a44507817982f2217a4b7c529005601142a48049100a25441e1805f061e12d426486090c16177c0d9864b057a089c06381fd0bfe073404b81d100d61e9a294c02b008a1524024880512a20efc1e1805f0992131431986310a5e2244294808f091f055c27e806b89520df478a81611ef1012601580450a92017c25a84c900d6135c30485df057a06fc024802b096a011402f806b09ae182c26486090bbe0af411380c70a920c3c32581fd12de04640d3848e92df00ac25884c9255608ac31c44ad87de4d72247c00509620f1c4a88079067604bca6283ef039601942ca8d6a809300ac25a804500be01ac26b860b0366132430485df057a089c0638549061e0eec2ff8177037e1674024864b03fa123c0e189c514ae283c42c881510860064455448f800a135c0bb889303ae069c08c93d526ba1e9c54884dd141e21620dfc4c90c6618c40818891255601e416e81a4836713143df896f1b2101ae01580450a92017c18784b5074a1324262860d037e0eec2568389036625bc298859d0c921934303860b0b66177c27e82bd044e031c09d81fd1d96254403c81ad091e262c41f883900d620aa4c5c9952962262c0268d7a932b33e46c9807d1c19262e7a994b1009a205a247c48f103925be264852d0c6618c415b81030db512b60df83bb005601142a4805f000a131425681b300ca1474477940709fa254481848ef89922e3c0e58633053e07f228ec2d324c106ce01584b107de06cc03c9122836700ac1f78549058206ca256c1bf077600ac022854900be0c3c25a84c9000a13140c687290a3a12b4160813b09fa00c43d386090c16177c4bf82271522031c026816d11ea23bc471853b1a2112b6187802b0a9206fc1dd851d031a1ca42588079091e013454883ef022a0b4c097448f92a223d447488ef11c6236c467848f038252ec03984ac8a3b147409d85a192a235aa28ec18d000a131427e80310f4e350c631815d1aa906fe01580450a92017c25a84c9037e177c30387bf12de06344bf85951ad60c3c0c685950b4231c44a881a700de0d8c6b18397105626ac4c6851d1629168626485df11ea23a447788d70b7636bc29d88e28b2b16842ca88de92ff13241f781150c960a4c319496f896200140348067053a0fbc0c582d7038601e409748fd87de044a3dfc4c5283906fe01580450a920af40df940700be08a42d984b1074a0014262860d06c6254403c812f07de019c0c6852f0c9219342ce81fd035a121680d800500ce35ac24288fd06e21efc7a690b303e6208247ec99f133201ae248806a8f7f0dc40278f4d216607cc43d4485910e20ac027898c87df132407e80fb0c7106fe022805f057a089c0158549096213241b181bf00f204640d282dd23224b020dfc363078e1314299800500d200ac2a481a712a206fc19990e521fe3de4a348da4837f0af4258812f005601142a481a712a2017c11380c7045216cc25a83a50992183436481d703fa09bc13c86330b3a0a8432583e70c5206fc38a83ef195608ec9378ac90562121441689b921be26821f7c92b1266123c03541bfa6c62292022c02b0a9200ac26485d7008a22643c58005098a1efc82189510582501c09d8521037e0eec1b180690a660fbc7bd8da721ce51a488043ef898a14cc0028069207a154c41c899911de014481f41bf805613242eb804511321e2c3df904312a204ec29082c1034a0b84a0381a7096a001401880e502320fbc47e9035293206fc4f5853b13bd23f60028065110e20ac4bd89ad1356238c02684d91b4d23ae4c589850a7a23fa470d173028d226615e92b68f171e2c51189cc90f342447c190d9107b079c7a9480f939a26b449a9489145630623dfc80512a21efc12a86f48f7f0f0c26284f90b6a1bcc81845b5898a13e426485d70b690116264802b0bae0c3c2628045078613e42a487bf298a20144a888010b6b232c46388bf293216d4882480585824962400c4a929363de23dfc4b10012198c0e88177019e05d404793ac808b132401585d70962002400280450cc6033c3df802f0666152409d807902620b5416b81748f7f12c42a4813b00f204c416a82d702e51e2e51289d30b6e252a331c2bd28bd04ee1608a6a80d72bb43314045899200ac2eb830f074a1834a628045077615241b1813b00d6232c40d88c5117e22e445a848f038216d429d866321b243b44078399152d01ae01594c50276148426485d700d6279c4e4883910d216d400a9147195a057c660406b80565314022813b0a920c4429084c90bae136c3df914710e201ac3c5885e8f7f20fc4188f090b6a1e2e29d91048277152429089eb13be20ec43588c7135a005429d837c808b) (q (ReplayFast.packedGroup 6 0x62c02f802b0992002421382470bb6033c08983ef01f612740ff830f084217b4368c843115222fca5f8a4a8bdb127416a84c900be176c34188dd04621c5436889cd10ca252c4b488e90b6217b409a827d054e2d7a368c009019e4184314c06f061e14dc26485db0a4200142a68077005a18fc16345b1939a136c4e4442780be14842c2804505b60b840c584c9000a13142d485ad0c5200cc2da86f30e2a017c1188729084e1b442f689c9130a26ac43487eb00360ea42d890a6884f109c21889808e530c3c4e6898710d6522400d8cf48da31b444bd892511c64c340a087688da308c42f687eb0d6a16c417082d507561b8420f8537034a23fc485884b0036429a2dac05f0462210c45c889f118e2314a4c83ab037610d42da841e8c5300ac21f81ff093a12b22dac2e105aa14dc29f81a51141086e43488470a3621b2024c79311690116002821b048e012416d82e10316017c11882d500561324262830f008a4aac31485850b5216b444581ff025a04bc21f88d5006613fc8de88930b6a189434183670a6e15341c5807700d20b3c39487a713361b444c945b585c2017c26284ff237a0c3c16a8c0f034a254440085b49117132424b849d0c7118a616d80452556086c123804905c2062c02f823100561324262860d0cb2090c4468665185607fc46a842124f618a48de84d709fe10fc4458287926a21ec49b8287124e11f4524488b85b61964407d4e528aa017c118888b138226f42418589244518a6002854d00ee00b4164896119562acc0b68529887e0c9ea5094af10c10b26002806511a221ec4528933126e2084026851b0515011610d824700920b6c170818b00be0b5401584c9098a183407493790a3e07fc2108045237219b411182c920c21ea40d285770b522374294862912562344492887b126624dc24683ab0a360c9a314c521000a25842de83b3156629142ba808700660e3c21f947e8aeb034c65545298a42132426285a90a520e3c0438623210e32ac2ba8169113d188e49288f7114a24cc29f84a88aeb25840a093f08a53148426484c50b522a6c4b090870766266c4cc84db11690116015805f0436147c0ff937901d20014123804905b60b840c582d509921314306822d0232068c2948683153a15342d491bd09fe0cd4050922b071616540228a9a8a5300ac02f821b0a3e07fc002824700920b6c17084c9098a090c2a786590aee16b42908951087e3ca401984a90b69147e264849d023a175c116421b8092017c16d82e105aa00ac26480090bb6033c10d8497093a18e43c582710242068c5c9851e8437012416d82e103160b540158009000a07fc86b9379043614a421f8033276a028a294c009019e0b54098821b00ee435c015804900be096c26485db05c2131407c85a7153a1e2c2a7851f9cf615dc4a88521220a42447eb943f1f05086e16a800921ae4de418780cf026200ac264805f0bb6012416d82e103160014032802d00f20e3c0d28595043613242ed84c5067613ec5ae878b1a5a36846348d8d280a365210dc2db05c2062c0159379000a01941c78595061e017c26284ff0f4e46f46078a9d0a3d012600282db05c2062c0158049043601b42948497261d14a600282db05c2062c01580090092086c036824905aa435c9bc838a87c724ac48b8a4f14a1086e264805f0492176c12782e105aa028c04f8171005201dc8de854d234e03fe2a6830b0992176c3c5895110f101260028009049e092406784c900be176c0ab82db05c2062c015806507261654024878b1afe35246ad8d2d04262c62024c4c9098a183433280e9153a2a6c2d48045902e188c0f98d3a8057132400284c5096a00ac02283bd078a0f0402483e301fe0b6c02f824328621964034897f0b2a086c002802f061e28d43d3816d0cd503fe02283c5000a0f041f1802f0bca01241de802b061e05cc29480ff288201a40bc897f0f4e53342ca8c5e81ff01142f283c5000a0f041f1802f02e601241de802b061e13243198631056e03fc49180670b2a05e43d394cd18bd14a602285e5078a00141e083e3005e05cc02483bd06c600ac25884c90c520f1400283c1005e0ef418794410cb249d403482a102f21e9c54894cd01564e9c655892687c701142f28049000a0ef41e083c500560c3c25a84b1099214a42ba880f2882196403482d305421ca42ca896f0aca069403c86190bbe181c1f1893b0f1626044c989b305ea36324b7c005077a0f1403483c1061e1324504853914c61e9c2eb88990f16369c63481691a91203e2ba8529008a0f041e283bd00560c3c26480050c6618c40df82b7277e03fc4918b170852019c2ca80c70a7235842ef878b1ea635fc6a481e91b6115d629480450bca0ef41b1802b096213242ba86298c6618c413784688aeb14a402285e500920f141de802b000a5104325857500d225fa2f2c1c912e515d61de83c528621654002806906c6154418784c903fa0af416085df0a9e01e487b85750bca055c279878b2086356c6ca85451a49179625a8a6301cd14a6024804507820f141de802b061e132400282e105b6017c12582550316175c3c58a3500d21e9c121865912fe16546a48d5b02be369a121c2db05aa13243198631020609c2024c005008a0ef41e08363078a00ac18784b509620e94264856b0ade15840df94410c92193403480490a72) (ReplayFast.packedGroup 6 0x11416282290b9a00ac1c781ff07d2112a07fc30f00560e3c0ff804501fe46e42f884490bea1114220863f8bfe05dc07c8a3a88fb0c9ca5440ff91160fbc015838f03fe0114264835d085a04c485082a505a60b5c160863308fa1db407f85a303f103fe015838f03fe10fc220854f01fe18fc2bb476d83fe10b426484c503ee1db422285ad0da11db6002854f061e07fc225887912a22994019876c88fb10842238443140e26044d9888f13a62694485813308fa0ea42488543142d10b61878009098a033c3078449088603643c6944b09fe10b2445c3ef00560e3c0ff8045099216cc44581030c660d740ff88cd0b660c3c00480cf0f161674480c441064e0f8a466c5b3089222643c5488b8b66002408287a50566033c224878a871f011401584c9095e125c24e888b061e0d9c31882b7052a09c407d91bf0242047411385df071e1e2c303859d0b360f8c2ee8326871f0e3c2a481a712a227d21c7c00503aa510403288cd0b2a149c1c748cd84be3662022c02b0992001426282d505c2017c022824b04a2176c4f588cd088e07fc24e8121023a0c3c9bc824307de1e2c0d18e7b12022e4c4fa89510aee510429385a5140a48ac61385951add2816002802700ca16546bf8d951b6247bc6ad49f584be43b2466c9eb008a0954128824b00be0b8416a802b098a13fc46689f501ba07fc24e8121034603fc5c9857893eb017c262825509fe0c2c128824b05c20b544fa81ff088628f24fac4c90bb61274090878b03462e4c2bc895109523e0a466c30b13d6132402f80450496176c12a82e105aa00ac45488c7117e16e44fa81ff024204749bc88b90346294452688cd1726084c61749f584aa22fc12588a900be231c2dc80db140d27ae02282db05aa00ac955888b03fe036c096451f932a058e0b6881b1e26210a022c05f098a058c16a800905b64aac44590d70492147c27f800500660c2c02282470b4a044c4ca89eb29be210a4f5c5f313cf216448e89c5815222022f9c01b13f217cc4264995898a13fc6558935114a1f1c48e46a597720d0445845298ff651544168caa8a3f058c16d82d500124aac44590d7048e00ac0ff843f0226017c02285a505a35154193892682c70114015816305a2192433a8243087e2812168c0f902c60b4402f802b04b6147c0ff843f28b2265401582d102c6017c12d851f03fe10fc21080e90c1a14a407e89c50d4a21844de898f134226d409a87148d4b10845ec889b118e22fc46088b50d4a22e24e2c005087e01740168cab105a226c0568842905b218445d8015105914a601582d102c6017c12d851f0a5207fa4cac02b05a2058c02f825b0a3e07fc21f82db12e7045c4b7c327299124ee84781e71f01226e6ea921b1592057c6558335210d1fee21f945889b71484a2a88bb137a26e426d90871e491f4e49580af111d058e022805f005600240b1811d019e07fc123863f08951a96246868b21a9058e02f8045005624ec24e81ff0896058c123805f0c7f0fa42d2c4c9098a19242d44163805624ec24e81ff0842418402f84c505a213fc002803301d2011428782e1099218342ed825b01f21614324814d0b4a16c4051804302c621cc5f688c882c7017c11884a102c60d04069821710d621043e9886c8b63255449f894b10fa25144ab868b0d49169624e82d50992017c2ed86830a6e01bc26284ff000a00cc18582e100f20b1c5ae863f113622fc51885b113921fec2d2493b80be0b4402284c90486175c324822d01f2096a168c04500be092412782d104860fbc3c5864907d21b4600480cf0992176c3b486d1064e2132368c6d1017647cc507887a8ed326cca50892a85a3002412480cf0992017c2ed824f008a00ac24e81ff061e0b4421f8675084e1ca44d980ad12551ca62ad86d1a9c2245a213c009019e13242ed886510d62134430885114a2162c2dc90db21f60fec52342d1893a0b54264805f0492176c3418009019e4184187806f0a6e093c022823105b609fc0bb87c3132e01dc7e4842710ca21ac42c8847109a217c428884b0d1616e4181859705060ab40d78c3b05a1109e16d805f093a0b5426482490bb61a0c022827f0f860024067906102ee265c7e48077002600ac0ff8421061e01bc29b824f01d208c43068427111a24fc4a283030b2e1dfc37380d5142628b480345ed9d5247cc7a94427826a093c124805f05b627344a5892b11d2242c34581af043225a483780a9111d011602f82e105aa00ac004860d008a109c2bb91bd16821b4424e8b5d0bda07fc124824f09ea108406790d720c203a407e937900f22fdc3948135124622343b4492392aa253c4a1868b270e2512446c30f14a2293c05d8ea91ca620f474647298012033c187886510b2217c4288303145e39b2368c4ad048517b6015805f098a0b8421391bd09fe15dc5a0804505b61324004860d093a2d740ff830f084210fc2f680e901fa05349bc8659071616b412380cf0da21ca43c9c8650d962942394c30f026a1ca43b4c9cd138e269438a89928e5304d4528890d0ab625544a789430e2b1a2c9c346d18012033c36845ed85b6044a213c04505b6109c32c814d0225109e02282db05aa002421382490bda0fbc955888b21ad17b626284c900be093c2d680090492033c16d802b093a41840ff843f022e13e44cb8176884f161402282db05c2))) (q (ReplayFast.packedGroup 6 0x17c407c8445037613149bc87a924c606cc563853482f3063c00284c500560e3c0ff8023088a110422480ff023e01149bc830f05ba07343d4817925d208941c5818d00ce265c03b817304da153427e847d14ad09b616e804501fe00ac1c781ff00461114224817926f2047c0c781cd0f5208940c6899702e60014220838b00ce01dc9748119044e0c3c8de866f0f26283c447888d10f9089600284c5088a112494f8ac70a5e299401980a329ce01e20bcc02b071e07fc0118441039a063c3d4826d02f20a8c10fc67501f10736150814c82f34de4002802b071e07fc011844508820e2c136818f08920c3c074860d0f5201b415186f702f22a4407c858517da02ac9cf418f800a00ac1c781ff00461114220844901fe047c0228119044e4de418784c907de177c4f2859d039a0a7c325864d071601b40c7830f000a01b40bc80330f4e285465594c8839b0014262802b071e07fc02281fd0376498c56381cd0c9214cc2b68604839b06ec2ce8441088a11240d941bb839a070c03c41b3800a0c3c931898a804703fc08f80450232089c9bc80e900560e3c0ff8421000a18340dd81b300460fbc10481fd24c6279432486b90ab6273444789d3134a23a43948992841313243258224804706cc0dd8585099203fc08f80450232089c2ed830f00560e3c0ff8421098a1834341838d03fa008c13c864b01fa16a42d38443087e08240ba817309ae12ec4cb817915221bdc241833f048a488a104c02b071e06ec26484c501fe047c0228119044e176c341838d03fa192c2d381ff087e110c1878005006613fc53884a10a4a22fa0d9c1bb099203fc08f80450232089c2ed838f098a06cc341838d03fa0a7c14b85a8836706ec26480ff023e011408c82270bb601bc18784c50f1623bc31488dd0a9213ec0d99407031a01e44a88043010e3f5c86c8eb91f06315487c91050412346a0ddc4c901fe047c0228119044e176c187821f0f1606ec8cd85c90c521524a03895121b245fc75c4629899251040e7826f0c65172626485db0f16252c4958a2f23e506ee07f811f008a0464113821f0f160fbc015838f03fe108430685c9139a252c44789d3134a23a4345823902660abc24882890cce203440991b523ee17ac0d681bb09ae18a44fd89c88b93087c07f811f008a13142e486290ece216c2994767843e172407f8045023e18a41f7802b071e07fc9bc800524c62b1a314c4c904de07f432686328b93087c1f780ff023e011408c822726f203a4015838f03fe18341c5855b861e13242ed8a510f161084002806d0ece18a42ca80770ab623c444b80531335156e002806d061e294431484210d1608e42ad88e310ee233c46f88f5092204cc1568543074e12048e4455b861e31c42e494b1088e156c42045c982660a24029898d1206267c24882ad0a8606bc2e4476792aa25144ad887d11ae250c394c68b09220e9c5ad421f81f2087a314cd2d042635fa2d8c21314dd0cfe26485db139a25545288a4f145e39ea10fc04501fe0e3c08f84c90232089c2ed8683071a09bc187821f067e273449a895512e229440ec8a4f14de47ca10fc0ff071e047c26480450232089c2ed8683071a00ac0ff8005098a153403b821f088e13e40ba93d8843f03fc1c7811f0992011408c82270bb61a0c2a68077071a07f410f814d0a6e01bc187802b03fe1314213843f09f205d453886291505109e26485db084d0cfe02280ff023e0e3c2648119044e176c341821f029a0e3413781fd05460c3c01581ff098a2d7419f91bd031a44ac8e984ff01be10fc213c729084d0cfe02280ff023e0e3c2648119044e176c341821f029a0e3413781fd05462d7403c830f005607fc002860d0a1e0b9494f8a0914e21a3c19f85b10d9600cc21f87298e521da22d8c30f0992176c19f8421088e110c2d88603148e249c2c489c0871b067c943421f8f520a840fe8659033e4f6a07fc30f01d200ac1c781ff008a1324262860d01fe0b14830821f0892111c22180d9018e1e34a25842d09fe16b407d814d147a0a8445488c7114a22ec45681fd0d162f640d68218843f03fc83082c526f203a4015838f03fe108402280090c1a033c11485b30cda17340d3821f071a03e42c2862309ae4cc40fb92e90aee09e419082990a1e41e456380430ece179c3f287fd235e19044798913035e060a3b3c9e917da225a311c02b266215e2294c19b020d0e3610f80f9001203fc83080cf008a0b1411485cd043e19b49bc830f00560e3c26484c50c1a0e342d387a9054207da1c6c2c5045217340ff8005098a10fc2d184f90ef64cc497485ff02ea0284915838d0ecd087e07f8045058a002483080cf045219b40d385cd26f20c3c015838f03fe132400284c50a5216b42d285a90c9610fc1c587a9244e07f49e584f90bfe05dc3b6821f03ce188a10fc1771832087c73388b88edb05dca4d8f4b1eee3db46e2907d1ec514a607f8045058a002483080cf045219b40d385cd0b6602e49bc830f00560e3c0ff84210eda10fc294888b13d6268448489b9183214fc0f5893a93d727ac056885e93d730645148a2b13d60f6c49d49eb873e0e5c9b08dc091172374495884d124e24944998135075602ac43d80fd125e11c49334529800a0c94294802d066a07545f94529864a10fc19e852890f3229455989608edb002407f9061019e) (q (ReplayFast.packedGroup 6 0x7fc8ad833302e911f6011849b087207fc1dd83c108fa1efc07c447d88fa008c24d843903fe0eec00284a300d214749e184bb837604ba251c47d0046126c21c81ff07760d8c1e084c9098a128c2a482c501f212ec2d39165254a4a7225dc18d0046126c21c81ff077611f41b1812b01920f0425181110b2a03e48fd85a303665304127832b03f6317c41680ab10e6005440c44a38946187c03c44a38046126c877812e88fb04ac08c811b0046126c21c81ff07760f042648005098a03e499887bf03464f0c03491dd0b2a11f49eb85a688fb15343d485a083f70634423884310ba106440a412b82560b7417081f703f5109e2cd896e876b172c34141fb800a008c24d812b05ae04c41c6807902760b841da81fb22b50ed6011849b087207fc00283bb02560b5c09881bb00d20b8416e811707691066028903f05150ed6011843901ca0f944b7412b8046126c21c812b08310e3e00a8828864b128c45c42c790da2fb4420412b8046126c21c81ff07760f04002934d044a01e4095906102620fbc4a882d300ce06248c4859506560ca46958da51af6319c6ac87411b15089616081a48267008c24d80cd172a0af49a4822d026610e40ff934d0786069403c41338046033411682bd044e092c0028247093609248ad85cf008a0c3420b4045898a13fc2648437080e16b4015ca3d067e2292011c02b008a0e3c0ff822508921114220802306160af423e8228804704cc011838f0012033c1904225808a04cc5a0835d004600ac1c781ff00120c9407c82c7088e10fc30790d7044a0b4c0898426864b01140998b4106ba008c015838f03fe132400484c50642033c216844326ba169a163c04502662d041ae802300560e3c0ff8321085a044c9ae8293058d0c86332938f02590b1e07c830b008a04cc5a0835d004600ac1c781ff0992002426286330c6e0b143328c2b08d2435c06c842d071a0d8c221878d0222018c27f8387147a46f443c42a39456419c0f98f32845703e4432886b109a2164436885f0b120c0c515906682670c3c25d82c5004613243068045071e00ac0ff82a3058e002429285db210a16cc21084c5026608ac432886b047e0c8442c8325080a13fc42184df064e0d040f389f8864f304ca6b432590b2004c2ff84d710be0ea452e432190d6078426484c5087e21842d6858b12760c843898325109621a429f885e864310fc43081e1098a13242d6889b108508ae0f082c5004613243068045071e00ac0ff82a3058e002429285db210a30ac2d980b908420014262823d0642112c2d683b50456004c19a802d01aa02343758c4128aa1fb44dc89bd26be22ea115c04500560e3c0ff80230546183416380090a4a0b1426485db210a0c8422583b503c213142d68cab064e02b4089811126ba0a4c416805d045618da1dac51b076a05ca28dc33502ea0ed616e8113064d0c8611e82c5099207fc16380090a4a176c8428c2b0b6602e421084c5087e0ed4202801300c217fc0b780d50222135c27c81fd0dd615dc19087ed0a1e17ac2fe4405898a05cc0bb81d309f10ed62d984c9000a131401983b5015222049ae91c307d10ed60f084c9098a101400d8cab076a02a42d4935d112d101646388bf11720c0c24684050f221f8c05486cd10e64d7446443b5847a32ac06a85850dd61fb4839413389760b1401184c90c1a01141c7802b03fe0a8c16380090a4a176c84285b3017210842ad85c9087e04cc49a884d123a09140db80d50dd61fb42f584d709be17fca5141b78026006c00b88a514862082099c02b071e07fc21f82c500461324306804505460b1c00485250bb642142d980b90842001426292e903ee476c07c93310c3e09e414c829b0b0a179c01984ff0c46237409981b7130e23c446389df13d2146c44441b7826a41cc12287e50fda1fbc3fe86eb01aa0ed45598ee7003606dc4af82a923ed0ed6320898913c62224464413390d6212c42c8841108621a442a821b02660ed415487dc8bcf13140ba817309ae13e400985770a1e17f42f385f30fca21b43fe86408bfb27344d68987112e229c4f445f38bce091454545c98366249a2adc3d3008a00241c7802b03fe008c30682a3058e12ec29281b3058a13242ed9085089613142d687fa8a4b0b1422485cd21ad12ee3068045071e00ac0ff82a3058e13242ef91b9018e1114220847d8bea17c431f433f82ee03e465586a514560cfc4be85f311750cfe90d8ac9210e0b3618d88b0858f0024262835d278a033c307830f0892110c06c944b119a1e3427f8a3d1176231c45488bf114a232c91282af24a61972151c02b071e008c35084c90cca18cc11282a30cca132409682bd0bbe0b0416b812b03fe1a441b182cd26462544821878b0b3a13242ef88cd12021e2a151c0230cca13241c786a1258109b64a288fb0a86256a112c4c9004619941c786a10c722c3c23441b38992131407c81f70c96169a0c7c841108e013440a4179889213143c684ff140e27344a58981117e17f426f8a731fa503fe09b81351029008e074802b071e07fc022860d061e4de407f806f023e04641138023089211140c7817903fa06b41c681bb0d0619bc2f885ff01f205dc0d980fb029a045c01a80430112224c39b82c718961bec09b86b30c8506ce015838f03fe008c2248045000a110407f811f031e05e40fe838d0d06) (ReplayFast.packedGroup 6 0x1eec0de92b0831f06b40e581c3039e210c36584ed10d1020614b93310311013642c8815076e2104002802f01fe01340408115108605b411a8198822b093c998817281032054420804d037221641db8005005e03fc426811502da210c0c7817305aa0b6c02f812f255621ac03788550d160204359933a831f0b74955848b10a9013e0778005005e04cc011849b009e017c21d81ff036e063c4288815108221341198285051205f4026811502da210c532817302ee071443484d710960ab45cd896f0352086a144c18f01de013c0db80230876211c144818d13ca1924146418f81de013c0db8023087604cc0c7828913ca109c146c05f000a00bc262860b051a51048e984fc851b001401788db11a21ce46554289804610ec07781bf8b960c34a6041b7804610ec24d859d13ca172c39a418f893610ec0ff83a500be001401780ff031e247448b887b104206dc11b804d03332edc0df418f800a00bc0cc818f11020134413418f893610ec0ff817d0b2a0ef4141823d01fe0a340c78017009a330c08394dd110e225410682150b96437c44e4199800a00bc4e28115002e063e0548818822b330c0f38c5a809f03a40778005005e04cc30681150332013c202824f13ce04cc077860d01d204540cc804f000a00bc202824f031e21ac44b80a91269063e09980ef000a00bc30680e9022a066402784050462093c0bb84d703a60b6c0c487a1051a03fc345843105120b2440a818f109a06e410c88550206219c25388710f520b1c2c4886c8593005c40c80a910410a36428887d0152245a144c107198610c434580ff03f6205442083b7037d07ee10982151a5d013e002802f01fe231c45488b11086206c439868b048a005c1db81bf113e013c0c641bf851206e4026808518ba2a54630404f8a1e510429588c9116a11fc14687bb009e4c6a0ccc11501de001401784c9098a055c0b684ff0cd606640df84df1102209c027804d12f2511446d41bf9076225c027804d13365114478419981de001401784c502ae13fc0b68ccc822b03bc002802f0266131427c812b0a1e04540c2c005005e131427c8177115222c4421881b2932231400b91f5197633843e782130dd61292095c005005e131427c8177031a04ac4588843113e206ca4c8873002e0134631412b898a13e4002802f022b05b4088c6f3199903be0998023093613240048005098a183421c81ff07820eec09580c903f623740c28115022203bc0748105033214bc29984770c4e514c2a685d912a2456c51a832506fa12a47e8925b0c8e0d020ccc12b01de046408d80e908fa008c0648111030a07ec24d843903fe0eec1b183c109921314306818d0b2a06642a68d6b12a21ea434185a91536104c4f5881707ce30644d041998222008c24d843903fe0eec0c2818d0b2a04ac0778119023603a4002847d019204541e081fb11ba1324262860d034e068c8fd854906d6071454e915b064a16a4164862b0f4103be0888115030a008c24d843903fe0f040fd847d025603241dd83630266132430680ef255618dc31c8c2b00f24b9c0cc873a81df001424d843903fe0eec1e084c9098a0b4c16e82db025e128c03c817308ee28d40c685950f4203bc14a85a9059218ac43c40efa77206342ca82cf0df22214077896282230614084c109022104560c281fb08fa008c09580c90992131408a86250b5206fc07e8110837f47044b74115830a07ec23e8023093610e40ff83bb078213242628549037e0e3c299811505ba434432c438f8046126c21c81ff078215240df818503f611f409580c9031a0a7c0c485a525f6072c1f384db29910616011849b087207fc1dd83c1000a1314033845f0a5e12b40028023093610e40ff83bb00d2117c0c283c1098a14bc2878067053a010c0fd88dd08fa04ac06480ff074a04cc30682c50c4e18940fe825b071e04bc0378079027614dc28d858b268a277c43489ab0ab626622c5c0ff1076205441588290ab710d42448a888a3720d49a289d6871f0b1406480ff06c6126c0748119267a1534341841319ce1574242887f0e6e0d141c74485836a070440f438f90fe1cdc2398489071e0dfa22fc0050046126c21c81ff077601a4033829d03f611f426484c50a3a062c0dd812f029a4344908438f88be1e543ba41fb8256008c24d843903fe0eec1b183c1000a07ec0338069053a0db428e818b0376070c097854d076a0fba1b6c05f0046126c26487bf253e395c15b811b258107ee02f847d0046126c21c81ff07760d8c1e083a5098a18340fd852f0f7e14cc23b864d249a395c30581890a9a01e44a885b309ae0b5c0d6812f07de12120fdc0230256126c21c81ff07760d8c1e084c9031a07ec16e836d0a9206fc32c897f0b2a35ac4a881a702324aac960436d80be008c24d843903fe172c304927106d907ee0c6805f08fa008c09580c9093610e40ff83bb06c60f0400284a302e6045416283b503fa153453c81fb023204442ca94df05160e3c62f4115831a008c24d843903fe0eec1e08549044a06fc4a88d6b0b2a0fbc1508114871f017c0028023093604ac06484a302e6063421c81ff07760d8c1e082c51cae07f4325838f03f511f6011812b0192126c21c81ff07760d8c1e08005098a11f402f859d0a5e4ba4034933123ba1654251817318be07ec6b4838f95660ecc1c744a38872)))) (q (q (ReplayFast.packedGroup 6 0x14c21e84390212265c21b8177011222c445c88bb116a230417a83451fe902260118053087a10e4084899702ee04cc0268077011a022401586270c4a0d9c18684b5087610dc1f68a3d01f20a6c972923b237a082408986f3023212840698d0f1a0206ec1b78cec84131b2c083402b8046014c21b84c9087613142d3843d087204244cb830d01f2082420284ff005508260118053086e132421d84c50b4e03e4104843d087204244cb808d058a1084099860d05b608c412d817709ae086c08c811304e2203c143421b8046014c262843b087a10dc26485a701f20234332814d12dd08260118053086e10ec0268109087a016c0d9c12b12dd06a614f8fc8821304240118053087610dc0d981a8836f214409a89228353008c029843d086e06da084c04d0046014c24d8005098a12d421e843b086e132417080a322b6093c2d6810905a10236026802300a610e424d8005098a10f421d84370352456c043808d09f217fc16d824f12e5023602681a9011a021c0118053087a01dc2a784b5086e15dc33a80f9036f04244b741a9809a01dc2a7802300a610e400284c5096a10ec099809103aa1a3c2bc84ff080a090c2569441264601b2048c4c90bb2153c18684c509f225440db4053809a01dc0998023093613240ff83c3077e0f14048808b011e0c34540836300a6254410d805f035225fc10481fd056e04943199103043f167421342098992192c10484690c61086e26484c509f217640dbc1771002232c45488c7293216dc81a4053809a008c24d81ff077e0d8c1e184c500ee2a04186808f011602441e2813309920b141da84f902ee014c064811908d204349b78637053607f47e485330cb216142da811110024c3492d9311295a041a086c177098a132486883e50055014e011849b082d006e26283c5077e14cc1e184f902ee06dc00d810d10e622d4029889e821b131427c86f3021a22ba00dc3c3098a0f1427c8177077e086c55983b31dce1ecc00d837d0a7e26620dbc4c509f205dc0db821b1566006c33541b7898a13e40bb828b2932368a077c00903fa09bc0e68104809b008c077804d019246a40db420f9a8a35e40f48daa836f008c21e8005006203820ccc821162a24ca08ac5cb0839013607780230936132402681150532083c0cc805f087606dc2ce81ff26de18cc16283b514fa30aa107c299022603e42d1814c83330454026829913e20454026829911fa0014077802f022a08d40bb81630046126c0cc81ff041e0c3420a866d02220ef410f83630df625ea10fc023093607fc0778005005e05dc0b18133077a0d8c1868415115619b465d86fb05962432107c023093607fc10f8177026622c445d85c7041e0ef41b188b5061a22e417a841519d633a4336839719e1087e0bb94d719c222c41868cd883330014077802f022a08d40bb81630332087c6614235898a3d943fb421f809a045414c80ef0266087c0fb420f82ee210c45488c729320914107421f800a00bc0bb8421096a008c1f682e104624f0c8de91dd00d20da40dd88431152231ca4c820f83f632ea0ddc6f319da48046844199843e04520c7c0052882149c0344115809a03bc002802f0266008c24d84c9098a0454150818f07de0b140cc8109037e16b432c850f037607fc10791c502ee096c0fe8563030a0c3451e41bb800a00bc262862f0376096c27c87c2841f126c9e282c5000a00bc022840b027618d20dfc43b037d0666011849b221e06649d341bb8ade15ac0de81fc8333008c026818f01fa0d9c24d8115221e0fbc16280fb054203bc09986490b36045c07482a1000a00bc07f860d037601a41de949d11ba0c340bb825b03fa06b439b819902da535c37d86f30cda0c9ca6a8cba8377001401780ff098a51040c581c311ba13e40d681cb033205b437983271976083c48b41999152229410c88ac831f01349ae8115809a03bc002802f0046126c26484c5029a045421b81ff031e16a402f93ab0c660b1461583b50b9629d43048173298d063e1f58022822b00140178023099213142d7811327560b7416d863302e6395c28f404d83320014026806500ce03bc08a863b0b3a14b4998948a822b008c24d8115036e04ac21b920326624f0a095c4c9098a04aa08ac02309361324262936f0c6618dc615811503fe0e4421d812b8b4e03e208ac38903764f0a026c199009a03e2027c2cb00f101360cc80ef000a00bc08a804d02fa008c24d84c5031e013c2ce85a3025613fc99892950b2a35a41b1903f27322212027c023093601340be818f009e06649b780ef000a00bc08a84c9098a18cc31b82c5185608d414285a7072245941de8362850b10ec1da81ff0a8e2a0211ac4c509fa04ac2e58d9a837b05dc12d41a9898a017c21d924b0c15066601193d712dd02060f49264809b013c011849b009a020416b84ba809b013402780ef000a00bc46d88770e721e8408a889f11b6131407c80ab11ca167c27f88f109be220a0c7c023098a192433a90790a6210dc8c04081809a03bc002802f0046126c264818d01020624a2882d305b619340b986330c6e063c72b899502da3ce20c7c0230b4a19d421d85cb076a0e44a638608809b013c0778005005e03fc0998023093618344288859102a21040268847031a143c040884d04660a140c7818928a20b6c326885502e621b415388430d12) (q (ReplayFast.packedGroup 6 0x1eda061c0ed01863fca1c0c2130701171e2e382130b9f03b47c445c781da3fdc2e385ab01da030c26885cf1ffe491439786d703d20f6c9688cc48b9f13440f38ff328aa482c9d245c998ee41ea2e3c5ab09a203b47a485c7193e3d3c90d81eb1561171e07684d11e9e030c7a293a507da48322dad1790daa4b422d5c0ed1ff1169601f86a68513115414445a389fe525c27c45a19dda376a2cfc36f175e0bec1e983110ea1162e1e9867528a915de00d82f10bc515ce01e8de08adf159c27d4543887e3d7a29fc3c109e200d2295c1c502e5071e0e181c727a9147e1408e4e85d70bac927451d826e437a28dc281101113b62688dce821304246df44db8a0e198225dc50d16fd0fde17583f686d70bb4a47424387a6090a134c36b04d112b626985aa89530eb44fb40f3808203ca253c2eb25f912961798be889470f4c496449989862fea245c3bd0ae511f62be913a88eb0af430c445f857a421220ec4d127f1106621f8274882b15fc868440785da47f21f7c2eb247d0fae2f7857d09a2169c14d93f887cf176c24c85d8876b06340e5926c871f0fec903438985de2afa1c0c2171f690df62ef85d9231228421b6c43b03fd0d160008ff4837b03e40de4341849e07da193c237048a2552192c24704510b7e457847513f10b468e381f6859f0ad49b442c9800a01a445088cf1206106440f42c783ee16b2146ccc719890a2694d83d0850b14a479441b79b7e0a140db828711be1d341ba837b1bfd0a1e0c08de4850b38bc70c94691ad509be18c83170801096e8e281748487090ca4f85871269094e344868b13d1090e2c6949e843f233c14188f6843700140188a630433023c3a541f5924a150c47b41cd82ba041a0dfc38900d106ee0f98b88836f14a468f41a9838a05cc16a81a4829b060481c4133919e207c0288902821b0f145e3410983ce28ca077c215042e398a04dcc191466241204bc4c502ee474c02f84f881231bcca4c408d998a0c34663405390423c243868c18809b101c0ff402b85c2039a011d1850ab1006e0118005098a126c026802b011a2e8402983bf003600a60c681a90a5d006e02680050046126c015808d00a60efc1b183c3061a12d45d08029099213143068533012203a407e8417082a032408d91fb14a6025c3d481bf13c213e400d4097809a00ac0118029011a0244002849b00a612d41e1830d082e105406480fd026613244f285d90b3a4a244b74091800a126c02983bf06c64592046c02b00520134011849b000a02340ff83bf012201b407e912281230134011849b011a07fc1df8363078602541e2802b0266025c5a681f5025e30ac28e836d0121025e026805b0046126c04681ff07860c3404b80290266132420b84150236026c312829f0bb2017c0fe409b8046023424d804d03fe0f0c1868417019202541e283bf098a279429781bf247613e4086408d805200ac09980230936132400284b5086e10ec21e808d01fa03bc08d809b021103be24d8c3920c2176204dc029011a03f4011843d086e4de425a838b0cea0222046c023087210f421d84b5005600a4448804d0936132426281f5025e30ac2a782d505ae18cc23480a106c617fc99184f880a707fc21e81ba8053014c074802b009a008c24d84c900120014262860d06ce00a40a689e50c6e1e9416280c914a602340ff83c3077e0f14534830d0a5e0ed49ef84f900da278400dc01b22b617fc12785a915360f944b089eb0766263a046c02b00a600a40118009093605343d280c9086e10ec0d9402986ce014c026808d0f5200a402e8fca805300ac0469061017201341628a530046445c313805301d204cc24d84c9000a1314306809b078a0cf45d081d5288207fc887801322b600a402180ef084210ec2058171049e08c40db91bd0b5a143c08381cd109621ac42a8847109a21840d7868b17b208620e6c4c5099216b409a80d50dca1ddc0e6821b2436087c0f4891d0702248210fc3db07c241420e6d047042a3fb2088c3d917a1026e029808d0f52073408b802309360234162804d0056294c2a683b5098a41849e2840b03fe0f0c27c841300a61ea40e691170266025c04a805b01de309c0bb8659041216143d985b502224c44400408d80a600ac02681330046126c2648639056e294c04681ff07860f1404d8097012a09bc02f80908137013401582b714a60f144a88005078613141df830d0a9e008c88b829507de04cc24d83ed099206a42998659043e09bc04d805f22b613e412790310b5a0f4c3d08c7122b23ff210fc3c50786026410f8090811b013401584c90c720adc01191170936001425a808d0377027c04e81d122b5023602983ef000a00ac01184c90c720adc88b8437093612d41b3808d02130b7c036915b040225ba046c023086e12d41c58253011303e44b740538056008c24d84c9025e30ac15b863880570134011849b00ee014c25a808d021200ac3128367011201742b987a90a9a199420593c48113008c0998053011a042421e8439132e00ac3138625061a0014262843b086e1084264860d011213e427f8235288210142d6806d05b619640838113238a03a408c81b70376283426284c90b5a0d9c09a82430437086c4c742438c06034c0568ce319ba336c1cb8924843726844da8715137906ee1098603124e07644b34089811a00ac31283670046) (ReplayFast.packedGroup 6 0x57c0ae812509f613f422281ff06661de2094c8c5119614ec45c41258e261b3400d8ee104ca40da027c713009e153409487150eea2542089c7130d9a006c089404f8e261be400d812d0e620c7402741138eaa3afa027c04f0e26006c292830f081a11b43818983138e0c0c4d4404f8df21c4c0968731024a01e40ea81290992013c292801b0226153c86092c3044607f4101830f00f619bc0ff843f08d60c7435e857b067644ac56384ad28aa1c0c4da46bd85d21b34389843f0622006c2af83eb066a2d94a3084bf18461af43ac8cab003e2b2417e41138e26149437c807903aa04b4398866f025207fc02784c9001213143ba8bf30bae1bd427f860f088e10fc1ae82db048e044c4b746f58012198c06780db0de9149637c807903aa1c4c0968731024a19bc09481ff009e1b3400d84c5087210dc20592f92586153c38a8bf304da13fc0ec81f5049e07f4185c29b025507d60fa8938825b04a408386cd042602e438983210cca04b438a82bd04d904a637c87130d9a2e4c24d8127093a1c5439887670615013e38986f90d9a017c3bf8715009e04a4093849d044e1cc4185ca1b04d9013e389877f14ca1be4337801b000a07fc21d8449088a1494185803328c21d34235840d0e560fec398804f0af207540b18cc68e571c4c00d830b081a1b344e389d31302186c18c94d1192d013e02f8009024a049c02781ff087611242fa872a809f0f14027477f8df22a045c981ff0a4a153a3bcd4d11925149621d801b001214949614777832a153a3bac01b058a1a023b6c44328951da634581e903ca43223b3c22d0992199415e85d700be089a3b2c5d91871097e12f901e8ea30d8c1df80788e9b1b3400d8edf04ca40b23a5cfd912be005c412474582c61d060488ccc85a329e416847138e260d9c3a08713092e0d9a3a0c01b08d51cde3418e188e27006c0bd846d0e251be600d817b0df230ac39d854f0e6e25944ba846d12d6411480d845b1dc911b600d849708d91cee0d3873985823ba239bcc2b0df21cdc2a787148e6f1b3400d81070e7209948108ded18d61cda39ccedd1b7a14a439bc39d12091cd60d38a79238e1fd42a447299b661ca473647318d9a006c71d82651cf91ca61cc8e6e8e2b1b3400d8ee504ca4112389c96b0e07006c38193c71dd51c0e5e2801b27a51be600d8b8b06cd0d461a889448def131427c8005005e05dc048816319c11b3636684970ded168e26284f90a4e168a37bc01b08d61b32379c90512160c0c47f46cd86ce0ba47ef86cd245a3b5c87892f30f6d1bae4b289b10c2226ba372c2e916351b5e2a7809a8d9b006c7f846cb9fd251bc77146b985d244a215ac2b503491abe17483d70dd91a9608e81fe8d43175c55585de85df32e4684815f19490ba617782e91fed1a4631d852e8d1f09940ee46839bbe066c7c6466f878a01e2335c18b270a0632333c7650efd198621f83e4881b10347f0465d81a633f232cc3bb066d10365d28eda809b10340264645803630721c1c15f085d08861b1838304420d9a316c2e50abe11da30ac507294d1696830837c8847214c3f4842302d23ec22c9c1811ac9164681285052059107e3579205083d140633f927c89b30e0c0ff447f87b23742218c1f30c59108e0ae87e8883f058427242879a3e0a1c6df440f861a0c3c207827482ff021c0bf43a789b210c420f437f8c0e3e9c21d80ce863b0d9c08c812708d50c161fc87f285db07cc57a8b8c82cb35740b28d5e854f0bb42d242818eb61d8c18b8305060e0fcc95482fd091a0e9c9a38479084650aa0b2c16528b635a20b3c03f07320baa0b2cd69099e359c69c81e921061e140b38d69099e359c69c828102be353c6a9816525050a061f08d69099e359c69c82a7063a07a40a48703226a44fc3dc87050eb20ba417f85910b260a04280861508fe1914401877906fe0d3c35342a783d2052438287591719059e6b484cf1ace45b40b2cd3903d235a42678d670eb6459c39881490296059489f924502be059c13e82a7030646bc5de8bbb0e8919361ed838883570e640d5464787f24ec2320c01b233918fe1e4835a8c7334cc9a54637801e3972319c49b019204b2318c8a311420032317c255004a0392314c2f1082d189e1278c1680b3210c5008059001914ae124852a8c4b10e420b453589a616bc29a83d3170d18661bd81811a7e48c216cc4cf05b118160008f228bfb143489445cf887a265a26ac15f09a9171e1ed918d1c2a0fb42f0937124bd0dde283837689ab18949a540ed8c4e3ff2061c5cf0c32030c97a862909aa141c076815f0c520bb430285aba5de4d2a076c4d525ea18a42d585fd0b8e0bb428387b722ce03b41ed928f226605741f68f3d0615171e2d584d101da3bd405285c71d3517f62e4862889ab4bd431480ed0c5e18c40af84d509a618cc2fe80a52852180c91e8e39251e18ac74f8e9d22ce11347248e751d3117f60768d770c62057c9c08e3d0bfa08542c18ef689ab18c426b80ed1de613540528585285218cea1f86048c6303b42d584cf1de602942e38e968c5f03b4317942f0b5518be97a815f0c52115c07693830c57484c0a243758a0e0dd43ce462981862c3c0768ff48c4f0bbc2858f188c4b4d5438246238082529a30cc0ed1fed18160768fde8b8f03b42e38fde8bfb4c9c92245eb842a50ca2f3c2ed0a0e))) (q (ReplayFast.packedGroup 6 0x3b4c4b445579d523f0c109906888f30c3c48b835120d2079c7ae40db8142005c02784c9000a080c23c824904960ee429f85d7045a047408c81ff087e00cc06d81630cbd14fe24d910e88f313241148227019a175a1dcc01b0992131416d82470b5a195214ac78b025908f600d8f7e835b245448885b711f504b601a825e8143006c169865505aa005c02784c9098a048c0ff823d057a005c162812d0f16028400d82d30cae013c26485d9023e06b416b8005005e027c584825e825b013c091801b05a6195416a80170992131488782c68143006c16982c5009e048c0ff82bd002e046c08f81ad0caa0b5c16a80a102e613242ec84c5025a08f621f82c6825b058c09641ad80360b4c32a801703260f9400d82d30caa132426288b683271324262816b888622da013c11d009d005e0138017088a52e2013c01700be11e42ce82950036195c11e844503fe14fc0028027005a013c00d8009092e048c13981fd020a024c08b402780be4684198801309ae08f422281ff006a143c027801b004e1d3424d849d06ba0474091854904e607f40d3855d035a026c4a8855713ea1f3c3e886b507c61b3c0c9870d026e0ee40418643047605ac10a890d00e623ea23cc713002e11140ff916b0bde0cda11ec44503fe11e427b80ada2d619ca00bc017089207fc027811d0bb900d6103804e802f006c14a86570e26167402f804f0e56045c3a580350bf607fc00b873103aa1c5200bc4d7061a006c32b8005098a00bc0c7874d09fa29040b9854d05ae06b413982290cfa320c20d823d002d00d63a5859d00121c4c2cd82950e56045c00d865700be18242ff8af702ee00d43b88731045a005c0b18125128e02b4428474b8e260a5439581170036195c02f804f0be217bc0ff85ff006a1cc43a6874b02464a7a3a6c121009d1d2e5e78177009e069c0eb87148e63131402e805b0a651cae2ce84270e251c5609181fc852b1c4c2cd859d009e00241508295020a125c0ff844912dd1c4e2ce804f0036002432a82a1052a041424b81ff089211044b74709887617c43b8454b98ca33bc1b88d0285bf152c18f8319219e0b7c96747038a96131427e88b111d601aa37ccc5301091b3646b88d911be076482a40519042234402889208d9716542bdc3b31ad1090e121857b124d1af612484048d0f51642bd851a8cbf131427f8ccd1986326c58c815f020d18060358d112156295486740db896a0b8406d92768b630b5c16e82728a7b11ec29e857b8486527c2c489bc8a7b132426285ad0a373fb40f38f2a88f724ac48d892711ee289c49c893704860aa423d851a8a7728e4083452b8c360f2487e45258b622942251c2e916f911e602f93cc876f271c264865b0bbe252c00d83b712d2186c84a8fdd04263af21dbc0fb009d082e4188981076e264c251847905ea082c47481cb233e3f3c3e9420b8d0e04dc00d8051037209f46c68d4d1b1e197c1054521845a17742eb44b789921314224844309fe175c116878b140e22fc4e689811366512c26f85ad125606ec7bd42b98496089a11ec005005e002411e81250e9607640838fe51fde0ae4734423d81fe23ec49f8851127a256c4118953076e08f4154827b0a7a461a00bc005005e245c48e884d1042005c09244ad8766333a236c4c920c2177a1b7c36f1a1d0ece26285330766276a214c8ff1096005c40f42cd800a00cc02242bb842632fa134d4c310a104b626284ff025a04964ee81251961053e18581f68277058c666412d927e25543e388a8824b27744038c808227017c0b940c180360b5416d8272809f1be40968127009e030415d87130036053c186840d0226041c00284c5044e1d3c02f824b006613fc09d812502ba0b32060c1070e26006c0a7830d081a013c0ca86cd04d21cc4109835107da0302134c12d024e1be20a7c12d0226041c38986f90d9a006c188814f02be0574092813b03221034214821304d110a6083804f032a1c4c37c910d0e221d843a693e304d3049c398414f825a013c37c8269029e049c3a7432183ce245a0a7c1130e2609a402781c5064204b46418731020e1b341098195029e1c2442883110036463ca30432184aa4eca134c12d020e1c4c37c86cd024e126c3988767042622a2096c113025a0494083815f0d9a013c0ca93f7257d04ee38986cd00361de2096c04f0df204ec0d08195020e1c4c366801b025a055c19081ff085249c433f840d02a21c443b082690b9a13dc2f785cb06a2076425b42698aca006c26484c504d213e4124831124d64302190c12d02ae013c37c813b0342041c38986cd00360024190830d081a0cb42a3855f14ca11b4a2f84ad06a207641098f530e621db406744ad85d2006c0278195020e054488993c916ca1eba236c4c90bae1764205874e865b006c262854909f217d433f43218036132422284f5066a10e42a4852b218104b609d804f0e26006c26484c5025a017c2908a350dbe13fc2a381ff06220cb421c85d7081a1d34235836716ca180412f412d809e1be409d81a1033e1c4c00d8005098a07f403b832108da07fc2b294c707764e1423b818d0d9604b4024446d809e1be40d08009098a11b427f843b0bea112411490d688db132400484450c1e10e4290835d0a8e175a09dc04f02760724112413b8eea1c4c38a804f027604a4096c1070e261b3400d84c50226) (q (ReplayFast.packedGroup 6 0x2ec4e689cf02d745a4495412b804a125c0ff8421009e03f458b80170036132407c812b0b0a0f4c1c88c591582119c961878b020e05ac0c288d326ca3a720c2c107003614941098969139e274c308909482d721444aa895712b624f443e83272431009600b804f0036132400484c502d603e42d3802503fe10dc21f8c5915824b0c3c58e7b030a41c408241858f1600141db877b0a4a093c7b28955127e00cc13488a909be3452012c4c9004905ae2648025030a0b0400b84c5099216a400d81ff26ee01dc0c792c3187205ac187878b076e39ec2928a6f064246aa0c7c01b099200142ec85db28c610e42a382cd005e0cb40de8404830b005c2648185031e07fc0b5820b958206ca0b5c421098a13242d4801b258630e4187878b0da24704115816b064e27344e789d3111e24ac4e385890f59063e264849d09360f9c14a418589920614012c49d07ce00920c2c017098a13242d481ff030a2b04343405b853a016c7e44185809e03ec00d92c318720c3c3c583b702d639ec21f8a6f2356079c23d416b861e131426485a90456223423c40db81f2146ca2c40a3820e03e410a851b122d028607c830f114a533c151409d9ea6287c2de404d861e17b2012c22d09360a5200bc0170142009424e81ff003619fc0b586810a6e16cc21084c9000a028c560910f087e0134098822700de0b6c11882490cae195436f80330b0a14ec0c2404d8142009424e81ff014610fc62c910f0992006c33f8ac114ee005c004823d009e01340b581050d02235408c846706c6036c32b827f1612149c2ff809d0d7a058c37b809119ea20f465340db80360284012849d001208f4027804d020a005c0ff867f0d02036c051843f02320fa4233836306d21324560820307a6131416e8a790c9e15348de84ff02ae041c58382fe82f3523480940a3802e0284012849d03fe006c33f8009047a013c02681050d02132426280a30816235408c846706c6053c2d686550ca229e4293854c8147005c0508025093a07fc00d867f001208f4027804d02d6041434084c9000a1314098838d031e0b6c1dc86570caa43048e285ad0872119c0bc83631612456c29380a30e89063e00d849d0d0219fc26484c503fa089c14d90c10b5a10e412d416b899210f42ed824b00bb031c113404d804a12740ff80170036132426282a10caa05ac00b80a1004a12740ff801b0cfe0a8432a858523621a0429b842109920134560910f087e09fc913805d03fa17fc2b186bd0e621d1202ec5b304622354124813100de01740c2c8b9118e22c445f85e90b2e1e043f5405d800a00cc29d404d802e0284012849d03fe006c33f82a10caa46c406d86810992001426285ad0416102c2ea8439009a471499881fd049e47748ad813100de061403b805d0412097c0c784a084bf22ec45882f51169063e06982ef199a0f64455897c830b010c287818f02c61bdc0c2809108ca0aec65d420b8992370c2ed40db80360094050849d03fe08f400b804f0012036c08282a1236219542c2820b14ee07dc00d867f0b66108434084c9000a08c41278251048e1b7c860843922b6108c45c88c7108622ec45888c107521a2c2f4813508e21224291420b80360024050823d009e036c08282a10caa46c400b8025093a07fc33f8681099213142d6843f244e082c29f8ac118b2110c13f89970d7a108ca678ff284171324098840b0bb6235423a81fd0ac615341968731266a082a06dc025093a006c23380170142009424e81ff003619fc340804f0992131406d82dd05b60a6c12f8119044e43045608439087a16b412dc2cd04b6194212fc0db05360b7400d83630142009424e8681161e005c0ff867f0992131409881a30816153429386510b5a150c7f98fdf107a3c7206dc01b0142009424e8681161e0d8c00b81ff0cfe132426286570caa149c2a680db0262068c52991c708164cc40e2856f0bb616b423a8543041717fc10540db80360284012849d0d02153432b850f0caa005c0ff867f009e132400284c502320e3403b81fd01b616b4560854308861d3c13f802f0417058c0488cec81b70014262824f04a2091c27d802d0676108c0c240258992005c06d85d9004a126c0ff843d009e16dc21c820b02321cec2a7830b2086132400b80db0bb2009424d85b703fe10e4027843d0416046439d830b12a20d041b1825e8683009424d81ff009e005c06d84390416046439d854f0a4e168c4fd430b8a9e06b451985a106160854083430b803625144288955128e24fc13683a9064e02ac17a887d12860a848d8852d0a4e195446b89530b0a06bc1d3420b893613243b2417986160d02012c4c9002e036c2ec878b025a190c06d80170f1616dc264830f0bb2028411e804f003613140ff8131004a05e42d6820b01fa39ec1db8525127a256c4a3852b129d0ede1db89d28417006c1858657009e0024262810508ce07dc1b1824f0a4e13ec2a4861f12a23ae487c90b521b24f9c88241798036195499f82a10da100963c584c90bb2006c0c984470caa194425b8179140e0b7416d82a1053e05d401293bd12d2252c4d989d304fe168c10546438b6e002426480db002e013c00d84c5023a033c0ff876d085a16b415086548b6f036c00b853f0f16006c53b84c90bb2028411e812d061e00240ff843f0886033c23c85571ea63fbc18781d903ce) (ReplayFast.packedGroup 6 0x9600b804f098a009402f804500ee00d4532808902e605d427b8191013a265c3a6945103fe14c421d85fb0bea04649df839305660ecc4b083e3220d027601a802500be01dc044817509ee027415b8076813b01dc0448005004a017c01a8173005e027c5328017009e006c2628273171e0a4c298806d02064c3a044c01b0b6100d603b8025006a07fc220804f003603ec838896e806b001401a803300ee009402f84c5095e02241598609190613f43a682cf067a058c0928945104623ec0398c6e8113009402f80a2806b02240128445006a0ce2044c025088a48ba01ac025088a07fc02f8005005a00d40568608806b009422281ff009e048401284f1088a07fc01a8077003643ac00b8005098a0b741498291188a14c49da4077808a009402f8017009e001403b8367011202ac05881ff0246048424e849b0146089c1878609017600cc278809c817700940228077011202c402f8009009e07fc05186090242048c082800509ee05bc01781fd021e027a058c05f088a110405885fe81570224027802500be001408e81ff088a10ec01785ff006617d437a4089809e01dc022802500be02243648a6502e605dc0e281d100f202ac08e81ff088202c62fd80da815715341b3830d01360b5c00d934920c204c44a8849b014627d4077895b129e24f44a58351029e186c1fe90ca8113013c03b8367004a017c00b801b011207fc08e81230242127424d80a3044e0c3c04e8323067a058c092895b129e24f41a8861b19fd02762a481a70dae25444fa80ef128a21444ab895b127a22a44a988fb026a09040da851e811300240278077020a011401280170112017c3bd8445098a1104186843b099216bc055822d13fa02c41518cab06a2027418c838120b102c6116830d124e21341f18f530cba180a055c445061a110421d85f502560cfc426892b01760332044c009087611141868441095e013c02f801b0232033c408835d0e6a17c42fa854f01f2028419f81f500d501de012805f009e02c407e849703fe110403b842d01560d7203bc04f01fa009424b81ff088201dc044861f12dd0226012804f01fa125c0ff8441088a017c0b685ff0bf602220b6c017004a02c402780fd092e07fc03b801b08ce0d8c00284c500be05b4532817323a60744298940e82db110400d896f01f24cc42f885fb16f64b0c1168951041201aca5f8e7680ef110400d80770a9e4b0c055c5f1011101de0028441088a017c160937700ee089c1c6802f02e6058c4b780f90be204944288947015621f20a7c729128904ae2f88e788163124c1b640a3a2d6013c264811d0246048411385a4808b1614012801b01f22744022892703d607cc7a18f371e624d9491e8f34808b00942c289d1002e03e402280a307be0f841ed83dd0862009402f80b10c0e005c49b8689109a009426480b103fe320c0958493092a177a095c49b124a24bc24483670b6604d4264892b0bbe02ec20186771d5a0e5475840b1888a10ec1868f53213101162c280f9004a27444b7805f009e2c14022830f02320d7407e811d0b9a0d9c0ff873b0dae11142fa854f03d63d4c2ff817703ea249c452842307b2431a051c91712ae16344a340459406009600b804f09920014262802504060af4051822d044e16cc16d8249048e16a4058812103fe10840228243086e10fc62c84ff0066028411584a101a615d449a891d09be04aa022c4c5099216a40028045086e10fc62c84ff0066028411584a101a615d47a98cfa808b25bc08b814f019a10e4022414f800a5092066c0cd061e3a2c833907f19ca0fec0698864819b3cac083944319a502c611684c901532e5483085d6814700941018017009e1324262811d023203340ff830f0146088c05485a70896053c1888243016225bc07e8367020e05b479581e72886249463e8cfb0732341a0b6d06720ea059c6fc40b1815200940518223029e013c08e81ff019a112c264801b057a175c3408119000a0cd4058854d141200b45d081d503fa043c4b740b1800a294c99a802c8153006c01282bd009e047426480cd0146175c34082230b6607fc210830f023202e400b8253087e02a407c82d10ef616142a6816d002602c42ff84d7031e17cc432885f10b221b40c28840831f094c4d68897139a261c4f48185891a120c3a4416d8d7a08d419e8163051902a601280a3044616cc027811d03fe1084066830f02320af400b84c9000a13142d4822b015229e452987f5266a00bc0b18091195604aa054c025019a0c3c00b84c5099216a4115801b057a013c08e80a30bae1a040ff8421023202e4002854d015200cc050833d048205b406a8cab0dd2249447b88210d6612a2054c025019a0c3c00b84c5099216a411580a3044616cc027811d03fe108408c82bd000a1af42e981d31412004c01784d7013e043c09582a3015252c2095cf53124a24d448e824507521a62051c04f023a07fc01280cd0232005c00d84c9000a1314961866306ba1cec17080c1048e153c2d4853d087e13fc01980a10af225440354025802e013c00d84c900121314012811d0232033c0ff8437081610242d392c301f21cec12181b301fa0d9c36b80a3208d009600b804f0992009407e849703fe082c0958025092e07fc02780fd002e006c9618185072225ba0c2c4c5099216a4187878b0da210fc115804d08f2))))) (q (q (q (ReplayFast.packedGroup 6 0x141e0802f061a073c6f3805b05b64e140b9818d015a15ac035881a80b7013c00b8053078a04640d38025000a0f04017830d077a0d8c6f3811b039e062c0fe856b0f8601ac02cc0ad1035014e0128017096a0e9402784cb00120274051805307860efc18683630112032408c8951012e05f402d8029012a05dc03586010e06017402c8873116a231445c88cb012210cc09a84810d1a1244158805f0c1216cc8e44097813a028c0648951004a014c0448017077e006c00284c5021a025c0368095236205dc0358ab320710326029809d1009025e262801700a60434012809d014602241df8363012e531405dc06b009322d4024937b1ad5025e262801700a60434012809d014602241df8363003607440ba82db0182195c6b88d6b07664dea044c017077e0f0c26284fd09f2074402f8173011e02540d389510052043400d9039076616748d884270ca100a600b83bf098a00a2029c09d0146009400b83a5009e006c07f8119034e254404480a109ae025c1dd832906660d8c04d80531bce02b408d882b1036207c41f881510721b840d88491056209043e29187234609e4334827304c22092056c015120a22849378cf90732341200ac07310be22e400a8cd080a702740278119002e00940d380a312a20224050809706520eec1b1809b06660c44264800523a602ac10081cb076a13dc16d80c10492143c0c4855d0bb2014c0219043268a041c0d6821500e6251204bc005098a00bc04b84fc8143069c0048005014200bc0bb806b02c6206c45c863100e631ea050c1a700120014050817700d6206c45c891f0c61028600b83bb06c60c441d28005002653144ae80ab0402072c1da81750a1e0b6c060824903121574029804303821be42ac4089813a013c08c81a70146254401280170036001426280a1011202b40bb802f077601a42998d6b0b2a46c4058c3b3207102b600280ad005e3342056c017098a0c441dd832906660d8c2998cf919e231ec682873f1a2d02ae00b800505aa0b5c0b987f102e9028e00b84b10ee9022604e804f0232069c4a88de7013a013c08c81a712a20284009817702ae009400b84b50036001405180ab081e527402f817305ba022405681bf070a195c822900d20360e6437540ad81460a1400d84c5015a14c42ce86550b3625ca056cd6b029a01f440e40ab850a001426280690a6635ac2d086192071028e0d38017000a10a440f83bb00fa01a46b540a1813a013c08c81a7004a005c258801b000a13140508163013e0eec0348533050e046c34089511ad6053403e8285103d02860128017298a027402781190236069c00b84b100361a044a88cd0813b005c258804f0036002400285490a9a0b0c04e811914d20d8c53c933d04e601a42338ba6813f211c40e8015113d027600d8017096215242a68025009e002400284c507760efc08c802f148213f40b1809d019e20443a0409d802e0efc01283bb009e04642a68005005e29040b184c509fa152400d84b1093e172c3a0405d834e131427e830d120a243c47f88a109ba00d699b803521ca0e648674035873e0e7485d402b861a1cdc6ee8c6f0b420e5c18c897a804b005c25a80250056009406480c7099212cc0278119018e032401284eb0236068c00d92c30142041c01a805d208602747118285042a33440ae88a8813b24541b988fa80bb0c3c00b895104da14a41e083bd122a241448586f306c60e742dd90be806b0c3c00b803512a209b41de83630dae08546f5403598f638dc6e38df702ba0854454402581920c3c027811b018e046400b84c9098a035c01285df006a068c05081fd00ba1e2c2cc8a670666254427e8157020e02747068df7042a0d4204ec30f013a3d642179064813b0d4437982151c45017618780170036001482189510aa20f0453183c5077a055c5048363270a15ac5b2805d0a5201343798fc280bb06341b1830f1c2206dc379404d831a14a42a28c71119d00d626485df002e17942a481a712a2009c2cc878b2085009e00b8099000a05bc9db4025802e12c400d84c9000a1314860868114ce29a42a68a7903464cf40e2821b077601a429981170cae1b2a00bc04f004a009c00b80d90d49005e04e9061013e132401a80250bba176c3c58017025a07fa00bc09f099200d401285dd0bb6005c22184470326512c121804d08f23f6c1099092808b08541098eae806b027c01284c9006a14840638024806b009412582bf00b9009e04f80250992009c01a91030bae176c15f82b8806b009c04f802511aa039c04f84c9008a0c3c0128017098a11242238034808b027c01388d518420092013c025009e009c22181ff023a45ea013c025004e037c26284c9002e009401391030b4e08b404f8251008a090c3c59046804f00940278027088e1a92013c09f09920c3c0128017098a009c0ff8449006b1db43c684ff0b4e00d2050c04f0036047408d8500813f027c012409d804a027404fc43d29650276012804f013a111c04f409d804a013c04e8449013d0276012804f099202742ed85d704960afc08c8226813b009402288990f16005c0278119013a009426484c50142273405187c10b4e26cc2c390468147273426484c50b5205aa050c04f02320094503809f824207fa04ec30f135e273c4c4895713d20c0c2dc855680ef022415a404580364b0a01aca3d0141) (q (ReplayFast.packedGroup 6 0xef400485690ac200640348363207d01460028017009a0f141de80090ad2158400c806906c615940bb83c1061a014a026c0090a6e009400b84b1074a013c00d8005098a15342a4849f0b6601340bb8a410e9e071426b809700de05cc16d805f0182093ca4e84f9078603fc028804300d2019c1da80fd0a1e016402e8555268a1f2440a8f011075017646e8017074a21a44d589df0ab6275a02cc999268a20a2028c017098a13e41e1949d06c6135c2d983a50036062423b86570766042c02c805126f61b3442e89991052266c0dc86fc80b3083c0cc404d801215242a682c3002e29a402640538a7622c445a889f0a964dec63883191b11013600b8025096a0384004854d004a005c2589377002e013402c83630776014a02cc04d002e002453a801b096215342a4849f05860014262805902c60eec29d931509f6017c0fe93850c5a063432883b3051616549bd829912c2248202cc04d002e014c1dd853b002e002453a801b096215342a4849f05860014262931509f6017c0fe93850c5a063432884ac80a7131427e853a809b005c0048a7500de15242a68537004a12d425883a5118a206c0e0804d0802020c36386cf0efa1f3c2ac850f00a60eec18680910d2a045445f405380323982026c81b118a005c2628163077622d41cd809f0032143c1d884768013005c258804f003600142628009009a014c27e83c307760d8c02c81a700ee4b1408f8225280e0b7403485330cae0ecc6b8937b1b520a2c0944059802e0024262804d00a613f41e18097002a2284937804919a1014e0048097002e06a402983c30145014e0128017096202ac31a404d8012025c04d8015002e006c002855107820f141de856b0ae200ac1b18b65120a01e42148cd110de00641648069119e055c0268286803300143354009802a005c0bb800907820f141de830d06c600ac482881f114223fc03c8019115600d2015c04f034e047c165400982ee00540128017096a12c4027801b00120014015805300d618c440d88b9118a069c03b92c500de047c45688cb044a501c15582e12692227c07288a9073609f442188b5046e0eec28e816301de338a029c177002a005c258801b0012001429d8631258a04a2024c02504222542015c01709621dd4015880512a100ae262801702ee00541e183bf06c601740458029021a02ea00ac017096213140ca8015150219bc3ba807901161d444a883bf011e00a4086802b00a605dc0244053802a005c0ca8079011e2a0425887750cde025c044402b802a005c0ca8079011e0f0c3378a8109621dd44a884c5091d00560ca8017002a321404680970056334404d8053050a02740e68058813b025c01280170962027405180ab0261028e00b84c5078a074408984f8813b005c26284fd078a058a02cc025002e12c41e183bb06c604c4055805880a700ac029409ba4e2005a015c195004a00ac8308950805714a40468195002e005464283c1077a0d8c0154097804a005c25a80e52206095451a408d832a005c00a8c85000a0ccc04b83c5077a298c2b5802f06c6055c1da80d100d2023429481b6812f00540c88017066606546428025096a12c400d84c509fa13e404b862f011219ec08a881108d9025e00a84c5002e0ccc27e815709f206440ca8c85004a12d4258801b000a00bc068808d12a214a46ee867b0d0204542f782d309de04247a9408d832a005c00a8c85004a39dc0838195002e00546428a33042602f40a94053832a005c00a8c851bcd00560ca801500e615340294073802e00141e083c514c600bc12a8a0880a700540128017096a001402983bb077e016e9a8802e80a70d8c00a8195004a005c830895100a60f1c188832b1bce40340b3901a80a70654012906112a2005c258813105a6006c26280950052043432b80b0802b005c04683bb07860654029807300b605dc01284b509620014262813120c20b544a880e500d6028440d80690a66227c00a8286811b0c340ca805300e6016c0bb80250b42418416f870280e705dc0128017096a12c41e083c502c64eb4072405b82ee009400b84b50a9a0f041e280e102c5014e0ca8017013633442a683c10119009600b804f000a009402983c1078a0c34017811900b615940bb8163013a025c05180ad1162206c45c807318ea0c5c63940ad8146005c02983c5004a00141e0802f009e04641de836300b615940bb8163013a025c6648561061a108c455897b104e25dc0398c788147005c02983c5004a0f04002802f00b615940bb813a813b016c02780530232151c39d4097802e014c1e2802507820014017805b0aca05dc0b18561077a0d8c186884b1142240c47f88570d5622ac1b7405b802e014c1de8363009e0f1408c8025000a0f04017830d034e016c04b81630136241445086fb0ad615c433582c8813714a4637409780b6013c00b8053078a04641de836307820c340d3809b01460094002802f03a605cc124824f018209b40fa81d91ba6259202dc04f002e014c1e28119077a0d8c1e0830d034e026c0518025000a00bc262801b0992016c034809714ca074c0bb81730492093c2b582db018235ac32b8d7100a216a44a0870d00fa323a04bc04f002e014c1e28119034e0ef41b18025000a0f04017830d02c631ec67c8d05015a0e64415405b809e005c02983c50232069c1de8363004a) (ReplayFast.packedGroup 6 0x40e26b803901fe1b541ec916f229e43840f386411fdd015e01c80ff0daa040c3608057204a162c13f81252051015e01c837b0b26015a13fc61d0b1645c213cc11505e6190497883ef276250dc1f6941684e7070480042718c824002136ccd51bae334a086ccc51abe057408681150e0a48c47fd426982ba500418c86b684c3191412fcfe52056375c814425b9fca40ac0aa902684a7057c0e042459bb21a746f442439f7a1cbc6f58dd91bae37a2048c215012106666628ffd0332376a120cb0f046908f601c803d1a3d08de0f480ac846b08c49f48ff2837f06fc0a34011802200320ccc15d03324b5a118cb0f200d08ae13e87cc844b4b8c33a421f863250044f6875c837b06f4a00421b818638ca10cd2b51fa908462af8530841f07a40c4420984123b6204fc0e722c2027c187420b86e2477a104cedf01463b72080cfb30c92134c13886db051e14c429a85a90aa21d4c2f0810084030c5c8f582eb068e1ec20fdc03f0d7107d601f91ea83e30c4401241dba3aa03920eac157013107462858706839b025c38241c1a22619b43bb8150837f459c07e41bda23a03920dcc097224906de0f3804c836b07a41eb91e88367057402f41ad807e0d2a0d4d12f01dd066604b87108327038c3ad418f85d2349a0c6c2e909a90626174940c830b0ba42d5417385d216d2002c005108905b60028aa482d70ba41f84163800a12920a7c2e92469053617491d682870ba438f413f85d22bf209dc2e9027d04de174872c826b0ba42884133800a3972098c2e9156904b6174922082570ba4685412985d2449a092c2e92649048e00281da822f00143564115800a4662089c2e926ad0436174935482130ba434d410785d21a5a081c2e90d3d03fe174917881fb0ba43db40fb85d24522077c2e90e35039e17484be81cb0ba43d740e385d246da070c2e92259037e0028c2c801b001400640db85d22e72066c2e922a5032600284cc81830c5c1f987530f564a448fd40bf83c2042a024c203009102f621a81fa8177055c8ab40b187f249fa056c2e924d102363ed808c81574e941f68aad16cd0276174850d0139028e1ec808a81434e9404fc3ed16cd02761fc8288813705f404cc0eb02860b6204bc2e90d4d02468868153032a055c98f86df0cb617842df408f87ae022a046c5c10091022e34284071ba20d5c5c140898afe19d47d983d304ba387a042c3110d51020e00285e280ef00141788c1c80a70574029407385d21edc38d86e522ce1e8c1e987d5029101ae17487b70dca459c1e9814903c2107202fc3d703d24f440f8405d87fa087405f870f254d01662f0804880a70ba4358402b800a00aa028c2e926425022027c2e902ba16aa026c2e91845012688e9113060e47940a9403585d21bb2015c4d1154900a600282f31859009e00284cf17ba160432485ef262e3ecc08584ff0ada2b14147824f0bb219c40fe402584fe1b8c2f0880a80370ba42fe4019800a18da00bc005169d0056221843f005d00262fa833509f100160048017002a0eec00283bf005e009425a9350802b0024012801700360014015801500520f1c01383330a1e00d41c6801900d20ecc32b82db02ea4f64a6240358052009c287802b002a15342a482c30036001453c933d0cae01a41d94029805600542a685490586002410c8016804f00ac00a854d0a920b0c0048025002e12c400d84c9098a0f1c19580270386006423b929f00be00a48c490c080530024012801704961d3ca6240278056009c00284c500d214cc6b440158056009c0048017003600142628015034e023c1608225280e0b7403485330cae15ea00ac04f0056009c0048013002a009400b84b5074a243c014881f00f2121404286cf0f9e00d402480a10ab2038c28782e1003100d6015801512060d8c0138005098a01a4299804c80530054482802b121e013c1b180270012005c26283c3012a023c014810d061a35ac6b485530069013e0158363004e002400a8017098a0ccc1e38095011e00a40868d69034e40fc481402b86c6009c0048015002e00141e28a6300e615942b5802b076a240c034804da07e35a2013c015002e010c0278027009a0f142b2856b0056063409940278012005c0278333004e026c26b8013004a12d425883a5077a0efca4e805100de01e411285370a92045402c8401104e20ac029883080b3002400b833309ae004c1d2898513562724029c5970cce2a82028c017077a0024027802700a2002400b804f066600141df802f077a009c26b8043002a009425a890f00a60a9416981891df623dc10f8049002a207c09b8485002e12c41d29187046611d447d4053802e00942588130809f0024012801709620014039804d07760efc017803104aa05d416b81c50c69013602980430012005400b84c5009a240c23b804f0132023c028404f80860634027801b0b2a46c44ce80fb01fa185a029c043004a005c25884c506d2014c014818d0a5e11dc14f807903120b5c0984053898a0da4299804d06c64dea028c1a705ce068a026c0430012009400b84b10036143c0c683b30cae46c41698595011e04c2004c017009a0ef41b1805100a64dfc00b804d077a00242b281770a7622d2029c005002e01341e283bd001215a42b0801900d215940bb83c1099213140298829116a296c4bc405380a2001400b804d078a))) (q (ReplayFast.packedGroup 6 0x5b4802839f120d097e2c0811482cf0e6401f808b01c6059c8f0877305ea18fa048cd5f1ac6097c6b380911ac20bc40af803f03121ae40f485071ada05942bf80c884bf359401f8bbf178218341498d6123c2059c30a808b07ea0c4c2c7825e8527038c3ad878f00ee4a0c6b64279a01e19d4805425f981210ac071877307324784189835b090e0f24238845d1816460a12dcfe504a708940518fde844b015c7f1420f840619b4a2441d989c61d0a0aac397257104c602b8dde81ef079c09a40f384f2407a048c15f07320c5c02588e1176501d60798de10122089402b80f3202a51dc07b81092046094c03a40f7a02a51dc8f083ed01fe44d47f280750cda463423e8203248a40a203ac1090d8a0e64813819b00e90246112805701e64054a3b8109222602448118fe5052640aa048d4770732025c07b8fe520563fdc0488717204903de084911304b5026e0ab809a81e7089402b80f31bbe0104084813101ee05541f7850b0a0e38bc1298e2682ab0104978878f02122adc1f783d30a1619d40aa81c102be0ad470141559c5237dc1078e3481ef010407f86ef1f7a1c4422b80b11c5a057c8aa81891bf6076407b41319bbe0104978878f02620554122850b0a0e1ffc71783ed1c0a19b41bc847d1c61091602083ee82ab16040208fbd0e5e4bc43ec878f156e0f4c33a82451bb504c66ef804108ae02c46f5412d87f202c45d19255071204b4229844f075210ac92440f3844a00f456e921501fe0424382872f0ec61dcc37782bd026247841cc830502ce115c95d80f304be0fb41fa837706b6101c1e982f52002055414a81c102be42a214ac3af007a0a94627858e82ab19d40aa8295038246340af8203248a42b214ad0ab273a42ca0aad05704a6414a098c05702aa00f4084813120360a540e041558c1a302480f81551fc50af602b8225007a03fc37792150ee61d8c15e91e107320c140b38457257603cc12f83f506ee0d6c20382f5075e0da48008bfd1ffa3fec2c7855f099e010c23b85d080932d042ec83ed009102463ef871101210af615e8add0c1a30247f19019094e406c0aa901f057e40749768ff4857f19b42bf85ef1e1a17620aacadd0fbe1cbc388803d07f202c42298154857b48543c78add0fae1cbc07482ab9fc60ae480e82ab0b021a747fa42b9811215fc7d98649203e097490f810a84bf115c73f422580ae0894a3b825f00ae4054136c6152049097e02b822528ee097c8038fe52046057c0c481e90aee40a212fd477099e401c17882438c8a190412f422580ae08941218ddf00ae4e4c311424380ae0894121826d1bba376c6f18dd90aee37a41bc83d703d249e215ac3791c5509b602b82251bbd090e6ef8ddd05e21914267864101d21d1c1214225844a09b402b82b5007a185401e902f031a3fa215ac03d202e06347f1426d80ae09b415a803d01c61dcc17882b906a601dc7ef82bb9ffe06440f480ad19890ae601e80ff22ba3fec1bc864520750ad602b803d056303fc8ae8107225e3fd403b9283203909b6802803d01c61dcc80583531fe5089602b822504da0ac4159c58b156d0ac601e8fbd0e0a405c7f1943903d215dc80e426da00a00f407f915d156e0f4c33a900f06f23fca112c225099e0bc43208645007a03fc8ae8fbd0e5e1c4415887ff07da4e94159826d02ba4ab48008379208d0ace7f683791fbd0ac601e8fbd0e5e0aae7f1901f1bae4072112c03d01c61dcc07f915d020e44bc7de8705200a4aec7f9900d044a0de42af8157201e051c0be8732844b3fcc806837901d6403c1888224854b0dd4071877325763ef4382908b1d1243fa14ac15f202d097e04b872f04bd0a4e0af92ac826304c480b420f82be083a147c3cb0d7e2f8a0aac21502aa4ab48a592990b860564255428d8b164092117c50b23d5015e02b822f1e45058603e831b02c230fc0834057a6f208bc02b8ede8517057461b4289823239ac10983fb169508be9bc822f27c1098661f875c845f015c9f48f1c83333f548b083f905f1029e18c86f080c30f4c33a921a80af08bc02b826108c206641208ff705120bcc0748123014e018406c83111eb61bc40ab93a885130a4c6654261845e066402b824104c215cc142c18d204509861798573012e0424388872f223a1aec6f082610c82030c7fb82690032332a117cfe50333090402b828503320c04179828b045e05dc19d84e904fe0a347fc8cc52002079c18d828914f60614a1b808301f10a36274828f199a079c1ec937c845f0bcc074800f010e048c0008ff902be0c540c29001051250dc1c3822e85170bcc145827f051a331480081e702ba190406f8c01099e3ffc101804f1ff6171ca0a428d85e60a4c66a864101be133c66992ed199d0a2e179800f024612640008641200209fe0f3942683330a1402b8241051a0a2c6ed8cc5007a09fc0ae810904e60662145c28b05270574147c3190de24ea2145c28b18dd0a36007828d05e609fc24c8270851b003c000813285170f6490a949085132c240814287967e1d4a142d3e91fbd09fe3239215282509e60f38125842a053a081c9f306c5015e02b8d6500ae4fa46af40578206015c7fb4103848200e408181251ff206347ef412580724bc432382f32002160413c410380724bc432382f319be040c01c80ff0daa4bc43ad83d905fa453c18b81e71fcd) (q (ReplayFast.packedGroup 6 0x9c0af825300ae037673790050b0610bc80f40b1972e03fa02cc00f010e4fea024cb3f021100ae1fc8218804f000c02b90168007015c03a8027026e04fc015804900b2082409480a50186000c7fb8e711aca079c0798213010e4b54076815701e23d6c9fd812b01ba177412884152051016602c8ff681131c940ce4049805604fc09b80270186002c02b80010092082405280891cd501260208457016209c2015c027027e03a401380570056082405280c3001600043208e6b009204c4800402b80ae009c09b813f005603a680380c51fed01267f98191198900ae02080e30f1e0124074802a8093115c0008049028904fe09f8fe482ab0104a27413f824a009a09bc13700ae405209bc057068a009a098c15d00b9022609b830880ef0d541a78c1e804f01dc01380891fee03ce02b80f3199640540f3821f0f060d2405640f380ae332c0ae901503ce4d2c2f587050e021d643da900720560bc42c08115204a141c5d7859f28a902267f2802780ee009c03a8131011233140ae8c0104260212044c1311fbd01de0798075004e01dc0aa80e90c1a30247fb8fdf17fa022409f8355051102267fb92f10f1e179c0444155804e03cc03b812900ea03a43068c09026235946058fe503ce03b4078813f83ce03bc07d804d228a44d410682052696052c0ee8159045503c62838355204a162c07883110a2503b67f281e701da162c1364131814603ca094c1291fca3fdc01d81e7039a04fa094c03b00ea4bc43c785e7012202267fd858b1866021608c8e6a80ef03cc0428077011102160798129010904b66c18d2928063632042c0a3010904a604881911fe503ce01380e900ae183404d40f1932e1aa406881571b3d03b609485151ba1026e6048ff501e63f8a048c03b06e211fa044cd65000a401a042cd5f000a3fca03bcff700760dc48ef9006804f009c7fb80570412009c80a8059808209b402084cf1fca01dc035855f03d2016481440779e0647aa035c0e30eb604a404d818880b319d432483d325fe14ba013c09100ae0824013804108ae01649788ab706d602c42f383ed00d601dc1e9808507b63ffa042c6750c7a42c203bc04125e21d6c3b9876308ae0fbca4992a880d70104978877302aa028c7fe4059804e024402b820900b200ae020802b00d60aec7f9406b88ae01ac18783ed06d501ae80784e103d20f5c60a84cf0abe2bc41b486908057115c2bf84d100563fcc035855f0cea1924098406b9fe6115c020913d20150166024805901da3fca02cc04100b208bc66882372081016622b80590a1648dc0c8900e80b340348208005182a0dc46b540498afe16140158ff308ae4034285876b22be0f4c13c402780ae3fd402c80770122015c013806b0afe33240ae83191ed6407c33685ef08fa17641f682031ce5009e02c809100ae082403b8075004e407408992ed25e23ef480c878f0fb21cbc155402780de009c80c80490072358c0f3808501e241ac2bf92992216083c80f408583ba478c3978727226a1d648a280fb0292145c0ab808505f5012660280b309a215fc084812d203e19b42f7804880b301dc048805701123fd402c806ba03a33240f4815d24c901662688027199243dc0ae831900b201ac80f408980ae3fd40488057041201dc03a81b30112044e01c8d63203a003c04383d7022603c40cd8c14822707a489f91e30e5e05f43ac8b8700d1022602b820900ea024403b81b300720fdc2bf808904ba03c47d990f728d502262688e6f2036358c7b48027203243dc0898059226a407c0ee85ef03c21052013c0890cea0ae480f83d30e5e312401341b3a5e23ef48f5878f0fb21cbc15590f680ef024402b82251fea401403b901d03663322112c0570412090c6b1803900ae0892121c00520090896158900483370da45864145828a3ffa0c0c1e115cd04c61e9928b0a5d024602b8209044a3f7c22b8041155a49ca03ac13100ae01d41048091014a06046fa8e131b72079c7438134830302440008ddb0263060402b8131202a00fc1428fe48307405ca1f8e6e8303015c0488131030200fc80a41818186002c121413180ae02440008131007e3fd2098c05700ea082404881250002029407b8e6a824b00047ef410d81ee3a5202cc3f9042a039402c81da812304340488ddb01463782086c1310123015c12d810d1fea00fc048818d1ff1024602b825b012204347fa82a70e5e00fc0f381252002038c8858135040639ac0c18ff3030247820c1c581000a05b439e86930981043602b80750122096c086803f00861834153872f03ce038c0948189029e07742f38159041a09f40c1871d04d504363068c0301e7301480a81e707b20434382872f2696052c0ad815901e504363ac916105fe0bf41e6819b079d03ce88581dd041a08aa048c25b01e600fc0c682a70e0a079c02b8075021a3fe409f8090821b096c02b80750122096c0f380f3007e0a9c382813f01c61d8c39781252216080c0868ff30fe606062f383ed20023fec2c092dd231a04542f781a70b4203e447c410d83ce04d409282f1200239ac2c0932b0662043209fc371029637440c083d9051903ce12d805700ea079c048813f01e61c14a1c90168337121c2398425075e1e5a079cff5006e038c3ad813f0e0a135c0f3814b029205f40c0815720323b2404c80f32036069c2c086410336) (ReplayFast.packedGroup 6 0x12478e8f1b1c820fec0788f21097a3c1a024cf23017e0122078c7e71e3902fe0518f1c809301247908f1b003234e405f8ebf0072287406180571e0d02fe0248f211e363c7400983d901e23c1c02b80c31e423c741ec80bf1e4a00a4795812b03d6337c35786d901664baa078cf2d07f20f343c3911d01e20422024cf291e4601247208f1d280a326a024cf1d193601241cb8fc12801012678e8c9b1e463c84179810d1d7e003402481171a71012679082f319360c6401c924324aa1d6c1fc8f07187a3cb40248f2b01be28da08bcf1d06320f645848f1d1e4e140c09f410d9e42326c78e8f0700ae030c0de839f021304646df40f1873e4aca06ec31707b248e2062c5051e4d030e79785091e5102fe78e831701770f6409f40ab89b20d8a002c0a101460012029c50d19ad0016055800300a642dc2868343000a013c679405381560d0c0028215000604f40298cc4815702840518f8881433c8c05080ab1f1d02b601d91ea81570d0c0028ccb01563a1c0f3943b01e102ae0f380ac81433c8c1a18209000a01041a18f8f199608dc001815d205211bc816817b28ea038c07f845b04ca1fe489a8621151e452c347863b02ee02fc815401b8142006c7f140919fbe00047f2401b8142006c09280aa8037028405d80c501860244062803b1e62000c00d905a818b030c17881231ae634ec00181891b01030e82882f1024606a46ba40bb81423e1a055cfe50143001479080050142405405582010176407c80b947d274a084c2098e6e8177057c31c40ab800a3fd2050cf8d000b028405180048143001417880c5024635940e39176800b0374061800503c6028408480bb0b660c04055810d0076361c6c7812d274a11540f3821307da48241e8410d8322160c086410981760bc408b812302123d2c72293a504260fb490693531e9d04261788123022e0cbc09a8ff906624ff4084413585e2045c0c8810c81770cbc1788f4921464e9419881e708263a4c09a803f007638040ee8d848143037409e80a1036902ae7a8819d01563d2a050c0c303c6037400282f1022e086c0508f4903b606da050c0fb226a02847a590af03ce4a62050c0fb22ba4e9419880a107da42dc05d8e9e83c70374002813d1e3a057c0c240dd80e60012061c0dd1db100167c480c5000a0bc40f181231f1e06e46a582f10c8203dc0618f9a83c73e2406282f10246078c7c78d4b1f220dc41ec93a507da297a0f1c2f1018a048c7c781e30372352c7cd83710975078e7c782f1018a048c7cc8d4b06e20f646e682ff1f261d5c3dc85771c3a3e5a0eed3fd024506261ec923c818711541b8818925022e62002c0c3000a3e240dc92cb035205920dac1b30d7105b608c830f024230e206ec1dd1fc607bc0f181dd01ba07947fa816d000640841328459036a40742be901f04030854a3e40dd83de07740f181e51fea000c10081e503ba078c7fa81df06024074268901702be0372100c3d703d24db481041ef83ba3c820f2c1dd1f19078e80a81dd8b92188c0e3c1c728e9076ea2e88d31cbd07662838f92838f071c0e6c0271e21071e0018f8e836306c425541b98076352a0d9c03b1abd06a601d820a817703f48be821d254e02ec0ed419d9a7a00ec7a3419b85ca127c371414583ce0512083c107202d044e0898f20831b1e6c80e418986e244c41ac4183806e34c20b5c5091bd905860f3868e82b344d407d4155807a377a0a2c1eb1e2d04fe0d482fc811306c4154827b0476022209ec50d200504de285850d208904c6286904a825303f48b392d2822714347974109807e376a083c50d206d04062868ff081ef14347cd40f5806e0582079c2dd038d03a60e28626817b0dc40b540b3847202f203ac0571e4101ce0018f1c804f3c8c001c00300ae009c80a805700ea009c03980b301d20824078c1191ce103a6020818c816750fc03940af9abe048c6624003804e000c81140739fca009e03980af004e000ca1f80e8815f0494013409b8e221ef420f40738136009c03a806f015e03c40af80f3008202cc03940f38186002c2178641290103c6013800301d300047fc40af80ea000c013809b01d201bc306815f02aa025c07f81890e0a1c4471086ef03de051c95f8153289e06bc1568457156e0674057872304ce03d2074c00120a503060f381b88137015c1a2802680e7057c0c4809703c6079438287110f7a38840a392bf02a606bc106819d0e420762013c0730136057c0138253030a10bc9a5850b20021bfc0e08ffc8137000c7fc80738146009e129800300ae026c01382530006015c7378ff5202e358c0af80e901e2401418b807302ee332419d88b3001a2cfc69a407380ae000c80b815f04a601d40789005062e3dac80f8581023238cc104811300e603cc80c90f70382030437f871881e7040415b8fb281e3001466480ed83ce0f649e040e982be358c60280b301d240149788a1d020e4f9414040e9800a04f4664402784a6009c074803b01ed03a6013803b04a603a4978810901da057c1008e491eea09cc7fe40ed804e000c0488ff881d3094c01380e902be03b47358ff30b0610bc80040ed84a6009c074815f06e22562074c00301463fe2013c2530006015c013809b8172060a013c0e9004e057c12980570c1a3fd418b8f6b203e03b401c809a81db1ae495181091be607042a0901a81d3)))) (q (q (ReplayFast.packedGroup 6 0x98494640c58686086c7c3800900ea057400f8125018a35746ec807d1fbe51c418c8bc303d9031600f81251f0e00240ae8b0f00260e1c16c817706762ee41f480f914f606ec549409ba85a3e3203dc1011e36000c7c3405381ee3e3200fc0dd161e007c0298f8a803f007c10f801f01ba015c7c4401f8012026c06e82f30632040c1b18369014e0bec38887530d76007c02b86451f2e4d647c7401f801204f4062815d02a2007c0ca807b00f1040e08180dd041e04ae02b8f868207002418c809b01ba0bcc0818591027a03140ae8f6b025602040f8410380120c6417980570c8a4de47cb8ecd1f1e0bdc102409b81ba026c0818057022f2c3c7c5410381ba2c3c0bc409b820608bc10f813d00120c6c08b80dd014e026a09ecf9b0a0a3e4a081c0dd00ae3e4406e80571f12037402b8f930a063e547c78367020611341428f9881bb03740ec80dd1f19041e18c820123b103765b2800304550266151814501b9012e07c800f025a00b403a8c310006375450c4039937610044174009827a002412d813d001200ae001805700563c82011c31702be44e4378916722fa1ef4a1c8147257e054c27184e50466012c14181af055a0eac0114009838204f40048ccb28ea51e479185910072026409290291fca0534083914d204505367f28f23205207a48168e71014a0f841f480f91dbe05ec1328b26813351d4a3c8591205605347918fe503ce10bc10a920f2216055c0be872f0eb202620a6c2311e46408c0af913922ce01ae9a58fe4807351d4791902d0b220534815803920460e0c7f24039a8ea16448169479029a3c8c00c8d651fca079c035803903363b7a0a6cf23024a40a4a2a81f31fca05349ad4107824a40a47918fe50972084c0f491ff0e5e4b540be875903a9002600493e90381014ea4682888013070409e80530012006ca4340098226028c81081e302620f64004810726fa079c080400987b204dc5b284cf0abe00241128157039a06342768181262d089609b8b650abe133c36f84fd262a178418882ed0319078e1fc8b65026e0f646288025020d0706121813d043e400c11d81bd961e3fcc7fb8f1d05e606f47ff9455038240040e6815702be3fe426780c90dbe171437141cd83e618ac94786132729070678e8281004a3fe20decb0f1fe63c741798017200209fc7ef41b1a062142481b413d819a036e7c493e91f1d03367c68f8f01ee141c7c98f890113022c039c3d307ae19d47cb40618056009c7978f2308aa03ec8ae92731e3900ae013806100063c8c0248bdb181214dc03a806f0c1a0d0c07280fb22ba00ac79681c100e6080c109918d1c820fb43ff8119041101ce072911301b601cc026402b81f644d40729113042a00ac1fc80cd255a4a6488684510362078a039c08922190186001860d0512018418783ed1e4e0d0c0de92a11e3901860018343037a15dc0e6402780c2009c09e406180c201cc09e4061827a08940018061011508960018224827b04f428680a320590a061ed828085133c7c0019012850b0fe4a088e64850307cc5f2930681bb3e747d18fab01ba3e9213ec2dd03964f5213dc279023e069213cc2e1038a0162050c0a11f89063e0c783491a8109ce0bb833b116500961fc949524721e1c18887db00490486237812108cd082e0729113221a0654895413f88aa09ca095c0df0c8a082a059cdf51be204446f7405197a20f64827403583d60f84077812b006a04fc02886d3062e02cc05a427388b23b72138c087023e4f52136cff705663b62135c23b000251e20c1c1831cd5099e7fc80a3204506ce0d98ff484a728fc1294029805240a212ed00f00524022129c40f06c5066e1b384630335090e09e8ff4847f0e641ce909a845f40bc28290368437472c7f041f1a092141481d41b98caa14c20cccd5f006e376a0c1c0011ce103d67fc8ddb1abe03d4662403d807a086a0b3c1b91f1900f601e818282ab01040aa409f847e1da203acdbf1e463c1c03a8f1f161e059c04f85770456066204fcb0f1e422c3c089809f1e5d059e0b380571e42073678e921b0115059e0b381130333090c35c416784c601d67918f0702ce01d40e68f21033208bc58480491d8e038c0f88f2c845f06645848ec71e5a038c3b1822e833303140cc8f2c839b073478d82530b0a058c09280c51e3a0b8c6cb41cd84ba0734783826702cf059c78e426780ea09767918f1b286a094e12181131439090e01f8f20847b383c38886e305ca17140ca92970dbd08ee7fe8509200507c63b187e103e108e65e68e6e826304c480f405380a63322117cf1d1e463994792422b844a3c82062c0c51e5d08962838f26843f3fec282900282d705ac6f3421b847a36f210cd01f002e4072107cff10a0a3fa20f8c3f903e24a32105d04b0a0a40f2008c2f3002108160c98c3c84030d1c42441a983523faa0f7d04b0a12410a0f2d0490a12410208bd137022d078e2e187db01c9077601d8d5c80b712d41dd805a8183518402080c0837b3f940509014836b2f8c804410182023f8a0d4c5091fe104de09b9472833b3f9405093a2826b06247f9412d810e003c016412585e6005a091c3fb01f6457417c4117a74240e2086c5371e36043458781171e423c741ec93d11c41045e0508f60821b012478f410981c6191a078c03901c5012602480bf8c0a3c72024cf291e46) (q (ReplayFast.packedGroup 6 0xfc7298003019900fe11682f1083600dc01f80d320d23d741098003129a016404481e7123100fe00482f321c642048528f73042647ac105803f1c4900de00482f10092106c1168037008a01e406680dd2102084c10540dd85e24044069c3fb129a084c7f740cd85e63af474e8eb503123aba03cc049006e08b4178841b05e6016c03c80c51d563a440c48ea0818b0bcc1fc894d042a3a0c04e8e8e80f30024022804911a6082a02dc2f1043a25341ff83fd200d01160248037045a0bc420d8075008a253400482f105e6016402d8e7107f21ae4750803f1b6d016e00482f105e60ffc1fe90b903f6382202cc00905e6016402d8e2521c607d4852405b80120bc417983fb213a38440fa90be80b30bc41798ea91b763af475a81ad1d5d011617882f300b2016c10a80450426076c7548dbb173e3af202dc2f105e6016c10e8db511a63a0c74081ab1d1d016e17882f3210241a484a8dfb035a41da02cc2f105e6293c02c80450426076c7548dbb035a3af202cc2f114de3a3201bc01f00b244ac0ca803680b3007c08f801f00b2021c007929f00f2070c0c5817f00b60bcc1c5817e80b3003ca11810f00b209c48a081fc8093012489589ff0187131c17885a4816351544948991138626ec28c9420815700241328a1d2059027e04f80aa80930124055c00f0582068c04981c527f501260ca80370092027e13d800b05e6003c0cf81a1024207f408793ff2845012626382f10006027c024866d0342089c1be409f85e23c7a020c2f3041211bc0bd896d22ea3b1201bc2f30412027c01580370082029c09d8e70814f05ec179846f08ae25b40409460813f0bc417990f1006e3f9473480b11fc1025e49888c3028223b2047c00904890236125824902590226128824f025902060048bea80fb0fe4046407b80121c1a03bc00917a101ce8a28071801203ba02fc00901cd017600480e0804700241f0813880430024311401f800601d2008c6b9001300440048021003e03dc7c585771f1e3e5c7c4808f0011004600480230021015609f9020807b099481040379cde3f8c7fa81df202900460108f88801300847c68021161e0d9c2268f891f1e008400880091caa3a9c7c54021804200dc01e811300a700ac78d403d8012098c78e94051e4500de0088e408043004401e8003004200240ae801f1ce239f401b8e7909a6058c73d842f1cd100f601e800900420d0c10d8fe5280a3f7a01ed43d001100de1ed81cc8043000ca3a80210486028c810402180060084a4382f128ea00240ae8011003e143411c805d01a64fbc10c4021800651d4004801104725014121401d87a619d46ea4011803a00847c68011003a008476e8ff500123c840019021006e507ca4240379e42000c8108c070e4e05847f14023804601dc004402785123e2a011c1070011008600e8011003e0084051801d038d00861368242803b008c7c4801d00420374011c363003a0c7400e8021003e00440118bf506cd008e00f8387002200f41b4800923b22c3c0c981b50011008600e823b00220024135813306c60da46a880c302ba0084a418bc9232a11aa010c00906320a1c17d401d80ae007c7c78f8900e64d92008c00900260074010801f25b602940084021804e00740048021040e008c0ab816902ba3e4400f84cf0abe03ac27d84450155008e011817d0012009c0a38705003a2c3c08c80371bba029c6ed4037804605f40048027028e1c1400e8b0f006e3e2c0538f88806f008c0be8027028e008400e801f00a600dc98c4053803a008c0be80270012051c37f91130e0a1b0c35d911d161e014c1b480551ac209a46af4053803a0084011817d004e051c1b28037889a2c3c00f80c50e0a458437f91130d764474004826924e6401a010c119004e0024011817d02d6354492b86ff223a1aec8898021290609a411d402180123544013815d004605f492b86ff0d7600dc101801d014a007c12981b1004203440678409044100860048021063e08ea01bc28b0011009e08c8074803b007401b807a803b03340018101019a00240ae802302fa495c37f91130d76447461b82030e0a000c05282150262025c00e811927190076004815d02a2000c038801d01a21cf4a4382690485008e004807d0046007c01b808900a6090c013815d28ea0204a4382f100be10bc10c4081801205740138243026e007c009830106323dac0988081031a086404f82730abe0b648e69316813f04c4121800906320c040ae8137003e004c0c6821904e60b6420e836903c21e0a044c07d0056008c7c48f8d1f1e00ac044801e806f044c0158f068047008c01b9379018500de9bc807d1812008c01b80090476520c129947901da06c201bc00905e64de46a8823b02ba029c18c94790e0a1c443de8f6b26ca495c963815302a207bc1eb83d5035e08340f2809f01be139c0d8402380fa046403a800901b62c3c29b8c09003e143c009836306d20e1c01b810309ae008c07a4103961e00dc179801f02063fdc7fc8199022a08f40849000820700240ae801f014e0c6438882fb02a21d4c0ca911d0d760b941348de2806f00240ae8ddd1fe635841478143006e085411b825d202101f603d812b00fa06a206ec01f018b06f4801407d80f6046403a8f87018a00240ae801f1bb23fbc03e8b091ab901f61a1821b001201f47ef83191fca) (ReplayFast.packedGroup 6 0xbcc1dd846907ca1aa413b80e90b5d008603282c50042019403e806700f2012400781a30a9a00ac04a8a608043019403e806700f205d4124802080570124032807d00ce01e400781a3012e12bc28080d900ea002c17880330ce6183c192802a80f30124179800f00f215342b193cb0ad20e2a03cc08f038a036403c406780fa0124261800f00ce024c0b785670ade00c42a6844506661a94079406780ca0124033854d0586068a033c07d00ca01242a3856500ce036404bcb9303fd019e02480650a8e01f400a800b05e20b145c98c2b00ce008406781fd23664d3c087843b0156375407c8a1880cf0194961807d058a01d4114824d048e2e54033802a805f00bc27a802c811f003c16181a30126427a03ed06100cb0124031c7390a9d00e617883e50156375407c89290072135c04c405593b2518485e840d268a09bc7d090f109b501460188255005d012e76780368093005417882f300aa37240d380490136012c483805103a23e5202ac00f22560b040d280f3023209e2028c6831f8d012e0258fb7073a3efa025c39f07323f1a024c1a705e20bcc6e48fad0b4208fc483403f85e611bc7678096807b079c7d04023807e0bc46ea80f907d224a40318145210e0a8c7ce80231f5100de6ea83e9136d00ae0078033098600ac1f4843f082900ae007802d012a005426384c30b5a37540258929117a0504473402181ae0b8416a801500160bc400780cf2982126c21d843722b644540b8824f1baa02644944015802a0bcc7f18fdf1fca3c6c00181891fe100560158015006e0bcc0908119041205ec01080a7007a01544b64021806e005408c82f304120084047901480430bc4803401f801604b44cb81272222033c033835c802b005400f80210012012407382a71bf6002417880b28093002403a80490012039c1538dea8043002417980e50042407c17884c305e60854802807d2029008600482f105e641dc82e805120d9007e00a8037001e019400f802101ae02a2055c4c7098602c4163402185e2515c3e5401f80ca00dc178800b098e130c007801f01ae033c3e58033049a091c21f8020803f00dc00a800b003e033c054c0d90b320f94054401f803e08a2054c0a903ee02c407c40a9898e130c0104065806e005400584c709860194033817505ae0b7411481f7019e03642cc83e50041019e00580d70492033a032c01505e2019416a82e1049e095c24d934f222a019a032c015098e130c0ba8af705ba07dc9eb80218b5a019a00ac015006e007e00482f301fa038c0aa811b0411005600f8037098e130c00780150042019403181fd00ce17bc08580890c9e4482033c00900ea0bc417983e928aa24a415181e726c228841f740658042005400f84c305e6003c05481fd052e0a6414d806d00ca03e404a806707d502a601b800b098e003c11180d700b6093c06783e722b5018e11180d700c50226179810b09da193c150939a80cf4f5c1f2838b08fa12bc108868080c7016c9ee4021802a00dc00780630042019c06b81fd02ea043c0368369001201d407e80ef22ce44bc044815f10ea05249a593031fbd02261798267202d019e0048037002a02e400582f1001e004c04480cf08161f2c0ab817500b6093c01f83e900ce02a40559455094624a44df8863055a065c1418b6881570024094807481530fa4a2a8948811300dc0318021002a01d40078203044607f40ba810f006601b418883690082002417882f31fc237643af8fe2808300240db4021811202a410182f30412055400f80210156010496c402185e600847f140b1898e130c2d6829b0b4d02a62638c250bbd022600482f30412055400f82f107da0394073911d00825184055840d24823f9a031c03700c602240548411025d02a600584c7015243a4257849d0d4102a626380d90a721a8422f85da811305f400a801f00160bcc03381fd053a0a4442784670209019e01b84c705e2003c11180d700b6176c20587cb02ae00240df807480c7005401b84c705e2003c03181fd0446035c02d85db081600fc3e54063806e007c00584c709860a5c14f8187224216bc38483e4802b007c26384c3001e0b74170809300c6005494f81cb006207dc3308c1a802b018c04982e105ba0224007801500ce05bc0548030802b131c261800f002a17c41634067801e024c034806500c60b8416e801f006e131c17884c30cb200c413e81f707ca16bc8d8811d2405018e04982dd0112007c01b84c709860bcc0078063039605bc0e980690caa14c41c584b1096a0eec585854d00ce00ba031c09305c2022400f8037098e003c016803101b202a40e7806309620ccc2a6860b00cf1a042ec80cb0bad018e16e800f0112024c0188037005a036405482e1253e073c0fc82f300c60e2c0334063803e194c1f4807500c602c2054c2f105e6075c03483c10cb215b41c54089803e00dc17884c305e6003c0d182dd0126070c0e281c9005a00c403480d90cb20eec98a81b9071501e6178800f0126070c018865900d100fe17093d7222900de01b803f00b2131c17885a5001e00dc01f805b00b2131c054405b85e2095c12c85f90bee1f2a02cc4c705e2011404685db07ce105c31285ce808b095c12c812c807f0bc420d822d007e016c01f822d1ce20024178841b008a3a047238049842a06da022c3f9018a253400194a4807f))) (q (ReplayFast.packedGroup 6 0xe001819d004d000e7f280051fee000c00e8035005240aa001cff70056000600080050012007c36c8071001a000c1ec802300620c441f680132656009c0458c07002e01040f38203016a034400740179fc6005c6614013800a00bc8ae927307b200fc2398023075e00c42438425003e1b646048bd51cd21e7c02581e70dce01340ad80d501690036000800907b2019c005d301004d0026005801f22ce00140ae806a8007000c8158009001700346654009800a007c8be815d255a3f92001c0050006002c80180092095002e00080090016001400b8cd5211a0064013400980be0f6400493d1004d002e0028189203e00747f14001808600cc009800b000100ce0198004805b007c002802d1db203c401b8d5e806700cc662402d800a00b40138033198a06447fc815f00963f7a016c005002200b401bc033002e3312019c04d1fbd00b60cc804f0109001606d8f8d000a00b4104400581b63e347c780331f263e2400283d9247a3e6a019cf8900663e346e68f8e806709040198d4b002e32bc7c78319004500ce021850f00b63e1a013c033200e04d40134033846a4012016c0811f1100ae6b28051202900861b38f20803b08540204019980e01c2000c001015d005e0008018802b0004099400d80020032007c0cf0003003c8e780910002084c02080be801f3f94000800f04260104791400f9e223f947c781e70002084c01e40018002060c0528edf00023f940008f23001e00bc89a800100060584816400f9f1e00068e780011fbe005c00d8003002a00740079020803b060c00b801b0006005400080a50181006e79080611e35005e0008f1d00ae00540008fdf001e400a00ac0012775003e0108160800b003c7c393790009003e0018052800b3e340078f89000a19d41e9808b1f1d001600a80051f1e3e5c1eb807700f601547c880491f320d3401b825e802b113400a8f97008a3e3a00ac01d089a001418084d30afe19d432483e5088216a40f08017002a006c72f811900d2372200dc173006632e41cc91431b91005ea1691430232018a00ac01d089a0f3c3c291450f121dbc26986490afe19d41f284410b520784002802d00560da41cc90791b9205f408c814b0d4638fa002c0050a1e3e2c17880150b0203240b2801704be00741f480f9028a4de47c6801b02ee02f42118a7e802b00147c582f101063e5c00e81171f1a006c0368d4d1f5e32cc01d81eb02e63964052864d07da0052036c005022e3e2c0b68f8d1a3a01ea002cf8b25b63e340368005003a02849808f0a80db3e2c96d801b1f1a0074178825f002e02840bb80f907d2051453f842300224e2c7838f91279e32ba034c3990065019e1fd803080cb07747f140639f163e246578e5518863e3a02dd39700e6079c0a540499f1e3e5c1eb804880b30f6405b40098012044202ac009031d014600480ac806b002401a404f8012048a026c009009d012e00481848093002499c4045801248da01fc0090e1500f6004804c807300248af403380122c4a018c009226500be00480fa805b00241af402b80120d82011c009017500860048158803f002407e401581fe1b540a78b390169003e00481670d710036007800d00170124010806f00c600840379061003e012401686770016025406c81fe8017007c010806f002a002c11190608017007c0248015001e016c0058033005a19dc26391510bb5005600f80490cf200b404981fd001e002c01980950cee0bc400a80f9005e10641f586730161005600f80490cf200b404981fd001e002c01980950056153433b866d004201bc03a801505e20bcc011803900da4a7c14f91bd066a042c1f28030807301bc03a84c705e2130c179848b083216bc018cdd51252268c15183990079008e0878c47007d002e0168093012a0124015854d003e19dc3368679002a0bcc00780230abe05c427981fd08ce0e2c017800b021e311c7678089006d002e00584c709860bcc0369121007100be9748bb480470124015854d003e19dc33c802100de01d400a84c7001e282412482570bb600bc0118628805f095c26382490bb601bc20580c2805b0124015854d003e131c178800f00620f04022802f005a0cdc3398a09087209242ed4031809200ac2a6801f0cf20bcc0078eef00a200c40fe8175270a15942af838a80732e3c01c4045809200ac2a6801f0cee111c36e4039820a012a015c049003e19dc33c802100de003c0d181c50386023c049803100d2111c13a4021803e012400a82f300863724043912b0042046401c866d00562e2c767883680730084024912b033e021c007854900720234063812d005e05d201cc0490a92021c01081192256068400f84c7001e177c2ec8633008a27bc504812c80570bcc104853705e219b42a3817b17163b3c02a896c8043012489581a1003e131c1788059044e0df4336809f0cc9007e0248537002a0bc40218013004201bc043912b003e395420d822d14a2269c4a68833075a01fc36391a30efa00ac4ea85471396100401c8f9f042e3f0a01cc0091f0e51741c7838080571244157918b0cd20e841d18217013a3e8a00fc049004244ac0d0819f003e049c06c80d703fa05fc01591810a9100ae01080492256007c06b80d9010e1e64093811900de14dc00a800b0026151c961803906fe07fc0d0819f03fa192c0bf84c70986) (q (ReplayFast.packedGroup 2 0x36000800500060f6479380391b9a11340104009800a000c0008f2507b2008c9808317004d00160008f2280073c74000c011000a000c000802d000a00049f480028003000403240058006000400880050366007c36c80a303ce358c02e804700b1001600193e90059000e7f28005003e459c0018e892045) (ReplayFast.packedGroup 1 0x11e0e000c00a801a8007001400183d9001600040868f29001a0024003800500060f6478380251e5a037c78d80351e55)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43103 : (runProg 6 (evenMask 217) (s43103,get4 s43103 0) p43103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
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
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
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
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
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
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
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
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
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
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h21 h50 h51 h57 h67 h69 h74 h79 h82 h83 h85 h89 h98 h103 h105 h110 h115 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u80 := (R u112 (R u96 (R u79 Z813 79) 96) 112)
  have good : Claims4 f s43103 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3876,(R (R (R Z7650 u21 21) u85 85) u98 98),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R (R Z1359 u74 74) u82 82),Z4937,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2211,(R (R Z6460 u21 21) u85 85),Z2211,Z2211⟩,⟨Z3098,(R (R Z7130 u98 98) u105 105),Z3098,Z3098⟩⟩,⟨⟨Z377,Z4150,(R (R Z7716 u89 89) u105 105),Z377⟩,⟨(R u32 Z1523 32),Z5347,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2363 48),(R Z6766 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3261,(R Z7344 u89 89),Z3261,Z3261⟩⟩,⟨⟨(R u79 Z657 79),Z4384,Z7835,(R u79 Z657 79)⟩,⟨Z1765,Z5498,Z1765,Z1765⟩,⟨(R Z2679 u115 115),Z6857,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3491,Z7465,Z3491,Z3491⟩⟩,⟨⟨Z1114,Z4566,Z1114,Z1114⟩,⟨Z1950,(R Z5764 u103 103),Z1950,Z1950⟩,⟨(R u113 Z2930 113),(R Z6991 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3684,(R Z7561 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3998,(R (R Z7666 u21 21) u85 85),(R (R Z165 u2 2) u3 3)⟩,⟨Z1385,Z4995,Z1385,Z1385⟩,⟨Z2242,(R Z6525 u89 89),Z2242,Z2242⟩,⟨(R Z3130 u57 57),(R Z7154 u105 105),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z404 u80 80),Z4258,(R Z7747 u98 98),(R Z404 u80 80)⟩,⟨(R u96 Z1561 96),Z5397,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2459 48),(R Z6797 u82 82),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3322,Z7362,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z765 79),Z4434,(R u79 Z765 79),(R u79 Z765 79)⟩,⟨Z1839,Z5591,Z1839,Z1839⟩,⟨(R Z2755 u50 50),Z6896,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3536,(R (R (R Z7504 u21 21) u82 82) u85 85),Z3536,Z3536⟩⟩,⟨⟨Z1194,(R Z4622 u103 103),Z1194,Z1194⟩,⟨Z2001,(R Z5836 u103 103),Z2001,Z2001⟩,⟨Z2989,(R Z7020 u105 105),Z2989,Z2989⟩,⟨Z3759,(R (R Z7580 u83 83) u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4050,(R (R Z7682 u21 21) u85 85),(R u1 Z212 1)⟩,⟨(R u32 Z1430 32),Z5089,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2280 112),Z6612,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3180,(R (R (R Z7308 u21 21) u82 82) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u15 15),Z4294,Z7775,(R (R (R Z538 u3 3) u9 9) u15 15)⟩,⟨(R u96 (R u79 Z1606 79) 96),Z5436,(R u96 (R u79 Z1606 79) 96),(R u96 (R u79 Z1606 79) 96)⟩,⟨(R u113 Z2508 113),(R Z6816 u83 83),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,(R (R Z7400 u82 82) u89 89),Z3375,Z3375⟩⟩,⟨⟨Z894,Z4476,Z894,Z894⟩,⟨(R Z1870 u98 98),Z5636,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2803,(R (R Z6952 u82 82) u105 105),Z2803,Z2803⟩,⟨Z3613,(R (R Z7520 u82 82) u89 89),Z3613,Z3613⟩⟩,⟨⟨(R u32 Z1221 32),Z4666,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),(R (R Z6055 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7087 u82 82),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3821,(R Z7602 u83 83),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z292,Z4094,(R Z7699 u89 89),Z292⟩,⟨Z1473,Z5138,Z1473,Z1473⟩,⟨Z2335,(R Z6720 u89 89),Z2335,Z2335⟩,⟨Z3229,(R Z7326 u83 83),Z3229,Z3229⟩⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z4336,(R Z7800 u105 105),(R (R Z613 u74 74) u80 80)⟩,⟨(R u96 Z1652 96),Z5467,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6833 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3430,(R (R Z7428 u21 21) u85 85),Z3430,Z3430⟩⟩,⟨⟨Z999,Z4516,Z999,Z999⟩,⟨Z1897,Z5692,Z1897,Z1897⟩,⟨Z2869,(R (R Z6973 u21 21) u85 85),Z2869,Z2869⟩,⟨Z3649,(R (R Z7539 u82 82) u105 105),Z3649,Z3649⟩⟩,⟨⟨Z1307,Z4713,Z1307,Z1307⟩,⟨(R u10 Z2156 10),(R (R Z6359 u82 82) u89 89),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3052,(R (R (R Z7111 u21 21) u85 85) u105 105),Z3052,Z3052⟩,⟨Z3857,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R (R Z7654 u21 21) u85 85),(R u65 Z31 65)⟩,⟨Z1368,Z4951,Z1368,Z1368⟩,⟨Z2224,(R (R (R Z6465 u21 21) u85 85) u105 105),Z2224,Z2224⟩,⟨Z3103,(R Z7138 u105 105),Z3103,Z3103⟩⟩,⟨⟨Z382,(R Z4160 u103 103),(R Z7721 u89 89),Z382⟩,⟨(R u32 Z1533 32),Z5357,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2403 48),Z6770,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7348 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u10 Z676 10),Z4394,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5547,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u49 Z2692 49),(R Z6863 u105 105),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3498,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3498,Z3498⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4582,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1966,(R Z5794 u103 103),Z1966,Z1966⟩,⟨Z2959,(R Z6996 u98 98),Z2959,Z2959⟩,⟨Z3701,(R (R (R (R Z7568 u21 21) u83 83) u85 85) u98 98),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z186,Z4014,(R (R (R Z7670 u21 21) u85 85) u105 105),Z186⟩,⟨(R (R Z1408 u83 83) u89 89),Z5005,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2249 48),(R (R Z6543 u98 98) u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3137,Z7159,Z3137,Z3137⟩⟩,⟨⟨(R u10 Z471 10),Z4266,(R Z7754 u98 98),(R u10 Z471 10)⟩,⟨(R u32 Z1574 32),Z5403,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2464 48),(R Z6802 u82 82),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3326,Z7368,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z770 79),Z4444,(R u79 Z770 79),(R u79 Z770 79)⟩,⟨Z1850,Z5602,Z1850,Z1850⟩,⟨Z2775,(R Z6922 u98 98),Z2775,Z2775⟩,⟨Z3555,(R (R (R Z7508 u21 21) u82 82) u85 85),Z3555,Z3555⟩⟩,⟨⟨(R Z1198 u85 85),(R Z4630 u103 103),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2035 48),Z5864,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2994,Z7027,Z2994,Z2994⟩,⟨Z3763,(R (R Z7585 u83 83) u89 89),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z256,Z4064,(R (R Z7686 u21 21) u85 85),Z256⟩,⟨(R u96 Z1444 96),Z5095,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2287 112),(R Z6652 u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3189,(R Z7312 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z545 79),Z4306,(R Z7779 u105 105),(R u79 Z545 79)⟩,⟨(R u32 Z1633 32),Z5440,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2519 113),(R (R Z6821 u21 21) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3393,(R Z7408 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4488,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1875,Z5646,Z1875,Z1875⟩,⟨(R (R (R Z2834 u103 103) u115 115) u117 117),(R Z6957 u82 82),(R (R (R Z2834 u103 103) u115 115) u117 117),(R (R (R Z2834 u103 103) u115 115) u117 117)⟩,⟨Z3617,(R (R (R Z7524 u82 82) u98 98) u105 105),Z3617,Z3617⟩⟩,⟨⟨(R u96 Z1236 96),Z4678,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2084,Z6084,Z2084,Z2084⟩,⟨Z3029,(R (R (R Z7095 u21 21) u83 83) u85 85),Z3029,Z3029⟩,⟨Z3828,(R Z7609 u83 83),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4106,(R Z7703 u89 89),(R Z296 u69 69)⟩,⟨Z1489,Z5158,Z1489,Z1489⟩,⟨(R (R Z2343 u105 105) u110 110),Z6729,(R (R Z2343 u105 105) u110 110),(R (R Z2343 u105 105) u110 110)⟩,⟨Z3235,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3235,Z3235⟩⟩,⟨⟨Z618,Z4346,Z7811,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5474,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2665,(R Z6839 u98 98),Z2665,Z2665⟩,⟨Z3436,(R (R Z7432 u21 21) u85 85),Z3436,Z3436⟩⟩,⟨⟨Z1005,Z4530,Z1005,Z1005⟩,⟨Z1924,Z5707,Z1924,Z1924⟩,⟨Z2876,(R (R Z6977 u21 21) u85 85),Z2876,Z2876⟩,⟨Z3660,(R Z7544 u82 82),Z3660,Z3660⟩⟩,⟨⟨Z1316,Z4722,Z1316,Z1316⟩,⟨(R (R (R (R Z2187 u74 74) u98 98) u105 105) u110 110),(R Z6380 u82 82),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u110 110),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u110 110)⟩,⟨Z3075,(R (R Z7115 u21 21) u85 85),Z3075,Z3075⟩,⟨Z3861,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z3885,(R (R Z7658 u21 21) u85 85),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨Z1373,Z4979,Z1373,Z1373⟩,⟨Z2234,(R (R Z6476 u21 21) u85 85),Z2234,Z2234⟩,⟨Z3109,Z7143,Z3109,Z3109⟩⟩,⟨⟨Z389,Z4168,(R Z7728 u89 89),Z389⟩,⟨(R u96 Z1547 96),(R Z5374 u103 103),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2409 48),Z6777,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7353 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z4410,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨Z1818,(R Z5563 u103 103),Z1818,Z1818⟩,⟨Z2738,Z6870,Z2738,Z2738⟩,⟨Z3505,(R (R (R Z7494 u82 82) u83 83) u105 105),Z3505,Z3505⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4596,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R Z1975 u98 98) u110 110),Z5800,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7001,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3716,(R (R (R Z7572 u21 21) u83 83) u85 85),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4026,(R (R Z7674 u21 21) u85 85),(R Z190 u67 67)⟩,⟨Z1413,Z5015,Z1413,Z1413⟩,⟨(R u48 Z2259 48),(R Z6557 u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3152 u117 117),Z7164,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4274,(R Z7761 u98 98),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u32 Z1581 32),(R Z5423 u103 103),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2474 112),(R (R Z6807 u83 83) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3333,(R Z7379 u105 105),Z3333,Z3333⟩⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z4452,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,⟨Z1854,Z5611,Z1854,Z1854⟩,⟨(R Z2782 u117 117),(R (R Z6934 u21 21) u85 85),(R Z2782 u117 117),(R Z2782 u117 117)⟩,⟨Z3561,(R (R (R Z7512 u82 82) u89 89) u98 98),Z3561,Z3561⟩⟩,⟨⟨(R u32 Z1206 32),(R Z4646 u103 103),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),Z5871,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2998,Z7034,Z2998,Z2998⟩,⟨Z3769,(R (R Z7591 u83 83) u98 98),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z263,Z4074,(R (R (R Z7690 u89 89) u98 98) u105 105),Z263⟩,⟨(R u96 Z1451 96),Z5118,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2306,Z6676,Z2306,Z2306⟩,⟨(R Z3205 u110 110),(R Z7317 u82 82),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z565,Z4318,Z7784,Z565⟩,⟨(R u32 Z1642 32),Z5445,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2550 113),(R (R Z6825 u21 21) u85 85),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3399,(R (R Z7416 u83 83) u105 105),Z3399,Z3399⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4496,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1885,Z5653,Z1885,Z1885⟩,⟨Z2840,(R Z6963 u83 83),Z2840,Z2840⟩,⟨Z3632,(R (R Z7530 u82 82) u98 98),Z3632,Z3632⟩⟩,⟨⟨(R u96 Z1244 96),Z4688,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6137,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3037,(R Z7102 u83 83),Z3037,Z3037⟩,⟨Z3832,(R Z7619 u83 83),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z303,Z4118,(R Z7707 u89 89),Z303⟩,⟨(R (R Z1513 u85 85) u89 89),Z5173,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2349 48),(R Z6737 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3250,(R (R (R Z7336 u21 21) u85 85) u105 105),Z3250,Z3250⟩⟩,⟨⟨Z638,Z4358,(R Z7818 u105 105),Z638⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5479,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2671,(R Z6844 u98 98),Z2671,Z2671⟩,⟨Z3451,(R Z7439 u89 89),Z3451,Z3451⟩⟩,⟨⟨Z1035,Z4542,Z1035,Z1035⟩,⟨Z1931,Z5737,Z1931,Z1931⟩,⟨Z2885,(R (R Z6981 u21 21) u85 85),Z2885,Z2885⟩,⟨Z3668,(R (R Z7549 u82 82) u105 105),Z3668,Z3668⟩⟩,⟨⟨Z1325,Z4761,Z1325,Z1325⟩,⟨Z2192,(R (R (R Z6401 u21 21) u83 83) u85 85),Z2192,Z2192⟩,⟨Z3081,(R Z7119 u89 89),Z3081,Z3081⟩,⟨Z3866,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3978,(R (R Z7662 u21 21) u85 85),Z160⟩,⟨Z1377,Z4984,Z1377,Z1377⟩,⟨(R Z2238 u105 105),(R (R Z6492 u21 21) u85 85),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3120,Z7148,Z3120,Z3120⟩⟩,⟨⟨Z398,Z4182,(R (R Z7734 u98 98) u105 105),Z398⟩,⟨(R u96 Z1557 96),Z5383,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2433 112),(R (R Z6793 u82 82) u83 83),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3318,(R Z7358 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z761 79),Z4424,(R u79 Z761 79),(R u79 Z761 79)⟩,⟨Z1822,Z5582,Z1822,Z1822⟩,⟨Z2748,Z6878,Z2748,Z2748⟩,⟨Z3527,(R (R Z7500 u82 82) u83 83),Z3527,Z3527⟩⟩,⟨⟨Z1155,Z4606,Z1155,Z1155⟩,⟨Z1990,Z5815,Z1990,Z1990⟩,⟨Z2983,Z7014,Z2983,Z2983⟩,⟨Z3739,(R (R (R Z7576 u21 21) u83 83) u85 85),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4034,(R (R Z7678 u21 21) u85 85),(R u1 Z199 1)⟩,⟨(R u32 Z1420 32),Z5028,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2273 112),Z6584,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3157 u117 117),Z7170,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z512,(R Z4282 u103 103),(R Z7769 u105 105),Z512⟩,⟨(R u96 Z1602 96),Z5432,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2484 112),(R (R Z6811 u83 83) u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3351,Z7393,Z3351,Z3351⟩⟩,⟨⟨Z830,Z4466,Z830,Z830⟩,⟨(R Z1866 u98 98),Z5621,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2789,(R (R (R Z6947 u21 21) u82 82) u85 85),Z2789,Z2789⟩,⟨Z3589,(R (R Z7516 u82 82) u89 89),Z3589,Z3589⟩⟩,⟨⟨(R u32 Z1215 32),Z4658,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),Z6012,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3009,(R Z7061 u105 105),Z3009,Z3009⟩,⟨Z3793,(R (R Z7598 u83 83) u105 105),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z285,Z4082,(R (R Z7694 u89 89) u98 98),Z285⟩,⟨(R u96 Z1458 96),Z5127,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2314,Z6712,Z2314,Z2314⟩,⟨(R Z3210 u110 110),(R (R Z7322 u83 83) u98 98),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z600,Z4326,Z7792,Z600⟩,⟨(R u96 Z1647 96),Z5455,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2645,(R (R Z6829 u89 89) u98 98),Z2645,Z2645⟩,⟨Z3420,(R (R (R Z7424 u21 21) u85 85) u98 98),Z3420,Z3420⟩⟩,⟨⟨Z990,Z4509,Z990,Z990⟩,⟨Z1892,Z5667,Z1892,Z1892⟩,⟨Z2864,(R Z6967 u83 83),Z2864,Z2864⟩,⟨Z3639,(R Z7535 u82 82),Z3639,Z3639⟩⟩,⟨⟨Z1255,Z4696,Z1255,Z1255⟩,⟨(R u10 Z2145 10),(R (R (R Z6353 u21 21) u82 82) u85 85),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R Z3047 u115 115),(R (R (R Z7107 u21 21) u85 85) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z3849,(R Z7629 u83 83),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z4134,(R Z7711 u89 89),(R (R (R Z349 u67 67) u69 69) u103 103)⟩,⟨Z1519,Z5314,Z1519,Z1519⟩,⟨(R u48 Z2359 48),Z6743,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3255,(R (R Z7340 u21 21) u85 85),Z3255,Z3255⟩⟩,⟨⟨(R u79 Z645 79),Z4372,(R Z7828 u105 105),(R u79 Z645 79)⟩,⟨(R Z1734 u2 2),Z5488,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R Z2675 u115 115),Z6852,(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3456,Z7453,Z3456,Z3456⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4556,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1941,Z5746,Z1941,Z1941⟩,⟨Z2891,(R Z6987 u89 89),Z2891,Z2891⟩,⟨Z3675,(R Z7553 u82 82),Z3675,Z3675⟩⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z4912,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2203,(R (R (R Z6452 u21 21) u85 85) u89 89),Z2203,Z2203⟩,⟨Z3088,(R Z7125 u89 89),Z3088,Z3088⟩,⟨Z3872,(R (R (R Z7646 u21 21) u85 85) u98 98),Z3872,Z3872⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R (R (R Z7651 u21 21) u85 85) u98 98),(R u65 Z21 65)⟩,⟨Z1360,Z4940,Z1360,Z1360⟩,⟨Z2212,(R (R Z6461 u21 21) u85 85),Z2212,Z2212⟩,⟨Z3099,(R Z7131 u98 98),Z3099,Z3099⟩⟩,⟨⟨Z378,Z4152,(R Z7718 u89 89),Z378⟩,⟨(R u32 Z1530 32),Z5351,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2364 48),(R (R Z6767 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3262,(R Z7345 u89 89),Z3262,Z3262⟩⟩,⟨⟨(R u79 Z660 79),Z4386,Z7837,(R u79 Z660 79)⟩,⟨Z1770,Z5502,Z1770,Z1770⟩,⟨(R u49 Z2682 49),Z6858,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3493,Z7466,Z3493,Z3493⟩⟩,⟨⟨(R Z1119 u21 21),Z4570,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1953,(R Z5767 u103 103),Z1953,Z1953⟩,⟨(R (R Z2942 u89 89) u105 105),(R Z6992 u98 98),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,⟨Z3686,(R Z7562 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z183,Z4002,(R (R (R Z7667 u21 21) u85 85) u105 105),Z183⟩,⟨Z1396,Z4996,Z1396,Z1396⟩,⟨(R u48 Z2243 48),(R Z6532 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3132,(R Z7155 u105 105),Z3132,Z3132⟩⟩,⟨⟨(R Z405 u80 80),Z4260,(R (R Z7748 u98 98) u105 105),(R Z405 u80 80)⟩,⟨Z1570,Z5398,Z1570,Z1570⟩,⟨(R u48 Z2460 48),(R Z6798 u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3323,(R Z7363 u105 105),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z766 79),Z4436,(R u79 Z766 79),(R u79 Z766 79)⟩,⟨Z1840,Z5597,Z1840,Z1840⟩,⟨(R Z2756 u50 50),Z6897,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3538,(R (R (R (R Z7505 u21 21) u82 82) u85 85) u105 105),Z3538,Z3538⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z4624 u103 103),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2002,(R Z5837 u103 103),Z2002,Z2002⟩,⟨Z2991,Z7022,Z2991,Z2991⟩,⟨Z3760,(R (R (R Z7581 u83 83) u89 89) u105 105),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z247,Z4058,(R (R Z7683 u21 21) u85 85),Z247⟩,⟨(R u32 Z1431 32),Z5090,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2281 112),Z6620,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3181,(R (R Z7309 u82 82) u89 89),Z3181,Z3181⟩⟩,⟨⟨(R u79 Z539 79),Z4296,(R Z7776 u105 105),(R u79 Z539 79)⟩,⟨(R u96 Z1607 96),Z5437,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2509 113),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3378,(R Z7403 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R Z904 u2 2),Z4478,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1871,Z5637,Z1871,Z1871⟩,⟨Z2807,(R Z6953 u82 82),Z2807,Z2807⟩,⟨Z3614,(R (R Z7521 u82 82) u89 89),Z3614,Z3614⟩⟩,⟨⟨(R u96 Z1229 96),Z4668,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),(R (R Z6056 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7088 u82 82) u105 105),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3823,(R Z7603 u83 83),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z293,Z4096,(R Z7700 u89 89),Z293⟩,⟨Z1478,Z5141,Z1478,Z1478⟩,⟨Z2336,Z6725,Z2336,Z2336⟩,⟨Z3232,(R Z7328 u83 83),Z3232,Z3232⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R Z4338 u103 103),(R Z7801 u105 105),(R (R Z614 u74 74) u80 80)⟩,⟨(R u96 Z1654 96),Z5468,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6835 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3432,(R (R Z7429 u21 21) u85 85),Z3432,Z3432⟩⟩,⟨⟨Z1001,Z4518,Z1001,Z1001⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5693,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨Z2870,(R (R Z6974 u21 21) u85 85),Z2870,Z2870⟩,⟨Z3651,(R Z7540 u82 82),Z3651,Z3651⟩⟩,⟨⟨Z1309,Z4714,Z1309,Z1309⟩,⟨(R (R (R Z2183 u98 98) u105 105) u110 110),(R (R Z6364 u82 82) u98 98),(R (R (R Z2183 u98 98) u105 105) u110 110),(R (R (R Z2183 u98 98) u105 105) u110 110)⟩,⟨Z3054,(R (R Z7112 u21 21) u85 85),Z3054,Z3054⟩,⟨Z3858,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R (R Z7655 u21 21) u85 85),(R u65 Z32 65)⟩,⟨Z1369,Z4953,Z1369,Z1369⟩,⟨Z2225,(R (R (R Z6467 u21 21) u85 85) u105 105),Z2225,Z2225⟩,⟨Z3104,Z7139,Z3104,Z3104⟩⟩,⟨⟨Z383,Z4162,(R Z7723 u89 89),Z383⟩,⟨(R u32 Z1534 32),Z5362,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2404 48),(R Z6772 u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7350 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u10 Z677 10),Z4398,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R (R Z1812 u103 103) u115 115),Z5550,(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,⟨(R u49 Z2693 49),(R Z6866 u105 105),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3500,(R (R (R Z7491 u82 82) u83 83) u98 98),Z3500,Z3500⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4586,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R Z1971 u98 98) u110 110),Z5797,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z2962,(R Z6997 u98 98),Z2962,Z2962⟩,⟨Z3703,(R (R (R Z7569 u21 21) u83 83) u85 85),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z187,(R Z4018 u103 103),(R (R (R Z7671 u21 21) u85 85) u105 105),Z187⟩,⟨(R Z1409 u89 89),Z5006,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2253 48),(R Z6548 u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3138,Z7160,Z3138,Z3138⟩⟩,⟨⟨(R u10 Z472 10),Z4268,(R Z7755 u98 98),(R u10 Z472 10)⟩,⟨(R u32 Z1576 32),Z5413,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2469 48),(R Z6803 u82 82),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3327,Z7369,Z3327,Z3327⟩⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z4446,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,⟨Z1851,Z5606,Z1851,Z1851⟩,⟨Z2776,Z6928,Z2776,Z2776⟩,⟨Z3557,(R (R (R Z7509 u21 21) u82 82) u85 85),Z3557,Z3557⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z4634 u103 103),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2038 48),Z5867,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2995,Z7028,Z2995,Z2995⟩,⟨Z3764,(R (R Z7586 u83 83) u89 89),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z257,Z4066,(R (R Z7687 u21 21) u85 85),Z257⟩,⟨(R u96 Z1445 96),Z5096,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2292,Z6656,Z2292,Z2292⟩,⟨Z3191,(R (R Z7313 u82 82) u105 105),Z3191,Z3191⟩⟩,⟨⟨Z548,Z4310,(R Z7781 u105 105),Z548⟩,⟨(R u32 Z1634 32),Z5441,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2520 113),(R (R (R Z6822 u21 21) u85 85) u105 105),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3394,(R Z7410 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4490,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1879,Z5648,Z1879,Z1879⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R (R Z6959 u21 21) u83 83) u85 85),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3618,(R (R Z7525 u82 82) u98 98),Z3618,Z3618⟩⟩,⟨⟨(R u96 Z1238 96),Z4680,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2105 u9 9),(R (R Z6121 u21 21) u85 85),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3031,(R Z7099 u83 83),Z3031,Z3031⟩,⟨Z3829,(R Z7611 u83 83),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4110,(R Z7704 u89 89),(R Z297 u69 69)⟩,⟨(R Z1490 u21 21),Z5160,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R (R Z2344 u105 105) u110 110),(R Z6734 u82 82),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,⟨Z3236,(R (R (R Z7333 u21 21) u85 85) u98 98),Z3236,Z3236⟩⟩,⟨⟨Z626,Z4350,Z7812,Z626⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5476,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2667,(R Z6840 u98 98),Z2667,Z2667⟩,⟨Z3437,(R (R Z7433 u21 21) u85 85),Z3437,Z3437⟩⟩,⟨⟨Z1014,Z4534,Z1014,Z1014⟩,⟨Z1925,Z5716,Z1925,Z1925⟩,⟨Z2878,(R (R Z6978 u21 21) u85 85),Z2878,Z2878⟩,⟨Z3661,(R Z7545 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R u10 Z1317 10),Z4726,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R (R (R Z2188 u74 74) u98 98) u110 110),(R Z6384 u82 82),(R (R (R Z2188 u74 74) u98 98) u110 110),(R (R (R Z2188 u74 74) u98 98) u110 110)⟩,⟨Z3077,(R (R Z7116 u21 21) u85 85),Z3077,Z3077⟩,⟨Z3862,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3886,(R (R Z7659 u21 21) u85 85),Z141⟩,⟨Z1374,Z4980,Z1374,Z1374⟩,⟨Z2235,(R (R Z6480 u21 21) u85 85),Z2235,Z2235⟩,⟨Z3113,(R Z7145 u105 105),Z3113,Z3113⟩⟩,⟨⟨Z391,Z4170,(R Z7730 u89 89),Z391⟩,⟨(R u96 Z1548 96),Z5375,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2428 112),(R (R Z6781 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7355 u98 98) u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z4414,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨Z1819,(R Z5564 u103 103),Z1819,Z1819⟩,⟨Z2742,Z6871,Z2742,Z2742⟩,⟨Z3506,(R (R Z7496 u82 82) u83 83),Z3506,Z3506⟩⟩,⟨⟨(R Z1147 u82 82),Z4598,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R (R Z1976 u98 98) u110 110),Z5811,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7005,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3719,(R (R (R Z7573 u21 21) u83 83) u85 85),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4028,(R (R Z7675 u21 21) u85 85),(R Z191 u67 67)⟩,⟨(R u32 Z1414 32),Z5016,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2260 48),(R Z6560 u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3153 u117 117),Z7165,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4276,(R Z7763 u98 98),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u96 Z1599 96),Z5427,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2475 112),(R (R Z6808 u83 83) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3335,(R Z7380 u105 105),Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4454,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1863,Z5616,Z1863,Z1863⟩,⟨(R Z2783 u117 117),Z6940,(R Z2783 u117 117),(R Z2783 u117 117)⟩,⟨Z3566,(R (R Z7513 u82 82) u89 89),Z3566,Z3566⟩⟩,⟨⟨(R u32 Z1209 32),Z4650,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),Z5922,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2999,(R (R Z7056 u21 21) u85 85),Z2999,Z2999⟩,⟨Z3771,(R (R Z7594 u83 83) u98 98),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z267,Z4076,(R (R Z7691 u89 89) u98 98),Z267⟩,⟨(R u96 Z1452 96),Z5120,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2308,Z6680,Z2308,Z2308⟩,⟨Z3206,(R Z7318 u82 82),Z3206,Z3206⟩⟩,⟨⟨(R u10 Z567 10),Z4319,Z7785,(R u10 Z567 10)⟩,⟨(R u96 Z1643 96),Z5447,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2553 113),(R (R Z6826 u21 21) u85 85),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3412,(R Z7419 u83 83),Z3412,Z3412⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4498,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1886,Z5656,Z1886,Z1886⟩,⟨Z2841,(R (R Z6964 u83 83) u105 105),Z2841,Z2841⟩,⟨Z3633,(R Z7531 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R u96 Z1245 96),Z4690,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,Z6139,Z2136,Z2136⟩,⟨Z3038,(R Z7103 u83 83),Z3038,Z3038⟩,⟨Z3842,(R Z7621 u83 83),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z310,Z4126,(R Z7708 u89 89),Z310⟩,⟨(R (R Z1514 u85 85) u89 89),Z5176,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2350 48),(R Z6738 u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3251,(R (R Z7337 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R (R Z640 u9 9) u15 15),Z4362,(R Z7820 u105 105),(R (R Z640 u9 9) u15 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5480,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2672,(R Z6846 u98 98),Z2672,Z2672⟩,⟨Z3452,(R Z7448 u98 98),Z3452,Z3452⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4546,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1933,Z5738,Z1933,Z1933⟩,⟨Z2887,(R (R Z6982 u89 89) u98 98),Z2887,Z2887⟩,⟨Z3670,(R (R Z7550 u82 82) u105 105),Z3670,Z3670⟩⟩,⟨⟨(R u10 Z1327 10),Z4800,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2197,(R (R (R Z6403 u21 21) u83 83) u85 85),Z2197,Z2197⟩,⟨Z3082,(R Z7120 u89 89),Z3082,Z3082⟩,⟨Z3868,(R (R (R Z7643 u21 21) u85 85) u98 98),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3986,(R (R Z7663 u21 21) u85 85),Z161⟩,⟨Z1378,Z4985,Z1378,Z1378⟩,⟨(R Z2239 u105 105),(R (R Z6496 u89 89) u98 98),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3121,Z7150,Z3121,Z3121⟩⟩,⟨⟨(R Z400 u80 80),Z4184,(R Z7737 u98 98),(R Z400 u80 80)⟩,⟨(R u96 Z1558 96),Z5384,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 (R u79 Z2434 79) 112),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,⟨Z3319,(R Z7359 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z762 79),Z4426,(R u79 Z762 79),(R u79 Z762 79)⟩,⟨Z1828,Z5585,Z1828,Z1828⟩,⟨Z2749,Z6879,Z2749,Z2749⟩,⟨Z3528,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z3528,Z3528⟩⟩,⟨⟨Z1167,Z4610,Z1167,Z1167⟩,⟨Z1991,Z5816,Z1991,Z1991⟩,⟨Z2984,(R Z7016 u105 105),Z2984,Z2984⟩,⟨Z3741,(R (R (R Z7577 u21 21) u83 83) u85 85),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4038,(R (R Z7679 u21 21) u85 85),(R u1 Z201 1)⟩,⟨(R u32 Z1424 32),Z5036,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2274 112),Z6593,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,(R (R Z7295 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z522,Z4286,Z7770,Z522⟩,⟨(R u96 Z1603 96),Z5433,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 (R (R Z2487 u80 80) u110 110) 112),(R Z6812 u83 83),(R u112 (R (R Z2487 u80 80) u110 110) 112),(R u112 (R (R Z2487 u80 80) u110 110) 112)⟩,⟨Z3352,Z7395,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4468,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1867 u98 98),Z5624,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2795,(R (R Z6948 u82 82) u89 89),Z2795,Z2795⟩,⟨Z3591,(R (R Z7517 u82 82) u89 89),Z3591,Z3591⟩⟩,⟨⟨(R u32 Z1216 32),Z4660,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2067 112),(R Z6049 u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3018,Z7066,Z3018,Z3018⟩,⟨Z3794,(R Z7599 u83 83),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z287,Z4084,(R (R Z7696 u89 89) u98 98),Z287⟩,⟨Z1463,Z5128,Z1463,Z1463⟩,⟨Z2315,(R Z6717 u82 82),Z2315,Z2315⟩,⟨Z3211,(R Z7323 u83 83),Z3211,Z3211⟩⟩,⟨⟨Z601,Z4330,Z7794,Z601⟩,⟨(R u96 Z1648 96),Z5463,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2646,(R Z6830 u89 89),Z2646,Z2646⟩,⟨Z3424,(R (R Z7425 u21 21) u85 85),Z3424,Z3424⟩⟩,⟨⟨Z991,Z4510,Z991,Z991⟩,⟨Z1893,Z5671,Z1893,Z1893⟩,⟨Z2865,(R Z6969 u83 83),Z2865,Z2865⟩,⟨Z3641,(R Z7536 u82 82),Z3641,Z3641⟩⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z4702,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u10 Z2146 10),(R (R (R Z6355 u21 21) u82 82) u85 85),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R Z3049 u115 115),(R (R (R Z7108 u21 21) u85 85) u98 98),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z3852,(R Z7630 u83 83),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z353,Z4138,(R (R Z7712 u89 89) u105 105),Z353⟩,⟨(R u32 Z1520 32),Z5342,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2360 48),Z6744,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3258,(R (R Z7341 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨(R u79 Z647 79),Z4374,(R Z7830 u105 105),(R u79 Z647 79)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5489,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R Z2676 u115 115),Z6853,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3458,(R Z7454 u105 105),Z3458,Z3458⟩⟩,⟨⟨(R Z1041 u82 82),(R Z4558 u103 103),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1943,Z5748,Z1943,Z1943⟩,⟨Z2892,(R Z6988 u89 89),Z2892,Z2892⟩,⟨Z3679,(R Z7555 u82 82),Z3679,Z3679⟩⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z4914,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2204,(R (R (R Z6453 u21 21) u85 85) u98 98),Z2204,Z2204⟩,⟨Z3092,(R Z7126 u89 89),Z3092,Z3092⟩,⟨Z3873,(R (R (R Z7647 u21 21) u85 85) u98 98),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R (R Z7652 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z1362,Z4945,Z1362,Z1362⟩,⟨Z2214,(R (R Z6463 u21 21) u85 85),Z2214,Z2214⟩,⟨Z3100,(R Z7132 u98 98),Z3100,Z3100⟩⟩,⟨⟨Z379,Z4154,(R Z7719 u89 89),Z379⟩,⟨(R u32 Z1531 32),Z5352,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2401,(R Z6768 u89 89),Z2401,Z2401⟩,⟨Z3264,(R (R Z7346 u89 89) u105 105),Z3264,Z3264⟩⟩,⟨⟨(R Z669 u69 69),(R Z4390 u103 103),Z7838,(R Z669 u69 69)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5540,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u49 Z2686 49),Z6859,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3495,(R Z7471 u105 105),Z3495,Z3495⟩⟩,⟨⟨Z1137,Z4574,Z1137,Z1137⟩,⟨Z1954,Z5768,Z1954,Z1954⟩,⟨Z2946,(R (R Z6994 u98 98) u105 105),Z2946,Z2946⟩,⟨Z3697,(R Z7565 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z184,Z4006,(R (R (R Z7668 u21 21) u85 85) u105 105),Z184⟩,⟨Z1405,Z4997,Z1405,Z1405⟩,⟨(R u48 Z2247 48),(R Z6540 u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3134,(R Z7156 u105 105),Z3134,Z3134⟩⟩,⟨⟨(R u65 Z443 65),Z4262,(R (R Z7752 u98 98) u105 105),(R u65 Z443 65)⟩,⟨Z1572,Z5399,Z1572,Z1572⟩,⟨(R u48 Z2462 48),(R (R Z6799 u82 82) u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3324,Z7364,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z767 79),(R Z4438 u103 103),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1843,Z5598,Z1843,Z1843⟩,⟨Z2771,Z6899,Z2771,Z2771⟩,⟨Z3540,(R (R (R Z7506 u21 21) u82 82) u85 85),Z3540,Z3540⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z4626 u103 103),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2030,Z5848,Z2030,Z2030⟩,⟨Z2992,Z7023,Z2992,Z2992⟩,⟨Z3761,(R (R Z7582 u83 83) u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z249,Z4060,(R (R Z7684 u21 21) u85 85),Z249⟩,⟨(R u32 Z1432 32),Z5092,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2285 112),(R Z6636 u105 105),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3182,(R (R Z7310 u82 82) u98 98),Z3182,Z3182⟩⟩,⟨⟨Z542,Z4298,(R Z7777 u105 105),Z542⟩,⟨(R u96 (R u79 Z1608 79) 96),Z5438,(R u96 (R u79 Z1608 79) 96),(R u96 (R u79 Z1608 79) 96)⟩,⟨(R u113 Z2510 113),(R (R (R Z6819 u21 21) u85 85) u98 98),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3384,(R (R Z7404 u82 82) u105 105),Z3384,Z3384⟩⟩,⟨⟨(R Z905 u50 50),(R Z4482 u103 103),(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1873,Z5638,Z1873,Z1873⟩,⟨(R Z2810 u51 51),(R Z6954 u82 82),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3615,(R (R Z7522 u82 82) u98 98),Z3615,Z3615⟩⟩,⟨⟨(R u96 Z1232 96),Z4670,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),(R Z6063 u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3026,(R Z7089 u82 82),Z3026,Z3026⟩,⟨Z3826,(R (R Z7605 u83 83) u105 105),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4098,(R Z7701 u89 89),(R Z294 u69 69)⟩,⟨Z1485,Z5150,Z1485,Z1485⟩,⟨Z2341,Z6726,Z2341,Z2341⟩,⟨Z3233,(R Z7329 u83 83),Z3233,Z3233⟩⟩,⟨⟨(R Z616 u80 80),Z4342,Z7804,(R Z616 u80 80)⟩,⟨(R u96 Z1656 96),Z5472,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6836 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3433,(R (R Z7430 u21 21) u85 85),Z3433,Z3433⟩⟩,⟨⟨Z1002,(R Z4522 u103 103),Z1002,Z1002⟩,⟨(R (R Z1922 u69 69) u117 117),Z5704,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2872,(R (R (R Z6975 u21 21) u85 85) u105 105),Z2872,Z2872⟩,⟨Z3654,(R Z7542 u82 82),Z3654,Z3654⟩⟩,⟨⟨Z1312,Z4715,Z1312,Z1312⟩,⟨(R (R (R (R Z2184 u74 74) u98 98) u105 105) u110 110),(R Z6372 u82 82),(R (R (R (R Z2184 u74 74) u98 98) u105 105) u110 110),(R (R (R (R Z2184 u74 74) u98 98) u105 105) u110 110)⟩,⟨Z3066,(R (R Z7113 u21 21) u85 85),Z3066,Z3066⟩,⟨Z3859,(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3883,(R (R Z7656 u21 21) u85 85),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1371,Z4959,Z1371,Z1371⟩,⟨Z2232,(R (R (R Z6468 u21 21) u85 85) u105 105),Z2232,Z2232⟩,⟨Z3105,Z7141,Z3105,Z3105⟩⟩,⟨⟨Z385,Z4164,(R Z7724 u89 89),Z385⟩,⟨(R u32 Z1535 32),Z5363,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2406 48),Z6773,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7351 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z695,Z4402,Z695,Z695⟩,⟨(R (R (R Z1814 u67 67) u103 103) u115 115),Z5555,(R (R (R Z1814 u67 67) u103 103) u115 115),(R (R (R Z1814 u67 67) u103 103) u115 115)⟩,⟨(R u49 Z2698 49),(R Z6867 u105 105),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3501,(R (R Z7492 u82 82) u83 83),Z3501,Z3501⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z4590 u103 103),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R Z1972 u98 98) u110 110),Z5798,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z2965,(R Z6999 u98 98),Z2965,Z2965⟩,⟨Z3704,(R (R (R Z7570 u21 21) u83 83) u85 85),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4022,(R (R (R Z7672 u21 21) u85 85) u105 105),(R Z188 u67 67)⟩,⟨(R (R Z1410 u83 83) u89 89),Z5011,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2254 48),(R Z6552 u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3141,Z7161,Z3141,Z3141⟩⟩,⟨⟨(R u10 Z475 10),Z4270,(R Z7756 u98 98),(R u10 Z475 10)⟩,⟨(R u32 Z1577 32),Z5418,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2471 48),(R Z6804 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3328,(R Z7370 u105 105),Z3328,Z3328⟩⟩,⟨⟨(R (R u79 Z773 79) u80 80),Z4448,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,⟨Z1852,Z5607,Z1852,Z1852⟩,⟨Z2780,Z6930,Z2780,Z2780⟩,⟨Z3559,(R (R (R Z7510 u21 21) u82 82) u85 85),Z3559,Z3559⟩⟩,⟨⟨Z1201,(R Z4638 u103 103),Z1201,Z1201⟩,⟨(R u48 Z2039 48),Z5869,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2996,Z7029,Z2996,Z2996⟩,⟨Z3765,(R (R Z7589 u83 83) u98 98),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z261,Z4070,(R (R Z7688 u89 89) u98 98),Z261⟩,⟨(R u96 Z1446 96),Z5101,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2295,Z6665,Z2295,Z2295⟩,⟨Z3193,(R Z7314 u82 82),Z3193,Z3193⟩⟩,⟨⟨(R u79 Z557 79),Z4312,Z7782,(R u79 Z557 79)⟩,⟨(R u32 Z1636 32),Z5442,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R Z6823 u21 21) u85 85),(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,⟨Z3395,(R (R (R Z7411 u21 21) u83 83) u85 85),Z3395,Z3395⟩⟩,⟨⟨Z941,Z4492,Z941,Z941⟩,⟨Z1880,Z5649,Z1880,Z1880⟩,⟨(R (R (R Z2836 u103 103) u115 115) u117 117),(R (R Z6961 u83 83) u98 98),(R (R (R Z2836 u103 103) u115 115) u117 117),(R (R (R Z2836 u103 103) u115 115) u117 117)⟩,⟨Z3619,(R (R Z7527 u82 82) u98 98),Z3619,Z3619⟩⟩,⟨⟨(R u96 Z1241 96),Z4682,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6123 u21 21) u85 85),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3032,(R (R Z7100 u83 83) u105 105),Z3032,Z3032⟩,⟨Z3830,(R (R Z7616 u83 83) u105 105),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4114,(R (R Z7705 u89 89) u105 105),(R Z298 u69 69)⟩,⟨Z1502,Z5163,Z1502,Z1502⟩,⟨(R Z2345 u110 110),(R Z6735 u83 83),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3248,(R (R Z7334 u21 21) u85 85),Z3248,Z3248⟩⟩,⟨⟨Z627,Z4352,Z7813,Z627⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5477,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2669,(R Z6842 u98 98),Z2669,Z2669⟩,⟨Z3439,(R (R Z7434 u89 89) u98 98),Z3439,Z3439⟩⟩,⟨⟨Z1015,Z4536,Z1015,Z1015⟩,⟨Z1929,Z5719,Z1929,Z1929⟩,⟨Z2879,(R (R Z6979 u21 21) u85 85),Z2879,Z2879⟩,⟨Z3663,(R (R Z7546 u82 82) u105 105),Z3663,Z3663⟩⟩,⟨⟨Z1322,Z4730,Z1322,Z1322⟩,⟨Z2189,(R Z6392 u82 82),Z2189,Z2189⟩,⟨Z3078,(R (R Z7117 u21 21) u85 85),Z3078,Z3078⟩,⟨Z3863,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3974,(R (R (R Z7660 u21 21) u85 85) u105 105),Z158⟩,⟨Z1375,Z4981,Z1375,Z1375⟩,⟨(R Z2236 u105 105),(R (R Z6484 u21 21) u85 85),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3114,Z7146,Z3114,Z3114⟩⟩,⟨⟨Z392,Z4174,(R Z7732 u89 89),Z392⟩,⟨(R u96 Z1549 96),Z5377,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2430 112),Z6787,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7356 u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4418,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1820,Z5579,Z1820,Z1820⟩,⟨Z2743,Z6872,Z2743,Z2743⟩,⟨Z3510,(R (R Z7497 u82 82) u83 83),Z3510,Z3510⟩⟩,⟨⟨Z1148,Z4602,Z1148,Z1148⟩,⟨Z1980,Z5812,Z1980,Z1980⟩,⟨Z2973,Z7007,Z2973,Z2973⟩,⟨Z3733,(R (R (R Z7574 u21 21) u83 83) u85 85),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4030,(R (R Z7676 u21 21) u85 85),(R Z192 u67 67)⟩,⟨(R u32 Z1418 32),Z5020,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2261 48),(R Z6561 u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3155 u117 117),Z7167,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4278,(R Z7764 u98 98),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u96 Z1600 96),Z5429,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2481 112),(R Z6809 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3337,(R Z7381 u105 105),Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4458,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1864,Z5618,Z1864,Z1864⟩,⟨(R Z2785 u117 117),Z6943,(R Z2785 u117 117),(R Z2785 u117 117)⟩,⟨Z3572,(R (R Z7514 u82 82) u89 89),Z3572,Z3572⟩⟩,⟨⟨(R u32 Z1210 32),Z4654,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),Z5942,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3005,(R Z7057 u89 89),Z3005,Z3005⟩,⟨Z3773,(R (R Z7595 u83 83) u98 98),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4078,(R (R Z7692 u89 89) u98 98),(R Z270 u2 2)⟩,⟨(R u96 Z1456 96),Z5121,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2312,Z6693,Z2312,Z2312⟩,⟨(R Z3207 u110 110),(R (R (R Z7320 u21 21) u83 83) u85 85),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z590,Z4320,Z7790,Z590⟩,⟨(R u96 Z1644 96),Z5453,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2574 u82 82) u98 98),(R (R Z6827 u21 21) u85 85),(R (R Z2574 u82 82) u98 98),(R (R Z2574 u82 82) u98 98)⟩,⟨Z3417,(R Z7422 u83 83),Z3417,Z3417⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4502,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1887,Z5657,Z1887,Z1887⟩,⟨Z2861,(R Z6965 u83 83),Z2861,Z2861⟩,⟨Z3635,(R (R Z7532 u82 82) u105 105),Z3635,Z3635⟩⟩,⟨⟨(R u96 Z1247 96),Z4692,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2138,(R (R Z6247 u21 21) u85 85),Z2138,Z2138⟩,⟨Z3044,(R Z7104 u83 83),Z3044,Z3044⟩,⟨Z3847,(R Z7627 u83 83),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u15 15),Z4128,(R Z7709 u89 89),(R (R Z326 u3 3) u15 15)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5177,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2351 48),Z6739,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3252,(R (R Z7338 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨(R Z643 u9 9),Z4366,(R Z7821 u105 105),(R Z643 u9 9)⟩,⟨Z1723,(R Z5484 u103 103),Z1723,Z1723⟩,⟨Z2673,Z6850,Z2673,Z2673⟩,⟨Z3454,(R Z7450 u98 98),Z3454,Z3454⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4550,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1934,Z5742,Z1934,Z1934⟩,⟨Z2888,(R (R Z6985 u89 89) u105 105),Z2888,Z2888⟩,⟨Z3671,(R (R Z7551 u82 82) u105 105),Z3671,Z3671⟩⟩,⟨⟨Z1329,Z4848,Z1329,Z1329⟩,⟨Z2200,(R (R (R Z6404 u21 21) u83 83) u85 85),Z2200,Z2200⟩,⟨Z3086,(R (R Z7121 u89 89) u105 105),Z3086,Z3086⟩,⟨Z3869,(R (R (R Z7644 u21 21) u85 85) u98 98),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3990,(R (R Z7664 u21 21) u85 85),(R (R Z162 u2 2) u3 3)⟩,⟨Z1380,Z4990,Z1380,Z1380⟩,⟨Z2240,(R Z6516 u89 89),Z2240,Z2240⟩,⟨Z3125,(R Z7152 u105 105),Z3125,Z3125⟩⟩,⟨⟨(R Z401 u80 80),Z4186,(R Z7739 u98 98),(R Z401 u80 80)⟩,⟨(R u96 Z1559 96),Z5385,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 (R u79 Z2437 79) 112),(R (R Z6795 u82 82) u89 89),(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,⟨Z3320,(R Z7360 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z763 79),Z4430,(R u79 Z763 79),(R u79 Z763 79)⟩,⟨Z1830,Z5587,Z1830,Z1830⟩,⟨Z2750,(R Z6888 u83 83),Z2750,Z2750⟩,⟨Z3531,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),Z3531,Z3531⟩⟩,⟨⟨(R Z1172 u21 21),Z4614,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1993,(R Z5832 u103 103),Z1993,Z1993⟩,⟨Z2985,(R Z7017 u105 105),Z2985,Z2985⟩,⟨Z3756,(R (R (R Z7578 u83 83) u89 89) u98 98),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4042,(R (R Z7680 u21 21) u85 85),(R u1 Z205 1)⟩,⟨(R u32 Z1425 32),Z5041,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2275 112),Z6600,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3163,(R Z7297 u98 98),Z3163,Z3163⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u15 15),Z4288,Z7773,(R (R (R Z533 u3 3) u9 9) u15 15)⟩,⟨(R u96 (R u79 Z1604 79) 96),Z5434,(R u96 (R u79 Z1604 79) 96),(R u96 (R u79 Z1604 79) 96)⟩,⟨(R u49 Z2501 49),(R Z6814 u83 83),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3357,Z7397,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4470,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1868 u98 98),Z5632,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2796,(R (R Z6949 u82 82) u98 98),Z2796,Z2796⟩,⟨Z3594,(R (R Z7518 u82 82) u89 89),Z3594,Z3594⟩⟩,⟨⟨(R u32 Z1218 32),Z4662,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),(R Z6051 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7070 u21 21) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3799,(R Z7600 u83 83),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z288,Z4086,(R Z7697 u89 89),Z288⟩,⟨Z1466,Z5131,Z1466,Z1466⟩,⟨Z2318,(R Z6718 u83 83),Z2318,Z2318⟩,⟨Z3222,(R Z7324 u83 83),Z3222,Z3222⟩⟩,⟨⟨Z611,Z4332,Z7795,Z611⟩,⟨(R u96 Z1649 96),Z5464,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2647,(R Z6831 u89 89),Z2647,Z2647⟩,⟨Z3427,(R (R Z7426 u21 21) u85 85),Z3427,Z3427⟩⟩,⟨⟨Z992,Z4511,Z992,Z992⟩,⟨Z1894,Z5679,Z1894,Z1894⟩,⟨Z2866,(R (R (R Z6971 u21 21) u85 85) u89 89),Z2866,Z2866⟩,⟨Z3642,(R Z7537 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z4706,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u10 Z2152 10),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u10 Z2152 10),(R u10 Z2152 10)⟩,⟨(R Z3050 u115 115),(R (R Z7109 u21 21) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z3854,(R Z7632 u83 83),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z354,Z4142,(R (R Z7713 u89 89) u105 105),Z354⟩,⟨(R u32 Z1521 32),Z5343,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2361 48),Z6745,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3259,(R (R Z7342 u21 21) u85 85),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z648 79),Z4378,(R Z7832 u105 105),(R u79 Z648 79)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5490,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R Z2677 u115 115),Z6854,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3488,Z7460,Z3488,Z3488⟩⟩,⟨⟨Z1095,Z4562,Z1095,Z1095⟩,⟨Z1945,Z5757,Z1945,Z1945⟩,⟨(R u113 Z2921 113),(R Z6989 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3680,(R Z7556 u82 82),Z3680,Z3680⟩⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4915,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2205,(R (R (R Z6455 u21 21) u85 85) u98 98),Z2205,Z2205⟩,⟨Z3093,(R Z7128 u98 98),Z3093,Z3093⟩,⟨Z3874,(R (R (R Z7648 u21 21) u85 85) u98 98),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R (R (R Z7653 u21 21) u85 85) u105 105),(R u65 Z23 65)⟩,⟨Z1363,Z4946,Z1363,Z1363⟩,⟨Z2223,(R (R Z6464 u21 21) u85 85),Z2223,Z2223⟩,⟨Z3101,(R Z7133 u98 98),Z3101,Z3101⟩⟩,⟨⟨Z380,(R Z4158 u103 103),(R Z7720 u89 89),Z380⟩,⟨(R u32 Z1532 32),Z5353,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2402 48),(R Z6769 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7347 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z671,(R Z4392 u103 103),Z7846,Z671⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z5543 u103 103),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u49 Z2687 49),Z6860,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3496,(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),Z3496,Z3496⟩⟩,⟨⟨Z1141,Z4578,Z1141,Z1141⟩,⟨Z1960,(R Z5792 u103 103),Z1960,Z1960⟩,⟨Z2958,(R Z6995 u98 98),Z2958,Z2958⟩,⟨Z3699,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z185,Z4010,(R (R (R Z7669 u21 21) u85 85) u105 105),Z185⟩,⟨(R (R Z1407 u83 83) u89 89),Z5001,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2248 48),(R (R Z6541 u98 98) u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3135,Z7158,Z3135,Z3135⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4264,(R (R Z7753 u98 98) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R u32 Z1573 32),Z5402,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2463 48),(R Z6800 u82 82),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3325,Z7365,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z768 79),Z4442,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨Z1844,Z5601,Z1844,Z1844⟩,⟨Z2774,(R (R Z6920 u21 21) u85 85),Z2774,Z2774⟩,⟨Z3553,(R (R (R Z7507 u21 21) u82 82) u85 85),Z3553,Z3553⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z4628 u103 103),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2032 48),Z5852,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2993,Z7025,Z2993,Z2993⟩,⟨Z3762,(R (R Z7584 u83 83) u89 89),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z255,Z4062,(R (R Z7685 u21 21) u85 85),Z255⟩,⟨(R u96 Z1440 96),Z5093,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2286 112),(R Z6641 u105 105),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3184,(R Z7311 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z544 79),Z4302,(R Z7778 u105 105),(R u79 Z544 79)⟩,⟨(R u32 Z1629 32),Z5439,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2518 113),(R (R Z6820 u21 21) u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3392,(R Z7405 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4486,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1874,Z5642,Z1874,Z1874⟩,⟨Z2822,(R Z6956 u82 82),Z2822,Z2822⟩,⟨Z3616,(R (R Z7523 u82 82) u98 98),Z3616,Z3616⟩⟩,⟨⟨(R u96 Z1235 96),Z4674,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2079 u103 103),(R Z6064 u98 98),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z3028,(R Z7091 u82 82),Z3028,Z3028⟩,⟨Z3827,(R Z7608 u83 83),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4102,(R Z7702 u89 89),(R Z295 u69 69)⟩,⟨(R Z1488 u21 21),Z5156,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R (R Z2342 u105 105) u110 110),Z6727,(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,⟨Z3234,(R Z7330 u83 83),Z3234,Z3234⟩⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z4344,Z7806,(R (R Z617 u74 74) u80 80)⟩,⟨(R u96 (R Z1658 u80 80) 96),(R Z5473 u103 103),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6837 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3434,(R (R Z7431 u21 21) u85 85),Z3434,Z3434⟩⟩,⟨⟨Z1004,Z4526,Z1004,Z1004⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5706,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z2873,(R (R Z6976 u21 21) u85 85),Z2873,Z2873⟩,⟨Z3656,(R Z7543 u82 82),Z3656,Z3656⟩⟩,⟨⟨(R u10 Z1315 10),Z4718,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u110 110),(R (R Z6373 u82 82) u105 105),(R (R (R Z2185 u74 74) u105 105) u110 110),(R (R (R Z2185 u74 74) u105 105) u110 110)⟩,⟨Z3073,(R (R Z7114 u21 21) u85 85),Z3073,Z3073⟩,⟨Z3860,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3884,(R (R Z7657 u21 21) u85 85),(R u65 Z62 65)⟩,⟨Z1372,Z4960,Z1372,Z1372⟩,⟨Z2233,(R (R Z6472 u21 21) u85 85),Z2233,Z2233⟩,⟨Z3108,Z7142,Z3108,Z3108⟩⟩,⟨⟨Z386,Z4166,(R Z7727 u89 89),Z386⟩,⟨(R u96 Z1546 96),Z5368,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2407 48),Z6776,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7352 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z705,Z4406,Z705,Z705⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),Z5557,(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,⟨Z2734,Z6869,Z2734,Z2734⟩,⟨Z3503,(R (R Z7493 u82 82) u83 83),Z3503,Z3503⟩⟩,⟨⟨(R Z1145 u85 85),Z4594,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z1974 u110 110),Z5799,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7000 u98 98),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3706,(R (R (R (R Z7571 u21 21) u83 83) u85 85) u105 105),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4024,(R (R Z7673 u21 21) u85 85),(R Z189 u67 67)⟩,⟨(R (R Z1412 u83 83) u89 89),Z5014,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2255 48),(R Z6556 u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3147,Z7163,Z3147,Z3147⟩⟩,⟨⟨(R u10 Z478 10),Z4272,(R Z7757 u98 98),(R u10 Z478 10)⟩,⟨(R u32 Z1579 32),Z5421,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2473 112),(R (R (R Z6806 u21 21) u83 83) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3331,Z7375,Z3331,Z3331⟩⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z4450,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,⟨Z1853,Z5610,Z1853,Z1853⟩,⟨(R Z2781 u117 117),(R Z6932 u82 82),(R Z2781 u117 117),(R Z2781 u117 117)⟩,⟨Z3560,(R (R (R Z7511 u21 21) u82 82) u85 85),Z3560,Z3560⟩⟩,⟨⟨(R u32 Z1203 32),(R Z4642 u103 103),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2041 48),Z5870,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2997,Z7032,Z2997,Z2997⟩,⟨Z3767,(R (R (R Z7590 u83 83) u98 98) u105 105),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z262,Z4072,(R (R Z7689 u89 89) u98 98),Z262⟩,⟨(R u96 Z1450 96),Z5117,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2302,Z6675,Z2302,Z2302⟩,⟨Z3202,(R Z7316 u82 82),Z3202,Z3202⟩⟩,⟨⟨(R Z562 u67 67),Z4314,Z7783,(R Z562 u67 67)⟩,⟨(R u32 Z1639 32),Z5444,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2549 113),(R (R Z6824 u21 21) u85 85),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3397,(R Z7415 u83 83),Z3397,Z3397⟩⟩,⟨⟨(R Z958 u51 51),Z4494,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1881,Z5652,Z1881,Z1881⟩,⟨(R (R (R Z2839 u103 103) u115 115) u117 117),(R Z6962 u83 83),(R (R (R Z2839 u103 103) u115 115) u117 117),(R (R (R Z2839 u103 103) u115 115) u117 117)⟩,⟨Z3620,(R (R Z7528 u82 82) u98 98),Z3620,Z3620⟩⟩,⟨⟨(R u96 Z1242 96),Z4686,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6132 u98 98),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3035,(R Z7101 u83 83),Z3035,Z3035⟩,⟨Z3831,(R (R Z7617 u83 83) u105 105),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z300,Z4116,(R Z7706 u89 89),Z300⟩,⟨Z1508,Z5172,Z1508,Z1508⟩,⟨(R (R Z2346 u105 105) u110 110),(R (R Z6736 u21 21) u85 85),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,⟨Z3249,(R (R Z7335 u21 21) u85 85),Z3249,Z3249⟩⟩,⟨⟨Z628,Z4354,Z7816,Z628⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5478,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2670,(R Z6843 u98 98),Z2670,Z2670⟩,⟨Z3446,(R Z7438 u89 89),Z3446,Z3446⟩⟩,⟨⟨Z1034,Z4538,Z1034,Z1034⟩,⟨Z1930,Z5724,Z1930,Z1930⟩,⟨Z2882,(R (R Z6980 u21 21) u85 85),Z2882,Z2882⟩,⟨Z3665,(R (R Z7547 u82 82) u105 105),Z3665,Z3665⟩⟩,⟨⟨(R u10 Z1324 10),Z4732,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2191,(R Z6393 u82 82),Z2191,Z2191⟩,⟨Z3080,(R (R Z7118 u89 89) u98 98),Z3080,Z3080⟩,⟨Z3864,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3976,(R (R Z7661 u21 21) u85 85),Z159⟩,⟨Z1376,Z4982,Z1376,Z1376⟩,⟨(R Z2237 u105 105),(R (R Z6488 u21 21) u85 85),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3115,Z7147,Z3115,Z3115⟩⟩,⟨⟨Z395,Z4178,(R Z7733 u98 98),Z395⟩,⟨(R u96 Z1556 96),(R Z5382 u103 103),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 (R u79 Z2431 79) 112),Z6792,(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,⟨Z3317,(R Z7357 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z4422,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨Z1821,Z5581,Z1821,Z1821⟩,⟨Z2744,Z6874,Z2744,Z2744⟩,⟨Z3515,(R (R Z7498 u82 82) u83 83),Z3515,Z3515⟩⟩,⟨⟨Z1154,Z4605,Z1154,Z1154⟩,⟨Z1989,Z5813,Z1989,Z1989⟩,⟨Z2978,(R Z7009 u105 105),Z2978,Z2978⟩,⟨Z3735,(R (R (R Z7575 u21 21) u83 83) u85 85),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4032,(R (R Z7677 u21 21) u85 85),(R u1 Z195 1)⟩,⟨(R u32 Z1419 32),Z5022,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2269 112),Z6572,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3156 u117 117),Z7168,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4280,(R Z7768 u98 98),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u96 (R u79 Z1601 79) 96),Z5431,(R u96 (R u79 Z1601 79) 96),(R u96 (R u79 Z1601 79) 96)⟩,⟨(R u112 Z2482 112),(R Z6810 u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3339,Z7386,Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4462,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1865 u98 98),Z5619,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2787,(R (R Z6946 u82 82) u83 83),Z2787,Z2787⟩,⟨Z3575,(R (R (R Z7515 u82 82) u89 89) u105 105),Z3575,Z3575⟩⟩,⟨⟨(R u32 Z1212 32),Z4656,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),Z5955,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3006,Z7059,Z3006,Z3006⟩,⟨Z3774,(R Z7597 u83 83),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4080,(R (R Z7693 u89 89) u98 98),(R Z272 u2 2)⟩,⟨(R u96 Z1457 96),Z5126,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2313,Z6701,Z2313,Z2313⟩,⟨(R Z3208 u110 110),(R (R Z7321 u83 83) u89 89),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z599,Z4322,Z7791,Z599⟩,⟨(R u96 Z1645 96),Z5454,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2628,(R (R Z6828 u21 21) u85 85),Z2628,Z2628⟩,⟨Z3418,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3418,Z3418⟩⟩,⟨⟨Z989,Z4506,Z989,Z989⟩,⟨Z1891,Z5665,Z1891,Z1891⟩,⟨Z2862,(R Z6966 u83 83),Z2862,Z2862⟩,⟨Z3637,(R Z7533 u82 82),Z3637,Z3637⟩⟩,⟨⟨Z1250,Z4694,Z1250,Z1250⟩,⟨Z2144,(R (R Z6304 u21 21) u85 85),Z2144,Z2144⟩,⟨(R Z3046 u115 115),(R Z7105 u83 83),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z3848,(R Z7628 u83 83),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4130,(R Z7710 u89 89),(R u79 Z334 79)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5192,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2352 48),Z6740,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3254,(R (R Z7339 u21 21) u85 85),Z3254,Z3254⟩⟩,⟨⟨(R (R Z644 u9 9) u15 15),Z4370,(R Z7824 u105 105),(R (R Z644 u9 9) u15 15)⟩,⟨(R Z1733 u50 50),(R Z5486 u103 103),(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨Z2674,Z6851,Z2674,Z2674⟩,⟨Z3455,(R Z7451 u98 98),Z3455,Z3455⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4554,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1936,Z5743,Z1936,Z1936⟩,⟨Z2890,(R Z6986 u89 89),Z2890,Z2890⟩,⟨Z3672,(R Z7552 u82 82),Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4911,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2202,(R (R (R Z6449 u21 21) u85 85) u89 89),Z2202,Z2202⟩,⟨Z3087,(R Z7124 u89 89),Z3087,Z3087⟩,⟨Z3871,(R (R (R (R Z7645 u21 21) u85 85) u98 98) u105 105),Z3871,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3994,(R (R Z7665 u21 21) u85 85),(R (R Z164 u2 2) u3 3)⟩,⟨Z1383,Z4991,Z1383,Z1383⟩,⟨(R Z2241 u105 105),(R Z6524 u89 89),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R Z3126 u57 57),(R Z7153 u105 105),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z403 u80 80),Z4254,(R (R Z7741 u98 98) u105 105),(R Z403 u80 80)⟩,⟨(R u96 Z1560 96),Z5386,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2456 48),(R (R Z6796 u82 82) u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3321,(R Z7361 u98 98),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z764 79),Z4432,(R u79 Z764 79),(R u79 Z764 79)⟩,⟨Z1834,Z5588,Z1834,Z1834⟩,⟨Z2754,(R (R Z6889 u21 21) u85 85),Z2754,Z2754⟩,⟨Z3534,(R (R (R Z7503 u21 21) u82 82) u85 85),Z3534,Z3534⟩⟩,⟨⟨Z1184,Z4618,Z1184,Z1184⟩,⟨Z1996,(R Z5833 u103 103),Z1996,Z1996⟩,⟨Z2988,(R Z7019 u105 105),Z2988,Z2988⟩,⟨Z3758,(R (R Z7579 u83 83) u89 89),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4046,(R (R Z7681 u21 21) u85 85),(R u1 Z207 1)⟩,⟨(R u32 Z1426 32),Z5056,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2279 112),Z6608,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3179,(R (R Z7307 u82 82) u83 83),Z3179,Z3179⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4290,Z7774,(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1605 96),(R Z5435 u103 103),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6815 u83 83),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3359,(R (R (R Z7399 u21 21) u82 82) u85 85),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4474,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1869,Z5634,Z1869,Z1869⟩,⟨Z2797,(R Z6951 u82 82),Z2797,Z2797⟩,⟨Z3596,(R (R Z7519 u82 82) u89 89),Z3596,Z3596⟩⟩,⟨⟨(R u32 Z1219 32),Z4664,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),(R (R Z6053 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z7083 u21 21) u82 82) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3813,(R Z7601 u83 83),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z289,(R Z4090 u103 103),(R (R Z7698 u89 89) u105 105),Z289⟩,⟨Z1472,Z5137,Z1472,Z1472⟩,⟨Z2319,(R (R Z6719 u21 21) u85 85),Z2319,Z2319⟩,⟨Z3223,(R (R Z7325 u83 83) u105 105),Z3223,Z3223⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4334,(R Z7797 u105 105),(R (R Z612 u74 74) u80 80)⟩,⟨(R u96 Z1651 96),Z5466,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2648,(R (R Z6832 u89 89) u105 105),Z2648,Z2648⟩,⟨Z3428,(R (R (R Z7427 u21 21) u85 85) u105 105),Z3428,Z3428⟩⟩,⟨⟨Z993,Z4514,Z993,Z993⟩,⟨Z1896,(R Z5686 u103 103),Z1896,Z1896⟩,⟨Z2867,(R (R (R Z6972 u21 21) u85 85) u98 98),Z2867,Z2867⟩,⟨Z3644,(R Z7538 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z4710,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u10 Z2155 10),(R (R Z6357 u82 82) u89 89),(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨(R Z3051 u115 115),(R (R Z7110 u21 21) u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z3856,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z375,Z4146,(R (R Z7715 u89 89) u105 105),Z375⟩,⟨(R u32 Z1522 32),Z5345,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2362 48),(R Z6765 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3260,(R (R Z7343 u89 89) u98 98),Z3260,Z3260⟩⟩,⟨⟨Z654,Z4382,Z7833,Z654⟩,⟨(R (R Z1737 u2 2) u50 50),Z5493,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R Z2678 u115 115),Z6855,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3489,Z7462,Z3489,Z3489⟩⟩,⟨⟨Z1113,Z4564,Z1113,Z1113⟩,⟨Z1948,Z5759,Z1948,Z1948⟩,⟨(R u113 Z2924 113),(R Z6990 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3683,(R Z7558 u82 82),Z3683,Z3683⟩⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4920,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2209,(R (R (R Z6456 u21 21) u85 85) u98 98),Z2209,Z2209⟩,⟨Z3094,(R Z7129 u98 98),Z3094,Z3094⟩,⟨Z3875,(R (R (R Z7649 u21 21) u85 85) u98 98),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43103 ok43103)
