import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s14407 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 945838390623158294) (lf 2113540) (lf 2113540)) (lf 1548465) (lf 3309867) (lf 141303619993626)) (node (node (lf 46732801187861) (lf 91270471958566) (lf 46732801187861) (lf 46732801187861)) (lf 119861130461395) (lf 3473789) (lf 134149545558024)) (node (node (lf 98967590600869) (lf 97863917453362) (lf 98967590600869) (lf 98967590600869)) (lf 17114587295) (lf 7527109338470707314718) (lf 76974001389580)) (node (lf 134702591025317) (lf 1702429936633724986) (lf 9372081014206750490710) (lf 97867541135380))) (node (node (node (lf 92369178460297) (lf 945838393307840534) (lf 92369178460297) (lf 92369178460297)) (lf 1459212463857270788) (lf 3506497) (lf 108856349114401)) (node (node (lf 13745439023113) (lf 108862657904710) (lf 13745439023113) (lf 13745439023113)) (lf 14430036119) (lf 9297996761853464100880) (lf 693629116787933192)) (node (node (lf 11342766245) (lf 115456908869706) (lf 11342766245) (lf 11342766245)) (lf 16644964552) (lf 9371765739143089799212) (lf 945832893065019404)) (node (lf 3825639449) (lf 2105597) (lf 134151224229896) (lf 108856349114388))) (node (node (node (lf 112161730035853) (lf 747682207921127450) (lf 112161730035853) (lf 112161730035853)) (lf 1486237360290627659) (lf 3293523) (lf 108862456283206)) (node (node (lf 14698127515) (lf 801732001324744742) (lf 14698127515) (lf 14698127515)) (lf 67626341195803) (lf 9372080980121890029592) (lf 74771757088776)) (node (lf 12684992677) (lf 62129856700463) (lf 9372080992216517935150) (lf 747675606019375118)) (node (lf 67623924883483) (lf 3514795) (lf 88521021014036) (lf 115454224449556))) (node (node (node (lf 79724190736521) (lf 1098987171064889370) (lf 79724190736521) (lf 79724190736521)) (lf 122059751022790) (lf 3457393) (lf 7305541231908302716936)) (node (node (lf 52231030431771) (lf 945864778902454314) (lf 52231030431771) (lf 52231030431771)) (lf 8389369933) (lf 7527109337371195686940) (lf 134149546000392)) (node (lf 7583703057) (lf 17047683254) (lf 8855419042361449857082) (lf 945838390622994452)) (node (lf 4228341791) (lf 3277079) (lf 1157516373765963798) (lf 90170020151318)))) (node (node (node (node (lf 1409392645) (lf 7305712376390724501526) (lf 1409392645) (lf 1409392645)) (lf 1515681) (lf 3457325) (lf 17248321578)) (node (node (lf 1237015) (lf 115459727441962) (lf 1237015) (lf 1237015)) (lf 134705007206611) (lf 8043465042451602014224) (lf 675614713715015688)) (node (node (lf 1368103) (lf 1098993769745367090) (lf 1368103) (lf 1368103)) (lf 106390194915959185433296928) (lf 9297996769550045495326) (lf 6125012663782550487052)) (node (lf 1098981675520925860) (lf 1711438235534327868) (lf 9372063014101892137072) (lf 11006754836))) (node (node (node (lf 24740957921293) (lf 90170288586778) (lf 24740957921293) (lf 24740957921293)) (lf 179226167328839) (lf 3260743) (lf 115459526115370)) (node (node (lf 972878685320454294) (lf 16375906378) (lf 972878685320454294) (lf 972878685320454294)) (lf 8120901719) (lf 9371927853336512643088) (lf 891802895300214792)) (node (node (lf 11342749833) (lf 16375562350) (lf 11342749833) (lf 11342749833)) (lf 2072817) (lf 9298140892434703007788) (lf 7305712370893166362636)) (node (lf 12416639157) (lf 3195139) (lf 76968632786956) (lf 16374906900))) (node (node (node (lf 43432789811215) (lf 84667361738778) (lf 43432789811215) (lf 43432789811215)) (lf 1679437) (lf 3318163) (lf 17247879242)) (node (node (lf 33537051025429) (lf 945847186716442662) (lf 33537051025429) (lf 33537051025429)) (lf 67626072629275) (lf 8043492070646436053020) (lf 74774978314248)) (node (lf 26941189349415) (lf 1648386740299874350) (lf 9372026952319524274228) (lf 7748380186566983991310)) (node (lf 104466155454618) (lf 3293449) (lf 97867339808788) (lf 134154512121876))) (node (node (node (lf 7674638256168252833928) (lf 134150753959962) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7583965261) (lf 3408249) (lf 630578722809937928)) (node (node (lf 8191210140627843104918) (lf 16375169066) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16980353237) (lf 9297996768450533867548) (lf 945830696726446088)) (node (lf 1466419) (lf 1693423836756377656) (lf 9298239979323086733370) (lf 90170288455700)) (node (lf 17114325179) (lf 3277083) (lf 141303619960854) (lf 945846091768283158)))) (node (node (node (node (lf 40133852274697) (lf 801723205231722518) (lf 40133852274697) (lf 40133852274697)) (lf 2105505) (lf 3277107) (lf 17248977060)) (node (node (lf 10671562903) (lf 891810593760657458) (lf 10671562903) (lf 10671562903)) (lf 134155184308437) (lf 9371648630159615164432) (lf 7748308125674411048968)) (node (node (lf 161631833538599) (lf 134152364965938) (lf 161631833538599) (lf 161631833538599)) (lf 1826977) (lf 9150566932148176764958) (lf 7748326142271943819276)) (node (lf 30239992635415) (lf 2089087) (lf 1157502079175065608) (lf 801731996492808212))) (node (node (node (lf 9887652997286160605188) (lf 945846092036718618) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 14362984647) (lf 3244363) (lf 17247879210)) (node (node (lf 32437673631771) (lf 11006853230) (lf 32437673631771) (lf 32437673631771)) (lf 14564368585) (lf 6862891440528599253016) (lf 747672307753074696)) (node (lf 163830319906859) (lf 2072749) (lf 7822257252446690033710) (lf 801717707673583628)) (node (lf 12416524441) (lf 3260675) (lf 134151224262668) (lf 945853783786012692))) (node (node (node (lf 95668115996815) (lf 84670582964250) (lf 95668115996815) (lf 95668115996815)) (lf 120960239378572) (lf 3490145) (lf 17248977006)) (node (node (lf 85837127663781805736280076) (lf 945847189400862758) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 120960977617050) (lf 9371657643955939688476) (lf 801715507845021704)) (node (lf 61026049777679) (lf 139104664330421) (lf 9371900852629469298742) (lf 945833995261329422)) (node (lf 8389107771) (lf 3211535) (lf 115454224113684) (lf 738675011350642710))) (node (node (node (lf 1466523) (lf 84670583521306) (lf 1466523) (lf 1466523)) (lf 14027448521) (lf 3506553) (lf 90169080446984)) (node (node (lf 270365) (lf 115456908869674) (lf 270365) (lf 270365)) (lf 8523604059) (lf 8855419025868775440412) (lf 675616911396077580)) (node (lf 168229171806259) (lf 16712114361) (lf 9372081006510169096264) (lf 891797393312530452)) (node (lf 17114325167) (lf 3359007) (lf 88521021145114) (lf 6567788570245471715350)))) (node (node (node (node (lf 92919001391241) (lf 134150485524502) (lf 92919001391241) (lf 92919001391241)) (lf 598021) (lf 3350935) (lf 141298385141798)) (node (node (lf 118209782161559) (lf 134152365310002) (lf 118209782161559) (lf 118209782161559)) (lf 14564384967) (lf 6862999522521609830416) (lf 6125012661583527231496)) (node (node (lf 12215238823) (lf 1098993771087544390) (lf 12215238823) (lf 12215238823)) (lf 2105553) (lf 9372080983420424912926) (lf 7748380185467472363532)) (node (lf 12282290327) (lf 1056893) (lf 801729253485199368) (lf 91266847391764))) (node (node (node (lf 112711552868493) (lf 6567788572444494970906) (lf 112711552868493) (lf 112711552868493)) (lf 13490512009) (lf 3391821) (lf 1157540564901183538)) (node (node (lf 1270064574955225115) (lf 945847186716180518) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 16711884953) (lf 9371765728147973521432) (lf 7748380183268449107976)) (node (lf 33538124898317) (lf 16980222125) (lf 8855419035764380090414) (lf 76974001831948)) (node (lf 67624059232283) (lf 3350935) (lf 141296773971982) (lf 108856617779220))) (node (node (node (lf 26939175854093) (lf 1098976175948447770) (lf 26939175854093) (lf 26939175854093)) (lf 43435743043599) (lf 3285391) (lf 630578715964833800)) (node (node (lf 990895282853224588) (lf 97863917256746) (lf 990895282853224588) (lf 990895282853224588)) (lf 8389369947) (lf 9371720694350722990108) (lf 7748524298456525225992)) (node (lf 3288702993) (lf 138554908508340) (lf 8043708259921224646714) (lf 82466190835732)) (node (lf 8389107741) (lf 3490065) (lf 17248976916) (lf 693636813369327638))) (node (node (node (lf 29139004497941) (lf 91270471565350) (lf 29139004497941) (lf 29139004497941)) (lf 185823237144659) (lf 3277179) (lf 891787497707831304)) (node (node (lf 1319069) (lf 7748524321546269409330) (lf 1319069) (lf 1319069)) (lf 14967070927) (lf 9372026939125384740892) (lf 891789696731086860)) (node (lf 33538661834773) (lf 68727731871803) (lf 9371927887421373104206) (lf 134150753566740)) (node (lf 96718788214909369626001440) (lf 3424553) (lf 1157540563290570778) (lf 747680009703178262))))) (node (node (node (node (node (lf 872488965) (lf 82470754402326) (lf 872488965) (lf 872488965)) (lf 1548449) (lf 3326251) (lf 88521021800474)) (node (node (lf 10182836931263069331460) (lf 97867541135402) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 1744981) (lf 3506557) (lf 74774978134024)) (node (node (lf 11544101029) (lf 134152364572722) (lf 11544101029) (lf 11544101029)) (lf 778329) (lf 8043618172535514284062) (lf 6124994649384040972300)) (node (lf 134702859460773) (lf 2072701) (lf 9298239996915272777818) (lf 108862657576980))) (node (node (node (lf 109962438246537) (lf 82471560265750) (lf 109962438246537) (lf 109962438246537)) (lf 1630279) (lf 3522881) (lf 108862456250410)) (node (node (lf 84628054252200188107210772) (lf 108862658003014) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8191327264458147414166) (lf 9371783738148436525072) (lf 693629117593239560)) (node (node (lf 11342766217) (lf 8188182602) (lf 11342766217) (lf 11342766217)) (lf 16644964520) (lf 8043618180232095678508) (lf 76973196263436)) (node (lf 8120639541) (lf 2105593) (lf 141303619846152) (lf 4966400020))) (node (node (node (lf 918828892453732493) (lf 747682208726433818) (lf 918828892453732493) (lf 918828892453732493)) (lf 181424653697099) (lf 3342675) (lf 141300532330566)) (node (node (lf 981886983952629915) (lf 891803990651093030) (lf 981886983952629915) (lf 981886983952629915)) (lf 67626072694859) (lf 6346391615862070296604) (lf 945830694041763848)) (node (lf 11611185293) (lf 69826438094895) (lf 9371765743541136310324) (lf 693632412906897422)) (node (lf 104466222637234) (lf 3547567) (lf 2818842644) (lf 7382581268))) (node (node (node (lf 114908697059469) (lf 891797396802551834) (lf 114908697059469) (lf 114908697059469)) (lf 122059751022734) (lf 3482023) (lf 630578719588712456)) (node (node (lf 86441664369572614550798350) (lf 134153706717226) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 8389369885) (lf 8043618171436002656284) (lf 74774978576392)) (node (lf 11879702701) (lf 16644751542) (lf 9150566947541339553850) (lf 82470754238484)) (node (lf 8523341883) (lf 3408153) (lf 141297310842902) (lf 801730903692165142)))) (node (node (node (node (lf 106501) (lf 801723202010497046) (lf 106501) (lf 106501)) (lf 2105529) (lf 3506477) (lf 141300533067846)) (node (node (lf 30238650343447) (lf 11006754858) (lf 30238650343447) (lf 30238650343447)) (lf 120960776315090) (lf 5829873768000938803216) (lf 6567716504954852261896)) (node (node (lf 30239724216359) (lf 945853786470629426) (lf 30239724216359) (lf 30239724216359)) (lf 1827037) (lf 9371783745845017919518) (lf 693631311247785996)) (node (lf 1499191) (lf 16980549853) (lf 9372081028500401651824) (lf 16375906324))) (node (node (node (lf 42333143965709) (lf 801730903960600602) (lf 42333143965709) (lf 42333143965709)) (lf 118211393167559) (lf 3293511) (lf 115457378631722)) (node (node (lf 7969822190145161576584) (lf 11006853194) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8120901705) (lf 9372026932528314974224) (lf 90169080889352)) (node (lf 6789194545579406164104) (lf 1974477) (lf 9371927868729675431980) (lf 801717704452358156)) (node (lf 12416639129) (lf 3219847) (lf 945832893064945676) (lf 8187625492))) (node (node (node (lf 1216014782356914191) (lf 945840589646413850) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 5167996941) (lf 3408225) (lf 16375881802)) (node (node (lf 51129237069845) (lf 134151559266342) (lf 51129237069845) (lf 51129237069845)) (lf 122060556427474) (lf 8855148809891132719132) (lf 7305712368694143107080)) (node (lf 25841409253391) (lf 1974385) (lf 9372080995515052818484) (lf 747675611656667150)) (node (lf 4094124085) (lf 3326217) (lf 141299189956628) (lf 115456908869652))) (node (node (node (lf 1269911) (lf 84670583226394) (lf 1269911) (lf 1269911)) (lf 5436448785) (lf 3424633) (lf 6124958618387998687240)) (node (node (lf 8191210140627843104910) (lf 8187887658) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14832803997) (lf 9371783744745506291740) (lf 134149546295304)) (node (lf 32439284441139) (lf 1693423836756377656) (lf 9372080998813587701818) (lf 747682203089190932)) (node (lf 12819292335) (lf 3375389) (lf 88520753365014) (lf 90170020708374)))) (node (node (node (node (lf 9740205143287027277828) (lf 891795194558070806) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 9445588753034933305504) (lf 3309875) (lf 141298384584742)) (node (node (lf 12282175639) (lf 97867541332018) (lf 12282175639) (lf 12282175639)) (lf 1761367) (lf 6862900443329807499280) (lf 675614718278418440)) (node (node (lf 100617059377319) (lf 945864778902487110) (lf 100617059377319) (lf 100617059377319)) (lf 2105565) (lf 9298140884738121613342) (lf 693631316616495116)) (node (lf 12416639127) (lf 140754602934462) (lf 88519813005320) (lf 891803990382395412))) (node (node (node (lf 9887797112474236461060) (lf 90170289143834) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1646665) (lf 3260747) (lf 16375881770)) (node (node (lf 50029859676187) (lf 16375906426) (lf 50029859676187) (lf 50029859676187)) (lf 16711885013) (lf 8043483061248158040088) (lf 6567788562548890320904)) (node (lf 163831125213227) (lf 16980517069) (lf 8043618181331607306286) (lf 891789699415851020)) (node (lf 16711622809) (lf 3293443) (lf 141303619878924) (lf 97863917256724))) (node (node (node (lf 113261375783055) (lf 7305712378589747757082) (lf 113261375783055) (lf 113261375783055)) (lf 1695823) (lf 3514795) (lf 17247977582)) (node (node (lf 85837127663781805736230924) (lf 891810587452260394) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 122060489244826) (lf 6862963500321660567580) (lf 1098976174740488200)) (node (lf 104465417232550) (lf 138555110105300) (lf 9372026953419035902006) (lf 693636807732150292)) (node (lf 4094074909) (lf 3244303) (lf 115459526115348) (lf 6125012669280108625942))) (node (node (node (lf 1728667) (lf 134150754353178) (lf 1728667) (lf 1728667)) (lf 14027432081) (lf 3187075) (lf 747672307484491784)) (node (node (lf 270361) (lf 16375463978) (lf 270361) (lf 270361)) (lf 6376087583) (lf 9150566931048665137180) (lf 693631310173995020)) (node (lf 12282405043) (lf 2039993) (lf 9371927886321861476428) (lf 84667361607700)) (node (lf 17114325151) (lf 3408159) (lf 801729254693158938) (lf 747680006481952790)))) (node (node (node (node (lf 110511187435657) (lf 82471559970838) (lf 110511187435657) (lf 110511187435657)) (lf 696397) (lf 3408193) (lf 141303620091942)) (node (node (lf 12282224791) (lf 97867541725234) (lf 12282224791) (lf 12282224791)) (lf 14967038163) (lf 8043591143241168617488) (lf 693629112224530440)) (node (node (lf 1384489) (lf 108859839332422) (lf 1384489) (lf 1384489)) (lf 9445732885817342951584) (lf 9371765736944066543656) (lf 801717702841679884)) (node (lf 7010591510958326464662) (lf 1056889) (lf 945844441561317384) (lf 134151558971412))) (node (node (node (lf 94568470151309) (lf 7305658335394219212826) (lf 94568470151309) (lf 94568470151309)) (lf 972891882211819656) (lf 3195219) (lf 141299190448178)) (node (node (lf 1270064576834273307) (lf 7305712385186817523750) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 1794139) (lf 8043618169236979400728) (lf 747672313121783816)) (node (lf 11068316686594672508940) (lf 138554572898476) (lf 9298140893534214635566) (lf 945832894944395276)) (node (lf 32439015923739) (lf 3416479) (lf 141296774234126) (lf 108859033698324))) (node (node (node (lf 26939175854089) (lf 801725404254978074) (lf 26939175854089) (lf 26939175854089)) (lf 61028197556239) (lf 3309935) (lf 5534653800828964536328)) (node (node (lf 17044242358287) (lf 134152364376106) (lf 17044242358287) (lf 17044242358287)) (lf 6241869853) (lf 8043564128240474112028) (lf 1098987169856929800)) (node (lf 7583703085) (lf 1135043461982617780) (lf 9298086856935755857978) (lf 801723200399654932)) (node (lf 12685058221) (lf 3277077) (lf 10805526548) (lf 1098962981540282390))) (node (node (node (lf 46731190542357) (lf 945847192219435046) (lf 46731190542357) (lf 46731190542357)) (lf 185823505580115) (lf 3342715) (lf 74771756908552)) (node (node (lf 1319065) (lf 891810590136778802) (lf 1319065) (lf 1319065)) (lf 17114587351) (lf 9372080982320913285148) (lf 76970780164108)) (node (lf 1387141674337476628) (lf 69827243499579) (lf 9372026969911710318676) (lf 84670582833172)) (node (lf 1564861) (lf 3195179) (lf 88521021702170) (lf 801723200399818774))))) (node (node (node (node (node (lf 1409359877) (lf 134150485262358) (lf 1409359877) (lf 1409359877)) (lf 2105533) (lf 3391789) (lf 141298385584166)) (node (node (lf 10182981046451145187332) (lf 108862657577002) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 5704933397) (lf 3383707) (lf 5682272789415183171592)) (node (node (lf 12080971941) (lf 97864722759730) (lf 12080971941) (lf 12080971941)) (lf 761937) (lf 8855274911780210950174) (lf 675616918106980364)) (node (lf 846777897163571364) (lf 1711438235534573660) (lf 9372026973210245202010) (lf 11006459924))) (node (node (node (lf 109962438312073) (lf 134150485917718) (lf 109962438312073) (lf 109962438312073)) (lf 179225630408775) (lf 3342661) (lf 4966400033)) (node (node (lf 84628054252200188107194376) (lf 115459727441994) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 5973401685) (lf 8043735258429244735504) (lf 90169080627208)) (node (node (lf 11879653541) (lf 134154512351314) (lf 11879653541) (lf 11879653541)) (lf 16644636840) (lf 9371783753541599313964) (lf 134149814173708)) (node (lf 8120639529) (lf 2105585) (lf 1157507577001721868) (lf 115454224187412))) (node (node (node (lf 1171471) (lf 801725399423074330) (lf 1171471) (lf 1171471)) (lf 181425459003467) (lf 3424597) (lf 141300532625478)) (node (node (lf 1286173) (lf 7748524314949199642662) (lf 1286173) (lf 1286173)) (lf 50033349713947) (lf 6862900449926877265948) (lf 74774173007880)) (node (lf 846773498580074636) (lf 1648386740367253550) (lf 8043618184630142189620) (lf 747675606287958030)) (node (lf 104466222637210) (lf 3178761) (lf 10804871188) (lf 16375169044))) (node (node (node (lf 7674638256168252850316) (lf 945840589646675994) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 5436465169) (lf 3506545) (lf 7748263089678137262088)) (node (node (lf 86441664369572614550765582) (lf 108859839004714) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 14832853197) (lf 8855274910680699322396) (lf 945830695921139720)) (node (lf 11879686313) (lf 139654621479094) (lf 9298140900131284402234) (lf 134150485098516)) (node (lf 4228309023) (lf 3490073) (lf 945844442500841494) (lf 891802896239738902)))) (node (node (node (node (lf 172037) (lf 801723204426416150) (lf 172037) (lf 172037)) (lf 1450145) (lf 3195187) (lf 17248321610)) (node (node (lf 1252030385236410391) (lf 16375906346) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 1098999269854716114) (lf 6862891436130552741904) (lf 7305586267904576503816)) (node (node (lf 161631296618535) (lf 134152364867634) (lf 161631296618535) (lf 161631296618535)) (lf 1827033) (lf 8043699237328807100446) (lf 6567734521552385032204)) (node (lf 31339772796967) (lf 16980549821) (lf 9372081032898448162936) (lf 11006853140))) (node (node (node (lf 42334217707533) (lf 891802896508174362) (lf 42334217707533) (lf 42334217707533)) (lf 13826064583) (lf 3342663) (lf 141301337702442)) (node (node (lf 972878685320454280) (lf 115459727671378) (lf 972878685320454280) (lf 972878685320454280)) (lf 8120901657) (lf 9372080975723843518480) (lf 945846090828759048)) (node (lf 32438747504683) (lf 1974445) (lf 9372026947921477763116) (lf 7748434228663000907788)) (node (lf 16711622839) (lf 3227907) (lf 945832896219463692) (lf 891810587452260372))) (node (node (node (lf 1216014783430656015) (lf 84669777657882) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 12249052440094493458444) (lf 3440993) (lf 141301337931858)) (node (node (lf 51129237069837) (lf 945847188595556390) (lf 51129237069837) (lf 51129237069837)) (lf 999920078253867162) (lf 9150296715071022415900) (lf 801715505429102600)) (node (lf 61026049810471) (lf 1657395039200477232) (lf 9371783759039157452854) (lf 945833992576647182)) (node (lf 4094124077) (lf 3178765) (lf 108862456250388) (lf 16375463956))) (node (node (node (lf 1466519) (lf 945840591525789722) (lf 1466519) (lf 1466519)) (lf 5436416017) (lf 3449251) (lf 675614712372822024)) (node (node (lf 1318945) (lf 115456103563306) (lf 1318945) (lf 1318945)) (lf 16980353181) (lf 8043699236229295472668) (lf 74774978871304)) (node (lf 168228903354419) (lf 1693423836756377656) (lf 9371927884122838220872) (lf 84665214124052)) (node (lf 17114325175) (lf 3391773) (lf 90170759266330) (lf 90170020806678)))) (node (node (node (node (lf 9740205152083120300036) (lf 891795197779296278) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 630857) (lf 3326259) (lf 141298384846886)) (node (node (lf 14429659287) (lf 945853789289201714) (lf 14429659287) (lf 14429659287)) (lf 47834326425623) (lf 8043492064049366286352) (lf 1098960781577469960)) (node (node (lf 11678318759) (lf 108859033731142) (lf 11678318759) (lf 11678318759)) (lf 1810593) (lf 9371927861033094037534) (lf 747674506776330252)) (node (lf 12282388647) (lf 2105473) (lf 141296371138568) (lf 91264431472660))) (node (node (node (lf 9887797121271134789636) (lf 90170289242138) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4899528713) (lf 3293515) (lf 17248976938)) (node (node (lf 50031738724379) (lf 801731996492840998) (lf 50031738724379) (lf 50031738724379)) (lf 16711885001) (lf 6862900447727854010392) (lf 7305658325498614562824)) (node (lf 163831125229611) (lf 16980517037) (lf 9297996778346138517550) (lf 891789700221157388)) (node (lf 1531963) (lf 3318163) (lf 88520082276364) (lf 134152364376084))) (node (node (node (lf 113261375897743) (lf 801725401033752602) (lf 113261375897743) (lf 113261375897743)) (lf 44535523139655) (lf 3539297) (lf 16375881850)) (node (node (lf 846764701413228684) (lf 97861501337642) (lf 846764701413228684) (lf 846764701413228684)) (lf 6241869909) (lf 8043555121041219354652) (lf 801715508650328072)) (node (lf 3288719405) (lf 138555110105268) (lf 9372080996614564446262) (lf 90170019987476)) (node (lf 4094009373) (lf 3293455) (lf 115457378631700) (lf 693636808805924886))) (node (node (node (lf 1728691) (lf 801732004143317030) (lf 1728691) (lf 1728691)) (lf 1728595) (lf 3219847) (lf 74769609424904)) (node (node (lf 270353) (lf 16375562282) (lf 270353) (lf 270353)) (lf 6376054815) (lf 9298140883638609985564) (lf 76968632680460)) (node (lf 102266796671155) (lf 69827377979483) (lf 9372081008709192351820) (lf 945840589646282772)) (node (lf 516145) (lf 3211559) (lf 88521021407258) (lf 7748380190965030502422)))) (node (node (node (node (lf 110512261177481) (lf 945838392502534166) (lf 110512261177481) (lf 110512261177481)) (lf 630789) (lf 3440961) (lf 97867339808810)) (node (node (lf 14429708439) (lf 108862657609798) (lf 14429708439) (lf 14429708439)) (lf 14430134471) (lf 7822257235954015617040) (lf 6567734519353361776648)) (node (node (lf 1333096279248805926) (lf 134153707143238) (lf 1333096279248805926) (lf 1333096279248805926)) (lf 16712081609) (lf 9372026945722454507560) (lf 891789696731267084)) (node (lf 3825655861) (lf 1056881) (lf 1157540562082611208) (lf 91267652698132))) (node (node (node (lf 112160656195725) (lf 747682205505208346) (lf 112160656195725) (lf 112160656195725)) (lf 50033081294923) (lf 3227987) (lf 141303620190258)) (node (node (lf 10671595675) (lf 801731998103519270) (lf 10671595675) (lf 10671595675)) (lf 67626206978123) (lf 9371927857734559154200) (lf 801715503818424328)) (node (lf 1351112876781576204) (lf 69826572574799) (lf 9371927869829187059758) (lf 945832895749701644)) (node (lf 67623924949035) (lf 3449251) (lf 141296774529038) (lf 134153706717204))) (node (node (node (lf 82209907429036952849072140) (lf 891797393581326362) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 61028197523471) (lf 3342703) (lf 630578717441228808)) (node (node (lf 52228882915351) (lf 97864722563114) (lf 52228882915351) (lf 52228882915351)) (lf 6241820749) (lf 8043591149838238384156) (lf 891787501197901832)) (node (lf 3288670225) (lf 16711868599) (lf 9371873833230728282170) (lf 891795194289242132)) (node (lf 12685058205) (lf 3326229) (lf 17247977492) (lf 693636814174634006))) (node (node (node (lf 46732801155093) (lf 91270471860262) (lf 46732801155093) (lf 46732801155093)) (lf 185823505596499) (lf 3391869) (lf 945830694041583624)) (node (node (lf 1319057) (lf 891810590942085170) (lf 1319057) (lf 1319057)) (lf 17114587343) (lf 6862963501421172195358) (lf 945832893064839180)) (node (lf 101716973740197) (lf 1702429936701104186) (lf 9372081013107238862932) (lf 91270471270420)) (node (lf 1564833) (lf 3244331) (lf 141297579835418) (lf 891795194289405974))))) (node (node (node (node (node (lf 73733) (lf 82471559708694) (lf 73733) (lf 73733)) (lf 1515697) (lf 3440941) (lf 11006197793)) (node (node (lf 10182981059645284720644) (lf 11006459946) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 12544200349672429731860) (lf 6862873421732043227152) (lf 6124994647185017716744)) (node (node (lf 12081004709) (lf 945853785665323058) (lf 12081004709) (lf 12081004709)) (lf 729169) (lf 9150422816960100646942) (lf 738675010679554060)) (node (lf 1098981675520925874) (lf 1711438235534573628) (lf 9372081016405773746266) (lf 115459727441940))) (node (node (node (lf 1155085) (lf 747687708432056346) (lf 1155085) (lf 1155085)) (lf 179226167279687) (lf 3211591) (lf 17247584298)) (node (node (lf 828750302635278472) (lf 11006754890) (lf 828750302635278472) (lf 828750302635278472)) (lf 5973401673) (lf 9298140877041540218896) (lf 801730902752641032)) (node (node (lf 12416524453) (lf 115456909099090) (lf 12416524453) (lf 12416524453)) (lf 136355549610152) (lf 8855419034664868462636) (lf 76974001569804)) (node (lf 8120639513) (lf 3162371) (lf 725164211797442572) (lf 7382319124))) (node (node (node (lf 25840603766799) (lf 891797393312661530) (lf 25840603766799) (lf 25840603766799)) (lf 181425459019851) (lf 3424599) (lf 108862456676422)) (node (node (lf 15944730714125) (lf 891803993872318502) (lf 15944730714125) (lf 15944730714125)) (lf 67626072694811) (lf 7526983236581629083676) (lf 134149545738248)) (node (lf 1433647) (lf 1648379043718479918) (lf 9371927873127721943092) (lf 6567788565847425204238)) (node (lf 103366643826842) (lf 3211529) (lf 17247322132) (lf 115456103563284))) (node (node (node (lf 7674638256168252850312) (lf 84669777920026) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 5436448841) (lf 3252619) (lf 630578722004631560)) (node (node (lf 105014031999119) (lf 115454224449578) (lf 105014031999119) (lf 105014031999119)) (lf 14832804045) (lf 9150422815860589019164) (lf 1098993766926794760)) (node (lf 16174686381) (lf 17047404726) (lf 9371927876426256826426) (lf 82471559544852)) (node (lf 8523341855) (lf 3244315) (lf 141297311399958) (lf 90170020413462)))) (node (node (node (node (lf 1122313) (lf 1098976175680012310) (lf 1122313) (lf 1122313)) (lf 2105521) (lf 3227955) (lf 17248321646)) (node (node (lf 1252047979033067543) (lf 11006853162) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 134154915848402) (lf 8043483056850111528976) (lf 675614715862499336)) (node (node (lf 161631833489447) (lf 97864723054642) (lf 161631833489447) (lf 161631833489447)) (lf 2105567) (lf 8855419026968287068190) (lf 693631313395269644)) (node (lf 34638307680295) (lf 1153060609204125884) (lf 88521021857818) (lf 91262283989012))) (node (node (node (lf 42334217805837) (lf 90170288848922) (lf 42334217805837) (lf 42334217805837)) (lf 14362935495) (lf 3195211) (lf 7382319137)) (node (node (lf 1269787) (lf 115459727769682) (lf 1269787) (lf 1269787)) (lf 14564384981) (lf 5829873772398985314328) (lf 90169081282568)) (node (lf 1342104577880981547) (lf 2072781) (lf 9372080991117006307372) (lf 801717706868277260)) (node (lf 12416622761) (lf 3252619) (lf 141296640311308) (lf 97861501337620))) (node (node (node (lf 113811198828687) (lf 134150753697818) (lf 113811198828687) (lf 113811198828687)) (lf 14832738445) (lf 3473761) (lf 115459526443090)) (node (node (lf 85837127663781805736280084) (lf 1098993768940060710) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 122060556427418) (lf 9297870667660967264284) (lf 7748434226463977652232)) (node (lf 61026049810447) (lf 1974449) (lf 9371864823832450269238) (lf 78073513197582)) (node (lf 4094124061) (lf 3244301) (lf 10805133332) (lf 8188182548))) (node (node (node (lf 1728663) (lf 945840592331096090) (lf 1728663) (lf 1728663)) (lf 7583965201) (lf 3473785) (lf 693629111150739464)) (node (node (lf 270367) (lf 134154512121898) (lf 270367) (lf 270367)) (lf 6376087639) (lf 8043735265026314502172) (lf 134149546393608)) (node (lf 168229171789875) (lf 2040053) (lf 9372026963314640552008) (lf 801725399422943252)) (node (lf 12819226783) (lf 3490077) (lf 747686059164614682) (lf 747680004334469142)))) (node (node (node (node (lf 9740205152083657170948) (lf 82470754664470) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 696393) (lf 3391797) (lf 1157540564095877158)) (node (node (lf 118208171548823) (lf 97867541626930) (lf 118208171548823) (lf 118208171548823)) (lf 12617996333166656897046) (lf 9371720687753653223440) (lf 675614719083724808)) (node (node (lf 12215189671) (lf 108859839037510) (lf 12215189671) (lf 12215189671)) (lf 2105561) (lf 9372026940224896368670) (lf 6567788564747913576460)) (node (lf 12819292311) (lf 1056895) (lf 74769609531400) (lf 945847186716147732))) (node (node (node (lf 112710479126669) (lf 747682203357724698) (lf 112710479126669) (lf 112710479126669)) (lf 14564270279) (lf 3342667) (lf 97867340005426)) (node (node (lf 50031738740763) (lf 891803990382428198) (lf 50031738740763) (lf 50031738740763)) (lf 14564270233) (lf 8043492068447412797464) (lf 747672309900558344)) (node (lf 1417261) (lf 16174915757) (lf 9371783754641110941742) (lf 76973196525580)) (node (lf 67624059232299) (lf 3326211) (lf 78068144414734) (lf 97864722563092))) (node (node (node (lf 1187857) (lf 801725403449671706) (lf 1187857) (lf 1187857)) (lf 61028197556295) (lf 3211631) (lf 17248977018)) (node (node (lf 990895282853224602) (lf 945853783786012714) (lf 990895282853224602) (lf 990895282853224602)) (lf 6241869901) (lf 9297933718055750565916) (lf 891787497976676360)) (node (lf 3288703017) (lf 136355885252788) (lf 8043699252721969889338) (lf 747680004065902612)) (node (lf 8389107757) (lf 3375377) (lf 10805428244) (lf 693636810953408534))) (node (node (node (lf 115460667555990) (lf 891803996690890790) (lf 115460667555990) (lf 115460667555990)) (lf 50033618231379) (lf 3244411) (lf 801715503818244104)) (node (node (lf 1319071) (lf 891810587720859698) (lf 1319071) (lf 1319071)) (lf 8523603999) (lf 9371927859933582409756) (lf 801717702841499660)) (node (lf 1482805) (lf 69827377979451) (lf 9298140911126400680014) (lf 84669777526804)) (node (lf 499761) (lf 3309863) (lf 945844442769276954) (lf 747680008897871894)))) (node (node (node (node (lf 110512261243017) (lf 1098993767866318870) (lf 110512261243017) (lf 110512261243017)) (lf 696325) (lf 3473729) (lf 141299189956650)) (node (node (lf 963870386419859607) (lf 945864784405479494) (lf 963870386419859607) (lf 963870386419859607)) (lf 14967038151) (lf 8043618164838932889616) (lf 693629114372014088)) (node (node (lf 92919941079177) (lf 134154512121930) (lf 92919941079177) (lf 92919941079177)) (lf 16711753897) (lf 9372080988917983051816) (lf 76970780344332)) (node (lf 8120639543) (lf 2105599) (lf 141296371875848) (lf 97859890659348))) (node (node (node (lf 112161729937549) (lf 7748380193164053757978) (lf 112161729937549) (lf 112161729937549)) (lf 1486237360290627659) (lf 3277139) (lf 97867340398642)) (node (node (lf 12550643867) (lf 7748434242956652068902) (lf 12550643867) (lf 12550643867)) (lf 67626206978075) (lf 9372026936926361485336) (lf 891787497708011528)) (node (lf 11879686309) (lf 69826572574767) (lf 9372026949020989390894) (lf 76974002126860)) (node (lf 67623924949019) (lf 3482023) (lf 88520752545812) (lf 108859839004692))) (node (node (node (lf 82209907429036952849072136) (lf 891797395997245466) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 122609439662223) (lf 3408241) (lf 6567671468958578475016)) (node (node (lf 52228882915343) (lf 108856617779242) (lf 52228882915343) (lf 52228882915343)) (lf 8389369941) (lf 9371765730346996776988) (lf 74774173270024)) (node (lf 7583703081) (lf 17047683286) (lf 8043735281518988918842) (lf 82468338319380)) (node (lf 16980091037) (lf 3211543) (lf 725164212468531222) (lf 747687708163620886))) (node (node (node (lf 29139004465157) (lf 134151560003622) (lf 29139004465157) (lf 29139004465157)) (lf 14430150867) (lf 3416479) (lf 74774172827656)) (node (node (lf 99517413531813) (lf 945853783786209330) (lf 99517413531813) (lf 99517413531813)) (lf 14966972575) (lf 8043555122140730982430) (lf 76973196083212)) (node (lf 134702322573477) (lf 1702428837122097210) (lf 9372026971011221946454) (lf 11006197780)) (node (lf 2105535) (lf 3260715) (lf 134151224377370) (lf 82468338483222))))))
set_option maxRecDepth 524288 in
private def p14407 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11a41cf83a3074a162415485e280b708441058317015a0e7c1d183a50b120aa422583a10b160b8c0788395003e15bc136830905ea024428b4059873e0e9420d83a10b16076407883a30b120e5404b80990a2e03fc0cf81e503f20e7c1d280590a920e8c18b8211041602b402d809309560064193409381160e941cf815d02b214740b2852c80b70e941cf801b003e12ac0ae851c80b3106c1f983e307420e7c1d2858b03b203c404583a30b120e5418c8211041e068c04984bf013a0c0c15482ab0afe15bc2e580970132145c07f81e503f2039402280650956016c1d2839f062e082c0fa815d00b21474072801f0a2e025c055405b873e0e941d18589013a0aac2b782a90afe0c0c1f18093097e068c20d83f30742162c0ec80f101160e542d280970132145c07f81e503f203940ae805b0a3a007c2c8409d873e0e941d1858903461532049c1a301e20ab403c80a281170e841cf83a50b160e8c2c480e90a92024c25f81a7055a009c1ca808b06d211a41dd83ed06b613e4166807301390d6e07982e300f2034a166c3130422081406b408b8116056e1d1839f032a0d82074c08b04160814290818901d20e8c1d0815a814b03cc05240e98116082c1028521030902f6187821103fe01b403880e8813b0c5c189809d05160d6a04ec39f074a0c5c189820b040a061c146857a81370c4c1088205017a035a045c3a5073e0e8c04582cd0a2e026c04e8364859b0e7c1d28093097e0e8c2c481a7055a0e544b683a1073e0e942c58205011601ac189821101ae13e40ec82e3012612fc03780f3004e0c3c1f680d101660b342c2408b873e0e9404984bf061e0844105820503fe14fc28d854f0c3e022c0c3461f841607fc49f819b08bd153e1d283a307420e7c2a48355073e0e941898211040a153a28dc39f074a024c25f853f06260844102861f0a92146c2a7c5d90a9e01e403880d709f1146e049853f073e0e9425f851b0c3f0e941cf830f0422082c10281ff030a022e0b9807101fe03a404585168af715ec4a485488c3708e419045e3872a0db229fc53f0bc307fc10781528a7f17841cf83a50bc614fa308c317063208ea300c3a507460c8a049c5cb073e0e8c04a809306c917760a786188b970844105831701510f9622983e481a70764069454f8c7a186c10581ff0bd2066c2a744df87460e841a940a5814a137c06945c787460e7c150835e8b6704a4082455586120db41de844c8aa70e941d181230645153e0c880fe8a9b0e5430f4521874a0e8c09083228a370e8c1d0835489bf0fb423f83e2877f0efc23044b9855a069c16f445f87460e7c1b04405862e0844105806d01510b9e0b0826f06990b7e0ec82e306da0e2423481d788fe11f207fc20501fe082c1d183a10c220d540c2815b86a60c5c1898075051503fe1cf820f041608140ff815b01fe17742e385d9127e070c2e581bd0a99056e1cf83a50aa60e842aa8395004e050c290815b03ae04f4202840907760efc22f848107120c141a640ff85be0e7c1d183a50aa60e842aa839506320c4c108820501b2137c17181d9071211f41dd845f09720d4c173833b0a9e03fc134851b02be0d3225cc39f040a0c4c10880d909be082c0c385b300e2180216fc39f07460e841898211040a0d5416f85d90b66036426f84b90c03031c30045518cae18d40de863c85bf009c1cf83a50aa60e842aa8395062e0c4c30881430a42056c0eb813d08120a441df855109020b7c1c4454387420e9418c8313041e08140a28251067512e61cf83170422082c102807100d6061c05485d90a8601e425c4473837a253a21fc27d07fb000421f845907610f1623983c4875f0e941d08631067604dc09883fd075e103c3284973858609ea328c6530ca2183c1d183a106aa05dc49f863b037a05ba26bc97303a2073426b497389a6075c274441d83ba03e406b436b83f20dac20e494b884e089a158c2b105190b9e173825088d7106c0fc4455837a05c21e1c3c308a90f7e4a583de86d70dac1dec3bd08d5114623f840487830f04228830892e31024231848092df22bc16288aa882f11fc20b496d8776187e234836887cf119c1f3416582ca076c07f8144814f03ec053461d8c3e187410943ff88b20ffa4b5c2490485171e2e285c7042524f6121893d026502ae07d80aa92d310c421e43d388ce0f4a1d5c225084e0eac217824292cf01d43c3496583f21184231841e92c710f423bc46708ed258649e824487c311641f045b9829a05442dc442b889210aa201c14b02690ee61dc8402876b10041d9c001076a0eca4afc247127a04d21e8c47507a10fd61fa811092bb0e941d18321064608cc08d8225021a256e215844907ed2566114827d12af109c23a843a8863119c2184955818e02ea4a6c16f129a09ea220c4490881254e22c843e92a3046c087494f84fa05c44a6c4410892104a4a5c47508190fd61fa83ab081a05c24a4c07d0bb1251e0b6840d07560fd408743cd88e60f324a2c4590821250e1228941800210c423383ac80a70184029493f87460e840bf8354927b100421ac449086924ee49a842e92730e8c1cf829d06bd24de1d283a3064114e61d2839f0a7214f419e8246926b11d4213493388ce0ff2498c14d125a0444497c3fb0bcf11d41fa45e38bce05342f1492d829a04d2495c14d0221185e326814d0c2d) (ReplayFast.packedGroup 6 0xeb4099416383b6058c10944458bf217dc1094421884204c221cc3b50261109e0bb8104884705fc08243bd877a0da2210c1370205107e09081148837049c0c0c181020910662008413077510561198293045d0fa61f4843684b7096c08c4411800e0792204c945017d1016003800d0ce10ffe099827f84fe05ba1fcc00d0f010fce17a830900250fc600280be87df091c1f6c96904f507ce0f9840087d70ff413c43e9877204c21f1c14f026109a6134824487bf052c09843dd8236040a1edc22712ae09e21ecc0a1000a023c1f080be87af0ecc209816c87ab0c04176c437048509ce002830083bf05b403e827880cf09cc033401b85da077c00d43cf800a0eca1e5c18b02310f2612383c78526094c11843c3858a08b411782530526091c4b483a6877706ec1dbc16f02660ec60bb83ad826e041a067c0cf05e90ea60b683df011d0e9e162827c806f03c401b409781e2025a16fc39905bd00461cf8010813303c404c40d181e203421b4c39b06d10e1e1cc838680bb03d402e40a381e6028a1c4c39907110e161cc838486031064180439d883210521cac41907b90e4e20c83ca871f11241e4436d88c610221b2c46d088d0d6e2368444869b11fc21c434788b20fa21a0c45907b50c9e23383ce861311d41e34307889a0c22182c44b061107e621081f88607107c0fc4001874e0002180c3b700010bd61d48000803b0e8400e40d381ea034a173c39d05cd019e07e806681ab03e406a40ad81f602b2054c0fb015103ae07b80ea859b0e7c1c942b187420e3a155c46d07f10aa60b8827f02650a8e0fc83090786108a146c171026a09fe1ff841084db018401f426992d209f212dc18b02e108a61378309089e118c23082e684230e941d18319062e0c842a9823a83ef068c12b85ba817f0ec400040ab8156003c1d0839f017d07d6163827a83e711241ea41e5875a00020d2c45908f1068e0d281a30c8905460f2814b02a218c20f2c5dd0c25069612d825d0c85068e12c8648833f01cc1654019874a0e8400c858306ee15820c4c2c302cb2504123415f8592091a0aec11101ff0ecc1fb40e9800204d449983ac81c70e044b1827c81b308a406bc001084e11d41d440cf88ea252a060c47508ad003e1bd8379001d02fe055857906ee15da055c3a1073e15642ae83750ab502961cf800f0a7a0de429b409d8316044204dc52306ee14a2040c961026501a61a18341003101962fe82c90ca5017e2fe81c10ca501161a38243086a116a01cc92f025d00de07183f1090a0f5c1f5805d03ee034200ec35105d20e3a00dc0f901b1004618081f30725003e00d8011008a0e841cf801904220c4c1028037001e0184256801d01ea0584137805f09f60f5c06b80bf0136030424280af0ad614642c383f103c20bcc0714037873e0e84108820b062e02b426080cf06260a442be82050b46176403d80a109f617a403580d680370c4c18c82510035007606783a1073e0c5c189820b040a0a442be801d010201ec2a584c1080a061a00ec0cf0bb1006e1d0801b074a083c102833b028a04a4300401b873e0e8404e85750632083c1088069095a03d4008804500320e941ca820503fe0cec173814508ca1484229815307b21504069824b0c4e18540a686488023004400d89370472033c1d0839f04220c5c189820b040a062405682910a9613042ec807d0af9004600d83a1073e0e8c1d282110632083c00884ad0c36019a008c01b002208e400880570252008a008c0cf0bb20e841cf80110ae208441058317015a13040678313003a00da008c39f074208441058317015a130406780110b4500de07484fa80370e841cf803709f60c6410782110036019c256839f074208441058317015a13040678319062608ec14885710afa004403d8594806f0e841cf80370ae20c6410782110036019c25680cf07420e7c108831706260c3c1058205015a035c260806b00e60304008828d0546161c2ce857d04ee160201bc01b0c21007606783a1073e084418b83130416081405680d7098201cc03882b1030e15f403e854a80370e841cf83a30b1a24dc055893701fe006c1cf83a1006e1184231846f074616341ca801d0a3e007c26082ad06d900de00c83950699007608d86008037003c06783a1073e0e8c2c6801904220c6418b8313041e0c1c182826f04d212b42ba8065003a006c01c8037004e147c260852f09f606940ea80a501d301ec07440ff80320e841cf815f02c2147c00e84ac81d30a442be40e588a60f62069c16104de0172067c3a107460c5c18980cf06a609fc14540cf87460e7c1af40ab834a069c28f801f0981025e17180d3012e0e2204ec3190626094204cc2e303b20e2406780978906024e22983ee80b7016c27b84eb016e134202dc05b0a1602cc2b3409186260c3c167408b92ca0d3202dc0b50162145202cc1c1026500be02c8491005e125a02cc02b005a136200cc3a5073e0c4c10882050116006406c84f880330e841cf83a50b160e8c2c48395003212e425f4019803202242e54019874a0e7c00c83bb08fa0e842c581d905c60e541c44019873e0e941d18589072a11a400c84bf055a069c1b64019862e084410580a901160e7c1d183a5063208441078059095601a400c801b064d01661cf83a3074a162402c857f0122069402d851c81230e7c1d280590afe)) (q (ReplayFast.packedGroup 6 0xa42d8402f81ee03e41ca401d81ee03e406185f1003a009e18881fd0599007600e80f701f2030c2ff401d806e007407b80f90186009c023832b065a01ec2914027806e007407b80f90186180c0db80f701f2030c0de85f3004e0ddc10681fd0bf603341b78361032a17bc0a9814d065214ea013c0f701f2030c2c78203041a03ec25e84f7005e161c1718099071201e42418547012605fc068802700520514295402f81ee03e406180fd065e0cc42b98043005e169a066c0f701f2030c02381bd0be60ddc07b80f9018617ec06980cd025a0cfc29383310b05034e07b80f9018617d407e8245048e092419e858309e20cc401580d2819b03dc07c80c30412080c10681fd086610dc4a983b9026203340a9819500ea0d9c0ad8444819b04dc07b80f9018603f429d84db065e00a4069404781ee03e406185670ac217d42fd833f067a257a01bc0f701f2030c01b85f30c0601d41048203041a07f4191403781ee03e40618603003a06f40668037026624cc2e0800903c900de0de80f701f2030c2d38037028617b201bc5a701fa03dc07c852509a613f402182f703ce0b6c12485f5127a011c1328036819b03dc07c80c30c0606f400e8137019a0a8c2d340cd81ee03e4061807b005213ac1ba832f09d101ee09b80fd01f2010c2d3802d0052138200ec20301ee03e406186030642082410681fd003a01ec1b285f280f703f407b80f9018603ec0de8487091a033424c401d840603dc07c80c30c0603f419081f901f600741bc85f3037a121c246807b09390de610180f701f2030c3018321041208340fe836580ea0c8e22282c30be90c8607b80f90186180c07e820301f6123c244849f09520ddc2538321003a01ec252432181f603f424480f9091e03dc06180cd09350a8e07c80fd007507e60fc837906ea128a0fcc4a106f612b2070c1290205037e1b7832081bb0dbc191407b80f61702069c0430b4d033603c85c0814703741378161054607e406580cd01ca0f9406980db014503760b080e101be03740fc80e507ca0e7a14bc30706ca0a5a1d1c0f701f2141c05984e683ff03dc07c81fe874303dc07c80fb096202cc25a439f81a6031c051439589e602c4288435381ee03e407d84b7016212ca18dc0f701f20dec1bb80bc83ff07fc28441ab8246045c01283250356082a18cc22f04e208c20c2c1db03090c5e0bf835886270a1413d430f84f6258c1bf42fd86de0d5216ec30905e90ae60a1810681b3096406c41eb84d60b74183413f828204fc0fd411f852a09e200cc11f083e041400c800f822e07ac0d4800e855307b4166427d85860fba134c10303b60412128c2c304f908ee17e82cc8457028400b4213872a110a108c0fd01f6047c010420f852a25620bac17f02e904ae0c8812a84170ae40544163854208c2007c00f02c50816007831a83f7003c10941c9837a07043b741c7838e07ec0e440bd817a144a0ffc0b309d107de1ee812e834710240b8415b852609f2024c4c309fe02d427e40478092011c0294151828e096a089c147051903ae0e08134817b159405884f481570b240e0895e80d30b1413d406584b20eaa00cc11f0205003e00c83a3074a0c8c007811308bd017e08d842680a70fa412140198bc2003e007805307460e8418b83130cae0d4c49c828a801f003c3078319061e0064131806904a6003c324863101d6050c121843308620d1c05585fd00be019405d80c500760184208859e8157050c08383170626082c102807300e2061c14584de80d30c6400c8253001e18c432483a507420c4c2d7825104960cec09b893d00be06f4038863a8033003c324805300d20c4c18780190c62056c0fb406980a60c4c1878019001e18c403481510b7a192402a80bd03ed01a6007806900a5024621a824480d319241d1839f12720d7c3268293058609a412483ae801f02ac007401992720b2a007c069074a0e8410281ff038a024400c800f06ea15a419f853480330e8400c833f034614ca034c1ff040a01a40e280ab80e2083a052c1d7060901a61d1839f06c20844107805307460e7c189830f12720d7c0ca82cb05260294034814d0c2e02ac30a82c3045609a410a856c8423083c31a893f0c11083e0ff82050416083c11d861d0c4e014c1d183a1073e24e422f835f0c5a062c14982c3129e09f4221839d02da05dc10841a3867e068a11dc23b00a6082c0ff845f0b8e14840cd423b80a60c4c1878939059607dc306421186aa15420fbc05308be0e7c1d1835f0526062c49c83a5074207dc3268639037a0a34154817100d204dc209833b086a25aa0fbc2c308e618ec13e843d0862091c034853883470ddc29d405380a607da095c0ff021d014e0958645042218640d185bd07460e941908319061e098402986108347068c11d444f84ae0eaa095c12b03ed0e4e0018300847705444ae41f787460e94191832106320c5c11d81290a8504ae1d183a506460c8418c830f04c21844094805303ee16e4095860a83ef0e941d183210646084430881290c0907be1c9842c82570e8c1d28323041e082c084895d0256014c0fb41b180060eca075c3a507420924125833b028616ba056c1ef01d5007e00f81b10159035e06b8224889b051c1e5444b84ae090a224c103020a04dc0bb83fe888f0ed40994035818e00d4193c32703c90f7609b83dc875b) (q (ReplayFast.packedGroup 6 0xf74086433d86de0d7a16bc2d70f010cde0e0830a808704a411c8043004907ae0f5883086670b24122432f879e100420983b686570f3c200841302a105ce090811702e60412194c8b90c52003a191c59b001e1ae20a8c151026906ae11c81aa8087010c19242ff820a09a40c3400f883e0484082800f02050ade20f8121028e1082056c94508020eea027c36306be0adc118402b909601c446b401f803e00ac027816305fe02b2190c933073a0eea18dc38302ee0d62186c1bb032224c2185c3b51259054e0a9806d00e21d4a027c163003e013c01542f78eaa01b43c040fd81fa01b417b430580e21f62181c7d700e20ac20e7c7db00e2073a17bc7d100e203f2179c2f300d601bc43642f38fb201cc40e42f1917201bc3f742e7900601bc4764199876a100a04fc06f0ec5007e0cc82a10126045c00f809e817306441eb403f849200fc0208057018a012c11e80b885c70a74118425f853e097c11842e1858a110c21b82df87920e9a16dc2c505b3091c4b4831282eb0ecc0ba42d385a61dc216bc0710ed10b4e03887ac85a305341fa42c187220d7a15fc363056f07b411d4299846e0a6411742b1901601ac42a42ad8ff601ac42242a980e61dba151c7af052301c43b9428780ea2152137c26f00e601bc3e8426f906201ac3f4426b8fce01ac41742658eb201bc3d2424d8eae01bc3cb42298eb201ac3b641b5836a1d5a108c80500de23ba106c79700e61daa105c1bd026908263e0806f0ebd07fe3e080730ee507e63aa806f0f0d07ae039878683ab07ac0ea806f0ea507ae057807303a9079e1ad828683c71dcc035875e83c30c0412c82ec83b310dc22541d780d620fa0eac76100d61dd20e8c1d10e1a01d438841d180e601c4396416182c20d9a0e7c80f00d621620e6c0bd12ae047a0d0c3b3037606820e5c00b001a1bc20dcc00b001a1c020dbc2850f5106d6035876a83671bc403586f2834f1ec4038877483431004099417588020f7a0b0c3910691056e3b2806d0f690566030803a82a71d6c035876e822b06ec0994113822e04540c58112828b1d54035876881fb03f4415413b80d61dda096c85700d6203207ec06b0fc503ee3f5806b106503b611a822481a70a5406740a9858a0122010c0a9004103460a68438819b065408c40bd852a089a054c0a701520adc01140678076019c02040258472009205bc30b061a0a42058c1f105990296162824481470704496409b86be0aa41b14099847208ba04bc2c51285024e150822e8117062c1b1407b837e0b1c4a64079888607d202dc29507d501261fe827a808f076404b401984220062021c1b30415007e15b801e806f05fc0ba81b5075900be169830b05a100ae0cc8118805303cc0d0846a804f050c081401d805201ec049802b003a07540e981d90a4615142b283510672157c10d8556803b01ec07b802b0a0603e400e802700b6079c023802f01f612ec0d382ad01fa127c1cd80ed006e148c0ac836a806f01ec01580ed003a03dc28180fd093e024c07d84bb008e00bc1cd81a701f2009c02d81e7055a028c2b082f7066a0cdc01b855705c60e2413580a48057024c023807b005e00741a982ad034e00ac16f80368057007403d80ed008e00bc04981cf06a6069c07e80f70162125407c802700b6078c045807907360ccc19a850d0092010c01581590b6a0c0c0e0836d0275022e1cd816104de022a049c04700f600bc1cd8029003a03f407b80ed01f203ec271848f0966132415681a7004e016c17b8093039a07440e584d509ea137419c835109da13bc1de81ea8127026407b80f900f6132400e802700b60bdc27181e1008e00bc07d84b3034e0ab407e848f073603b404d815902c2024c26a8079006e0cdc1c384ed03ae09ac170830481370e6c076836a813303dc07c801d00f6009c02d84e309920784023802f01f612cc0d382ad073603b40dc831b06d6024e07c80fd091e138c00e815902c2135419a807880f7007418880f701f207f403d809306f60262049c01d00f602d407b80fb01f202dc2578047099a069c156839b01fa122c18880ed03fa024c263826b05ae0da423883c105e20266166805a812703dc07d80f9095e13340d382ad06d203e407e80f7091611a423781d7077e026c267833305ce132a03dc047003a03f407c83a107460ab40d3807b091a024c04c84e106d211a423781d7077e0b9c272833303fe026e16c8384813303dc07c84c505e603f424683a1034e0ab41cd80ed04d60b5c2aa409381ee03e403d84c505e603f4246801d0742011c1d181a7055a0e6c07682bf0126138413585548127007415f80f701f201ec26282f301fa12341d0804707460ab41cd80ed012611a423881d7078209bc2728333066e07fc26b8388812700741d080470746069c156836880f700741d080470746069c156839b01fa03dc07680b305b6124c03d81ff01260b2416080990a020ccc1148504813309ac0158305069a0932049c0f701fa124c00e80f906d211bc1df82e70a0a0ccc19a80430a02012401685b480f700741d080470746069c15682de80f303dc07c84f10162143a023c36f005100be00e802f0ac500de00e80f701f202f2014c65504060c54158801d062203f407b80f903fa192c31982cd0592070402d84e3093e15940ec82e3071212041df82e70ac20cb4195809b0086) (ReplayFast.packedGroup 6 0x8e4336800705ee003c198c131074902ae00880ab050a003405480fd003e0da41618313088609cc345806b0d3902ae00883bf060a00443c0801102a61724057800f074a05341ba80ab00ee094c0b1432f85b60b641b4432d801a02b2195c2b9004e0ca60bb811b128d0c8e0dd81a285d7002c18042d188860c4a166c3ab0ecd09960068300847b2544082416d832202fc4a2816d0255084e13980788413007c32d4095847a0882021c83d00d61fca012c675003f010c04c8129012a0092008c2130412222413282130412007c0068011115e0b0443d42658426082444482130412007c0088089035622bc35681bd0655084e1048265042622e447780110322007c044829900860dbc1f286c3059a013a109c011003e003404482d104260b0402186b885a3249c0ae88d0859b0284149817707510b060de81a284cb082400f810906520064084800f0646193c109c1bd065d0826008820904ca084c4558879114e026c443421384ca082400f8011011206ac35580a1042622a2132c209003e0a14006826501320a4c1f54265803e003413281890d5d099600f80110142084c0068189116508260088089003e099410482c100861adc37186df01361b02160c00d0112010c16081890d910b06006829f0dda057435d429f850a0b0c0de8313129a10f40bb89330759082600f820900210a3e0bb82b90e49084e14c801f050a00341b783e5009e05dc1498087042609e2132c011003e0994146c12102060a2e19680dc84cb082400c85a1001d05760c8814d02b90826142800d014208241f8811b06820d44082420987e200044a983c504f2105411541eb8242044a00fc011011205a407c801f00220224104800703d6010c33e4209803e0ebc00f83bd037a00440f585d30346003c10641e9858a0fb405241a38322068a0c4c2c301870c040c4401f8022007c00380c283af0d9441a41d58246044a0c4c43f086e0f2200fc01f0022030e04480c30312075404d877f008619d20eac1c70efa010c33941c7835619c42c9800e83131e24021867e8187022434180430f19026e0c88092803f004400f809b0f0a1dfc06187888137004404d80f70322062404987a305861ea41b7804f03330a4c21f41898f4e05460de81a281ef1e543cc878f018706f4060409b8136030c2e2800e818706f406085cf001d03061618411126610c423b8150813f0d0c1c0409b8bae003a049c1bd05a1007e3c687ab0f9e10441d9893307ee0adc3ce819112550046008800d012607540fc80070186058c00f87cb04a6027c12640938022001c006800b01360304049821f01ee058611c86828183001c006800b043e030407bc1bf058e038e0fa830f087a0e6402383e7017503063c680430d2d026e0a2839b0032078c114813b036a0534021806b02c61dec12982c3037a257a045c28500f5004607b801100d60a840b182530116026c15f80c106de247c4a0815e813f082404f8265029a02aa060c8af11e204c4493409b90de212c17981bd029a04d414683fb031603040b0408b81ee0044049816304a60a840358169005e022c0e382bf056a026c14282db01c606fc163855f06de0a3a071c8eb124604c4455409b81360dbc3e2409b858a0592045c25301c6062415f808b06de213a045c2d910d2022c16c874306de097c04d418990e221440a682390d4609cc22e887306920dbc16040e38ef606243b9401181ee0044410880102222072061c0430d2100460b480f90021022e0de8198802303dc04581d7053205a403b828504de205c1ca814d037a0fd40c5881906de0d8c1b08293053e0e4400882cd01c607c40f482bb0a62030c175828a84df0b0c11dc3fd0625075e09d8229022305340de80e88117208c403814d0ece0a1441283b307d60dbc1fb82930116044207bc0f704de058c12981d70476234443d88c905e2057c2198437128a0ee41dd423b8542058c12983e906de0d8c1af81970475075e137816304a601ac07b81d7036a210c41e82d985860b62137c0f702d21fd43fc80f904dd0b2e198835484df1fcc0da82c3062610f4499843108ee1fbc1e081bd02a304d41c08343048d03de0b4801f01ee03e60578076803f01ac00f40f781ee09bc2f2800e81ef05a407b80f905960fbc0de815108860c4c161800f0fcd05461dc839d02a10fbe00787e08597003c3f640f9801e051207bc1fd062a080c07c80f70622177c0e182cb01850fa63cd82db11950f961b7835706aa0ba414543df907e01c445f41d783ae1fd21e0c7f700d621021dfc79f00da1d621d1c3a30f210ef63e580730ef50ebe3d280730ed9027e04f87c6875701ac3bd42bf857e0d7a1d3c7f300da22f21d2c79100da1d5a182c76300da1eca096c12d00da0c121d1c0710ed50e861b587b2873f1acc1dd86b0873719b4035866e872b1ffc0358848870f205c0358866815b02fc1d980ac870b20f403888bc87071fb4035883486f306fc0b84377909a01ac401436986d201ac036885a86eb1d9c03687b6826305341d983f7080204c21b6c80700da237209dc13b0ec50dae038877686af0dbc1ab43698fba01c440843038faa01c43fd42b1856201b41814321887a0c8422143678f5e01b43af436580861a8a1adc7b700e21dea1a9c79f00e21db21a8c177010d0d36087816d80be05b201bc18b006d0cfe0a681318262)))) (q (q (ReplayFast.packedGroup 6 0x1eac15b879c8087006400986470f7e0034451800f02da231a00cc019000e00340058025008605141cd8129004e06ca021c019000e00340058013043e08640e687830cf200f437c4019804a01dc009801900f6010c04482b1025a095c16c408990a601ac404404380f600640128089016a06f4060829f070e00e40f580428073053401c40c184d60b6412b80fa816b022403d8019004a0e541618313087610f449a843106ee095c1128215047d02360bb816b0479022603d8019004a004c044808d053e02d201cc03902ee05bc206840f0bce24cc0fb810c80730414083811b026e00e408640b5905a02c603587e4811b204c035885c8113211c03587fc80f70064142805b00f6006403b801304de23da03dc019050a016c03d4085855e0d8a03dc01900f602140098089053e230c320800e811306f4009887711422274060808c810b004c45b88850c46003a03dc2c1002605b44424019804a0064042807b02a605140de813b03c60b0c12b895f028e053420f81b480f70064012807701121ecc03d82a2811300640238413080202140de817102de062c0c88177011204640588147025e04dc083836f0f15022607b808881670e5c1cc837c816304641b0836305f602c2044c77d0b6619ca042c019004a08a43d387a300f70b0c12b820e80f306441a640478856110405e8217023d0066012801300f21e0c023807b0f26006433c407b8026009416981bd0f7603043dc4047808e0b04169407980261e82023c77100d61d72012c025008e003400381b90f1a009c0948682808f011c012807700f218fc44d807b001e230203dc131121d01e6012804700f209d418080bf0766110c4a2840106260eec4b740798bb61e3403c800f0f3901e609887ce808f00943d5800d050a02a4475402580ee011c044802500f601e417b85c9001d01ee0e082c700f201ec04282f68113011c16380b3018a0efa03dc00b043e038a03cc28500f1011e03d82c7018a0b1c0df804704f60a0c10f8089017d011e0df843d08860f9c23b82eb06fe0e6402380ba80f701ec16380b50f160316006823a816b0b1c190827b043e02b2012c0af04ea009203dc1bf058e22343d48285062601ec21e83e712aa0a3a059c0af04ea01dc01240a78b9a003c3c1408d83aa1aa2044c945034a05bc18d837e80ef01c40b4807701120d4c16b8779084605fc1b28121020e1bcc1b580a707450226009808900e20034142805b108e2184416842302fe0484083885f042620ea044c07100da05a41818753039e03f4006842302fe0484083812d04261f4a03bc01300ee0224059808d043e085c069408d8026022404680b38f421e0c3de842302fe0d9409081070df21eec3c980a7826e002c068408d852a073410c83ea811301b40b4875502b6108c1b287590242072c042c331060901de006828500ee016c03b8285001a01b4044807901090226054881a810b01b40b488030ffe095c1974077850a004c03b8079123a228c0bf836f0596041a03cc2c703ea070421e830f07ce24cc4aa80bb01d604cc06580c902aa0e244b8813c80ef221447288e3084607d4094844304e61afa01ec129004d004e13a8012804b022403b401381f201e4008803d002600943d180710112221c474801f02fe108c36081070572049c01788eb0142050438f80a7058e035406384b2804b01c44244013804a00340cc80711052007c009869a804b0d4c3bf8209004900f607c8079007a0314046800d010a02cc04486ab114e22ac0d581c1061621e2059c01f02e61b7c09886b6811b023433d801f0f090236003878502e61f0c0988794810b0a1400683f1079e028400083eb06820f844a98401078a0a4c0438085062608bc0e980c7016602d4119808d026604d4115810b033a055c09e811d0556101a062c01105220034038882f10d2219c0b9817f070a084c083403d81f201e4008803d05c2099417083b904120f0c04481610382071c11c867f125a19ca01ec07101120b44006801304de075a009c285001a02841f8841100020fac1a08431078a0a4c0438085046208bc0bb80c504a608cc121822b00260924125811b00ae041401e870685a301c41d087690ef2170400f800f02fe19bc3b58107000e084e09b80d083330c0417040f98022066446a8079011203e40cc807900220a8c1428901001a0b6c44988bd003e034405f86cd026e0d040508351020d06660088199042600440cc83531106007c35e82d111b90b7e1398442833300440cc83c304120b8411c86d10b321a9c1dc839d001e0e7c05186d483330664142800d017e0fac4a9829306260b0c488804f86de013a0ccc7b506b60b0c16b801f06de19dc02780070331084e1e1820904721af2104c2c5000e1044180843108860b7a055c2c3062501e600880ab00f201b43ff8367001a082403687e702e604c41d3420980da205a03cc01101560d9c104828500f2220c00f86bd04260db203cc0ab00220d9c0068285041201e41a183a70262224a1a1c01105b718dc007889280f300441808079121d082600882b101570044055806d068601c41af82c5062610f423b893308860a1403682db03d20f0c125823904120da43f0420980da09cc10483650d290da63f587ed0382027c075436582fe0ae21afc0fd003e1a141b482d184e60b0c1684343877e0c142df81530786) (q (ReplayFast.packedGroup 6 0x7243b481d5022502660378073017a04d404d80c506020ecc21b8401022e026443c40c580e6031209ac1270fcd02f641a8135037603c41d980bc819b033400988ac819b055c00988af02a601c44b38831001a0cdc075887b028e03320a9c013115e22540de816302a600340af81f882c7004c09388a482bf026c0ea887a82af004c44440fd84b203f205bc3b3016e21f209ac881030a20d2097c1bd03a9049e12b80d781ae08541ea4115800e03f2089c755061a1df205ec1470826096a05bc401013306f409a80bf028e2514093408f832202f414a808e8033007c06480b701320a4c1fc80190f010326027801080b70b0c05a4025813200941ae805a807701840a182b904da00ec127841c80ef066403b40b7912a013e037829d05c608bc03a82bf016e013c09740b7822a1f9c05b829d04be0b8c15f822f00e601d40ab80c9013204540898899080a024c1d9841310fe06441bc88aa822702dc171829d057e097c117807300ea055c064831f022a024c13a81a9115606fc08988e8825f0c7c0e1411580ea0a7411782e3057e013c1b9831f05fe02dc14e8073018a0264202822f05c60afc18e804f04be04bc03a8253060210dc0b283b302be090c15d840104920a04174833b026e226408a88f481930dc4144838b05020d64064816280ff031c03f41c786960d120e2c253046608b20e1c10504d20dcc0c341b7801a1daa0dac00d0f1106ce00386a682eb0fdc200833e81f705d41ee80fa835b092c199415b80ea0aa205dc007017502de14e82e30632013c0ad80b704c5023e214893507c2023a0d5c5ab0b5a11aa0d4c90300ea247a0d2c1a5120d065e12b819701a1069614287b2832f256c076418583760c2a05bc29b016e0a020b1c31d030a0cea062c0130189038e1e38250818b20c40628075106a20a441580e30ed200340b14193837a058e0a88123889a03a202dc12300b5013e14e804e818b0314413411d86de058a062c0c50239058e0b182a1057d032e1fe8972818b09d406580c50ed1059e18081d8825b08d4044411d906220a4419883500de1f4404d8075105503fe07f80d0812721a4049828d105d024e049882f0ee621a400f885d023a0a1408e80e10b6604a41b7841b03b603741928167046604b40e683db0fae0a4c0cb8362812721a441781a90d3e20f408e836f034a024c42e8235003a0f6c3eb8293067a0d8c0f6819301e703cc092812d069e0372049c36f0126062c0c8836305421f5a0d2c1a5023906a643488550d3e047413a882f02fe01b43eb8773050a007442e829907c9069614287728127219c4358093109105ae0b583f6823b21941438865105e06944358867109201bc0de87d7013620f408e841e834b001c005869f007a1c3a0cfc96912e505ce1338296825f0c64097822e82d70e3c0444153800e1ab20a5c173025904be11b812e8277040c082813702ee05aa07dc14b01f5023e09d808e81cb0394105404d83e601320a2c2530691049e1e58454810f0fc41a08086824b03cc0938125025905060a981450e3606fc39340c985f20322011c0230c4103d61b182fb06c103ce0c1838d05f903c60dd80e881df0b540a040bb846a095c06b4083800e002c3438703007a1f7a03fc0050105012e0db88ee806706fc1648247086610dc1a38945017605bc03f83008047067c31280f501de069407980230b6e012c1e8842f042a090a011c0f10b2e069411980330b52008c0948606834b0bd449a822501e7189412b862e81e3067c07980f5046a0fca019c00b01e203d4312800104960f34019419f801a170a0cec1ef01d9066610e821f03d105ae0de83fe808f10140cc804702d5066600680070d06003400384050cea19cc0b5868106ca19dc0de80390cfd05ce092810282d7003400580070cb1058600680070cf90216159808482b70be413141458e16051438940498016012204fc2c3037a09f413d843d126611dc04f813482af0ad4138812e82a7051439881bb0e2505160e081bd0e1905061778277054a079c183413f8402081c0c3413b881a10ec0ef401d846a0732007c01d001d04ce00e813e825f0074102412d803a07ea090c25901ad047e12c8242823b051c074411784ae057a086c2c30489028621a844a810702841f88341010503f611a80d681cb113422a401d840607f407280fd003a01c40e140fd81ca0c4418a819e802b0b7400a40fb81fe0432075c3b501d503e649d824081ef001416e40e586220c54167801d040607f40724059876a0162072c1c300e20712029c14d04ae014a071c1c1037a20aa018c3270061035600482f481a706ec13f811481a3053408640cb819620d441882c3105d032e4b782c9058e2292064c2e5059d03063cd8285119d021e0508005010d02d61258244813b06a40d68354812f10240b74089800a08aa011c06100450176072805c80f7041c194810280ef02a410d809680b708e419240478242009a021c19106550096091811680330a141f54013804a0064009804700b6010c007838280b7009400c8013059a0a1400683eb07660a4c1fb807700d621cc1b7885100b621c203bc82506de201c411805b86c6053404e40478c0601ac2f540438ff201ac4214013804a0064021835b050a003403b801300b623f2021c043008e0034142805a808f010c00c878d008e0fdc200841300f2) (ReplayFast.packedGroup 6 0x540018029009e011436186750cba0a14024404580060054014804f008a199432c86690cc60a1404f8666808b0114023805d0d061a040de81a3023a19b202ec04700ba1b8409186ee80bb047402d81bd0346048c347405b8d2e05743764045809e011c37481bd03461b9c08e86908053011c33c86bf0cc21b5c36e81bd03461a34125802900de1b62014c285033e043200ac003008e005401480450dee1ca4027872d050a04ba022c045009e011c02d86fd0e02062437d405b809e011c02d873d0e7e1ce4142815d01521c14035871280b7013c0de8079037a054404b844701d2063c0c6817902aa04f4228826f03550116023873502221cca014c0150006011c022805d009e0c0421b80290f621edc02d87ae8053013c014890b120a0a1412583d5078e0faa014c04f00ca0a1406580291201019618084370766116c1fb890911fe241c05a814d01a203a408d837b038e037202ec04711ee23f41258301086e0ccc086885300e623e2022c0c9008a046448d4045808e02fa014c14d01d20c0422183b308b60a1418983eb05260dec0a28230802f0ec422340158006005438e87270dea013c39082850e3e0b7c4b940158006011c00a88dd0f3e2354469804f04de235a00ac003008e005402788e511be092c1808437066601cc42340158006011c1808443002a048400b87a5023a00a4400829303220f6200bc301086e110c00b828504f20a4c014c3b307ee042408e836f067a0d8c0c581ed07ae043c0cd81770236027406e83350201005e3d5805b0f45005647087a111ca02ac46f40038006011c00a80170cba197c33481110ccd005e00b80290d9a092c36986d1029a095c2278045046602f2014c04705d60ecc21b84010052017412581670dda0ccc350405d8dc6024c05186de805300a409386ed037a068c037869280531b8c0de81a300d61a3a00bc0470d82092c0b386c4802b000c0238017005201cc0a0807d046a021405880d700ca0ecc22380e9012e0954209815502f205c409e810b0816017400a40b1824e1bfa042c739037a01e6074814d0e6d00a600b871f01761c8a00bc079046a000c0238085002e0bac1d980cf086e109420082930052092c05a822105760a0c1404029920a024c0e0892d1201005e11a802905d60ecc2128401082601bc00b816d07761f72014c3b3083200a2042c073000501e611a800300f22354125844f11b101e6023807306020ecc21b806f00f2201c3ff81ad0fa901f6074814d0e5d00a6014877a8007004c001807d0cca045c372407d808e004c11a808500fa1cb408b89068007004c473872111ae1b0c05d800305cd021637e85d50ba21f04175824b01ae033c21b8425016501f603e873d02221cea03ec23501aa0bac49a8425002e02c44904017837a005c04b402d83160d5c04283e4802f0ecc20980d5061206f422a80e9088e042c00b801500fa00b41104029846a0bac23d802881df1a8c03b86e28167095412280ef044100a617a83090766104c0de84550166025c0748447031e06340a4810b027205ec00b84170051012636480490d8104be39580cb0e61048e142804985860122046c04f1235000e00181b1017202340d140bf817e07940de894512660eda048c2c3037a05bc4a68413086a086c086406980d21064162821b012102060e082c90101048647a88ef11d21c9412582c30016250a050c0a102e902361fb808c823f00643664069864201a208cc0070261026612b8175085610d404c8224822f002c09841138266052a07cc25701f2089204dc81311ee245c04d891480f30fdc209807881d701ac42840e582b6069a071c02510f5033606f8112802304d4066801103690336180844300220334055878880cb019410e812081b3096409080d90602059417782a7086e0af40b9811e81bf00cc0278118818b1fa402787e4804b0094009807501d9030e0198118804b00cc01240bd8696037a026c25d029e01341f140b7846a1b8a012c025016e2244451812f110902de05b8025809e009444a889b11260b0c00c80ea804b0094066804f017a031416180e30802104c072811701850316062812281c70b0c21a844101c6091a091c3b30826221c0de812308a904d600888a6823300444504113802603b600888ac81d706cc06140cd802222c205ec0c9112902c649386e904ae03b2030c061004100460588075002102c60098787115e222400680b1106202f419b887a817b004c44480b1002222bc4188787001a065408c814701d502c60388011806600440278891114602c441680bd110a013c0668877013601bc3f240cd837e0752058c011017a00cc02788a311222214027812f10ee026c05840bd8066004402780bd019a013c43b88a31122044444240cd8066004402780b7910a02f40668890802300cc0088113080a02da08bc77f000a1a92089c0190f062244451889f110a0a1404f40b7816e004408988950312226a089c0c9016f00cc44888a3110a02dc01980cd8326228a062c89d0f0a006400286aa817b1e0c00286a8802300cc44e8011112502de4488885022221da04cc215089500ce066807500e601bc019888b1162225c0da88330fd60c8c05b403380e601d404c888f11061dfc414888704ae00ca04cc07300ea026444d882b07f20c0421b811711250266037807300ea026400684050f1a))) (q (ReplayFast.packedGroup 6 0x445f80bf11a1006600080de802300640008013002201bc07640198026004403780e3002201bc009801d0006006c035883f049a0cb417840118042000400980190042003c00f80210002020c00840218066004c062401f80061f8c0018001001e1fc200cc00f0fa601cc3fa4011815a1fba004c0f70111000e00980030046007403a80e300ea05a41ef879700da1fd400486b900320014083813700b22342004c12900ea038c03a816907be01b43fa8103020a04dc0be80190d72008402b801f118a00443cb804d002e018438c80c7001200c2011c075000622e400ec00f0049006e00988be803305dc3cb8087015e03040bf88bf11720cb441f40078032013c4618007008a232a00cc0131191001e35b8235000e21e44658301085a089c149801901e604940c0401986de0d8c0f6833c802f005c0098748802f1d2c03a87470e8203343a280bf000a04ec094866a802b004c45c401180262332001c00100220004001804f01d9002e125802a8007030c000c001000601e4000800300361ebc00a80270252011c3d182750f86053407881fe8007000c06480170007008c00c80010006050c070802702360ae40bb801d008e002c014804701321e9433a82c3019608d410d80f88047000400c800302860384013811b003a010c0238023005302fc3d0402380de1d6404c8762803b1efc3d587cf032e1a0a00cc0010006050c07080270236006c3d6879f0cee065c3d9400b8f4e02443e34003801600bc000801b0f5a1bdc3cf800301c204dc12580530f65000600080c90002005e009804f0446006c01488d70232241a005c01b0032000a000c0010016237c00b80131225005e00d806f0135002e00b80370002009c0948047003a002c15c817700d6024c01688eb0116239a00ec06f002f002c01b8001002e010c3ff4017806e009c094800b0236000400b81bd008600e440b4017816e1b8c491881b02d60342005c01b0002003446a81311201000601b803d0016000401b82b902ee005c4728047005a02e4431806b1029005e01b80010016007400b801311c10076037801d002e010c3fe401d91ca0234023815d1029005e0de800d002d002e01b803d0002007401a800500160104011804901fa1d3a024c00504de18ac3a6816d01b1010600280bf01f609cc3a88443084a08d40208114801700dc000801d006a0014024823500160a1404780cb100e02a4075400b8016106c02182b9028620040c1807b0226062c073836f06c203d40f8805500a2018c1304049800a02fc13983b3088610940ba8235022a249c020c285012a0c4a01ac03500261b0a01ac00d017e05b4374869700d603ba00ec001006e0034037801d006a02ec0b68802806b01bc0068119017e05b4411401d803a010c344401d817e016a000c0350002006c365801b11a600141d9817511f5000601b803d0036000402086bd11ae01dc142801d05590106006801b0091000601b801b0002010403787fa8083006c35e8235004e046c46c808904ae0672000c03700de003400083c5076605d400d80270da2046c096880c806f006c0018035808a002a017c01b002900ae0048034805323e400c86ce801700a447480290f52002c014802f00360ae401381430056010c0d7818703ba010412488ef100a0174035884e805f00a43d4800b004e046c0158275005200340958210805700a400d88da8053002c00d80290572009c0a1813f035e061c0ee802b0252019a015c2b90036009c0d7818703ba05dc0a18159008e00ac021802d012601ac40c402b8036240a014c02b001600bc01381290052010c01b806b019221840348918806f004c40f402980360ae401381af030e010c0ee81770286010412480a1005210640168435014a0582017c00b004e04a4023801b076605d4486402b805600f4005402b809e002c013811b005600bc3e6804701fd00be0178005017e0464494402f8dd6026436d402b8036011c013811b01fe2432005c01b0016005446d400b80360054005813100360054486401b80ea00dc00d801311cd006e009804b06ca00dc03a87a500961c84125806505060c5c00d88f102fe05a40388107005600bc19c80c7059213b2032c0370096092c03a87a5001a05fc03288e100fa007c361407d84960e4c21282ed038a0882032c7a5001a0c0421282210b6608d4361404b806e1ea403e8065006e01d402588f5007a25cc22182730d8d01f603a803700ca012c47a82c312e610f421880b50e49019601b807511dd00de03a8065006e01e600987c080cb019401b801300ea1f2c1b280750dfa092c0bf8169020e039409b8080806f004c0328365001a01940bf807502d2108c083811b026e00dc223873d03820742032c01300ea1f2403a800d0262249201bc00901aa0ecc2f38401006e043a005c00b001a1bda024c3b302ea241c0d2890f0196240200ac003003e0054024800b001a1bd202ec28503d1012600a80030092011439240498006005402288e311d2092c0b388f2808b04a414580e0805b06ec04b402980260bca00ac029002a002c05f811702da01bc4114015802a00a60018029017e0ecc0ba873e802b000c00a8029837204a409d4015822e004c00a4017802e025a00ac925124e06f41d98413012e05c40bb802c8007005400180290daa197c33b86cb009e1b3c091811e8053) (q (ReplayFast.packedGroup 3 0x260398699007a01cc0db8709000e092c0f2843108962102002c005000600040078073002a03340048837017e210a004c23500361c54008807f00be002200dc005002206841ee8008802b003c00f80cc80070044000800f00e6000c00e8791107221d400a86b300421c5c03f817700360412010c0030f220054359801f8022009c00dc11b046a002200ac003116a005403980031072038409b805911810056001800d0f21003e0278003002a22ec0078890802b013c00a80a70f250056027801b10ee01cc027883b002a22da00dc00f01bd00560dd841908920f3c09486b4800303b400e80010f2e003400a8003003a) (ReplayFast.packedGroup 2 0x26000400c801d00060014106877d000e011c056878e800f03842d9813702ee034c3c740058006000402780050186003c00680090766106400486b1000e00440f283e707a6002c00a801701b607840a1803e802b01cc01d400b800e1c5407081370015)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14407 : (runProg 6 (evenMask 217) (s14407,get4 s14407 0) p14407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h73 h74 h85 h98 h116 h118 h121 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u115 := (R u123 (R u116 (R u113 Z2603 113) 116) 123)
  have u59 := (R u123 Z2999 123)
  have u117 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u121 121)
  have u119 := (R u118 (R u117 (R u113 Z2708 113) 117) 118)
  have u125 := (R u118 (R u117 (R u113 Z2712 113) 117) 118)
  have u101 := (R u118 (R u117 (R u113 Z2713 113) 117) 118)
  have good : Claims4 f s14407 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R Z7336 u85 85),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,(R u96 Z1649 96),Z3524,(R Z6340 u58 58)⟩,⟨⟨Z478,(R (R Z7500 u18 18) u125 125),Z478,Z478⟩,(R (R Z2130 u97 97) u121 121),Z3877,(R (R Z6761 u58 58) u74 74)⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z7708 u101 101) u119 119),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R u112 Z2437 112),Z5259,(R (R Z6916 u74 74) u125 125)⟩,⟨Z1348,(R (R Z3131 u53 53) u57 57),Z5862,(R (R Z7204 u18 18) u74 74)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z7382 u125 125),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u34 (R Z1734 u33 33) 34),Z3618,(R Z6457 u85 85)⟩,⟨⟨Z567,(R (R Z7535 u18 18) u119 119),Z567,Z567⟩,(R u123 Z2235 123),Z4857,(R Z6789 u119 119)⟩,⟨⟨(R u116 Z1019 116),(R (R Z7802 u101 101) u125 125),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z5453,(R Z6975 u85 85)⟩,⟨(R u32 Z1425 32),(R u112 (R u96 Z3306 96) 112),(R Z6018 u58 58),(R (R Z7229 u74 74) u85 85)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z7419 u119 119),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1893 u5 5) u33 33),Z3704,(R Z6570 u101 101)⟩,⟨⟨(R u73 Z651 73),(R Z7587 u125 125),(R u73 Z651 73),(R u73 Z651 73)⟩,Z2311,Z5056,(R (R Z6821 u85 85) u101 101)⟩,⟨(R u118 Z1139 118),Z2797,Z5586,(R Z7040 u74 74)⟩,⟨Z1486,Z3337,(R Z6174 u74 74),(R (R Z7265 u74 74) u101 101)⟩⟩,⟨⟨⟨Z380,(R Z7458 u58 58),Z380,Z380⟩,(R (R Z2024 u101 101) u119 119),Z3829,Z6722⟩,⟨⟨Z740,(R Z7653 u85 85),Z740,Z740⟩,(R u48 Z2362 48),Z5139,(R (R Z6860 u58 58) u101 101)⟩,⟨(R u32 Z1221 32),(R u123 (R (R Z3047 u115 115) u121 121) 123),Z5743,(R Z7181 u74 74)⟩,⟨(R u32 Z1575 32),Z3427,Z6244,(R (R Z7308 u18 18) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7344,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u96 Z1653 96),Z3531,(R (R Z6356 u18 18) u85 85)⟩,⟨⟨Z512,(R (R Z7505 u18 18) u85 85),Z512,Z512⟩,Z2168,Z4746,(R Z6767 u85 85)⟩,⟨⟨Z936,(R Z7715 u58 58),Z936,Z936⟩,(R u48 Z2471 48),Z5266,Z6933⟩,⟨(R Z1359 u74 74),(R (R Z3184 u54 54) u58 58),Z5870,(R (R (R Z7211 u18 18) u74 74) u119 119)⟩⟩,⟨⟨⟨Z261,(R (R Z7399 u18 18) u85 85),Z261,Z261⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3647,(R Z6466 u85 85)⟩,⟨⟨(R Z614 u74 74),(R (R (R Z7543 u18 18) u58 58) u101 101),(R Z614 u74 74),(R Z614 u74 74)⟩,(R u48 Z2248 48),Z4897,(R Z6797 u18 18)⟩,⟨⟨(R u116 Z1031 116),(R (R (R Z7850 u58 58) u119 119) u125 125),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u118 (R u117 Z2762 117) 118),Z5501,Z6983⟩,⟨(R u96 Z1440 96),Z3319,(R Z6053 u85 85),(R (R (R Z7235 u58 58) u74 74) u85 85)⟩⟩,⟨⟨⟨Z309,(R (R Z7426 u85 85) u101 101),Z309,Z309⟩,Z1924,Z3756,(R (R Z6616 u101 101) u119 119)⟩,⟨⟨Z677,(R Z7605 u101 101),Z677,Z677⟩,Z2315,Z5068,(R (R Z6828 u85 85) u125 125)⟩,⟨Z1149,(R (R Z2813 u51 51) u53 53),Z5649,Z7100⟩,⟨(R (R Z1518 u85 85) u125 125),Z3357,(R Z6190 u74 74),(R (R Z7275 u58 58) u74 74)⟩⟩,⟨⟨⟨Z405,(R (R Z7465 u58 58) u101 101),Z405,Z405⟩,(R u48 Z2044 48),Z3859,(R Z6730 u125 125)⟩,⟨⟨Z773,(R (R (R Z7664 u58 58) u85 85) u101 101),Z773,Z773⟩,(R u112 Z2386 112),Z5146,(R Z6868 u125 125)⟩,⟨Z1254,(R (R Z3075 u58 58) u59 59),Z5748,(R (R Z7188 u18 18) u74 74)⟩,⟨(R u96 Z1602 96),Z3446,(R Z6284 u58 58),(R Z7313 u18 18)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z7352 u125 125),Z159,Z159⟩,(R u96 Z1657 96),Z3559,(R (R Z6392 u18 18) u58 58)⟩,⟨⟨(R u73 Z539 73),(R Z7513 u18 18),(R u73 Z539 73),(R u73 Z539 73)⟩,(R (R Z2188 u74 74) u98 98),Z4767,Z6772⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7731 u58 58) u125 125),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u112 Z2476 112),Z5304,Z6939⟩,⟨Z1374,Z3211,Z5956,(R Z7216 u74 74)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z7404 u18 18),(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3665,(R (R Z6480 u85 85) u119 119)⟩,⟨⟨Z621,(R (R (R Z7563 u18 18) u119 119) u125 125),Z621,Z621⟩,(R u112 Z2279 112),Z4910,(R Z6806 u85 85)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u118 (R u117 Z2769 117) 118),Z5535,(R Z6991 u125 125)⟩,⟨(R u96 Z1456 96),Z3323,(R Z6090 u58 58),(R Z7241 u74 74)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z7433 u85 85) u125 125),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R (R Z1972 u98 98) u101 101),Z3762,(R (R Z6692 u58 58) u119 119)⟩,⟨⟨Z695,(R Z7617 u125 125),Z695,Z695⟩,(R (R Z2346 u101 101) u125 125),Z5072,(R Z6835 u119 119)⟩,⟨Z1167,Z2991,Z5692,(R Z7157 u125 125)⟩,⟨(R u32 Z1523 32),Z3384,(R Z6205 u74 74),(R Z7293 u18 18)⟩⟩,⟨⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z7485 u119 119) u125 125),(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,(R u112 Z2061 112),Z3863,(R (R Z6750 u18 18) u74 74)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7672 u85 85) u125 125),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2404 48),Z5183,(R Z6901 u74 74)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u123 Z3082 123),Z5788,(R Z7193 u74 74)⟩,⟨(R u96 Z1607 96),Z3460,(R Z6302 u85 85),Z7321⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R Z7374 u58 58) u101 101),Z184,Z184⟩,(R u50 (R u34 Z1728 34) 50),Z3613,(R Z6436 u119 119)⟩,⟨⟨Z548,(R (R Z7519 u18 18) u58 58),Z548,Z548⟩,(R u123 Z2223 123),Z4827,Z6780⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z7779 u58 58),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u112 Z2484 112),Z5312,Z6964⟩,⟨(R u123 Z1406 123),(R u48 (R u32 Z3280 32) 48),Z5986,(R (R Z7223 u74 74) u119 119)⟩⟩,⟨⟨⟨Z289,Z7412,Z289,Z289⟩,(R u116 Z1854 116),Z3672,Z6508⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z7571 u85 85),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,(R u112 Z2287 112),Z5001,Z6811⟩,⟨Z1103,(R u118 Z2780 118),Z5577,(R (R Z7015 u101 101) u125 125)⟩,⟨Z1476,Z3328,(R Z6124 u85 85),(R (R Z7257 u74 74) u101 101)⟩⟩,⟨⟨⟨Z356,(R Z7441 u58 58),Z356,Z356⟩,Z1990,Z3823,(R Z6714 u74 74)⟩,⟨⟨(R Z723 u74 74),(R (R Z7639 u85 85) u119 119),(R Z723 u74 74),(R Z723 u74 74)⟩,(R u48 Z2351 48),Z5101,Z6849⟩,⟨(R u32 Z1215 32),(R (R Z2997 u114 114) u121 121),Z5727,(R (R Z7176 u74 74) u85 85)⟩,⟨(R u32 Z1535 32),Z3397,(R (R Z6224 u58 58) u74 74),(R Z7303 u119 119)⟩⟩,⟨⟨⟨Z471,(R (R Z7493 u18 18) u101 101),Z471,Z471⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3870,(R Z6755 u74 74)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7698,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2429 112),Z5189,(R Z6908 u74 74)⟩,⟨Z1313,Z3115,Z5831,(R (R Z7199 u58 58) u74 74)⟩,⟨(R u32 Z1642 32),Z3510,Z6324,(R Z7331 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7339 u85 85) u119 119),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z1650 96),Z3525,(R Z6346 u125 125)⟩,⟨⟨(R Z480 u9 9),(R (R Z7501 u18 18) u85 85),(R Z480 u9 9),(R Z480 u9 9)⟩,Z2136,Z3878,(R (R Z6763 u74 74) u125 125)⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z7709 u58 58) u101 101),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R u48 Z2457 48),Z5263,Z6919⟩,⟨Z1351,Z3158,Z5864,(R (R Z7206 u18 18) u74 74)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z7394 u119 119) u125 125),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1765,Z3619,(R Z6458 u85 85)⟩,⟨⟨Z588,(R (R Z7538 u18 18) u125 125),Z588,Z588⟩,Z2237,Z4858,(R Z6792 u125 125)⟩,⟨⟨(R u116 Z1025 116),(R (R (R Z7814 u101 101) u119 119) u125 125),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z5459,(R (R Z6978 u85 85) u119 119)⟩,⟨(R u32 Z1426 32),(R u112 (R u96 Z3309 96) 112),(R Z6020 u58 58),(R (R (R Z7230 u74 74) u85 85) u101 101)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z7422 u125 125),(R Z299 u66 66),(R Z299 u66 66)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3706,(R Z6572 u101 101)⟩,⟨⟨(R Z668 u69 69),(R Z7597 u101 101),(R Z668 u69 69),(R Z668 u69 69)⟩,Z2312,Z5058,(R Z6822 u85 85)⟩,⟨(R u118 Z1140 118),Z2807,Z5597,(R Z7074 u101 101)⟩,⟨(R (R Z1514 u85 85) u125 125),Z3339,(R (R Z6185 u74 74) u85 85),(R (R (R Z7268 u74 74) u101 101) u119 119)⟩⟩,⟨⟨⟨Z383,(R Z7460 u125 125),Z383,Z383⟩,(R (R Z2027 u101 101) u119 119),Z3830,(R Z6723 u101 101)⟩,⟨⟨Z748,(R (R Z7657 u58 58) u85 85),Z748,Z748⟩,(R u48 Z2364 48),Z5143,(R (R Z6862 u101 101) u125 125)⟩,⟨(R u96 Z1229 96),(R u123 (R (R Z3049 u115 115) u121 121) 123),Z5744,(R (R Z7184 u74 74) u119 119)⟩,⟨(R u32 Z1576 32),Z3433,(R Z6248 u85 85),(R Z7309 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z7345 u101 101),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,(R u96 Z1654 96),Z3533,(R Z6368 u18 18)⟩,⟨⟨Z518,(R (R (R Z7508 u18 18) u85 85) u119 119),Z518,Z518⟩,(R (R Z2184 u74 74) u98 98),Z4751,Z6768⟩,⟨⟨Z941,(R Z7717 u125 125),Z941,Z941⟩,(R u112 Z2472 112),Z5267,(R Z6934 u85 85)⟩,⟨Z1360,(R u118 Z3201 118),Z5871,(R (R (R Z7212 u18 18) u58 58) u74 74)⟩⟩,⟨⟨⟨Z262,(R Z7400 u18 18),Z262,Z262⟩,Z1796,Z3649,(R Z6467 u85 85)⟩,⟨⟨Z616,(R (R (R Z7545 u18 18) u101 101) u125 125),Z616,Z616⟩,(R u48 Z2259 48),Z4900,(R (R Z6798 u18 18) u101 101)⟩,⟨Z1036,(R u118 (R u117 Z2763 117) 118),Z5502,(R Z6984 u101 101)⟩,⟨(R u96 Z1445 96),Z3320,Z6073,(R (R (R Z7237 u74 74) u85 85) u125 125)⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R Z7427 u85 85),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R u34 Z1931 34),Z3759,(R (R Z6618 u58 58) u101 101)⟩,⟨⟨Z678,(R (R Z7609 u58 58) u101 101),Z678,Z678⟩,(R (R Z2342 u101 101) u125 125),Z5069,Z6830⟩,⟨Z1160,Z2840,Z5652,(R Z7106 u125 125)⟩,⟨(R u32 Z1520 32),Z3359,(R Z6192 u74 74),(R (R Z7277 u74 74) u125 125)⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z7467 u101 101) u125 125),(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,(R u48 Z2045 48),Z3860,Z6735⟩,⟨⟨Z774,(R (R (R Z7666 u85 85) u101 101) u125 125),Z774,Z774⟩,(R u112 Z2387 112),Z5147,(R (R Z6878 u58 58) u119 119)⟩,⟨Z1255,(R (R Z3077 u52 52) u59 59),Z5752,(R Z7189 u74 74)⟩,⟨(R u96 Z1603 96),Z3451,(R Z6290 u125 125),(R (R Z7316 u18 18) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u3 3),(R Z7362 u101 101),(R Z163 u3 3),(R Z163 u3 3)⟩,(R u96 Z1658 96),Z3560,(R Z6404 u85 85)⟩,⟨⟨(R u73 Z541 73),(R (R Z7514 u18 18) u101 101),(R u73 Z541 73),(R u73 Z541 73)⟩,Z2189,Z4773,(R Z6775 u119 119)⟩,⟨⟨Z967,(R Z7769 u101 101),Z967,Z967⟩,(R u112 Z2479 112),Z5305,(R Z6945 u125 125)⟩,⟨(R u123 Z1396 123),(R (R Z3261 u119 119) u125 125),(R Z5962 u74 74),(R Z7218 u74 74)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z7407 u18 18) u119 119),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1818,Z3666,(R (R Z6482 u58 58) u85 85)⟩,⟨⟨Z622,(R (R (R Z7565 u18 18) u58 58) u125 125),Z622,Z622⟩,(R u112 Z2280 112),Z4916,Z6807⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R u118 Z2774 118),Z5537,(R Z7005 u119 119)⟩,⟨(R u96 Z1458 96),Z3325,(R Z6092 u58 58),(R (R Z7244 u74 74) u119 119)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z7435,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1977,Z3763,(R (R Z6700 u119 119) u125 125)⟩,⟨⟨Z697,(R Z7634 u85 85),Z697,Z697⟩,(R (R Z2347 u101 101) u125 125),Z5091,(R Z6836 u58 58)⟩,⟨(R (R Z1196 u85 85) u119 119),(R (R Z2993 u114 114) u121 121),Z5704,(R Z7173 u74 74)⟩,⟨(R u32 Z1531 32),Z3385,(R Z6206 u74 74),Z7294⟩⟩,⟨⟨⟨(R u73 (R u65 Z450 65) 73),(R (R Z7487 u58 58) u125 125),(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,(R u112 Z2071 112),Z3866,(R Z6751 u74 74)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7682 u58 58) u85 85) u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2405 48),Z5184,(R Z6902 u74 74)⟩,⟨(R u73 Z1283 73),(R u123 (R u116 Z3087 116) 123),Z5810,(R (R Z7194 u74 74) u101 101)⟩,⟨(R u96 Z1608 96),Z3462,Z6306,(R Z7324 u101 101)⟩⟩⟩,⟨⟨⟨⟨Z185,(R (R Z7376 u101 101) u125 125),Z185,Z185⟩,(R u50 (R u34 Z1729 34) 50),Z3615,(R Z6440 u58 58)⟩,⟨⟨(R u73 Z550 73),(R (R Z7521 u18 18) u125 125),(R u73 Z550 73),(R u73 Z550 73)⟩,(R u123 Z2227 123),Z4833,(R Z6781 u85 85)⟩,⟨⟨Z989,(R (R Z7793 u119 119) u125 125),Z989,Z989⟩,(R u112 Z2487 112),Z5362,(R Z6971 u85 85)⟩,⟨Z1407,(R u48 (R u32 Z3283 32) 48),Z6002,(R (R Z7224 u58 58) u74 74)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z7414,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R Z1866 u98 98),Z3699,(R Z6520 u119 119)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z7579,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z2295,Z5007,(R Z6817 u125 125)⟩,⟨(R Z1119 u54 54),(R u118 (R Z2786 u114 114) 118),Z5579,(R Z7018 u119 119)⟩,⟨Z1483,Z3331,(R Z6140 u101 101),(R (R Z7261 u74 74) u119 119)⟩⟩,⟨⟨⟨Z359,(R Z7443 u125 125),Z359,Z359⟩,Z1993,Z3824,Z6715⟩,⟨⟨Z735,(R (R Z7640 u58 58) u85 85),Z735,Z735⟩,(R u48 Z2352 48),Z5110,(R Z6853 u58 58)⟩,⟨(R u32 Z1216 32),(R Z2998 u114 114),Z5730,(R Z7177 u74 74)⟩,⟨(R u96 Z1556 96),Z3417,(R (R Z6230 u74 74) u125 125),(R Z7304 u58 58)⟩⟩,⟨⟨⟨Z472,(R Z7494 u18 18),Z472,Z472⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3872,(R (R Z6756 u74 74) u101 101)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7701 u119 119),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2433 112),Z5192,(R (R Z6909 u74 74) u101 101)⟩,⟨(R (R Z1333 u18 18) u58 58),Z3121,Z5849,(R (R Z7201 u74 74) u125 125)⟩,⟨(R u96 Z1643 96),Z3519,(R Z6334 u119 119),(R Z7332 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7340 u58 58) u85 85),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u96 Z1651 96),Z3528,(R Z6352 u18 18)⟩,⟨⟨(R Z481 u9 9),(R (R Z7503 u18 18) u85 85),(R Z481 u9 9),(R Z481 u9 9)⟩,(R u34 Z2145 34),Z3881,Z6764⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z7711 u101 101) u125 125),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u48 Z2462 48),Z5264,(R Z6931 u125 125)⟩,⟨(R Z1354 u74 74),(R (R Z3179 u54 54) u58 58),Z5865,(R (R (R Z7207 u18 18) u74 74) u101 101)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z7396 u58 58) u125 125),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3641,(R (R Z6461 u85 85) u101 101)⟩,⟨⟨Z591,(R (R Z7539 u18 18) u101 101),Z591,Z591⟩,(R u48 Z2243 48),Z4884,(R (R Z6794 u18 18) u85 85)⟩,⟨⟨(R u116 Z1028 116),(R (R Z7827 u58 58) u119 119),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z5463,(R (R Z6979 u58 58) u85 85)⟩,⟨(R u32 Z1431 32),(R u112 (R u96 Z3310 96) 112),Z6040,(R (R Z7231 u74 74) u85 85)⟩⟩,⟨⟨⟨Z300,(R Z7423 u85 85),Z300,Z300⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3710,(R Z6588 u119 119)⟩,⟨⟨Z671,Z7598,Z671,Z671⟩,Z2313,Z5062,(R (R Z6825 u85 85) u119 119)⟩,⟨(R Z1142 u85 85),(R (R Z2809 u51 51) u53 53),Z5603,(R Z7095 u85 85)⟩,⟨(R (R Z1516 u85 85) u125 125),Z3351,(R (R Z6186 u74 74) u85 85),(R (R (R Z7269 u58 58) u74 74) u101 101)⟩⟩,⟨⟨⟨Z403,(R Z7461 u101 101),Z403,Z403⟩,(R u48 Z2039 48),Z3831,Z6724⟩,⟨⟨Z749,(R (R Z7659 u85 85) u125 125),Z749,Z749⟩,(R u112 Z2376 112),Z5144,(R Z6865 u119 119)⟩,⟨(R u96 Z1238 96),(R u123 (R Z3050 u115 115) 123),Z5745,(R (R Z7185 u58 58) u74 74)⟩,⟨(R u32 Z1578 32),Z3437,Z6266,(R Z7311 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z7349 u119 119),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,(R u96 Z1655 96),Z3555,(R (R Z6372 u18 18) u101 101)⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R (R Z7509 u18 18) u58 58) u85 85),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R Z2185 u74 74),Z4757,Z6770⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7727 u58 58) u119 119),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u112 Z2473 112),Z5280,Z6935⟩,⟨Z1362,(R u118 Z3202 118),Z5872,(R (R (R Z7214 u18 18) u74 74) u125 125)⟩⟩,⟨⟨⟨Z263,(R Z7402 u18 18),Z263,Z263⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3651,(R Z6468 u85 85)⟩,⟨⟨(R Z617 u74 74),(R (R Z7548 u18 18) u119 119),(R Z617 u74 74),(R Z617 u74 74)⟩,(R u48 Z2261 48),Z4903,(R Z6799 u18 18)⟩,⟨Z1044,(R u118 (R u117 Z2764 117) 118),Z5505,Z6985⟩,⟨(R u96 Z1446 96),Z3321,Z6075,(R Z7239 u74 74)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z7430 u85 85) u119 119),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R Z1948 u54 54),Z3760,(R Z6640 u119 119)⟩,⟨⟨Z680,(R Z7614 u119 119),Z680,Z680⟩,(R Z2344 u125 125),Z5070,(R Z6831 u101 101)⟩,⟨Z1161,(R (R Z2866 u52 52) u54 54),Z5662,(R Z7111 u85 85)⟩,⟨(R u32 Z1521 32),Z3372,(R Z6198 u74 74),(R (R (R Z7287 u58 58) u74 74) u119 119)⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),(R Z7470 u119 119),(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,(R u48 Z2048 48),Z3861,(R Z6748 u74 74)⟩,⟨⟨Z777,(R (R Z7669 u85 85) u119 119),Z777,Z777⟩,(R u112 Z2390 112),Z5160,(R (R Z6880 u119 119) u125 125)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z3078 u52 52) u58 58),Z5782,(R (R Z7190 u74 74) u85 85)⟩,⟨(R u96 Z1605 96),Z3452,(R Z6294 u18 18),(R (R Z7319 u18 18) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),(R Z7369 u125 125),(R Z164 u3 3),(R Z164 u3 3)⟩,(R u50 (R u34 Z1724 34) 50),Z3561,(R Z6420 u101 101)⟩,⟨⟨(R u73 Z542 73),(R Z7515 u18 18),(R u73 Z542 73),(R u73 Z542 73)⟩,Z2204,Z4779,(R Z6776 u58 58)⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z7772 u101 101) u119 119),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R u112 Z2480 112),Z5306,(R Z6959 u85 85)⟩,⟨(R u123 Z1401 123),Z3264,(R Z5964 u74 74),(R (R Z7219 u74 74) u101 101)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z7410 u18 18) u125 125),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u34 Z1822 34),Z3668,(R (R Z6484 u58 58) u85 85)⟩,⟨⟨Z628,(R Z7567 u85 85),Z628,Z628⟩,(R u112 Z2285 112),Z4926,Z6809⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u118 Z2775 118),Z5540,(R Z7008 u125 125)⟩,⟨Z1466,Z3326,(R Z6098 u125 125),(R (R Z7245 u58 58) u74 74)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z7436 u101 101),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1978,Z3764,(R (R Z6706 u58 58) u125 125)⟩,⟨⟨(R Z718 u74 74),(R (R Z7635 u85 85) u101 101),(R Z718 u74 74),(R Z718 u74 74)⟩,(R u48 Z2349 48),Z5097,(R Z6838 u125 125)⟩,⟨(R u32 Z1203 32),(R (R Z2994 u114 114) u121 121),Z5707,(R (R Z7174 u18 18) u74 74)⟩,⟨(R u32 Z1533 32),Z3388,(R Z6207 u74 74),(R Z7295 u85 85)⟩⟩,⟨⟨⟨(R u73 (R u65 Z452 65) 73),(R Z7490 u18 18),(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,Z2083,Z3868,(R (R Z6752 u74 74) u85 85)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z7686 u58 58) u85 85) u125 125),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2408 48),Z5185,(R (R Z6905 u74 74) u85 85)⟩,⟨(R (R Z1302 u81 81) u121 121),Z3108,Z5816,(R Z7195 u74 74)⟩,⟨(R u32 Z1629 32),Z3500,(R Z6318 u101 101),Z7325⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z7379 u119 119),Z186,Z186⟩,(R u50 (R u34 Z1731 34) 50),Z3616,(R Z6450 u85 85)⟩,⟨⟨(R u73 Z551 73),(R (R Z7531 u18 18) u101 101),(R u73 Z551 73),(R u73 Z551 73)⟩,(R u123 Z2229 123),Z4852,Z6782⟩,⟨⟨(R (R Z1011 u18 18) u52 52),(R (R Z7795 u58 58) u125 125),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,(R u116 Z2671 116),Z5414,(R Z6973 u85 85)⟩,⟨(R u32 Z1414 32),(R u48 (R u32 Z3284 32) 48),Z6004,(R (R Z7226 u74 74) u125 125)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z7415 u101 101),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1873,Z3701,(R Z6524 u58 58)⟩,⟨⟨(R u73 Z645 73),(R Z7580 u101 101),(R u73 Z645 73),(R u73 Z645 73)⟩,Z2303,Z5050,(R Z6818 u85 85)⟩,⟨(R (R Z1121 u18 18) u54 54),Z2795,Z5580,(R Z7021 u125 125)⟩,⟨Z1484,Z3333,(R Z6156 u119 119),(R (R Z7262 u58 58) u74 74)⟩⟩,⟨⟨⟨Z377,(R Z7453 u101 101),Z377,Z377⟩,Z1996,Z3825,(R Z6719 u85 85)⟩,⟨⟨Z737,(R (R Z7642 u85 85) u125 125),Z737,Z737⟩,(R u48 Z2359 48),Z5122,(R Z6855 u125 125)⟩,⟨(R u32 Z1218 32),(R u123 Z3035 123),Z5731,(R Z7179 u74 74)⟩,⟨(R u96 Z1557 96),Z3420,(R (R Z6232 u74 74) u125 125),(R Z7306 u125 125)⟩⟩,⟨⟨⟨Z475,(R (R Z7497 u18 18) u119 119),Z475,Z475⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3874,(R Z6757 u74 74)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7704 u125 125),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2435 112),Z5211,(R Z6910 u74 74)⟩,⟨Z1335,(R (R Z3127 u53 53) u57 57),Z5852,(R (R Z7202 u18 18) u74 74)⟩,⟨(R u96 Z1646 96),Z3521,(R Z6336 u119 119),(R Z7334 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z7342 u85 85) u125 125),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,(R u96 Z1652 96),Z3530,(R (R Z6353 u18 18) u85 85)⟩,⟨⟨(R Z483 u9 9),(R (R (R Z7504 u18 18) u85 85) u101 101),(R Z483 u9 9),(R Z483 u9 9)⟩,(R Z2159 u58 58),Z4740,Z6766⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z7714 u119 119),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R u48 Z2465 48),Z5265,(R Z6932 u18 18)⟩,⟨(R Z1356 u74 74),(R (R Z3180 u54 54) u58 58),Z5868,(R (R Z7208 u18 18) u74 74)⟩⟩,⟨⟨⟨Z247,(R Z7398 u18 18),Z247,Z247⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3644,(R (R Z6464 u85 85) u101 101)⟩,⟨⟨(R Z612 u74 74),(R (R (R Z7542 u18 18) u101 101) u119 119),(R Z612 u74 74),(R Z612 u74 74)⟩,(R u48 Z2247 48),Z4896,(R Z6795 u18 18)⟩,⟨⟨(R u116 Z1030 116),(R (R Z7829 u119 119) u125 125),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u116 (R Z2680 u114 114) 116),Z5499,(R (R Z6981 u85 85) u125 125)⟩,⟨(R u32 Z1432 32),Z3317,Z6042,(R (R (R Z7234 u74 74) u85 85) u119 119)⟩⟩,⟨⟨⟨Z308,(R Z7425 u85 85),Z308,Z308⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3719,(R Z6598 u125 125)⟩,⟨⟨Z676,(R Z7604 u125 125),Z676,Z676⟩,Z2314,Z5064,(R (R Z6826 u58 58) u85 85)⟩,⟨Z1148,(R (R Z2810 u51 51) u53 53),Z5646,Z7096⟩,⟨(R (R Z1517 u85 85) u125 125),Z3352,(R (R Z6188 u74 74) u85 85),(R (R Z7274 u74 74) u119 119)⟩⟩,⟨⟨⟨Z404,(R (R Z7464 u101 101) u119 119),Z404,Z404⟩,(R u48 Z2041 48),Z3854,(R Z6727 u119 119)⟩,⟨⟨Z767,(R (R Z7660 u85 85) u101 101),Z767,Z767⟩,(R u112 Z2385 112),Z5145,(R Z6866 u58 58)⟩,⟨(R u96 Z1242 96),(R u123 (R (R Z3051 u115 115) u121 121) 123),Z5746,(R (R Z7187 u74 74) u125 125)⟩,⟨(R u32 Z1582 32),Z3445,(R Z6280 u119 119),(R (R Z7312 u18 18) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z7350 u58 58),Z141,Z141⟩,(R u96 Z1656 96),Z3557,(R (R Z6388 u18 18) u119 119)⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R (R Z7511 u18 18) u85 85) u125 125),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R (R Z2186 u74 74) u98 98),Z4763,(R Z6771 u101 101)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7729 u119 119) u125 125),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u112 Z2475 112),Z5303,(R Z6938 u101 101)⟩,⟨Z1371,(R Z3207 u125 125),Z5895,(R (R Z7215 u74 74) u85 85)⟩⟩,⟨⟨⟨Z267,(R (R Z7403 u18 18) u101 101),Z267,Z267⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3663,(R (R Z6477 u85 85) u119 119)⟩,⟨⟨Z618,(R (R Z7551 u18 18) u125 125),Z618,Z618⟩,(R u112 Z2269 112),Z4904,(R (R Z6805 u18 18) u125 125)⟩,⟨(R (R Z1064 u17 17) u53 53),(R u118 (R u117 Z2768 117) 118),Z5508,(R Z6988 u119 119)⟩,⟨(R u96 Z1450 96),Z3322,(R Z6088 u119 119),(R (R Z7240 u74 74) u101 101)⟩⟩,⟨⟨⟨Z346,(R (R Z7431 u58 58) u85 85),Z346,Z346⟩,(R u118 Z1970 118),Z3761,(R Z6650 u125 125)⟩,⟨⟨Z694,(R Z7615 u58 58),Z694,Z694⟩,(R (R Z2345 u101 101) u125 125),Z5071,Z6832⟩,⟨Z1164,(R u118 (R u116 Z2879 116) 118),Z5679,(R (R Z7117 u85 85) u125 125)⟩,⟨(R u32 Z1522 32),Z3375,(R (R Z6202 u74 74) u101 101),(R (R (R Z7289 u74 74) u119 119) u125 125)⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),(R Z7473 u125 125),(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,(R u48 Z2050 48),Z3862,(R Z6749 u74 74)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7670 u58 58) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2402 48),Z5173,(R (R Z6882 u58 58) u125 125)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u123 (R u116 Z3080 116) 123),Z5785,(R Z7191 u74 74)⟩,⟨(R u96 Z1606 96),Z3456,Z6298,(R Z7320 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R Z165 u3 3),(R (R Z7373 u101 101) u119 119),(R Z165 u3 3),(R Z165 u3 3)⟩,(R u50 (R u34 Z1726 34) 50),Z3564,Z6424⟩,⟨⟨Z545,(R (R Z7518 u18 18) u119 119),Z545,Z545⟩,(R Z2212 u59 59),Z4812,(R Z6778 u125 125)⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z7775 u101 101) u125 125),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R u112 Z2482 112),Z5309,Z6960⟩,⟨(R u123 Z1405 123),(R u48 (R u32 Z3274 32) 48),(R Z5981 u85 85),(R Z7220 u74 74)⟩⟩,⟨⟨⟨Z288,(R Z7411 u85 85),Z288,Z288⟩,(R u116 Z1852 116),Z3670,(R Z6502 u101 101)⟩,⟨⟨Z634,(R Z7569 u85 85),Z634,Z634⟩,(R u112 Z2286 112),Z4932,(R Z6810 u101 101)⟩,⟨Z1095,(R u118 Z2776 118),Z5541,(R (R Z7012 u101 101) u119 119)⟩,⟨Z1475,Z3327,(R Z6121 u85 85),(R (R Z7247 u74 74) u125 125)⟩⟩,⟨⟨⟨Z353,(R Z7440 u119 119),Z353,Z353⟩,Z1989,Z3820,(R (R Z6708 u58 58) u125 125)⟩,⟨⟨(R Z720 u74 74),(R Z7636 u85 85),(R Z720 u74 74),(R Z720 u74 74)⟩,(R u48 Z2350 48),Z5100,(R Z6848 u101 101)⟩,⟨(R u32 Z1212 32),(R (R Z2996 u114 114) u121 121),Z5720,(R Z7175 u74 74)⟩,⟨(R u32 Z1534 32),Z3392,(R (R Z6218 u74 74) u119 119),(R Z7299 u101 101)⟩⟩,⟨⟨⟨(R (R u73 Z455 73) u74 74),(R Z7492 u18 18),(R (R u73 Z455 73) u74 74),(R (R u73 Z455 73) u74 74)⟩,Z2084,Z3869,(R Z6753 u74 74)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7697 u101 101),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2411 48),Z5186,(R Z6906 u74 74)⟩,⟨Z1307,Z3109,Z5830,(R (R Z7198 u74 74) u119 119)⟩,⟨(R u32 Z1633 32),Z3505,Z6322,(R Z7328 u119 119)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z7380 u58 58),Z187,Z187⟩,(R u50 (R u34 Z1732 34) 50),Z3617,(R Z6452 u85 85)⟩,⟨⟨(R Z563 u67 67),(R Z7532 u18 18),(R Z563 u67 67),(R Z563 u67 67)⟩,(R u123 Z2232 123),Z4854,(R Z6785 u101 101)⟩,⟨⟨Z1018,(R (R Z7800 u58 58) u101 101),Z1018,Z1018⟩,(R u116 Z2674 116),Z5417,(R (R Z6974 u85 85) u101 101)⟩,⟨(R u32 Z1420 32),(R u112 (R u96 Z3300 96) 112),(R Z6016 u119 119),(R (R Z7227 u74 74) u85 85)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z7416,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1892 u33 33) u53 53),Z3703,(R Z6530 u125 125)⟩,⟨⟨(R u73 Z650 73),Z7581,(R u73 Z650 73),(R u73 Z650 73)⟩,Z2305,Z5053,(R Z6820 u85 85)⟩,⟨(R u118 Z1134 118),Z2796,Z5583,(R (R Z7033 u119 119) u125 125)⟩,⟨Z1485,Z3335,(R Z6170 u74 74),(R (R Z7264 u74 74) u125 125)⟩⟩,⟨⟨⟨Z378,(R Z7457 u119 119),Z378,Z378⟩,Z2021,Z3827,Z6720⟩,⟨⟨Z739,(R (R Z7652 u85 85) u101 101),Z739,Z739⟩,(R u48 Z2360 48),Z5137,(R (R Z6859 u101 101) u119 119)⟩,⟨(R u32 Z1219 32),(R u123 (R (R Z3046 u115 115) u121 121) 123),Z5733,(R (R Z7180 u74 74) u101 101)⟩,⟨(R u96 Z1561 96),Z3424,Z6234,(R Z7307 u18 18)⟩⟩,⟨⟨⟨Z476,(R (R Z7498 u18 18) u58 58),Z476,Z476⟩,(R u73 Z2113 73),Z3875,(R (R Z6760 u74 74) u119 119)⟩,⟨⟨Z920,(R Z7705 u101 101),Z920,Z920⟩,(R u112 Z2436 112),Z5217,(R (R Z6913 u74 74) u119 119)⟩,⟨Z1342,(R (R Z3130 u53 53) u57 57),Z5859,(R (R (R Z7203 u18 18) u74 74) u85 85)⟩,⟨(R u96 Z1647 96),Z3522,(R Z6338 u58 58),(R (R Z7335 u85 85) u101 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14407 ok14407)
