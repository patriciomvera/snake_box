import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s34498 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3408249) (lf 945849385739501610) (lf 2113540)) (node (lf 26941055131661) (lf 9298077833243826683932) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832738445) (lf 1157562552718147598) (lf 14832738445) (lf 14832738445)) (node (lf 138554572898476) (lf 7305604284502109274124) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 1171471) (lf 963886881576763476) (lf 1171471) (lf 1171471)) (node (lf 11879653521) (lf 9297942731852075089960) (lf 11879653521) (lf 11879653521)) (node (lf 120410819158163) (lf 909818389160312865) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204713140467) (lf 7748326143371455447054) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 13745439023113) (lf 9298059812248247402512) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001394393243) (lf 7822320306140008218676) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398278219) (lf 134154512506962) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326217) (lf 1071950177184858132) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627843104918) (lf 9372026936926361485336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105533) (lf 9372026971011221946454) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 7305658325498614562824) (lf 14967070935) (lf 14967070935)) (node (lf 3408193) (lf 7305658335394219212826) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13745036271621) (lf 3473789) (lf 1099009162371514410) (lf 13745036271621)) (node (lf 1417357) (lf 9372080982320913285148) (lf 1417357) (lf 1417357)) (node (lf 114912858300559) (lf 141301337702420) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144046262788341966) (lf 7748398199865981878284) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 9346855575561) (lf 8043465042451602014224) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 7896161319033439420456) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206611) (lf 1157533967294447658) (lf 134705007206611) (lf 134705007206611)) (node (lf 14020102025499227422780) (lf 1098971777096564750) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1270064576834273307) (lf 6862891440528599253016) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094074909) (lf 7896161326730020814902) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139083) (lf 6272523563778688778248) (lf 138003542139083) (lf 138003542139083)) (node (lf 3211543) (lf 1126010965704917012) (lf 3211543) (lf 3211543))) (node (node (lf 98967590600836) (lf 9297870667660967264284) (lf 98967590600836) (lf 98967590600836)) (node (lf 696397) (lf 765700456466169864) (lf 696397) (lf 696397)) (node (lf 663585) (lf 1071931485487251464) (lf 663585) (lf 663585)) (node (lf 3539273) (lf 1071941381091901466) (lf 3539273) (lf 3539273)))) (node (node (node (lf 92919001391241) (lf 900827138058944536) (lf 1126030756914511922) (lf 92919001391241)) (node (lf 96218744414351) (lf 7379508364282998194206) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781587041621250719886) (lf 1071945232067444758) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 136905641320629) (lf 8781559983183671934988) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 29139004497941) (lf 7526983229984559317008) (lf 29139004497941) (lf 29139004497941)) (node (lf 104465886920854) (lf 7379517380278345973806) (lf 104465886920854) (lf 104465886920854)) (node (lf 119311441748119) (lf 111061479538738) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153061709118554334) (lf 9224443971639603740686) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 33537051025429) (lf 7379454317788934766616) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341815) (lf 9298086856935755857978) (lf 4228341815) (lf 4228341815)) (node (lf 9224362949183415074970) (lf 8781289765007005958152) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3473695) (lf 7748380190965030502422) (lf 3473695) (lf 3473695))) (node (node (lf 126456052433063) (lf 7600842270470639566876) (lf 126456052433063) (lf 126456052433063)) (node (lf 1035945575462789314) (lf 88520081686540) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9445732885817342951584) (lf 9224443968341068857352) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391829) (lf 9224443978236673507354) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9887797112474236461060) (lf 900827140072210486) (lf 9224444004624952574026) (lf 9887797112474236461060)) (node (lf 3288719401) (lf 7896107270340352737310) (lf 3288719401) (lf 3288719401)) (node (lf 16174948559) (lf 909815645750247450) (lf 16174948559) (lf 16174948559)) (node (lf 205617131094070) (lf 1125977980355641358) (lf 205617131094070) (lf 205617131094070))) (node (node (lf 1252047979033116695) (lf 9297942718657935556624) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16711622837) (lf 9150512897748741242926) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 945864784204152902) (lf 8120901717) (lf 8120901717)) (node (lf 3219847) (lf 945840589646282772) (lf 3219847) (lf 3219847))) (node (node (lf 52228882915351) (lf 7822257240352062128152) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325151) (lf 9298239987019668127816) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 675614714251886600) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 1125982378402398230) (lf 3309867) (lf 3309867))) (node (node (lf 12416524425) (lf 9371765730346996776988) (lf 12416524425) (lf 12416524425)) (node (lf 181425459003467) (lf 747686058359308302) (lf 181425459003467) (lf 181425459003467)) (node (lf 16712081577) (lf 891789696731086860) (lf 16712081577) (lf 16712081577)) (node (lf 3244399) (lf 7748524314949199642662) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 13020315780) (lf 3506553) (lf 7453376411968333201450) (lf 13020315780)) (node (lf 11879686315) (lf 8043735265026314502172) (lf 11879686315) (lf 11879686315)) (node (lf 61028331806791) (lf 93461307203604) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856700463) (lf 9224065668171392303116) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43433863667727) (lf 1144046259834699888) (lf 43433863667727) (lf 43433863667727)) (node (lf 1378133375436881971) (lf 9297978760649094119464) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 133605361344659) (lf 945847192018108454) (lf 133605361344659) (lf 133605361344659)) (node (lf 139105067032763) (lf 747675606824828942) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 84628054252200188107194376) (lf 9298086833846011674640) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001260044443) (lf 7896044233139708969014) (lf 138001260044443) (lf 138001260044443)) (node (lf 52232909905947) (lf 1126015364221583442) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 111055640870932) (lf 3211535) (lf 3211535))) (node (node (lf 270367) (lf 6346391615862070296604) (lf 270367) (lf 270367)) (node (lf 1450145) (lf 9372081016405773746266) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 1098969577670623240) (lf 14967038159) (lf 14967038159)) (node (lf 3522881) (lf 1098969578878582810) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 945864778902454322) (lf 40133852274697)) (node (lf 25841409253391) (lf 7822176178857304195102) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609439695047) (lf 725164212468531222) (lf 122609439695047) (lf 122609439695047)) (node (lf 1144045712428351662) (lf 891789696731332620) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 82209907429036952849055752) (lf 6862891436130552741904) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 30239992635415) (lf 8855401018067335692328) (lf 30239992635415) (lf 30239992635415)) (node (lf 134154915848402) (lf 945849391041364010) (lf 134154915848402) (lf 134154915848402)) (node (lf 139105067245789) (lf 945833992576712718) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 120407060603027) (lf 7895909108658213191704) (lf 120407060603027) (lf 120407060603027)) (node (lf 8389107741) (lf 9371900852629469298742) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356819) (lf 7748263089678137262088) (lf 138003676356819) (lf 138003676356819)) (node (lf 3408153) (lf 134156391399444) (lf 3408153) (lf 3408153))) (node (node (lf 12081004676) (lf 7379454319987958022172) (lf 12081004676) (lf 12081004676)) (node (lf 1459212463857270788) (lf 945844441561317384) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1827025) (lf 7748524298456525225992) (lf 1827025) (lf 1827025)) (node (lf 3260747) (lf 7748524308352129875994) (lf 3260747) (lf 3260747)))) (node (node (node (lf 756688309946753156) (lf 900827138327379996) (lf 1098989373040967750) (lf 756688309946753156)) (node (lf 131403384971407) (lf 7379517371482252951582) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 1125988427595989014) (lf 1712209) (lf 1712209)) (node (lf 136905641074869) (lf 1098993767195230220) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46732801187861) (lf 7379454313390888255504) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639465) (lf 9371765740242601426990) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 115457378631730) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061708313116862) (lf 82466727706644) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 85837127663781805736280084) (lf 7600842268271616311320) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341879) (lf 9371909862027747311674) (lf 8523341879) (lf 8523341879)) (node (lf 8389369947) (lf 693629111150739464) (lf 8389369947) (lf 8389369947)) (node (lf 3211559) (lf 765694403380854806) (lf 3211559) (lf 3211559))) (node (node (lf 1333096279248805926) (lf 9371729701549977747484) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 44535120453641) (lf 945844441829752844) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958119) (lf 639588116256112652) (lf 1958119) (lf 1958119)) (node (lf 3539285) (lf 7453250308979743342630) (lf 3539285) (lf 3539285)))) (node (node (node (lf 112709673787525) (lf 900827140340645946) (lf 1126034063234121838) (lf 112709673787525)) (node (lf 3288702993) (lf 8043699237328807100446) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 1071945232335880218) (lf 14027432081) (lf 14027432081)) (node (lf 1693423836756377656) (lf 675618012786769934) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 118208171548823) (lf 7896026197850478526480) (lf 118208171548823) (lf 118208171548823)) (node (lf 1531963) (lf 8855392014166615818286) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 134153707462726) (lf 8120901657) (lf 8120901657)) (node (lf 3318163) (lf 765703198936973332) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614550798350) (lf 7822320290746845429784) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1056825) (lf 9372081008709192351820) (lf 1056825) (lf 1056825)) (node (lf 14832738461) (lf 1098960781577469960) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 9224263832052555104278) (lf 3457325) (lf 3457325))) (node (node (lf 32438747504683) (lf 8043618171436002656284) (lf 32438747504683) (lf 32438747504683)) (node (lf 113263389532354) (lf 88520215904270) (lf 113263389532354) (lf 113263389532354)) (node (lf 136355549855912) (lf 134149813993484) (lf 136355549855912) (lf 136355549855912)) (node (lf 3375473) (lf 7748542329347709157414) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 73733) (lf 3244411) (lf 9224263843047671382058) (lf 73733)) (node (lf 1417387) (lf 8855401011470265925660) (lf 1417387) (lf 1417387)) (node (lf 43435743043599) (lf 10804936724) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648379043718479918) (lf 7453232280287582666764) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1216014783430770703) (lf 6420151563962208682000) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1482805) (lf 7896107275837910876200) (lf 1482805) (lf 1482805)) (node (lf 8929206032956583854226) (lf 134151559979046) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1144052860663513274) (lf 8781397854696597929998) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 972878685320454280) (lf 9298122862643030704144) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 9224227824150619963546) (lf 9371783759039157452854) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 50033349713947) (lf 1157562559160598638) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440913) (lf 137447141163028) (lf 3440913) (lf 3440913))) (node (node (lf 1319071) (lf 7379409283991684235292) (lf 1319071) (lf 1319071)) (node (lf 1630403) (lf 88521021857818) (lf 1630403) (lf 1630403)) (node (lf 14966972575) (lf 7453250292487068925960) (lf 14966972575) (lf 14966972575)) (node (lf 3342661) (lf 7453250302382673575962) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205152083120300036) (lf 878288798419763216) (lf 945866977925742642) (lf 9740205152083120300036)) (node (lf 61026049777679) (lf 9297915704756752678942) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439694991) (lf 765700457405693974) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974511) (lf 134149814239244) (lf 1974511) (lf 1974511))) (node (node (lf 7674638256168252850316) (lf 8043483056850111528976) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3691307031) (lf 9372026945722454507560) (lf 3691307031) (lf 3691307031)) (node (lf 5973401683) (lf 134151828414506) (lf 5973401683) (lf 5973401683)) (node (lf 9445872513900345000124) (lf 8781541969884674048014) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 120409073868947) (lf 6862900447727854010392) (lf 120409073868947) (lf 120409073868947)) (node (lf 16980091067) (lf 9150666024534118629430) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855819) (lf 639585915219591176) (lf 138003407855819) (lf 138003407855819)) (node (lf 3244315) (lf 693636809342795798) (lf 3244315) (lf 3244315))) (node (node (lf 161631296618535) (lf 9297915703657241051164) (lf 161631296618535) (lf 161631296618535)) (node (lf 179225630408775) (lf 1125988426656464904) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810641) (lf 7748542312855034740744) (lf 1810641) (lf 1810641)) (node (lf 3359055) (lf 7748542322750639390746) (lf 3359055) (lf 3359055)))) (node (node (node (lf 900812294652559497) (lf 878294296917508126) (lf 9224317901636362715206) (lf 900812294652559497)) (node (lf 7010555477762724118670) (lf 7527109338470707314718) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465169) (lf 765700457674129434) (lf 5436465169) (lf 5436465169)) (node (lf 1117027414004367540) (lf 1126034056657453068) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10182981059645553156100) (lf 7600833256674315042832) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8120639529) (lf 9150422825756193669166) (lf 8120639529) (lf 8120639529)) (node (lf 999917878962176150) (lf 16374972449) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1056889) (lf 1071939182068416532) (lf 1056889) (lf 1056889))) (node (node (lf 121508719730843) (lf 7600878297068635340824) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325103) (lf 9371927876426256826426) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 891787497707831304) (lf 6241820701) (lf 6241820701)) (node (lf 3326247) (lf 8781415873493153955862) (lf 3326247) (lf 3326247))) (node (node (lf 12416524455) (lf 8043591149838238384156) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 134151224262668) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 8781289767206029213708) (lf 16040911015) (lf 16040911015)) (node (lf 3375457) (lf 9224137740059081523238) (lf 3375457) (lf 3375457)))) (node (node (node (lf 95118293049477) (lf 981891933633462330) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703057) (lf 9150566932148176764958) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 1125988427864424474) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 8781325797102559870990) (lf 2056315) (lf 2056315))) (node (node (lf 118209782145171) (lf 8043618164838932889616) (lf 118209782145171) (lf 118209782145171)) (node (lf 67624193450035) (lf 9298122879135705120814) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384921) (lf 945866983227408458) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 945847186716147732) (lf 3449251) (lf 3449251))) (node (node (lf 122606218076311) (lf 9298059816646293913624) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564861) (lf 9298140911126400680014) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 693629112761401352) (lf 8523604059) (lf 8523604059)) (node (lf 3227955) (lf 8781596017478249103382) (lf 3227955) (lf 3227955))) (node (node (lf 163831125213227) (lf 9371783744745506291740) (lf 163831125213227) (lf 163831125213227)) (node (lf 5167996941) (lf 909815644944941070) (lf 5167996941) (lf 5167996941)) (node (lf 16980517069) (lf 675616913275142156) (lf 16980517069) (lf 16980517069)) (node (lf 3482023) (lf 8781596026274342125606) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 9463472261) (lf 3375485) (lf 9224281857446180896810) (lf 9463472261)) (node (lf 1450157) (lf 9298140883638609985564) (lf 1450157) (lf 1450157)) (node (lf 100948774286038799349235726) (lf 111061479538708) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507191861423) (lf 9224119711366920847372) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 113261375783055) (lf 7526956208386795044880) (lf 113261375783055) (lf 113261375783055)) (node (lf 16443187381) (lf 7896134297435675148328) (lf 16443187381) (lf 16443187381)) (node (lf 5973385237) (lf 93469293297706) (lf 5973385237) (lf 5973385237)) (node (lf 1144052310303523002) (lf 7305676343195658960910) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 50031738724379) (lf 9372026932528314974224) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124077) (lf 7896134305132256542774) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357895706) (lf 630578715964833800) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178773) (lf 1126008766681628692) (lf 3178773) (lf 3178773))) (node (node (lf 12148121769) (lf 7895918118056491204636) (lf 12148121769) (lf 12148121769)) (node (lf 630857) (lf 141296371138568) (lf 630857) (lf 630857)) (node (lf 778273) (lf 9224137723566407106568) (lf 778273) (lf 778273)) (node (lf 3260743) (lf 9224137733462011756570) (lf 3260743) (lf 3260743)))) (node (node (node (lf 110510650499205) (lf 954870333050617872) (lf 1071972167417741362) (lf 110510650499205)) (node (lf 97318524477583) (lf 7379481342685233922078) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532684431) (lf 891801246972297238) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 8781541968785162420236) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 6198817656675055681552) (lf 14161207443) (lf 14161207443)) (node (lf 104465954168998) (lf 9371783753541599313964) (lf 104465954168998) (lf 104465954168998)) (node (lf 5839151127) (lf 108856349179937) (lf 5839151127) (lf 5839151127)) (node (lf 8523735135) (lf 1098989369282871310) (lf 8523735135) (lf 8523735135))) (node (node (lf 981886983818403986) (lf 7822131139562495524888) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12684992669) (lf 9372080996614564446262) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675210) (lf 639585917232857096) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375389) (lf 6272640665065582018582) (lf 3375389) (lf 3375389))) (node (node (lf 100067236446375) (lf 9297933718055750565916) (lf 100067236446375) (lf 100067236446375)) (node (lf 127008023109831) (lf 725162012774154252) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105561) (lf 8781596009781667708936) (lf 2105561) (lf 2105561)) (node (lf 3277139) (lf 8781596019677272358938) (lf 3277139) (lf 3277139)))) (node (node (node (lf 42333143965709) (lf 900827139132686376) (lf 8781596046065551425610) (lf 42333143965709)) (node (lf 8781505959783715618958) (lf 9150422816960100646942) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436416017) (lf 84671052791834) (lf 5436416017) (lf 5436416017)) (node (lf 8523817015) (lf 765690004797292558) (lf 8523817015) (lf 8523817015))) (node (node (lf 47832447000599) (lf 7600842263873569800208) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639129) (lf 8855337970971087274030) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 137449758998578) (lf 5973401685) (lf 5973401685)) (node (lf 2105593) (lf 765696601867108372) (lf 2105593) (lf 2105593))) (node (node (lf 8117414157133615939724) (lf 8855256894083166552088) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292319) (lf 9298086864632337252424) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 134149545558024) (lf 14832853205) (lf 14832853205)) (node (lf 3522857) (lf 909809593067388950) (lf 3522857) (lf 3522857))) (node (node (lf 12416524455) (lf 7822239228152575868956) (lf 12416524455) (lf 12416524455)) (node (lf 972891882211819656) (lf 141296773791758) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16711999689) (lf 693631310173995020) (lf 16711999689) (lf 16711999689)) (node (lf 3490145) (lf 1071947978161668134) (lf 3490145) (lf 3490145)))) (node (node (node (lf 918820095555379332) (lf 1135017070347386952) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174686383) (lf 9372026940224896368670) (lf 16174686383) (lf 16174686383)) (node (lf 185823505580115) (lf 91270270042150) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827243499579) (lf 6272586617472006963214) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 963870386017198226) (lf 7822320286348798918672) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 67623924949019) (lf 9372062977818008420398) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885001) (lf 1157562556744679498) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 93461844148244) (lf 3383707) (lf 3383707))) (node (node (lf 122606218043535) (lf 8855401009271242670104) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105535) (lf 9298239993616737894484) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 1098962980600758280) (lf 6376054815) (lf 6376054815)) (node (lf 3391797) (lf 9224443976037650251798) (lf 3391797) (lf 3391797))) (node (node (lf 11678351531) (lf 9371846795140289593372) (lf 11678351531) (lf 11678351531)) (node (lf 14027432139) (lf 1071945231530573838) (lf 14027432139) (lf 14027432139)) (node (lf 16913400012) (lf 9224047653772882788364) (lf 16913400012) (lf 16913400012)) (node (lf 3252619) (lf 9224443984833743274022) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 1204357) (lf 3424633) (lf 1071950177184923690) (lf 1204357)) (node (lf 33538124898317) (lf 7822347314543632957468) (lf 33538124898317) (lf 33538124898317)) (node (lf 990906280989769868) (lf 88520752545812) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1957999) (lf 7748326142271943819276) (lf 1957999) (lf 1957999))) (node (node (lf 25840603766799) (lf 1135023667417153620) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686353) (lf 7379517376979811090472) (lf 16174686353) (lf 16174686353)) (node (lf 133605361377491) (lf 909818394999078950) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204713140411) (lf 8781343811501069385742) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 48929945329673) (lf 7600977371862391160848) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911211163) (lf 9372080995515052818484) (lf 105015911211163) (lf 105015911211163)) (node (lf 67626206978131) (lf 141303620452434) (lf 67626206978131) (lf 67626206978131)) (node (lf 3178765) (lf 134151827439636) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627843104910) (lf 9372062965723380514840) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515697) (lf 9372062999808240975958) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 7453232278088559411208) (lf 14967070927) (lf 14967070927)) (node (lf 3440961) (lf 7453232287984164061210) (lf 3440961) (lf 3440961)))) (node (node (node (lf 22541129293829) (lf 3506557) (lf 9224443987032766529578) (lf 22541129293829)) (node (lf 1433647) (lf 6420223629252828135454) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 16375881748) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144046262788341934) (lf 8781415867995595816972) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 44531361882121) (lf 9297843639466133225488) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655847) (lf 8855392010868080934952) (lf 3825655847) (lf 3825655847)) (node (lf 1098999269854716114) (lf 909820594022334506) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 14020102025499227422780) (lf 9224137726864941989902) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1270064576834289691) (lf 7379400274593406222360) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8389107765) (lf 8043735279319965663286) (lf 8389107765) (lf 8389107765)) (node (lf 121510733373595) (lf 630578717978099720) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277079) (lf 1071972167417741332) (lf 3277079) (lf 3277079))) (node (node (lf 12081004712) (lf 9371657643955939688476) (lf 12081004712) (lf 12081004712)) (node (lf 5704884229) (lf 88519813251080) (lf 5704884229) (lf 5704884229)) (node (lf 106390194915959185433296928) (lf 134149545803784) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3162443) (lf 134150753763354) (lf 3162443) (lf 3162443)))) (node (node (node (lf 110511187435657) (lf 963877532842246168) (lf 137455329034290) (lf 110511187435657)) (node (lf 131403384971431) (lf 7822230222052832739358) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125297806) (lf 1157555956185153558) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664576181) (lf 1098989369148653580) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46731190542357) (lf 7600770206279531741200) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655849) (lf 7600878309163263246382) (lf 3825655849) (lf 3825655849)) (node (lf 119311441649815) (lf 141300800766002) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153061709118554302) (lf 693636807732150292) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 51129237069845) (lf 8855193843688383250456) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341791) (lf 9371873833230728282170) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956382669815962) (lf 1098956383530893320) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490079) (lf 8781397859094644441110) (lf 3490079) (lf 3490079))) (node (node (lf 1384489) (lf 7822203199355556839452) (lf 1384489) (lf 1384489)) (node (lf 1035945575865442498) (lf 891801246301208588) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990887) (lf 1126034056389017608) (lf 1990887) (lf 1990887)) (node (lf 3424597) (lf 1126034057596977178) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9887797121270329483268) (lf 963877534855512118) (lf 1126034060818202698) (lf 9887797121270329483268)) (node (lf 3288719377) (lf 8855337962174994251806) (lf 3288719377) (lf 3288719377)) (node (lf 14027448465) (lf 1157536165243994138) (lf 14027448465) (lf 14027448465)) (node (lf 205616728162358) (lf 5682272792713718054926) (lf 205616728162358) (lf 205616728162358))) (node (node (lf 87421443301523) (lf 6862999522521609830416) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416524441) (lf 9298086850338686091310) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 1157540566243360838) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 1071941381091704852) (lf 3227907) (lf 3227907))) (node (node (lf 52228882915343) (lf 7896044216647034552344) (lf 52228882915343) (lf 52228882915343)) (node (lf 516129) (lf 9372026963314640552008) (lf 516129) (lf 516129)) (node (lf 16980353237) (lf 7305586267904576503816) (lf 16980353237) (lf 16980353237)) (node (lf 3326251) (lf 7453376400973216923670) (lf 3326251) (lf 3326251))) (node (node (lf 1515689) (lf 7527109337371195686940) (lf 1515689) (lf 1515689)) (node (lf 181425459019851) (lf 1157516373229092878) (lf 181425459019851) (lf 181425459019851)) (node (lf 16174882985) (lf 909804095509004300) (lf 16174882985) (lf 16174882985)) (node (lf 3285391) (lf 8781541983078813581350) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1089541) (lf 3187075) (lf 7748524317148222898218) (lf 1089541)) (node (lf 11879686315) (lf 8855392004271011168284) (lf 11879686315) (lf 11879686315)) (node (lf 44535523106831) (lf 93469293232148) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826438094895) (lf 6272640659568023879692) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1215997190170869775) (lf 1144052856904466556) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 168228903354419) (lf 9371765736944066543656) (lf 168228903354419) (lf 168228903354419)) (node (lf 8929206034056162730178) (lf 1157540564095877158) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140204578660539) (lf 7305658328797149446158) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 972865490711134344) (lf 8043735258429244735504) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 855787295844155546) (lf 8043618185729653817398) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 67626341195851) (lf 1157562557281550418) (lf 67626341195851) (lf 67626341195851)) (node (lf 3244303) (lf 115454224252948) (lf 3244303) (lf 3244303))) (node (node (lf 270365) (lf 6641539521041959993372) (lf 270365) (lf 270365)) (node (lf 2105521) (lf 9372063014101892137072) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 9224119709167897591816) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 9224119719063502241818) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926016521) (lf 3473791) (lf 1071965570347876402) (lf 40134926016521)) (node (lf 61026049810471) (lf 7895963155152276619294) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532717255) (lf 1157509776696098838) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 909804095509250060) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 7379400270195359711248) (lf 79724190736521) (lf 79724190736521)) (node (lf 3691405351) (lf 9298122875837170237480) (lf 3691405351) (lf 3691405351)) (node (lf 134155184283858) (lf 945849388893880362) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980599005) (lf 1071934784022134798) (lf 16980599005) (lf 16980599005))) (node (node (lf 120409073885339) (lf 8043483061248158040088) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107381) (lf 8855401025763917086774) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356811) (lf 8781280757807751200776) (lf 138003676356811) (lf 138003676356811)) (node (lf 3424537) (lf 1126030756914511892) (lf 3424537) (lf 3424537))) (node (node (lf 1368103) (lf 7600815248872875294748) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1071945231127920648) (lf 1630279) (lf 1630279)) (node (lf 2105567) (lf 8781541966586139164680) (lf 2105567) (lf 2105567)) (node (lf 3293515) (lf 8781541976481743814682) (lf 3293515) (lf 3293515)))) (node (node (node (lf 900803498022609028) (lf 918841536836894748) (lf 9224281872839343685702) (lf 900803498022609028)) (node (lf 105015105872015) (lf 7600878300367170224158) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465229) (lf 1157562553255018518) (lf 5436465229) (lf 5436465229)) (node (lf 139104664330421) (lf 9224317869750525509644) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10182836931263069331460) (lf 7600815242275805528080) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3825639449) (lf 7600896323561772761134) (lf 3825639449) (lf 3825639449)) (node (lf 122609976533143) (lf 141301337702450) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105473) (lf 891795194289242132) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736280076) (lf 8855220865286147522584) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228243487) (lf 8855419042361449857082) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 747672307484491784) (lf 6241869853) (lf 6241869853)) (node (lf 3227943) (lf 7305676347593705472022) (lf 3227943) (lf 3227943))) (node (node (lf 10920724719606218145800) (lf 6862999529118679597084) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5436416009) (lf 945832896219463692) (lf 5436416009) (lf 5436416009)) (node (lf 1892551) (lf 7305550241306580729868) (lf 1892551) (lf 1892551)) (node (lf 3391835) (lf 7748398214159633039398) (lf 3391835) (lf 3391835)))) (node (node (node (lf 95118293082253) (lf 918841538850160698) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703085) (lf 8043708244528061857822) (lf 7583703085) (lf 7583703085)) (node (lf 16174948553) (lf 1157555956453589018) (lf 16174948553) (lf 16174948553)) (node (lf 16712114393) (lf 7305586271203111387150) (lf 16712114393) (lf 16712114393))) (node (node (lf 118209782161559) (lf 9297978747454954586128) (lf 118209782161559) (lf 118209782161559)) (node (lf 33539064487979) (lf 9298113871936450363438) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564384981) (lf 141303620354118) (lf 14564384981) (lf 14564384981)) (node (lf 3326211) (lf 91262820859924) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614550765582) (lf 7896107267041817853976) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 401441) (lf 8855392031758801862734) (lf 401441) (lf 401441)) (node (lf 16980353181) (lf 9224047651573859532808) (lf 16980353181) (lf 16980353181)) (node (lf 3506477) (lf 8781559988681230073878) (lf 3506477) (lf 3506477))) (node (node (lf 1342104577880981547) (lf 8855274910680699322396) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 119860459299010) (lf 141296774037518) (lf 119860459299010) (lf 119860459299010)) (node (lf 131956832010408) (lf 1125976880844013580) (lf 131956832010408) (lf 131956832010408)) (node (lf 3408241) (lf 8781559997477323096102) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1409392645) (lf 3277179) (lf 7748542331546732412970) (lf 1409392645)) (node (lf 12684992683) (lf 9371909845535072895004) (lf 12684992683) (lf 12684992683)) (node (lf 61028197556239) (lf 8657453076) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648386740299874350) (lf 7748380185467472363532) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 113811198828687) (lf 6715299469142098378768) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538661834773) (lf 8855337967672552390696) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929206034056095482002) (lf 141303620091942) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9372081034555501002938) (lf 1098969578073276430) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1269787) (lf 9298140877041540218896) (lf 1269787) (lf 1269787)) (node (lf 1126003273486385306) (lf 7896107283534492270646) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 67626072694811) (lf 137455329353850) (lf 67626072694811) (lf 67626072694811)) (node (lf 3457297) (lf 909835981346619412) (lf 3457297) (lf 3457297))) (node (node (lf 1319069) (lf 7526983236581629083676) (lf 1319069) (lf 1319069)) (node (lf 1663171) (lf 725156514947497992) (lf 1663171) (lf 1663171)) (node (lf 17114587295) (lf 7748398197666958622728) (lf 17114587295) (lf 17114587295)) (node (lf 3162439) (lf 7748398207562563272730) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205152083657170948) (lf 878294295977984016) (lf 1071967769371164722) (lf 9740205152083657170948)) (node (lf 97318524510375) (lf 6862963501421172195358) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532717199) (lf 1157518572789252118) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974481) (lf 1125976880844259340) (lf 1974481) (lf 1974481))) (node (node (lf 7674638256168252850312) (lf 8855139796094808195088) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101717107859607) (lf 9372080988917983051816) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401671) (lf 141303620124714) (lf 5973401671) (lf 5973401671)) (node (lf 2089087) (lf 1098987170259582990) (lf 2089087) (lf 2089087))) (node (node (lf 837756402579759250) (lf 7379409281792660979736) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12685058221) (lf 9298239977124063477814) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 5682236760618164142088) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 7453178242589612261398) (lf 3277083) (lf 3277083))) (node (node (lf 161631833489447) (lf 9371702679952213475356) (lf 161631833489447) (lf 161631833489447)) (node (lf 179226167279687) (lf 725157614727577612) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105565) (lf 8781559980984648679432) (lf 2105565) (lf 2105565)) (node (lf 3162451) (lf 8781559990880253329434) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1155085) (lf 927848736225869854) (lf 1099009164250562630) (lf 1155085)) (node (lf 8781505959783715651750) (lf 7822257243650597011486) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7583965261) (lf 1157518573057687578) (lf 7583965261) (lf 7583965261)) (node (lf 1135041812513849524) (lf 675618010907705358) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1237015) (lf 9371720687753653223440) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 9297996778346138517550) (lf 8120639513) (lf 8120639513)) (node (lf 972895731106496662) (lf 16375881778) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1056881) (lf 134150485098516) (lf 1056881) (lf 1056881))) (node (node (lf 846764701413228684) (lf 7822239225953552613400) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819325087) (lf 9372062984415078187066) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 909801896485748744) (lf 8389369933) (lf 8389369933)) (node (lf 3424553) (lf 1098971777633435670) (lf 3424553) (lf 3424553))) (node (node (lf 11342766217) (lf 6863008536317934354460) (lf 11342766217) (lf 11342766217)) (node (lf 14564270279) (lf 141303619878924) (lf 14564270279) (lf 14564270279)) (node (lf 15503777959) (lf 1098956383799328780) (lf 15503777959) (lf 15503777959)) (node (lf 3408225) (lf 891803990382493734) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112710479093893) (lf 1135014320964337722) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702701) (lf 9298140884738121613342) (lf 11879702701) (lf 11879702701)) (node (lf 50033618231379) (lf 1157562553523453978) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979483) (lf 1098960781980123150) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118209782210711) (lf 9297996761853464100880) (lf 118209782210711) (lf 118209782210711)) (node (lf 67624193450027) (lf 9371909855430677545006) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564368585) (lf 1071967772794011722) (lf 14564368585) (lf 14564368585)) (node (lf 3482023) (lf 1071947978161569812) (lf 3482023) (lf 3482023))) (node (node (lf 105014032031887) (lf 7896125281440327368728) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564857) (lf 9371927887421373104206) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 7305604282303086018568) (lf 6376087583) (lf 6376087583)) (node (lf 3277107) (lf 1098993767866318870) (lf 3277107) (lf 3277107))) (node (node (lf 163831125229611) (lf 7822320292945868685340) (lf 163831125229611) (lf 163831125229611)) (node (lf 5436448781) (lf 1157536164438687758) (lf 5436448781) (lf 5436448781)) (node (lf 16980517037) (lf 7305586270103599759372) (lf 16980517037) (lf 16980517037)) (node (lf 3506545) (lf 1098993768940060710) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1122437) (lf 3391869) (lf 8781596028473365381162) (lf 1122437)) (node (lf 11879686285) (lf 9371927859933582409756) (lf 11879686285) (lf 11879686285)) (node (lf 100949364644900102929465358) (lf 115454224113684) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452495) (lf 765688905822715916) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 927837191354318991) (lf 7600743184681767469072) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16443220149) (lf 8855364989270316662824) (lf 16443220149) (lf 16443220149)) (node (lf 6241820693) (lf 93467145814058) (lf 6241820693) (lf 6241820693)) (node (lf 2072701) (lf 7453250295785603809294) (lf 2072701) (lf 2072701))) (node (node (lf 50031738740763) (lf 9372080975723843518480) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124061) (lf 8855364996966898057270) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 5534653800828964536328) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227925) (lf 945866977925742612) (lf 3227925) (lf 3227925))) (node (node (lf 11611218053) (lf 8043492070646436053020) (lf 11611218053) (lf 11611218053)) (node (lf 696393) (lf 725162012505718792) (lf 696393) (lf 696393)) (node (lf 761937) (lf 891787497708077064) (lf 761937) (lf 761937)) (node (lf 3293511) (lf 891797393312727066) (lf 3293511) (lf 3293511)))) (node (node (node (lf 92919001325701) (lf 963877532305375248) (lf 134154512121906) (lf 92919001325701)) (node (lf 131403519221927) (lf 7527055295275178770462) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606491791) (lf 909815645481811990) (lf 131406606491791) (lf 131406606491791)) (node (lf 16846315731) (lf 1098987170125365260) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 6346391609265000529936) (lf 14161240211) (lf 14161240211)) (node (lf 104465954168982) (lf 7822338316140471222316) (lf 104465954168982) (lf 104465954168982)) (node (lf 6376054855) (lf 108862456250418) (lf 6376054855) (lf 6376054855)) (node (lf 115457138711704186097745982) (lf 9224281842053018107918) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 981886983952621714) (lf 8043492068447412797464) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16980091053) (lf 8043681238323460374586) (lf 16980091053) (lf 16980091053)) (node (lf 8191345281055680184474) (lf 7305550239107557474312) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3391773) (lf 747680004871340054) (lf 3391773) (lf 3391773))) (node (node (lf 1035927981531660455) (lf 9371720694350722990108) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8486466157489772093634) (lf 725164211797442572) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1777825) (lf 1098993766926794760) (lf 1777825) (lf 1777825)) (node (lf 3293523) (lf 1098993768134754330) (lf 3293523) (lf 3293523)))) (node (node (node (lf 42334217707533) (lf 1135014319756378152) (lf 1098993771355979850) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 9297996769550045495326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965201) (lf 141297579343898) (lf 7583965201) (lf 7583965201)) (node (lf 8120885303) (lf 78068681179150) (lf 8120885303) (lf 8120885303))) (node (node (lf 47832447049751) (lf 7822203192758487072784) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622839) (lf 9298059828740921819182) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 141304022384690) (lf 5973401673) (lf 5973401673)) (node (lf 2105585) (lf 84665750994964) (lf 2105585) (lf 2105585))) (node (node (lf 990895282853224588) (lf 9297978751853001097240) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325175) (lf 8855392028460266979400) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 1125974681820758024) (lf 14832853197) (lf 14832853197)) (node (lf 3195179) (lf 945838390623223830) (lf 3195179) (lf 3195179))) (node (node (lf 11342766217) (lf 7896026204447548293148) (lf 11342766217) (lf 11342766217)) (node (lf 1663051) (lf 725162012908371982) (lf 1663051) (lf 1663051)) (node (lf 16711999657) (lf 747674506507747340) (lf 16711999657) (lf 16711999657)) (node (lf 3514795) (lf 134151559069734) (lf 3514795) (lf 3514795)))) (node (node (node (lf 918828891648401540) (lf 963882483530252364) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686313) (lf 9372080983420424912926) (lf 11879686313) (lf 11879686313)) (node (lf 185823505596499) (lf 141298384650278) (lf 185823505596499) (lf 185823505596499)) (node (lf 1702429936701104186) (lf 693632411296284686) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 963870386419859607) (lf 7896107262643771342864) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 67623924883483) (lf 9372080992216517935150) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564270233) (lf 1157555960211685458) (lf 14564270233) (lf 14564270233)) (node (lf 3178761) (lf 891806189405683732) (lf 3178761) (lf 3178761))) (node (node (lf 122608365592719) (lf 9298122867041077215256) (lf 122608365592719) (lf 122608365592719)) (node (lf 1548473) (lf 9372081013107238862932) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 9224065665972369047560) (lf 8523604047) (lf 8523604047)) (node (lf 3506491) (lf 1126034057328541718) (lf 3506491) (lf 3506491))) (node (node (lf 12483657899) (lf 7822338307344378200092) (lf 12483657899) (lf 12483657899)) (node (lf 14832738507) (lf 1157555955648282638) (lf 14832738507) (lf 14832738507)) (node (lf 16913399980) (lf 6125012663782550487052) (lf 16913399980) (lf 16913399980)) (node (lf 3277175) (lf 1126034058402283558) (lf 3277175) (lf 3277175)))))) (node (node (node (node (node (lf 1597573) (lf 3449251) (lf 134151827505194) (lf 1597573)) (node (lf 11068316686594672508940) (lf 8855364982673246896156) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1695823) (lf 88521021014036) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 8781343810401557757964) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43432789811215) (lf 1135024766928781398) (lf 43432789811215) (lf 43432789811215)) (node (lf 8855234388183685070992) (lf 7822239234749645635624) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 120410953375891) (lf 909818392851595302) (lf 120410953375891) (lf 120410953375891)) (node (lf 139105067229403) (lf 9224065669270903930894) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 84628054252200188107210772) (lf 7822338300747308433424) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001528610987) (lf 7600896327959819272246) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626206978123) (lf 1126015363751493665) (lf 67626206978123) (lf 67626206978123)) (node (lf 3244301) (lf 1125993373518610452) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843072142) (lf 9372080980121890029592) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515681) (lf 9372081014206750490710) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 7748380183268449107976) (lf 17114587355) (lf 17114587355)) (node (lf 3473729) (lf 7748380193164053757978) (lf 3473729) (lf 3473729)))) (node (node (node (lf 22541666164741) (lf 3539325) (lf 1126034058670719018) (lf 22541666164741)) (node (lf 26941189349415) (lf 7379454321087469649950) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858267791) (lf 17248976916) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080995317645164718) (lf 1098971776962347020) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 82209907429036952849072140) (lf 5829873768000938803216) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 34638307680295) (lf 9298113868637915480104) (lf 34638307680295) (lf 34638307680295)) (node (lf 120960776315090) (lf 1157536166317735978) (lf 120960776315090) (lf 120960776315090)) (node (lf 1711438235534327868) (lf 891790796242960398) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 87421711769747) (lf 7526974227183351070744) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094009373) (lf 8855392018564662329398) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139035) (lf 7305541231908302716936) (lf 138003542139035) (lf 138003542139035)) (node (lf 3293463) (lf 134154512121876) (lf 3293463) (lf 3293463))) (node (node (lf 11544100996) (lf 6715371533333206204444) (lf 11544100996) (lf 11544100996)) (node (lf 630789) (lf 891801246032773128) (lf 630789) (lf 630789)) (node (lf 1827037) (lf 1125974681821003784) (lf 1827037) (lf 1827037)) (node (lf 3195211) (lf 1125984577425653786) (lf 3195211) (lf 3195211)))) (node (node (node (lf 110512261177481) (lf 1135014318682636312) (lf 7748542346939895201862) (lf 110512261177481)) (node (lf 105015105904783) (lf 8043591150937750011934) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125265038) (lf 134151224344598) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028053) (lf 9224281840953506480140) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 29138736029701) (lf 7895918111459421437968) (lf 29138736029701) (lf 29138736029701)) (node (lf 3825655833) (lf 7896026214343152943150) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631495) (lf 115454224252961) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153061709118423230) (lf 747680004065902612) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 33537051025421) (lf 9297915701458217795608) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341883) (lf 8043735281518988918842) (lf 8523341883) (lf 8523341883)) (node (lf 6241869909) (lf 9224011622776840503304) (lf 6241869909) (lf 6241869909)) (node (lf 3522847) (lf 1098969578610147350) (lf 3522847) (lf 3522847))) (node (node (lf 26940786663433) (lf 8855220867485170778140) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 909815644810723340) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 6124958620587021942796) (lf 1892547) (lf 1892547)) (node (lf 3473749) (lf 765703199473877030) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9887797121271134789636) (lf 1135014320695902262) (lf 1099009165055869010) (lf 9887797121271134789636)) (node (lf 7583703087) (lf 9298059819944828796958) (lf 7583703087) (lf 7583703087)) (node (lf 14027432137) (lf 945844442769276954) (lf 14027432137) (lf 14027432137)) (node (lf 205617130815542) (lf 6124994650483552600078) (lf 205617130815542) (lf 205617130815542))) (node (node (lf 100615582834835) (lf 8043591143241168617488) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622825) (lf 9371873826633658515502) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 1071965573770756166) (lf 8120901705) (lf 8120901705)) (node (lf 3260675) (lf 134150753566740) (lf 3260675) (lf 3260675))) (node (node (lf 52231030431771) (lf 8043618169236979400728) (lf 52231030431771) (lf 52231030431771)) (node (lf 499761) (lf 9372081006510169096264) (lf 499761) (lf 499761)) (node (lf 14832803997) (lf 7453160220494521352200) (lf 14832803997) (lf 14832803997)) (node (lf 3375405) (lf 8781541974282720559126) (lf 3375405) (lf 3375405))) (node (node (lf 1384585) (lf 7822257242551085383708) (lf 1384585) (lf 1384585)) (node (lf 120410416455883) (lf 765700456868823054) (lf 120410416455883) (lf 120410416455883)) (node (lf 16711753897) (lf 945832893064839180) (lf 16711753897) (lf 16711753897)) (node (lf 3309935) (lf 1098987171870195750) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 872488965) (lf 3195259) (lf 8781541985277836836906) (lf 872488965)) (node (lf 12684992683) (lf 9298113862040845713436) (lf 12684992683) (lf 12684992683)) (node (lf 52232104534087) (lf 141298653020180) (lf 52232104534087) (lf 52232104534087)) (node (lf 1648386740367253582) (lf 747674507313201164) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 1216014782356914191) (lf 5756068777307456864272) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 168229171789875) (lf 8043618178033072422952) (lf 168229171789875) (lf 168229171789875)) (node (lf 8043744303020015894674) (lf 1071947981584711718) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 138005018534075) (lf 7453232281387094294542) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 972878685320454294) (lf 8855391997673941401616) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1126004373065261226) (lf 8855274924974350483510) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 67626341195803) (lf 134156391817326) (lf 67626341195803) (lf 67626341195803)) (node (lf 3293455) (lf 130849266090004) (lf 3293455) (lf 3293455))) (node (node (lf 270361) (lf 6715326497336932417564) (lf 270361) (lf 270361)) (node (lf 2105505) (lf 9372081028500401651824) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 765686706799460360) (lf 14967038111) (lf 14967038111)) (node (lf 3178821) (lf 765696602404110362) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40134926082057) (lf 878285499884830736) (lf 134153706717234) (lf 40134926082057)) (node (lf 61026049810447) (lf 8043537107742221467678) (lf 61026049810447) (lf 61026049810447)) (node (lf 113813078204559) (lf 747686058896179222) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323012656) (lf 945832893065084940) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 114908697059469) (lf 7600761199080276983824) (lf 114908697059469) (lf 114908697059469)) (node (lf 3691405335) (lf 9371909852132142661672) (lf 3691405335) (lf 3691405335)) (node (lf 134155184308437) (lf 1071950180607967274) (lf 134155184308437) (lf 134155184308437)) (node (lf 16980598973) (lf 134149948456974) (lf 16980598973) (lf 16980598973))) (node (node (lf 120407194820755) (lf 8855139800492854706200) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107373) (lf 9298122883533751631926) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 1098955284019249160) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 6125012669280108625942) (lf 3490073) (lf 3490073))) (node (node (lf 30239724216359) (lf 7822176177757792567324) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 134151224229896) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 1098987169856929800) (lf 1826977) (lf 1826977)) (node (lf 3342667) (lf 1098987171064889370) (lf 3342667) (lf 3342667)))) (node (node (node (lf 900812294115631236) (lf 963877533110681628) (lf 8781596043866528170054) (lf 900812294115631236)) (node (lf 131404458746023) (lf 7896026205547059920926) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436465225) (lf 747686059164614682) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982863572) (lf 1099009160358248460) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10182981046451145187332) (lf 8855193839290336739344) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8120639541) (lf 8043618181331607306286) (lf 8120639541) (lf 8120639541)) (node (lf 999917878962176198) (lf 130852689133618) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1056895) (lf 909809593067159572) (lf 1056895) (lf 1056895))) (node (node (lf 85837127663781805736230924) (lf 9297942723055982067736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341855) (lf 9150566947541339553850) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 765686706262409224) (lf 6241820749) (lf 6241820749)) (node (lf 3260711) (lf 7453250300183650320406) (lf 3260711) (lf 3260711))) (node (node (lf 1333096279248805896) (lf 7379508363183486566428) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 5973286921) (lf 1157540562351046668) (lf 5973286921) (lf 5973286921)) (node (lf 1892519) (lf 7453124193896525578252) (lf 1892519) (lf 1892519)) (node (lf 3490139) (lf 8781415882289246978086) (lf 3490139) (lf 3490139)))) (node (node (node (lf 112710479126669) (lf 927848738104918074) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670225) (lf 8855392005370522796062) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 134151224377370) (lf 14027399313) (lf 14027399313)) (node (lf 16712114361) (lf 7453160223793056235534) (lf 16712114361) (lf 16712114361))) (node (node (lf 100615985488019) (lf 9371765723749927010320) (lf 100615985488019) (lf 100615985488019)) (node (lf 67624059232283) (lf 9371900848231422787630) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384969) (lf 1126008769299300422) (lf 14564384969) (lf 14564384969)) (node (lf 3350935) (lf 891803990382395412) (lf 3350935) (lf 3350935))) (node (node (lf 87421577519247) (lf 8043681219631762702360) (lf 87421577519247) (lf 87421577519247)) (node (lf 1056817) (lf 8855401038958056620110) (lf 1056817) (lf 1056817)) (node (lf 1826911) (lf 6125012661583527231496) (lf 1826911) (lf 1826911)) (node (lf 3162419) (lf 1098989369819742230) (lf 3162419) (lf 3162419))) (node (node (lf 1342104577880981547) (lf 9150422815860589019164) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 119860593516738) (lf 891801246435426318) (lf 119860593516738) (lf 119860593516738)) (node (lf 136354878521512) (lf 6124994649384040972300) (lf 136354878521512) (lf 136354878521512)) (node (lf 3441009) (lf 1098989370893484070) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 106501) (lf 3309947) (lf 8781559999676346351658) (lf 106501)) (node (lf 11611234445) (lf 8855419025868775440412) (lf 11611234445) (lf 11611234445)) (node (lf 52232104501263) (lf 108862456250388) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203907735783) (lf 8781397853597086302220) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95668115996815) (lf 6862873421732043227152) (lf 95668115996815) (lf 95668115996815)) (node (lf 11363464596172608782356) (lf 9298059825442386935848) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1744981) (lf 1125991177113255974) (lf 1744981) (lf 1744981)) (node (lf 1144052860663316666) (lf 9224119712466432475150) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 32437673631771) (lf 9371927853336512643088) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998013082) (lf 9371846809433940754486) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 67626072629275) (lf 141304023384186) (lf 67626072629275) (lf 67626072629275)) (node (lf 3490065) (lf 1071965570347876372) (lf 3490065) (lf 3490065))) (node (node (lf 1319065) (lf 7600770212876601507868) (lf 1319065) (lf 1319065)) (node (lf 1728707) (lf 725157614459142152) (lf 1728707) (lf 1728707)) (node (lf 778333) (lf 8781415865796572561416) (lf 778333) (lf 778333)) (node (lf 3211591) (lf 8781415875692177211418) (lf 3211591) (lf 3211591)))) (node (node (node (lf 84122371432581) (lf 878301992559493136) (lf 134153975185458) (lf 84122371432581)) (node (lf 97318524510351) (lf 7527046288075924013086) (lf 97318524510351) (lf 97318524510351)) (node (lf 131406606491847) (lf 88520752775190) (lf 131406606491847) (lf 131406606491847)) (node (lf 1974449) (lf 7453376395475658784780) (lf 1974449) (lf 1974449))) (node (node (lf 7674638256168252833928) (lf 9297861653864642740240) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 7527055302971760164908) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839151175) (lf 1125993376136511530) (lf 5839151175) (lf 5839151175)) (node (lf 8523833455) (lf 9224263827654508593166) (lf 8523833455) (lf 8523833455))) (node (node (lf 981871590655615122) (lf 7526983234382605828120) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685058205) (lf 9372026953419035902006) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855771) (lf 6124958618387998687240) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293467) (lf 8781343815899115896854) (lf 3293467) (lf 3293467))) (node (node (lf 161631833538599) (lf 6862963500321660567580) (lf 161631833538599) (lf 161631833538599)) (node (lf 179226167328839) (lf 88520081440780) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810593) (lf 1098989368880218120) (lf 1810593) (lf 1810593)) (node (lf 3195219) (lf 1098989370088177690) (lf 3195219) (lf 3195219)))) (node (node (node (lf 24740152582149) (lf 963877533244899358) (lf 9224444002425929318470) (lf 24740152582149)) (node (lf 8781442908838841073806) (lf 8043618172535514284062) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436448785) (lf 84665751052314) (lf 5436448785) (lf 5436448785)) (node (lf 1135043461982617780) (lf 693632409685622798) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 30238650343447) (lf 7379481334988652527632) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 9371783754641110941742) (lf 12416639157) (lf 12416639157)) (node (lf 999917878962077846) (lf 16375619634) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2105599) (lf 1125982378402168852) (lf 2105599) (lf 2105599))) (node (node (lf 990879889489084556) (lf 7896026202248525037592) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114325179) (lf 9372080998813587701818) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 945830694041583624) (lf 6241755165) (lf 6241755165)) (node (lf 3457321) (lf 9224137731262988501014) (lf 3457321) (lf 3457321))) (node (node (lf 1384615) (lf 7379517370382741323804) (lf 1384615) (lf 1384615)) (node (lf 13490512009) (lf 1125988426924900364) (lf 13490512009) (lf 13490512009)) (node (lf 16712081639) (lf 9224011624975863758860) (lf 16712081639) (lf 16712081639)) (node (lf 3440993) (lf 909818389160411174) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112711552966797) (lf 954873085252239432) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702697) (lf 9371927861033094037534) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157846528083) (lf 765703206922960934) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827377979451) (lf 9224047654872394416142) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 819742003801809042) (lf 9371783738148436525072) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 32439015923739) (lf 9371927869829187059758) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885013) (lf 1157555959674814538) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 134151558971412) (lf 3514795) (lf 3514795))) (node (node (lf 122606218076303) (lf 9371864807339775852568) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564849) (lf 9298239990318203011150) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 7453178234893030866952) (lf 6376054863) (lf 6376054863)) (node (lf 3309875) (lf 9224317875248083648534) (lf 3309875) (lf 3309875))) (node (node (lf 102816082665643) (lf 8855337961075482624028) (lf 102816082665643) (lf 102816082665643)) (node (lf 6241755149) (lf 945844441963970574) (lf 6241755149) (lf 6241755149)) (node (lf 16174915757) (lf 7748308127873434304524) (lf 16174915757) (lf 16174915757)) (node (lf 3539313) (lf 9224317884044176670758) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1155205) (lf 3416479) (lf 1098993769208496170) (lf 1155205)) (node (lf 12684992653) (lf 9298239962830412316700) (lf 12684992653) (lf 12684992653)) (node (lf 100949364644900102929432590) (lf 115459526115348) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773452463) (lf 7305676342096147333132) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 113261375897743) (lf 7822104113566684741648) (lf 113261375897743) (lf 113261375897743)) (node (lf 134153036562613) (lf 9298086847040151207976) (lf 134153036562613) (lf 134153036562613)) (node (lf 12544200349672429731860) (lf 141298653085738) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1711438235534573660) (lf 7748398200965493506062) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 1270046982769180699) (lf 5829873772398985314328) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8389107771) (lf 9150512902146787754038) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 5682227753418909384712) (lf 138003542139091) (lf 138003542139091)) (node (lf 3277077) (lf 1071967769371164692) (lf 3277077) (lf 3277077))) (node (node (lf 12148088965) (lf 8855148809891132719132) (lf 12148088965) (lf 12148088965)) (node (lf 5704851461) (lf 725164211529007112) (lf 5704851461) (lf 5704851461)) (node (lf 729169) (lf 909801896485994504) (lf 729169) (lf 729169)) (node (lf 3342663) (lf 909811792090644506) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110511187370117) (lf 1135014318145765392) (lf 1126015363751493682) (lf 110511187370117)) (node (lf 131403519221903) (lf 8043564129339985739806) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297862) (lf 945844442500841494) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 137455330025682) (lf 9224263826554996965388) (lf 137455330025682) (lf 137455330025682))) (node (node (lf 115459056910483) (lf 6862900443329807499280) (lf 115459056910483) (lf 115459056910483)) (node (lf 101167352037526) (lf 9372080991117006307372) (lf 101167352037526) (lf 101167352037526)) (node (lf 5839052823) (lf 108860308766770) (lf 5839052823) (lf 5839052823)) (node (lf 140204578824415) (lf 9224317870850037137422) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1286173) (lf 9297870665461944008728) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 8043699252721969889338) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675162) (lf 7453124191697502322696) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 7305658333195195957270) (lf 3490077) (lf 3490077))) (node (node (lf 126455515512999) (lf 7379481341585722294300) (lf 126455515512999) (lf 126455515512999)) (node (lf 963883583378350274) (lf 747686058225090572) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 2105553) (lf 9224317867551502254088) (lf 2105553) (lf 2105553)) (node (lf 3342675) (lf 9224317877447106904090) (lf 3342675) (lf 3342675)))) (node (node (node (lf 42334217805837) (lf 963877534318641198) (lf 9224317903835385970762) (lf 42334217805837)) (node (lf 1450033) (lf 9371783745845017919518) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 891801247240732698) (lf 14027448525) (lf 14027448525)) (node (lf 8523538487) (lf 909805195020632078) (lf 8523538487) (lf 8523538487))) (node (node (lf 1252030385236410391) (lf 8043564121643404345360) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416622761) (lf 7896134300734210031662) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 909835987185123398) (lf 8120901719) (lf 8120901719)) (node (lf 3162371) (lf 891797393312530452) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 9371765728147973521432) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 9298113886230101524552) (lf 12819226783) (lf 12819226783)) (node (lf 16980353243) (lf 6124994647185017716744) (lf 16980353243) (lf 16980353243)) (node (lf 3244331) (lf 1071939182068645910) (lf 3244331) (lf 3244331))) (node (node (lf 11879653513) (lf 8855256896282189807644) (lf 11879653513) (lf 11879653513)) (node (lf 50033081294923) (lf 725164211931660302) (lf 50033081294923) (lf 50033081294923)) (node (lf 15503794345) (lf 765688905285664780) (lf 15503794345) (lf 15503794345)) (node (lf 3539297) (lf 1125991174495420454) (lf 3539297) (lf 3539297)))) (node (node (node (lf 918828892453732493) (lf 1135019269370642508) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879686289) (lf 7379481348182792060968) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 891803996489564198) (lf 120410953392339) (lf 120410953392339)) (node (lf 1702428837122097210) (lf 7305604285601620901902) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 963870386419851410) (lf 8043681215233716191248) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 94905178124558541550600218) (lf 9371765743541136310324) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711884953) (lf 134154512121889) (lf 16711884953) (lf 16711884953)) (node (lf 3211529) (lf 909820588183601172) (lf 3211529) (lf 3211529))) (node (node (lf 7010483411371519295630) (lf 9371909843336049639448) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548465) (lf 9371927891819419615318) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 6272640657369000624136) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 6272640667264605274138) (lf 3350935) (lf 3350935))) (node (node (lf 12483674283) (lf 7896125283639350624284) (lf 12483674283) (lf 12483674283)) (node (lf 13758980237) (lf 134151224279054) (lf 13758980237) (lf 13758980237)) (node (lf 16107798700) (lf 6272586616372495335436) (lf 16107798700) (lf 16107798700)) (node (lf 3309943) (lf 891806189405749290) (lf 3309943) (lf 3309943)))))) (node (node (node (node (node (lf 1597587) (lf 3473785) (lf 1125993373518676010) (lf 1597587)) (node (lf 1351112876781576204) (lf 7896161312436369653788) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 44535523139655) (lf 91270269943828) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826572574767) (lf 1098962980869193740) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43433863553039) (lf 1144031966183538774) (lf 43433863553039) (lf 43433863553039)) (node (lf 32439284441139) (lf 8855256902879259574312) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092909203) (lf 1157536166049300518) (lf 133605092909203) (lf 133605092909203)) (node (lf 139105067229371) (lf 6272640660667535507470) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 84628054252200188107210760) (lf 8043708236831480463376) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001528610971) (lf 7822257256844736544822) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626206978075) (lf 1126015366369067090) (lf 67626206978075) (lf 67626206978075)) (node (lf 3326221) (lf 108856349179924) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 6198817663272125448220) (lf 1318945) (lf 1318945)) (node (lf 2105529) (lf 9372026973210245202010) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 8781397851398063046664) (lf 14967070879) (lf 14967070879)) (node (lf 3506497) (lf 8781397861293667696666) (lf 3506497) (lf 3506497)))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 909835981346619442) (lf 22541666230281)) (node (lf 34637770743847) (lf 7600815249972386922526) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405666967695) (lf 137449758998548) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144046262788145326) (lf 9224137725765430362124) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 82209907429036952849072136) (lf 6420169578360718196752) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228309043) (lf 9371900844932887904296) (lf 4228309043) (lf 4228309043)) (node (lf 1098999269854716114) (lf 945849385739436065) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16980599029) (lf 909805195020877838) (lf 16980599029) (lf 16980599029))) (node (node (lf 102814874558611) (lf 7822122132363240767512) (lf 102814874558611) (lf 102814874558611)) (node (lf 8389107757) (lf 9298113876334496874550) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066955) (lf 7453115184498247565320) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 1126015363751493652) (lf 3326231) (lf 3326231))) (node (node (lf 12080971908) (lf 6862945485923151052828) (lf 12080971908) (lf 12080971908)) (node (lf 696325) (lf 909815644542287880) (lf 696325) (lf 696325)) (node (lf 1827033) (lf 7453376393276635529224) (lf 1827033) (lf 1827033)) (node (lf 3244363) (lf 7453376403172240179226) (lf 3244363) (lf 3244363)))) (node (node (node (lf 110512261243017) (lf 878304192388087836) (lf 8781560015069509140550) (lf 110512261243017)) (node (lf 131404458746027) (lf 6863008537417445982238) (lf 131404458746027) (lf 131404458746027)) (node (lf 8781650092016033906830) (lf 141303619960854) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028021) (lf 8781596011980690964492) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46732801155093) (lf 8043492064049366286352) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639543) (lf 9150404811357684154414) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631447) (lf 115459526115378) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445881521099197104318) (lf 765694402843820052) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 51129237069837) (lf 7527046284777389129752) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228309023) (lf 9371900854828492554298) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 675614712372822024) (lf 6241869901) (lf 6241869901)) (node (lf 3162407) (lf 9224119716864478986262) (lf 3162407) (lf 3162407))) (node (node (lf 31338833174537) (lf 9297942725255005323292) (lf 31338833174537) (lf 31338833174537)) (node (lf 4899528713) (lf 945832893064945676) (lf 4899528713) (lf 4899528713)) (node (lf 16242229442) (lf 6272532573176966791180) (lf 16242229442) (lf 16242229442)) (node (lf 3490133) (lf 7305676356389798494246) (lf 3490133) (lf 3490133)))) (node (node (node (lf 86321394720901) (lf 1144021519950659638) (lf 9224444009022999085138) (lf 86321394720901)) (node (lf 3288703017) (lf 7600977379558972555294) (lf 3288703017) (lf 3288703017)) (node (lf 16174948557) (lf 1157540563290570778) (lf 16174948557) (lf 16174948557)) (node (lf 2039929) (lf 6272568603073497448462) (lf 2039929) (lf 2039929))) (node (node (lf 118207768879251) (lf 7379517363785671557136) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622809) (lf 8043735274921919152174) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 1157555959406379078) (lf 5973286937) (lf 5973286937)) (node (lf 3293443) (lf 1125984577425457172) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614550798358) (lf 9371783742546483036184) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 466993) (lf 9298113888429124780108) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 7748308125674411048968) (lf 16980353229) (lf 16980353229)) (node (lf 3391789) (lf 1098987170796453910) (lf 3391789) (lf 3391789))) (node (node (lf 1400875) (lf 7896044218846057807900) (lf 1400875) (lf 1400875)) (node (lf 981897982156300482) (lf 1157518572252381198) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136355549855944) (lf 1071933684510261260) (lf 136355549855944) (lf 136355549855944)) (node (lf 3342703) (lf 9224263840848648126502) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1409359877) (lf 3219847) (lf 1098987172138631210) (lf 1409359877)) (node (lf 11611234445) (lf 9371900838335818137628) (lf 11611234445) (lf 11611234445)) (node (lf 61028197556295) (lf 3355713556) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648386740367253550) (lf 7305658327697637818380) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1216014783430656015) (lf 5829855753602429288464) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 168229171806259) (lf 7600959370658021179432) (lf 168229171806259) (lf 168229171806259)) (node (lf 8929188018558074372242) (lf 1157555957258895398) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144052860663513306) (lf 7748380186566983991310) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 7969822190145161576584) (lf 9298113855443775946768) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126004373065261210) (lf 9297996782744185028662) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072694859) (lf 141303620681838) (lf 67626072694859) (lf 67626072694859)) (node (lf 3375377) (lf 16374972436) (lf 3375377) (lf 3375377))) (node (node (lf 270353) (lf 6862900449926877265948) (lf 270353) (lf 270353)) (node (lf 9445588753034933305504) (lf 9372081032898448162936) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587343) (lf 7305676339897124077576) (lf 17114587343) (lf 17114587343)) (node (lf 3293509) (lf 7305676349792728727578) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205143287027277828) (lf 878287698908119056) (lf 1126008766681628722) (lf 9740205143287027277828)) (node (lf 34637770711055) (lf 8855193846986918133790) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606491851) (lf 1157516373765963798) (lf 131406606491851) (lf 131406606491851)) (node (lf 1657395039200477232) (lf 1071933684510507020) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 7674566190327676371080) (lf 7822122127965194256400) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4228309031) (lf 9298239969427482083368) (lf 4228309031) (lf 4228309031)) (node (lf 1761367) (lf 1157555957527330858) (lf 1761367) (lf 1761367)) (node (lf 16980549821) (lf 1125977980355887118) (lf 16980549821) (lf 16980549821))) (node (node (lf 120409073901723) (lf 6420178589958019465240) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107357) (lf 9371909859828724056118) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356763) (lf 9224002615577585745928) (lf 138003676356763) (lf 138003676356763)) (node (lf 3522841) (lf 6272586621870053474326) (lf 3522841) (lf 3522841))) (node (node (lf 1324087980348211239) (lf 8043537106642709839900) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1468220762757857351) (lf 141303619846152) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810649) (lf 9224263824355973709832) (lf 1810649) (lf 1810649)) (node (lf 3391821) (lf 9224263834251578359834) (lf 3391821) (lf 3391821)))) (node (node (node (lf 900812294652502148) (lf 1135014318951071772) (lf 1098993771087544390) (lf 900812294652502148)) (node (lf 131403384938639) (lf 9297978755151535980574) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965263) (lf 1157516374034399258) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982863540) (lf 9224443970540092112908) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10182981059645284720644) (lf 6420241635954756255760) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825541145) (lf 8855274920576303972398) (lf 3825541145) (lf 3825541145)) (node (lf 8191327264458147414166) (lf 141303216980018) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056893) (lf 945838390622994452) (lf 1056893) (lf 1056893))) (node (node (lf 121506572230797) (lf 7379517368183718068248) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325111) (lf 9298140900131284402234) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 74770146295816) (lf 8389369941) (lf 8389369941)) (node (lf 3309863) (lf 7748398205363540017174) (lf 3309863) (lf 3309863))) (node (node (lf 11879653543) (lf 7822230220953321111580) (lf 11879653543) (lf 11879653543)) (node (lf 12101460473106039095304) (lf 1071945231396356108) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040911047) (lf 7748272099076415275020) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 1098971778707177510) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112711552868493) (lf 963877535123947578) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703081) (lf 8855419026968287068190) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 141303619993626) (lf 16174948497) (lf 16174948497)) (node (lf 1153058410180837560) (lf 7748308128972945932302) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 118208171532435) (lf 7822257235954015617040) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638576115755) (lf 9150548926545760272430) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885015) (lf 1157562556476244038) (lf 16711885015) (lf 16711885015)) (node (lf 3416479) (lf 909818389160312852) (lf 3416479) (lf 3416479))) (node (node (lf 105014032031895) (lf 8855337958876459368472) (lf 105014032031895) (lf 105014032031895)) (node (lf 96718788214909369626001440) (lf 9371909873022863589454) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 6272586614173472079880) (lf 6376087639) (lf 6376087639)) (node (lf 3195187) (lf 9224281846451064619030) (lf 3195187) (lf 3195187))) (node (node (lf 163830319906859) (lf 9297996768450533867548) (lf 163830319906859) (lf 163830319906859)) (node (lf 1679437) (lf 1157533965415399438) (lf 1679437) (lf 1679437)) (node (lf 136355549610152) (lf 6272568601973985820684) (lf 136355549610152) (lf 136355549610152)) (node (lf 3457393) (lf 9224281855247157641254) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 172037) (lf 3342715) (lf 1098989371161919530) (lf 172037)) (node (lf 11879686285) (lf 9150566931048665137180) (lf 11879686285) (lf 11879686285)) (node (lf 61028197523471) (lf 108860308766740) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735759) (lf 1098969577939058700) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113260302041231) (lf 7379382255796850196496) (lf 113260302041231) (lf 113260302041231)) (node (lf 1387141674337476628) (lf 7822347321140702724136) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 5704933397) (lf 1157562554328760358) (lf 5704933397) (lf 5704933397)) (node (lf 1135045111048782010) (lf 765690005334343694) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 50029859676187) (lf 9298239956233342550032) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124085) (lf 7822347328837284118582) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961242) (lf 5239505895649074839560) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522833) (lf 134153706717204) (lf 3522833) (lf 3522833))) (node (node (lf 1319057) (lf 7822131141761518780444) (lf 1319057) (lf 1319057)) (node (lf 5704884297) (lf 88519813005320) (lf 5704884297) (lf 5704884297)) (node (lf 778329) (lf 1098971776693911560) (lf 778329) (lf 778329)) (node (lf 3227975) (lf 1098971777901871130) (lf 3227975) (lf 3227975)))) (node (node (node (lf 92918464454789) (lf 900827137522073616) (lf 1126010965704917042) (lf 92918464454789)) (node (lf 131403519221931) (lf 8043555122140730982430) (lf 131403519221931) (lf 131403519221931)) (node (lf 122609439662223) (lf 141297310908438) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846332147) (lf 7748524300655548481548) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403111059) (lf 9371648630159615164432) (lf 10403111059) (lf 10403111059)) (node (lf 855785096552431766) (lf 8043618180232095678508) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 47834326425623) (lf 1157562554597195818) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523833439) (lf 7748542316153569624078) (lf 8523833439) (lf 8523833439))) (node (node (lf 981886983952629915) (lf 7600770210677578252312) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091061) (lf 9372062982216054931510) (lf 16980091061) (lf 16980091061)) (node (lf 138003407790235) (lf 6272532570977943535624) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326235) (lf 9224065673668950442006) (lf 3326235) (lf 3326235))) (node (node (lf 100617059377319) (lf 8043555121041219354652) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 141296639574028) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777873) (lf 9224281838754483224584) (lf 1777873) (lf 1777873)) (node (lf 3227987) (lf 9224281848650087874586) (lf 3227987) (lf 3227987)))) (node (node (node (lf 24740957921293) (lf 878297596123529256) (lf 1126034060549767238) (lf 24740957921293)) (node (lf 8781505959783715651726) (lf 8855274911780210950174) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7583965257) (lf 88521021210650) (lf 7583965257) (lf 7583965257)) (node (lf 8523817047) (lf 747675606019375118) (lf 8523817047) (lf 8523817047))) (node (node (lf 47830836387863) (lf 7527055287578597376016) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639145) (lf 7600959373956556062766) (lf 12416639145) (lf 12416639145)) (node (lf 999917328870719638) (lf 17248976946) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105597) (lf 747682203089190932) (lf 2105597) (lf 2105597))) (node (node (lf 990895282853224602) (lf 8043600154838469885976) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819292335) (lf 8855365006862502707272) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 1071931485487005704) (lf 8389369885) (lf 8389369885)) (node (lf 3506473) (lf 891795194289471510) (lf 3506473) (lf 3506473))) (node (node (lf 11879653543) (lf 7527091322972686172188) (lf 11879653543) (lf 11879653543)) (node (lf 14027399305) (lf 88520215658510) (lf 14027399305) (lf 14027399305)) (node (lf 16175128745) (lf 675616911396077580) (lf 16175128745) (lf 16175128745)) (node (lf 3473761) (lf 945847186716246054) (lf 3473761) (lf 3473761)))) (node (node (node (lf 774704907479523460) (lf 963880284506996808) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879702673) (lf 9298239963929923944478) (lf 11879702673) (lf 11879702673)) (node (lf 185823237144659) (lf 1157518573862993958) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727731871803) (lf 6125012664882062114830) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 963857191877664914) (lf 7600959357463881646096) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 67623924949035) (lf 9298239972726016966702) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564368537) (lf 134153975898186) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 1125991174495322132) (lf 3547567) (lf 3547567))) (node (node (lf 105014031999119) (lf 8855364980474223640600) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564833) (lf 9372081009808703979598) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 8781343808202534502408) (lf 8523604055) (lf 8523604055)) (node (lf 3326259) (lf 1099009161029337110) (lf 3326259) (lf 3326259))) (node (node (lf 102266259734699) (lf 9298059818845317169180) (lf 102266259734699) (lf 102266259734699)) (node (lf 12249052440094493458444) (lf 1157540562485264398) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980222125) (lf 8781325796003048243212) (lf 16980222125) (lf 16980222125)) (node (lf 3211639) (lf 1099009162103078950) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 1122313) (lf 3441021) (lf 9224317886243199926314) (lf 1122313)) (node (lf 1548461) (lf 9372026939125384740892) (lf 1548461) (lf 1548461)) (node (lf 114912858300615) (lf 115457378631700) (lf 114912858300615) (lf 114912858300615)) (node (lf 131407143362735) (lf 7453250294686092181516) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1187857) (lf 7895891089861657165840) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 9371873823335123632168) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 891806195512819754) (lf 134704738771155) (lf 134704738771155)) (node (lf 1711438235534573628) (lf 8781415869095107444750) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 1270064574955225115) (lf 6715317487938654404632) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4094074925) (lf 9298086854736732602422) (lf 4094074925) (lf 4094074925)) (node (lf 121510733439131) (lf 6124949611188743929864) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293461) (lf 134153975185428) (lf 3293461) (lf 3293461))) (node (node (lf 12148121733) (lf 9150296715071022415900) (lf 12148121733) (lf 12148121733)) (node (lf 598021) (lf 747686057956655112) (lf 598021) (lf 598021)) (node (lf 1056857) (lf 945830694041829384) (lf 1056857) (lf 1056857)) (node (lf 3490121) (lf 945840589646479386) (lf 3490121) (lf 3490121)))) (node (node (node (lf 110512261111941) (lf 878304192119652376) (lf 134156391399474) (lf 110512261111941)) (node (lf 105015105904807) (lf 6862999530218191224862) (lf 105015105904807) (lf 105015105904807)) (node (lf 8191291231262545068174) (lf 1157540563022135318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028083) (lf 7748542315054057996300) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15944596496389) (lf 7379409277394614468624) (lf 15944596496389) (lf 15944596496389)) (node (lf 855785096552431766) (lf 6863008546213539004462) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311441748167) (lf 141300532297778) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578693311) (lf 1099009160492466190) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 15944730714125) (lf 9371657641756916432920) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 8043708259921224646714) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 7748272096877392019464) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359007) (lf 7453232285785140805654) (lf 3359007) (lf 3359007))) (node (node (lf 126456052383911) (lf 7527055294175667142684) (lf 126456052383911) (lf 126456052383911)) (node (lf 1035941177416278210) (lf 765700456734605324) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1712289) (lf 1099009160089813000) (lf 1712289) (lf 1712289)) (node (lf 3375445) (lf 1099009161297772570) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9887652997286160605188) (lf 1135014320159031342) (lf 1099009164518998090) (lf 9887652997286160605188)) (node (lf 3288719405) (lf 7600959365160463040542) (lf 3288719405) (lf 3288719405)) (node (lf 14027448521) (lf 1157533966220705818) (lf 14027448521) (lf 14027448521)) (node (lf 205617131094102) (lf 1071934784021889038) (lf 205617131094102) (lf 205617131094102))) (node (node (lf 1252047979033067543) (lf 8855220860888101011472) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416622745) (lf 8043708253324154880046) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 1157536168196784198) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 909811792090447892) (lf 3195139) (lf 3195139))) (node (node (lf 17044242358287) (lf 7527109335172172431384) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325167) (lf 8855401035659521736776) (lf 17114325167) (lf 17114325167)) (node (lf 14832853149) (lf 6272568599774962565128) (lf 14832853149) (lf 14832853149)) (node (lf 3260715) (lf 134150485327894) (lf 3260715) (lf 3260715))) (node (node (lf 1450153) (lf 9297978754052024352796) (lf 1450153) (lf 1450153)) (node (lf 181424653697099) (lf 1157509776159227918) (lf 181424653697099) (lf 181424653697099)) (node (lf 16712081609) (lf 76969169551372) (lf 16712081609) (lf 16712081609)) (node (lf 3211631) (lf 7453376409769309945894) (lf 3211631) (lf 3211631)))) (node (node (node (lf 918828892453707908) (lf 963883583041880142) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16174686381) (lf 7822203205952626606120) (lf 16174686381) (lf 16174686381)) (node (lf 118211795902611) (lf 1157533967026012198) (lf 118211795902611) (lf 118211795902611)) (node (lf 1702429936633724986) (lf 7453178238191565750286) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1253401) (lf 8855337954478412857360) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 8043618184630142189620) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 134154512769106) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 945849385739436052) (lf 3260681) (lf 3260681))) (node (node (lf 8191075032088930599054) (lf 9298239960631389061144) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548449) (lf 9298239994716249522262) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 747672308289945608) (lf 8523603999) (lf 8523603999)) (node (lf 3375425) (lf 747682203894595610) (lf 3375425) (lf 3375425))) (node (node (lf 1417261) (lf 8043699236229295472668) (lf 1417261) (lf 1417261)) (node (lf 14027432077) (lf 1125988427059118094) (lf 14027432077) (lf 14027432077)) (node (lf 16913105068) (lf 693631311784656908) (lf 16913105068) (lf 16913105068)) (node (lf 3342711) (lf 909820588183666730) (lf 3342711) (lf 3342711)))))))
set_option maxRecDepth 524288 in
private def p34498 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe2c40188070de21bcc3f687550c5e073422d801f11da01bc05a42cd8db61b5c2fd86d9059a18e40cc864e86471f3c3c742cd8daa177436d86d70bf60b340cc8afc859b1b5436c8b37162a139436d86d70bf217ec59c86cb06460b3433488010dde206c352855713c201d45e945dd8daa219c1c0837922e217742e3863b22e6458c8b451738db61b5c2fd821517a545c631c916f8bba171a8b6c805103d1cbe37b872e807f00fc004516b84de18ba8b4c30d1621459e08c867718e5458e68a8cb305ee335a8b0c6db0dae17ea5e9c6d510ce16cc1c6838117a60024612815b22c227825e9cbd30daa45948b189e0a2cb16cc1c6838102b5458e8b186d50b720e341c38381016e0a740868c2515fa03044ae516398de04fc61251618daa16e41c68387213e006c5948111018625728afc38106f2338c18751538c76454a8aeccef081e34428adc2f72151456623d87b980021ee43f186e4a2af173c8a3515582da04d2405c0310e8f1d1c37dc80b0df5454e36b86d50d1e14d46714ceb8ea233ac1d95151855242728a7c4c9228d453605d8008a297143c23c514985ee0a324dcc6d50b1e1702193c327063a0c644dc4327936a0c9c4f7514787220f0a8a2c3790b56060a093c1270011450e19a91418326055a89fc335032604a40ab513d94be14ea497c087010a24ba89dc6370b8d44e63ca83b2a26f13cc2535135855a0ac470651338b5616b41c751318ac2100a897c9370106252256bc78106dd297e246848f0c7614fa51cca5f010e021451c4a5f94be020c56b5121a2420dba896c2f7051d44ae37b87dca2531bc440151278b461cec40e87d28ecf20743b35125832615a403a81588f8320743e047d98dea1f642d151238ed21fc441051218efe209e41488268e43203c3904779903a1de288fc29706de1de440e8780a23b1edc88dc7f90e6144662e985c6a22f327464c838ea22b31d463b838ea22717342e35111869e0c2a856d0ad0e41443e3f1875ea21b0fbc1f0510b87de0f7a606cc0b181a0e3a843c3df210e07c2884c5d10b8d043e0ca810e82fb06441a9817ca20f42243db51058e6a440e3e78814a20343ec3cb50ff87c606c483887a4a1fb173c2e350fb8ff21c2a87cc39307d91b861d887950dc21e941ef43bb87220eea87bc36f0fde1fc43c250f58f6e20463fc8810a1e7083c03b50f18fd243be41487b0a1db421c1f047238fc61c8a875c6db0dae1b545bb860716e943a6115823117cd04b62d985ab071a0de4096853d01720602873c5bd071a0e2c03780b08f371f3c3cd46ed8ea211ec37687bca1cb08a40f950e380264386863800121bf423439850dd82ba048a86dc6ed0ec51ba63b086e780021ba437350d987c6421c0f950cf8dda1d42850c751076a33ae376879c8e13203c3844ce399c61b6c36a90cf2142338c36d86d70daa33ac34a868f05d2170c311822321ab0aac84ed09d217d41e63cd87cf0e9d33ae20290a119c64354215907919d5435e2e485e6a0f31b6c36c86d70daa0aac86b86e10ede0a3c17486910b86188c11181b50e9e1ba43cd90790761435e36d86d90e921e540d983b103860f142f74ceb99c61b6c36c82ab19d642fc3b786e10b9217a43a490b099d71b5c36a82e90d2218dc67550d599c616cc2d590d10a75434e85a83b4a143338c8508ccb21a30e5431d90cd8b92171a850cce321a2428423885b30b5613fc866853aa1a31b6c36a90cf8b921882866c405085632fc865c4b521930ed423d90b58f2a42b640787b4a143338c36d86d70daa0e041bc86950d1e0c2c2e190b50c4542263fc87a699c71b5c36a8ce321121a52671d0ad19c616cc2d590a10a760e4c2e3863719ad43163c687b2a15b338c8568cd6a17b04fc0098064a15b42842e186d70db219342dc85b309491c66405871899c7428427f86d70daa42b42e1869105d242f48628d030556338a863c13f0241338e2e186d70db2193c14882890ede1b843a4879519c52c6e30586071635338e0d5838706f20ae467150c58b861b6436b90c308f611e424a864d096a172c67550c38f761ba4860c775217f0aac14750bd8db21b5c67d8d0f0c9a193c24a8291217142ee15584b5215142e614690a708f142de3e787baa16b07d42fd50b38fc61ee2671c6db0db21b542e58ce3036606d40e185ef078a0ec4304860b166942b685090ad0c6e42cc6814b3187ca17e258ec6db0db21b5459b8b310c0a2c72859c1ab06f20e1c15c85b30b5614ec1c984ff0db61b5c1558c6f1a1e17e42fd83e5216a42cc85482f5042232ca85ac6db0daa16e42d584cd19d612d45958b2f0c0a2c62859c4af078542c60e181b2a15f08ac0f750ada14216cc2d5853b21570e4c2e350a988f60a3c853c7bb0f9e1dd2852c2310369428e09f801301a1428631d86d70daa1a44844d0972111427e2dc85b3095942760da90710edd426e145876f0dc21d240d950998b9610f284bc6db0dae08442fd470390161c0a84ac6db0dae17e2849c7e30ee542461f0908f80021e9c846c7f90dc52be632e8af8a11742141f1508987020de418550878ec242163e787aaa1070f8c1da907d0f491e36405878ca10307fc0f7507f807a044283ec80f0f291d763fc875ca0f713242495079878a179a83bc22b20da41d60da90738eb641c64078748a0df103c1da506d845607ca835c22b0369) (ReplayFast.packedGroup 6 0x1fb450989c9058e0edc5bb8041089e45d436b86d50d96066455e826b0c5d284e8d389a2858f1b5c36a82c693471b5c36c86db0bde179c2e1864f033245824bec2d105a62acc0238984858f0b1c39dd17f167105362ab814d0e7a1a92075c4c901ed03968b080e5072216e42d5838d070e268c00480b701761cec0868a1301d60b34268897c81d70e1c1c880e51346002405b80ea8e7703941c889a3001202dc1c383790e7630dc14f82ab185e174c0df8a1b833245d2509c381072203944d18009016e02ec2d9838d02b61b6436b86d50d9616e42d582c7059a03642688b8517062ca450946f5831a0b4c27486f50209208e2ab83290d4a052439ec8230fb61cf21e1c3910b960f0a4e4c6db0db246b24bec6d90daa25f24d1c19f22e903961c0837901ca0c3c4b3c3910d2718dc34940e581ca234e10881fa8f631ec450d89f10236268a3d8c8d314ba045c5a847558c721be61c886938b96171a072c5b307221b6436b85ab01ca1a4c29e86390c9e19342408009033e4582349c6d70daa18dc3484419807202d2072c0e50dae1b5431b869281cb16cc1c0838d02b21b542de838b06f227244c08b51083202c48a288f514ba045c5ef8085010642545a1878104ae10ac07244198daa26045a885b307020e340ac89c90b7216ac1c38379083231cc3508c630a1e319c4dd810d030230ac4b3875514b91a861c8842d07d9106604086d50dae2d54194855716a20eac02086cb0b560e341bc811714ba06044dd8a751a161a842888509103233e437c842d0f622d0c227841894eb144c5e6813f184126ee1c880b90c7241ea4c0c98113760be417d8c9c93931b5c36a8a21143627c433b8981137732dc17a8cda8e8b1b5c36a86948def1bdc3a2498198a631cc17b8c5a923343dc31748d38232045453a48b78a2a2dca3c0c6d50f022722444cc97189e31dc40dc2fb03e11e0636b86d515f62bd48b38ad48ddf046463944dd89ba22dc02e88d289bb016402d89ba81cb16cc2de840280831b6c36a85b3071a0e04072804102b6287a163c38701d70de415d40e388fa1342020c6db0daa0104377881b0dae2e3419485570d961a92020c6d50db61b645c586cb100201044c084e905a619a2020c5b9071a0e1c08680e50daa1b6436d85bd071a0e2c0718919016a010402185ee81c71b5436c86db171603ac5c082c705a2038c55842c78daa1b6c0758b810daa1b6c36588010db22e2c26e866881c70e341c385b902221b5436c86db171613743e986d7171a155c0c588890d96011c01d8b6308b2168c2bc8a7901c60022075c6d50db61e0436b8b8d0652062c36c8b8b0d9603a407380eb14f20b34163834706de1b5436d86d90b720e341c38111170e45cc48c80410bdd45ce36d86d5111209b4558803b00112e1e36d86d50086011c48c826d15611d5606a873b85760b32395c7f10ea903c6078914688ff06348c340e5a2d20392092c0b7001103be402872a81db16cc1c68381024a055a072c6db0daa222436c8b8b003a11fc00480e514f203b407791a081cb1b5436d80e513021b645c582d309d21b2c39d86ef22e51cee36b86d50db62e341c0847f003a222400480b70b660e340ab8a1f0652155c07289810172063402986cb0b561cec40d814b0d42045c338853d170d11fe00e86d50db603944c08889070e0e048d4800922f20a7436d86d90dae1b542dc85ab070e0de48cc82b70c9a0b3406c8b8108fe13428bcc6d90dae45e432791998db61b542dc85ab070e0de431c82bf09a246628d6c5cb0bd146ae1ea804a8deb1cb437a88090cd146a6617838706f20adc59b8c36a34f16e48d2c5bd07b1468e2e485e8a33f1cac4028710a3332e0406c82cc8f8f1bd43e340e5a332467c36d86d50db22e2c07380e523432e0432d82cca33f466c36d86d5111200228cec22d191d466e2dc838d070e00640885199871a0e1c2dc810ca24f449c0a551978fb61cb28cac2650c5d464e63f8ca10456339a0a6c329029946460e185eea2f3335c649838706f2311c15b917893f30f1c4fc518fa3161f42389c72b100a1f52379c6f30e2546363f4918b90521cfa8c4c5c90c4545b68b687c2a30f0424394814ca30b19948c1c76f0fef203c3fb518188ee429c145515b83ca069a4c1c50f22b525f64c1865b12f945fe36c86d70daa2e3c32d8b84a2fb168c33491290fa945ee36d86d90b9a076c2f4517985520b328bbc6f70e2d45d636c86d70b7216cc32786550c721292378c36f0f061bc44018668a2e7200433451718b7a0e341c58045016945a636d86d90b9a07542f45163870e0de42e68c9317a70ae459bc2ab05991ca639d881d0e512cd637987ee965313a4169878e95fb1b6c36c85e9008e179a545c01d0011278637b875890cf1e343c944e184e2116c05442cd8daa1b6459b85b90b660b3443384e1094a2ca2476c27108b618ba433c6db0dae17e42fd86d50b660e341c0886713c201d40ad48678daa1b6459b86db166a1b5c59c86cb0b720e341c3855706521a943c7881b06ce0b4416986ef151625743f581110c5e011c22b8b148f1f0ca42ab86690d4a20042eec81d10350b3636a86db166a0b34545826f0db22cdc16886cb0b720e341c385dd0cd21674274862f12ba1fb408886f1003e1d4c0e645dd8daa1b6c59a826f0db22cdc16886d70bf217ec36585bd071a)) (q (ReplayFast.packedGroup 6 0xafc2d585b909aa464c36a838106f20c3453a822b00821ad463d82f7168529d66478ccf18860aac17b84bd161129760b6809c8fbf203c3ef4a3d880a0f8a509c6d90daa16f42d58d11192e08ac2e5843d19de45745708ae50cb2195c4d1d0a1036920a61c58379180225f45fd82570d6a20a446bc6d511ae2b92481c5c50b8616e42d580bb092604ec0b684d4911312bc1da47a18dae0b345858673161d1bbe2d985ab07160e041bc83110a7e22243778cb7194a314c28a85c9195e240c2e987a0920732bc65286d70daa16f42d58ca1087a103c5098b730cea2dc2377c5b30b5614fc1c08379062217243778cf919ea0e2c1bc89a28ddf1bbc2e485b30b5614fc1c0837906221b541c58a3d0b9a094c5668ad50d6a240a51ec38106f20c441c588dd134717343d0c2530d6a010a377c5c907020de418886db0dae0e2c2fc85fb07de44940ff81ef0ec21f3c3d583df0dde1e848ae48898b6616ac29f838106f20c444448cb7194a314c28a85c9195e010451e89a3167d28f62de85ab2131268e02086d521d619d45b9488984460e041bc83110db61b5c2e489a30bf217ec1f7912503fe1bbc3d587cf0ec207c446e822b0b9a22224d1c5b30b5614fc67c8c6319ea0bec1158041190e268c509c6d70daa2cfc5a186731681010e36a804315ea19dc56a49a38b7a16ac2e885d3087925f62de85ab0eae110a3c0d0ed03e11bbe1ed85b30b5614fc1f083df12061bbc020c60b0c120102377c6db0f02181456789c50cf21bba481cc6b0a2a344246ecc6b05f6344246bc40f0b962fba414d0e90b9a2f8a401c8d71206022446047ed8fda231c04488dc8fdb02140438a3c8eaf16f42d587570b9e10fa3d0c5d304a51d6651c88f68e17057c0488001211a1c2a3abc6db0daa0e2c1bc86270c421744128473f8672056a39cc6d322d51cb6308871787be42143f247158b0a1b22389c58b09991c3e5638af915dd0d960b4873f10521c3c39c80a506ca052a388c4650ab617022cdc6d30c59139632585630d61056e0c9815a88ff0ca43514453a31620620abc59306c21b22093c5a3231e05aa076c00121be0472072c5a30e260412021c47f003a010c04086d70daa222c020838d0b660e04072801f0156002448d8453031e09c422d80a714421c3c0ab812701da04a4414811316aa29ec5c4873f068615cc0b440e58daa1b5c1c683870b7204444c280e50b6612b45bd801d11160e045d78c25018604045108c47024a055a23fc6d70daa4594510845381ca1b5c36a85b90b660e1c1c084ad16f6114c064829d1605114e0728c2485a31b6436d85e880db33ac0d9404585a20732021c0430dae1b5436c86db071a16f41c58045123602cc1ea85cb0bcd0116021804507aa011400d809f03ca0132022c0e500da007461286d70daa11fc5b2838d070e16e4088898501ca16cc022845288ff1b5436b838d070e16e4088898501ca00a45d7406d8daa1b5c1c683870b7204444c280e50b660e040ad806d08a7268c51040438b72010c8d286d50dae16f41c5838d008602cc48d86db0db245a43f6406d976e2e640508bd880d71c5c3c587a0808b039436b86d511160e342dc85b3070e0e040888157130a002405d9137053a2dec0638b0280871b5c36a86d9171e13944be84e51006114c36a86d70086246c00f806b0fea1e2c3ac87ef0fe2201c36c8b8f0d9601145598047130a13a4334406b80821b2c317404583861b6c36c81cb0356468c388404389ca200c00f86d70daa1b645c7838d0b7a0e2c058804500862acc4c282d1031a13a4036847f16f6166c55e806b1442030c084859d8e5a1f6c3ab81cc8b371b5c36d81ff0c0111fe072909e80db1b5c36a86d9171e13a402980e50b7216cc037806d157a288419287150186154423f4453803e039436b86d50db22e3c020838d0b7a16e42d9838b0b3a166c22d845312362da40588045008601bc03680531566261455e8a2105a20c9423f89a381861c52401c0410dae1b5413782711566011448d47eda1ae1c462de85ab07160de4388473b8a66133238ac4ad16f51c4622282590dae1b545bb804115f6182436b86d516ee1b6c57d8627010e2fea37ac7f309c31f6c38a426b84e2116c05240e58dae1b5436c8b8f0d960e342dc85b30b560e1c1c0837901ca007c8bd86f507aa13840ad8a21031609ac4c282d309d219a440487db0e5a041c06984d5057e1cea135c6d70daa16cc1c680e504d61b6444585b9070e1c42270c0e504d61b5c36a86d911160e342dc85b3070e13844c28711821a2bf42e18a130c99138602980e5003e1b5c36a86d9171e0104365818d05a613a43348803100a1c443f684e112351fb636b86d50db22e3c27482d301ca007c0c686cb0cd220243ed872d020e034c37a83d5071a16e42d583790156061453d80d709aa2e1237ac0e509cb1b6436d81e50bdd09ae07286d70daa1b645c780410db61b2c37a8b650bde139401d8037130a246c169826a8deb1b5c36a86d9171e0104365803d0072261448d82d309d209ae3348803100a1fb447640e58dae1b5436c8b8f0d960e342de85b9070e04444c289a304d6034c37a83d901ca007436a86d7130a222c1c685b90b660e0409281571442030c5bd8a13894a0b1e05c800884d7268c36b86d50db22e3c1c683870b7204444c282d30d9613a43348803100a) (ReplayFast.packedGroup 6 0x2ec29c40358082170c36b86d500761a441848ce317c61b542e186d70d220c246718c7b189e31fc34784ff05d216e42d5838706f20ae43dd85c9006a14c42668c8b096a11ec85487b70e761fe407e873121b900d66478c7b06f20e1c15c8c7f0b8a16f42d5843d190e103c1f187a70f521fe43f187710e660a3c091873b02ba03d404b803500111eee36a85c30dae1a441848ce318f631fc34784ff05d21b642e488b70a62322c25a847b0f761f3c3ba828d05222c2245bcc8f06f20e1c15c8c7f0b7a16cc2d5853b087a321c05c8485081e1cec57c8c2e8fc31fe43f04607a11e0f8a20cc51121950e361d683a8859b1ad433f412d8a2a0f8a01ad19b071a16f41c580348077240c02086db0b7216ac1c3837905721724414803b099a04b40ac80430e76235c1668b2b0d6a181430389a3192d05661bc838705721b5c6888c8f199e33ec15584b5059a2cb433a8673215104b62dc85ab099a20a436a85b307020de4187853d03fa088c56e812d08320aac64b8c8b02b2313a20cc5ab0b6614f436a8cdb18b6332c0acc6b5096a144c5be412d87020de418781fd04460e1c15c88b6807720a41bc8387057216f42dc85ab025a088c0ac80bb0076135439d8419059a10f450986b514f633e2509c379070e0ae439d82cd0dae34446478ccf14262cb433a909c807717141c685b9070e05b400480f515ea00ec0884af58db61b641c685b9070e41fc2f74159825a088c4148379070e0ae42e2838d0b722b740ac88b70e7602e407c80090036044245bc5c30db21b5c16686b5192e336c0da8749101e1dbc14582910c9e3452414c379070e0ae46738cef18fe20a465f41598b8a16ac2dc84d501720024257838106f20c3c0968223070e0ae436a838d0b7a16cc56e8af5116e101421e809301ea466c0ac8afd192e313c35a87b107ca425257ec2ab076a336c3cb8afb8d6a1fe43f08612916f0e041bc830f0b861b6436b86d5116e325c63d8c4f0d6a0be45a1840f190e43e423e864d22c522de2e286d50556336c62d86b515f60fb4661840f116d2bee2e186d90dae11f43268cd695eb002c1bc838705720b3435a8c9715e706d4577c6e70e9d2b766888c8f199e31ac15582f9213904b61bc8387057217142e185bd0b7216ac1c081fd061e02ec09684d50832124c21e812f0139284e25e8c4292fb1b6c36a8a1315b9240e60085c912051bbe111909c808301043778be70b9a172c36a85c30dae0e2c1bc838707024454671868f0a6e172457d46ef8b9a1bba46bc4b5097a30fa3abc00103e61d7437146ef80821bbc2e586d50b861b5c348868f09fe17243ab838b06f2094c36d85bd0b560e1c1c082b9061614dc21e8a5d0e760b3458d8af28eaf0ba41c38379191e338c8a98cfb0572333c15590a9095e12e40218c428e772c0c61782ad18f51bbe36a85c30dae010434784ff0d220ba41c5838706f209445f18ce322a614dc5fb8bf312fa1d5c15c8beb17f60aac854822b11ae195c58e40418b9201042e68caf196e1ad457e462d8cfe43d423d44198b8a170c2998492825b05b457a8094808318b42e486ef0b8a0e342de85b90b560e2c1c383790082174c12982b90e76240c21683ed07d2297404e80990a6604b4268841892070de41c382b917f62f8c5f588298d6a2cda39dc5d30b8a16e42d58c0115de10b438783ed14ba14cc26840418b9a0102021c0b702da03f2020c6ef0b9218b41c08379061a0e2c129890310520e1c15c80410b7216ac35a870f0e76010a020c379070e0ae41c585c904a60e04186862d0dde0f6c11586b517c631ec84a82cd05ee0ab40208c2f07ca2af605b8a7582da04ea481cc0115de16e42d5838706f20ae438784cd0a66240a414cbfb1a220e1c1bc82b9157a16e42d584d514e91e8625e8b04883300241de8069083118b62e6862c8ec71d8c33f877d102d18b61c583790b92094c1c083110dde0f6c2e286d90daa16e42d58387057226042e58829008210143d091930c5a323c63d86b516a60b3432d82ad169230bc26680b90012002c582c3b515a700043ca880f0dbd1e8636d86d70daa2b54569867316622b32316c379070e0ae436d86d70456333c1558b310f4101061bc838705721b54365862d191e1ad40208b428d971b6436a8ad515a2196455f462d86f20e1c15c86db0d9608ac1128ccf05560b345868b050d6e113c31690f1083520a664b8aef105100d601a80b4961f203c89c4b098c9e324a581c2ab056230da414d0d519b51bbe377882917ce17242e685cb15f52bf61c58379070e0e0488a8bd3222d2bee1c5837904a60e1c1c09115195e32942de85b90b56328421e840f14ba30cc26a82bf05622be625e8b1895eb1714004838d0b720e1c07a803502212af60b68abd012920a6377882917e617342e48cf5190e08ac1c5837904a6172c579c5bd0b7216ac1c38379087a297426a82bf0e1d2bbe688822b192d20a62e68828958f1ad43094a7ba2ba29ec66d4abd816e17142d98381001204cc033815a94f733bc2dc85ab09aa312c53cc4bd055a2c62387c6d90daa1c3a53acce71886333c25e82f7055a2c22509cb6f0c0e2db2414c6ef0b9220a436c86d50b7a16e42d5838b070e0de41298a130b9610f452e84d5057e29d4387c70f14f2196432b8ac494f31b5436c870f059a196c5794a75870e0de41c5825314ba))) (q (q (ReplayFast.packedGroup 6 0x32de15c80f497bf2f7c3d6497d92fa0702652c4af16d932861568b6c993b451c64bc4af0cc9324e17a8ae0991f436c3f34c8b881e196263fc4c9229e0f0422f8c7e990f00443714c7f8782310c1e9852898f7424c3724c7786ae095a639c6970d220d6c38a4c6b8032013a631c2db0cdd317e21183d1077d316e0f882c18ee60a3215ec2c106e60af2629c2f5217d313e27f910c98970ac41558e68988f13fc2578c428a53147429485c0988718ec2494c378b9a30da61fc1010dbe1bf40174c3783b20acc0df4c33801e1b92617c40f07be1e9483e906e98570f8c610d10708f13006849828e97f71acc3324bf78b9a08ec59b414f826a064c0a785c097e719bc2f74befa1260a32386c70d0ec12fae33785e897cf1ee423b4bdfa1b607ba5ecc22d03dd0ebe20783ae97a70ac40da4bb78e4203825d7c2ab15c129ee53d83e0973310140ae809c971f13fc1f14b8b89fe2af23bdc7430ef52e2615581b4970f08a40da4b85a0ea07ba172c5eb0bce0b94277866e97070ba455e4b818bba1faa5bec0130dcd2dee27f83e096ef08a40f74b73838606925b8c6e704461d840f74b6f876642d423b4b6d8202003c5b4c0df0e461b925b2c6e70eea0a2a5b1c6eb16ab1eb41ef4b53801e1baa5a4c16d012915ae180856a96870a640e881a696830a2c0638476967311a4059456b860e0e3a19ec56b067a056a35ec6bd0c412cde0e781bc83430a440d04b31801e1b9a596c0a100c52cae14f81c096530f8c58ec4af163710148a34b198a220efc1e08405095e0f8c88387da961f088c0f74b0d8386013a354c6370d521a5a584c0a1001a1b8c382806294bf0bd4572492f85ea208e14681f1103b0a44407c1ff035120161c885cf22751f761c887dc8ff31d441d947f1961e1b7a3f1c51105ea0f8c14787770f591f7600e81248fb7144423d47d788220ed21b2c18b06c905360c5814c8f1f1b3c3c747d5872a297a0abc6d502ad1f4e0c588228f9f24bc897447f8d9e11fa3e6c6d3232919a636886688297062c0a541498316052235dc6cd0d751a7e367869e8153063c05440a5831e0292317c6d30c5d04260c68108820b06340824107831a041a352c6cf0d491a76367869c8d471b3c351479f8fb61f323bec7db0f3d1d0e3ed87428dd71df437547778efa1dda39bc77d0e6d1c9e3be87268e0f1df438347018efa1c0239ac7cf0e691c963e787248e3f1f3c38f47698fe21da23e1c8050f851f2e40e87ca8f5f20743d747338fc61cca38ec7e30e391c163fc87048dfb203c37e45a38fba168a3e8c7d70b451e1e3ea85a28f0b1f4c2d1473f8fa2168a1b7c78706dd1b763c2836e80031b7400046eb8dd6000236fc6df0001059e0c4816682d306240b440a7831e029a0b5c18902d5115e22b873880e301c439f47158daa1c52272c6d709c909ae0c7826a91db1b4c4764b0388ca44c257ec01d21e502d60cb80b4815f065c05740b3832e02ca058c197016105560c9815482a7064c0a943e987260fa20c2c191030906060c88180891f0e54247448d872a1232245c39509150f061c883c0877b0e441de43bf87220efa248c3950921124e1ca849282230654088410b832a042a086c19502190f9e1c983e687d70e4c1f546c98daa1b22337c6d90cdd05fe0c8817e830706440c146c78daa1b1a362c6d50d891b0e36a86c28d831b5436046b18dae1ac257cc55f227d2bd619c91248f070dbc3c18753900a1d4a572c28f0ee607c23c4c36f0b4644ac3c4477f8efe0dba3c5c36f0f161e22570c28f03e61dce887877295bb05b404b4ad18b9e10e48a34ac3815601ea53dd10708f5111e25a850f21911106118822d1f8d096e22385a90881095612a837504b5284e11181fc930318e42e348139026323a4bec29f051d1fbe22d85a30fae1fc43f788ec92070e5446ec63b0b8d1eae33f91030f55235e10a81fa8dcb1b9400048b784462972414c00b0011204e1558cce8ff702840474751a0fa1dba3a4c51308f11cc601a85c68e1b1f3c3864659897a0ed2168c03505a116ae289847a82b31d441f1877d0f590106526808511d100d62e690970082172c01a404182b2170c36b86d507020de4348868f0a6a0c2a01ac0350b9222dc2d585bd010211141c5837904a205642e283870cb20fb402087fa8cb30e041bc830d006a172445b85ab0b7a0204222838b04a21b6436a898115962b4456a8659006a22dc39881b50e92203c3ad881319de105c688481390520e041bc83111026237417d841718bd20a66508417195d204e45b838b06f2020412886db0daa2b3c56a860503e632ba371c6e300011fee15c87fa87db14cc1f647fb95861b6436a8ae50cb22b823cac795101e1dbc85f47bb8fc61fea3d3c7e3102505662e581588d97260436541598b9a00d404085b90b560e2c1c38379099a0ae42e4825902b222dc3874159806a02041bc838b0b9209642d58387057216e426687a71052235c0ac87bb04621c3a3d3c03501020de41c585c904b207f418487a722be1cc246bc08106f20e2c12c85ab0b7a11142dc84cd1052056420b897c8f4f170c36b86d50d1e0c2427f915f0f4e31fa398cc7f082e323a020c7310082339a45bc8b7045208c465748b7a33a31da3ddcc7f096a322a3d3d0cb19151cee1da907d0eb51cc6209841719bd01062088cf4806b17342e580348077) (ReplayFast.packedGroup 6 0xd28fcc08f21f61e5c1d851f789da13428f7d1ef23ee104c20b9026a3ef40cc208902aa3eb118c05a51f3833a06f28f8c2df0345479611981f523c947be7558ea5081e3a9a8f6c5cd03aa0b6c0df51e583aa07e40fd91c9034608fc16a91e48daf083c36b51eb842217f28f4c01b03ca41d610881a48daf07e40fd90750dad46d61ab91b4a24f163c89351e79e7602dc7bf51dd87d243e41df91470e23160438851d1842217fa36bc01d041e1b5c8e891dd03514796195838e9857143c61551df83f607e40d281a923ae0cac8ef51dd865647728f1c5cf0c4947860fd81f923bf0d448eec275071d476e2b4815aa3b315940ad51d783520b740d251d5803607840d251d3803607840d351d1841e007436b82dd0351473e39b87aca39b006c0e991cb834a0ccc0d351c983aa17340df420d841a07ea8e3c5d3038147160808032a38714c462151c183fa0cb40fc471189da1c428dfc4030bf946f62ad8402a283085446b807d065e04ac8a0427b8ba607f40de81f9069e0b5c13d458d86b203cc2c68184a3770d642c8825b088606142e9845f01e60f0213dc27b065a0e3a8dcc5150cfd46de0ea85cd0bd946d61a781fca3672e6c8d8c197032a006c0e98048a35f065c0c891ad84820252864c4b7219146a61868132a34f17ec2fe83370ace1ac28d2c5d3077d1c9e393879ca34313ac8ccc5890b8145ee1a98587025e06028bac2a9233145c605a827703f1038e27580e2a2d7172489d516993c21e2c15281c8a2cf162c893c35b0d8943a627e82e70221439e14180b4a14313b427d80f8821b13f408647298e52041284bc53107d541d60fc835103f5344631885c91a1e0d7c3104d0f8b9218c43124d038ab615842484cd788021c8631885fc81231c243908091163a038201ac035214131fe01a8c7e829f00d40a74529806a14a22b5c0350ad51c4601a87108b8300d42e0438f806a0e3a18ac2f705f63b6a189c31306e20c52667c335053932ce10581f8995f13fc637c40521f1309685b84789027204c5394be3822e27ba5efcc7b051d20ae415859a933330cc4c6c72301b924a64cc80d51251247e4c680d7123d2bb614e81a895cf02ec29a8134946f262451b811914652b56042808306f12b3e055804a95970c240fd497d844625f2561c22315c1286e17d81f2939312f4158806c91b70f141d84813969e045450c479f85ee2b823b1c4c909251d1600c8ac28e63076c129470f8a2211e2386d0b308f11bde29983ea8db71c3404846d988221b8236bc20f003a069236ac3290cbf016489342d180360b422dec6f70b4516e635a865e85a3074c0d24035806a1b6c36c85bd0b7217a42f39175212e45a4168438b838641d21bccbdf07bd0b4616880350db61b541c5837904a6094421c86208d971d8c0f945b3857606fa28cc23103610b468bd839105a21cc2251d08507c1121e01c80b4870f17743c240678266019c04a4381861207f2168c9c90db61b5c2fd85f922f61b542dc85b307020de48d083db07fa2b3c84b82d10ce218ec251838707ca10b434a90e70616044c0ad848715da2ba44e18ae711b6152c8b385710f3e1462243cd03092e30921c3c2d1212e2b3c8d089c910260e1c34690f8870f1d1429b8387090e2b2a1c3ccb319ae0bd463742d1a12e2b3c36b86db234227242fd917b05a2066c1c344878db61b5450d8ad4870f0e4401a863d070e0f042438008870f45a41bc8391070e0ae436583b70e1d1b2e1c08379061a0fb43654acf8dae1b6c2fc91a107fa204c2fd917b05a22f8c1089169159d2f8e01a842d013245c41df4acf87160e1c1c0837921d22f8c88a4a1b8c0a2b3a4e4c6d70db617ec8bd8a1b1391204e36d86d70bf607fc8bd839122d600d44098ccf1a1e425c89d8caf22e63442409d16b006a0a7c0e08812a3431b6c36b85fb0bf216f42d9919d8442100a8cdc50f14f5466657781b2a32b103c3705193801a1baa5f1c22d04562f8a380c7010f39463e00686e690572cd4415518783a606f28bfc3fd07d145ee01a86db0db216f42dc91798bce17a48bac1e507b145ce17b8ae4a2d700d436d86d50c45459e138845b0fe618ba3e8c18f0fa21e1c37980ef014e0d9c08451658b5e169c27b84f12279458e2ac853ea2c3095412b8275037d457e1ae8182808f011c1718110a2bb02e424751538c7614d405d849095a72b4c1d8514d813a025c8a2c277016944fe04f80629657088c5955139881e0f7a89bc22b175d44c60ea8cef037e069c16a8357057544be0d281a703fe0a4462d4baf85ea2eba895c4b916d944a638387aca24b03f407a912189e2044288bc2e9221d2dc65b88ceea21f1ba40f8510d827e019438286e2a207021c05350f784524272879c495091d43b61ca85c6a1d714d405d8c42a1bf0ab41474b7383fe2dca407c80f03e143761ca914ca1af1b94399811ea197060404e50a1866609cc1c7509f8522423284cc5cf077d2f365e68bc9071d319e6338c65071d425667d81ee8343070c0d0508d85560a2a83fc6e903dd41ee26680f68ee7069c0d2829103fe0a2c3b981ee99c712f467150758522069a68ac7bb0e9933be2e68cee9a1744a43344cfb83fe069267cc4b5076533d623083be99df07540de4ce7a2421aea671c2b116d9337e0f18cdb8532069a665c4b91941330e3b08775125d32fe1e284af0781)) (q (ReplayFast.packedGroup 6 0x15433a8191032604dc638877f85ee315a33ac8710b8d01560c88193026e015462b4673872643321b2c6b50cc901560c88193026e31c413582f700aa0d940f8875d180a004c371436585ee06440c98137177608841b244e587fa0faa1b2cbbb032e06440c98ab9136a28cc03e857f069a152c1f783fd18c2421c56a845106c901560c88193026e31c417b826b03fe01544798bba80ab06440c981370cee09a40ff84e51722061c0ca80530406015402b892113e2211c4c7857f069a19cc4f785c711ea318433a891b0c96272c0d482cb00361dfc5ce918b014205a233bc1ff032e064c03e8bbb00b6015c4f144e58322064c09b838506fe0e241bb85c30c72315c63382f70a1e318427283eb0ceb0ddc1bf83850712319c2dd81930b6a0ff45dd8057094a301424b89e489cb0ddc0c88193026e079c2dd85ad032e065487c9173053e0ab41558c29189a03ec0e084cd148210ac8b0426b8322064c09b8c7109ca315c0cb8191032604dc0ca82f7112a22a413588e289cb0dfc0c88193026e31c40cb86750cee06542728c5705ee2254454882b11dd19d60c88193026e31c40cb837f032a22c445088f1122a19d448988e509ca20ac48548e5832a065c45081931162064409b826b11c9246e2458491000602e40d28c290e8e315c0e19175189923d62df85b507b6100a479c193032e007403b467791e619dc33988f491e723cc33c891aa4d3079402452678b7616fc4d481b787b206da932c1e503494986111809494e3104c11683789057030c602426b818230120b2c72f22ee49820b1c82b0d7505860b0845b04e21e241b78143028e13848cb826b02be04120b0c27102ca058c0b0836f09c2465c538526390e2064452a8193069a0d1c3d88b0b0b7616b41bb925118c54986084813f015129660c8819314b2045c4f64a5b8322064c52d49318322064c0ca8921022e24c2538c26b027e041250bca17022a29c2539c1150aae29ca49dc1910326065449d81151255497e0c881930cf219d44094be38322064c3398a5b97c6296a92ec2f90a2a04b435a87aaa4b7483c2e046a98ab61aa292cc5c50011017e0c5818f00bd495e16f925589ee0442929c22d0c214946362916b0d91493e26d85750b4531ae0588c6b016501d603a91daa49b09f405a524b849207f28abd1570e224262924c3c108be451a36dc6db03e5491e1f5845d21f1491631b86a70d2d490e1ca8980a483104c3035155800645522c9c5930d8948fe00d800887db0e4c1f651a1848a08d41c74d0388ba18ec681863b18864684248523d892e11e287ac01900111dee23c90f50cf9187631b86a70d2e1a442e3835f0c3a1c5217ec34305fa1dec0b4523b83aa17aa91cc00300f148de1298094a46b007403c523383aa06fa918c38503220ddc0ca8cb6a45f06440ca829f055203ec5ed522d897242a2915c4b7055242a28a0c21103f130060cb8191012d2f260cb8191049210cc04d4b01832e0644520c42d012d27ce5fa853317b927561e2804a939b0e141bf838906ee2f342998bba935331741e38b9c93230f1c0db40eb8322065405c80ea9283327c1e38ba0918b0e141bf838906ee125c5e641b7803a06da455c1970b6a0ff48a047478b7616b42e984d4836f065c0c88193115606dc45f899112da28945da80c1033a29020dbc747128206da3a3c8c50e8e06de0db89a8918b23148d88b92918b2ed4455800b036e231463d8bc101820a224b6c197032a070c01380511725248e2028096915706540c98923032224cc4a088c5129e2f0445584ff00060e141bb82bb01ee12bc8548bc909922f0c1d98c010f312506001819103260ba408a8133177523163a380030b7616b40cb8191032a0a7c07a8bb91282070c02881bf1726174c26a8bc3097a2314013896a9283000c0ca8191053e03d45dc894103aa1d1a4a0c191032a289406a8940915706540c889330006064c09a896d022e2eea3a3c747032e06540288b93177a22ac4e6838506ee0ae24e6c197032a2a0c4a7802711cd22ae0018191032a22aa3a3cbbd000606440ca8bb50e8e22ae14f80f505622ee23a3c1c3032e06440ca88ab112e24cc3a38223010626f604a8bb28e8f002c3a389a980362e4a3a3c0330e8e06ba455c1c3000616ec0c885b5032a030c060801b033a2e4c5808101094a2ee407b84af099201b45e141b7800616ec0cb8191032616d40ca88ab1246009c4d489bd0446275414f81b7177a06740d78bb5139a1d3c08080c70f362ee44f980f7094a12bc26483b3178527560ca8193124606444c8800301ea275406a8bb8937b064c0c88991032e22ac04a89bd01062eca914c6fd0dbd489e16c81bea44b0b7416a81bea447007411081a893930f1c4e4522182da2af405b921f8266157c0ad521d87aa0efa90dc5e90bd613e417086410cdd231646280d5113d48662088b04a42f0b540d3519f809e0124276846d0b8111861c883930c2e118421e44d7a33e029a269c4d70b4e134a90ac57d0af621541b08886a427020c1a5816aa42311542a6878682fb05f41a98183098e161c249520f89e613ac1e0520d8b4a16c4221421d843e08641c74217842e08741c7520b866e1392904c42d07d1481e3538690a40b17342f5520388660fa2900c4b708ed47fe00e83fd044201ea8fec1d30036173467781a705a247ee0df835705aa) (q (ReplayFast.packedGroup 6 0x65c0c88115118e064c44a924502961ec41a28295028e1b442f885f314d228dc03e805904d22f5436e82fb0ed2081214ac6d104e2116c48c4145814602a445086d1112a491402a81970322061c0c9819513d222c4495899b09d20b4c0a587b10afe051418c831d062e26dc50c89d10bee192c4ff8a091a1648420a2c2950322064c054899b00aa2254922814b0f6215fc4f48343014622840ca892b05a613a40cb88b10da2061c176826904e205144db8147102617d434f89ff0bba11542a9878485db1b440c386f0852b06440c98055112a4914054814b0f6227a44cd8343014622840ca892b05a613a4368818705da497c37881458326065c45889e900aa09a413889b70be6051a054c895248a01542d6819103260ddc05481450cf2246a0a2c055015204640c881950326046c48e80a3133e0b4c27486d1032e229444a92450b5a061c1bb8145132611542a38669100e202459a87d911da15c44ce87b10c621b1a0a2c191032a064c48e899f05a613a43348193032e06444528801100e177459a8327134217c4476899c8153028c02a8197032624c452c84e905a602a44548145052a278c3348801100e177459a88ed13d617c452d83278a921a7214ac1910326263c2b98197115224c416984e90da2061c22a854722f905160c881930152263c2b981971152015449880a314b20b4c27486d1030e141c0a289e308aa45f20a2c0550a0e06440c980a9131e15cc0cb88a91262028c52c84e90da2061c0a28801101217743ec845b13d617c42fa8a5b064e1a920a2c0551262028c52c82d309d219a2054c0551262028c52c82d309d21b440cb8191030e045c2a588bd0152296c0a285150a1a0a5452885f10fde295a14ac45500b21e143d783f6828b06440cb88bd112a491402a81930cd2201c59a88ed14ae17c42f9807d14a228dc02d8bd48153015449880a314b20b4c274878e8147225492280550322064c054814512620a5408b814b0f62028c5f185e514a6030c61345e58322192451f80c1184d028e0c8819300aa49140a28295022e052c3d885710d9a065c45e854b1262061c322864714a628fc27180c30596028a14ac055028a24c492281970322061c0c988a9131e052c2b987b10d9a0a54322864713ca272c2a284e30596031c051cc270a2a144c60c849d09ca1f243e08bb50e5e1e140518108852b06440c9898f069a15cc0cb88a91262065452d8be30a921a7440c8821104e2cd435d860311da27ac2f085df122a269a0a2d24500aa065c0c88193032a046408d88a5123a052c3d886790ae20d140a289a1063a1a7c40c8821104e2cd435d860311da26742f085df122a261a0a2c191032a064c48e86450c8e265c4c580c7184d02a644a924500aa16b40cb819103260ddc054893b028a051c36986c50f620d1448988b104e223b414a87f50fd6177447e831d062e179450c49138da6015449d81970322061c08a831b118e09c447687f50fd61e2c2ee82cb148a191c4098a730d4923f60c381930d3e1e2c50c82cb0bcb191c4e842958322064c02a924502961ec44cd83431276061c176925f05f219143238a0913a20b2c0638ad70ef20a520a2c0a9112a49140a241478322064c50a811514dd05160c8819300aa16b41bb86c50f6224ec0cb81950c6217842ef8051028a244c013802d11f905160c88193135e045451640a9912a491402a81910326052c3d880a9136a2d2a054c19114aa064c02a8895248a052c3d8857f0d9a498c0cb88f1032a25944f4818704e2116c47687f30fea13840a28a8d0bca2cec01484e70152051c3ec4145804e0b3c05481450f1526d60cb88f1032a259431885e10bbe2a3448ac051004e244e5d886b51755228602a88a116991cae1368027059e1b7439581cc902701540c881931025225644a8d1306fe16d435880550b5a06440c9837719a60be448986030c6224545f1891b8d8a1ec248ac197032627a44788b4f16960ca42ab86a504e2116c5c0859a9227344c02a85ad0322064c1bb86c71a1a1ad43d848f58a224562471c40f0831225602a8cd3070a16ec337837711c6170c47a86310bd2075444a48f5870a16ec33788e30b8616b41bf83770d921a5447a81d50bd217cc485c29d034523d66698055070a0ddc44ac2b919220aac44a82f511a632c2471c5ad06ee238a0fbc21103ed238e34c88e30d9123be85188e58e320002471c5bb0b7e43342e48631072245e2450c1910326285a44ac0550322064c5858a47022e274a438c191032a000c07b482b8c62433413586810bf101560c88193026e01549228c6c8eff0fc41f047418c62188202ac191032604dc02a88d318a119d60cb819114d6241c0418ade8c471b14135c631231101560a580550322064c09b8c6c82d310cc87c414b8b5a0ddc362405584d606440c9813718e2065402a81690b86315c17b8a5512ca2d440a5834d0afe1ad45a58c6908b619dc31187e90446462c0b380d515c105a60c88193026e31c40f3826b00aa19d43bf81688e7b0e241bb82510ba2095a33bc2710b3505a60c88a5516a215fc1a6814b169609c422d867702d21d0459a862e8cef064452a838906ee02040428083167e2b3430f82568297064c4f48677156e17cc2fa8b4f167a155c1948059029519de0c989e9032204dc33b832500ae17c45a7855702971a9439e814a8ceb) (ReplayFast.packedGroup 6 0x302c40952a19ec202dc7d2528f84561b9c3a78761251d29465288ed0a53f10ac4099147253b16b42dd84d0a4e71edc93987bca537418421c8ebaa5330a440675297900a40da94ac1b325270e2c145529184564a3e0f78b7303614a360018ee3183a47ea7dcc2fb1f714a060f283d525022682945c51507c14a267de80b71ee94a1e59887610eea208a942cfcb195247ea632cc6523f63e12941cba923f63612940c10d0bd947368e6918703a60b440df81a704e60d5c912838ea4ff0bdc7c551fb99de07540d391fb0349425667781d50446425293ec2b1036549ee8498761125d49e664386e50eba424c49752778d1e49d61aa86c8a3c73e4c05b8f4e9d031b5c107899e9cdf3a0405b8e6ea35f10e412791e284f70a6c0d44241a35e090413d52738eba1ddc49752718d360a44329526f8eba321a83bc2f5055241da936c2a915e5068637381a09f731ba48364f719ee202dc05c8fb89ee33cd405d8f70a4d73f2c05c8f38a4c71ba4872525f81723b42927c2e9051d48761548b64851313fc09041a18eea1d843a7800305ea29a414481ff034206ca046c3ef000601ec03f809f027a02341ee811ea43710dc21285c0959b2b341474b0f83fe2c3a90bc5110f7a1eb459487daa42b1444908c3e323fb441c91e51998a6e0faa8c8c74f03652ade3738ab6a31308b483f51858e66048a8bec1f905d21bba8bcd0b70ff945c617a906ca2d310b458091dca2c30aa459d515785524292388d0f90e220fa2899c2f920214466115909c8e230f948d287110a8544461568364a1cf3d7c05c903aa1a7104430350b59eb202dc7ce4b91972202ec05c8f30a15b3d2405b8f8ca1071044841508787de1d12772cec701723bfa771cec501723bc2770cec7016e3b6257ccaf91d893b3e77880bb1dad3b0e17b81f29baf036c0914d0d9e3602ec76f4b819a1a2e0405c8ec29a1b044c05d8b809a171f0c24e4d039dbe02dc76645a393c2168a63fc6eb08222d5262fc7ad22711d8e86787770ec52f8e05b8f84976f3dcc05b8fba97233d6c05b8f9e97033b3c05b8ee0911310144444b4f817638b25a6cf5f016e3e8a5a5c9eb216a48023b6c7190ed92ae637382f515712cfe0a9832f06730ce40fd4b3d802a005c6f54b3b8e9e1dd43b14b39892e3c0a596c4971bd12bfe27f83ea95f302dc76b4adf9bae02dc6ec4ad5839627843fa4acf8e120232566c1230e6a1dd22c9c4f309ee164a36dc417045a057c36d4ac38a6e43e255cc76103e12ade3b08b76951b2edc3b74a7389fe42e2537c0ab00ed29ae76480b71db529a617a81f094b706fc0de8a59853e2b0a52bc4ff2151295605b8ee494a72c1465791588f831e743de87c080db0aac0364a51816e3b8a522cfa1016e3d72520d07d19f128fe0e18048946f0f1c1d84a33855a4612516c777102d286625b87f0942f144433b4a158b4a16c421e4a13845641fa504c4971e2d27fe1e2862b232127be25b90d3240106061ae818088eb1bac3de847493d712dc1d949e3896a0ed24e8c4eb094926de1c791330b76133a4dac58322c526be26483c0934f01dc59c807e9343000c1ea804e933f064c0cb807692770cd4199893b06fa0cd419980b300ed266e27584ac93170ccc19581fa930f429c23b496595f201fa2d9c3750706075c2d9493b80fe11a403b4931869e0e3a495c429098a0f0a48dc3c7076524560ed81be829f22f40a74913861644441a891c691fb1a2419886b091e343e49239198918f16942d384ac917b16c42db84ac9163161c0bf48ab897e0f4c27448a98a220bd485c48a18a220f8244ac477215a037a409c42b21f2455c1f448098d6a1982403c2fb20d920061e984c307811fbe2ac856107d51f4e260848e8f830ed4657847a8f63088c0d847af880a15023c7c531212e340c87c476987aa0f02255c511212112a625585af09511d8e147872f836a1cae1748a128deb14f402a46f185f2144c85c46dd8a621392363c7bd0e911a7e25b8be68d0722ac27246778f7211e2334c2c322d1192e36987ee8c8b063c39545f38b86486a2f8c5cb18fd0c86226924e829b0ca40a642ed8b920c82132c27105d9051e132814685af0b5c90b45e5801a2cb22cdd24d22e109ee13d91c68b27006456745738d9e1f4a2a5c5752429152605c876281c7160407145478b9e317a23fc55708fd01d619c80748a87174c8a344618b1e11822a0c5cb243914361b0859289d3174c1e043f7a36247f21a6c4ef18c50d0e23790e6821b0b9c086404789f6011a038c56500e10c9e27f84af09250c961c89118864318c42f443198536068a176c45b014a1bd433b42cb8a8616942a04295897a0eca134c55d0d6108161398250830f0cc434386b082cb06341658ad682c3007411081a4828f18242cd41458d06052a054c02908b205942d140a38aae1a9202ac895015205140a38055064a0c841948ab715fe2d3c32585f7168a0e8459e4055815206440a38a550326015444a924502961ec41a680a3114206544b282d309d2065c47886d1030e058455b82690de105860548147030e01540c88a55032e23c40a2819512ca028c45086d105a6064c44a924502961ec41a684e902c22d2c2bf85f30bea204c59e85570d4a11541c34147828a028c05488a100aa24ec27482d3028e1e3c409414780aa02a40c380a31142051418d893b05a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2cba4d0c2cb076e42ac23d89a122d206ac597d1df04220ddc1c4825903f126861db89a1162b02dc00391df04222bb41bb837f03f644ec18749a1a2621db661691de88f7204c215837706fe16b42dd914721f2084426881fb016e1a3418743dd855642921dbc2cb1342034c3b6929f25fa000c25c929922f211ec1cd84ff261e43e4214800322f212e406981ab057a0aa40038b3907ba3c0489d86b50d822c541db8b2ea61f000c8bc83a7257f0aa48b492bf15de2e1a95fcaf31cbd1db616592fd0ed94ace25c8be69e3f005c375476d934212e415680d30596001c89880e7253e352c77980110dd61ffc1b2876c93430b2c78f89a10556000c95990cf257d42c685881a693433c7c15582cb000e26848b4930f2546396478182312276427417c8f04a61f2ebc89b82230452397c2158d0e9e3f0b2c78f92fd802e1bac959c497002e1ef43c8923d08ee13fc25783eb07820fbc1e283a89e3f45a40788ee915f24acc77980e7256d02460af809087bb001c0018f0522f244ec59c42cb8b960b2c1ee8f1f002e4b1e15492c180061b94849929322e945e625c929908ed3c7e16583dd22f2190c00184b9253211dc1d380071dfa3c7c89d8f2105ee4bcc93190d51e3a4b1c94dc2231a1d45e61ee82cb0c860aa4003800309724a6423d847722f2143c59c913b1e094a6615492c0a2f3001c990898301ce356c5a2d13b1ab1244e287836522f211ea1eec2cb1226001c1ee8c830972477c7e48eef092e11dc7f687bd22761ddc7f78b1785ee437a3f1c10101bd0f763f1849712260b2c06982bd055a12e41ee8477080a1ef43bb828b0522488c58b929907e2039c68f47e392264c8a3b6cef522763bda165c5cb0596190e003800323be08443218aec8597172c3b687e3092e244c00382cb168a4a6c80b913b2032430e17c90c30e914a6e24b8c53175e44dc9908775045242dc23b8749095e451c3b4929b1b6620146da52c596a61b1a5a2c0e7168a02dc9908d74968b039c9908d6493d3088c21c8d0e8597125c0038f3f1f9242a47f680b705ea200489d8fef05960c4c97e8513168a04fc252856513d11db62e587e3092e005c50b876c9647178c300476d8fc6244c940876d016e039c59193211add2c8e0038003101e4c84987476d85560af41ee8405092e005c0019321162e0fbc1f88b230442488c03f8291027a42343b680d09647039c68d4b17892e005c1ef87a30f521e3485992c507510f7624b8017077e451c1e284af09da134423b85a50b021ecc252878d162e2c8c1ee83a8a503001c0019281016e3df47c4913b101e3e2a940c00700063ce47a2913b101e3d1a8dfc2e9248942a67c180b71e7d1f8e48987e30b9642a460c91dea153244c3f1800321522c6410891bf0bc60692854c007000629548ef82110c87171c2da85bf0352267c20186430bfd1f8e2e587e31dde039c9908d528fc7172c940932505564c843f180e71a991f8e28882f50fc62c7485453258b964c8e0038ef501ce44ec6a58ef700224bd298ec0070c624c72940caf913434c846a380e7a5021da40f280e713414c86155800300224c7e373874f0eea4a5298ec43915a2344431084cb24a146fe00191df042246fa987cd7b227635e2489c003261e244a98dc6430bf5244e2e99131016e000c8fd85b506fe16b429d891300a944c60019130a63314ec02a53178006425298ac1d503494c4e1bb837f061e07ea8dfc5b50b7e267c8df5311800e4abc2e34aed80062bb2987c1d520e94a1e00182f7250d4c362578be6a6172e7c8ef8d7c901f125c28782f7247a42e43db82910eba203a984c22119ad2bb68ef821106fe0e1457653078522488c71252af800618c49574af3855208ac5795299892e005c0018101260e30cc0e1871d2532069a983cc33000242cc37d8477197e4712982c55d0bf14c0e00886e6a603057c0914c218a22308445052ff9906477a97ecfef1c224aa69549222a5f70aa45ef52f9845a07ca97bc41f08524b742e052f58a1e2ca63758b28980f301c8ef4b29a2b21eb459452f385524462978c4af22b14bbe0e18160a5db0bdc5ef52eb85960c4c02a91faa5d3182c33f511985ee44620a6c7490ef61edc367814d22360482973c2210e89477e001821123bd498e17b9262a5cb143c971c7b924794b8611582f70ead484628792108deb0ddc2da837f061e1bd296fc21103514b761fd852307d504de1bb85b506fe064c0c885ad18520c3429c8136a5b714447f752d98d3617ea96bc4f509494b5617d90e4a5a71ddc8464be397c63d02968cf43016e3e1a967cf2701763b9a92fceff01763b62791d25f1e453c9679386371e49395681186372041394e72980b71ca94b3633c86649da702dc6024a5594aa3b4a965c0b71dcd4b261e9866b0bcd4b1e78e84391cb946160af91850dc94b1665f8476a5871b9c59d52c18f6a1ef483892bf8eee4a5295ec0150dcd4aee85b8b3aa57308b450d52b79dd60bd472b8d4b00224ac293cc01124f14ad63ae81ff14d14ace6038812a4f3000c93c40f1800647ec67781d506ee0e2458081bf04ae10ac078929ea56308b43ab52af83aa17cc0d34d49a3f633bc1bb838904ad351e6a380b71a914ab679c80b71ef94aae7a680b71f214aa614886f0a4f71b94373927aa54f12e44c390dea39b46c48e652a59f2a02dc7a852a39e02) (ReplayFast.packedGroup 6 0x3ba2954ccfb0a260be485d5293802e4b8a944caed05f2144c7818497247a1bc43db911b218e4c1a943cc2323bd33ee07192891e0e4aa40719289000633ec2e88c1523f533ee0719293250e4a240018efb1dda0aac9908ae51aa2079467d52a981c64a2478380e325264a240018c151df63c5489b8eed24e317348fd47a7a1261e9c938828ca52f17348985271a4e219f2949d289251b038c3bd522d855a48b2944d2830a2648f43db911b01c64a1c863849702863ff49548e1ca50f0be417d8ffca507044c891d1df04224c4a772cc5d23bd28661cd8a188ef730548ef46a5896a2f9a0a1c5130e920bec3db877b22361d748638121143607c40a1814104be1a9489182069cdf31f48ef4d4983ca0582597c5130a22412a071c4710b96038a321c6a70bf111ee1f88c2081c7038c59780d3000e171c23d8642965f038c5978113162a02f268ac497142d2cbe00380e30b8e0b2c68a90b5162a11ee23d9131165d345607183db0c852b1660891de9227084c17f81fa8c03191c300425187de17fa078c51107c5038e2e580f10596000c071825112263ffc80191691d2e40146a492cb1f8a401c11882b109722f4c68a836492cb13941fe822112ca488a489c25101c603c4165891315892b261f783a8958b034c00380031e1a3c2478791692276396c6a48f11057a08b4775825509721ad41588ac9158a39a62c586c09ac32d4c3de42518596038c07882511227005c44ac4972565094606980071e1a3c3c89d8f11226212e477582b11225038e16580e301e2034c988929f1faa12e415880e71b3a3c2424b81011129038e07882cb04a2038a4a9c6b304d5038e00385c701a63be424b9005255e039c96586311f8a363480382bd2592040428784b90562042c4aa895301c6255a128c0f10596001c1288017092e151c31886eb0dce2f9c3de87ad0ec212bc91e9147078213fc287840507a60f7c1f783f10bfa07fc0f781f104460ba4135882b00aa26e49848e328d8f143c91e42519e1e4b2c788850f097229ec1d083a517cd03c62e582cb04a235847728e69092e03c480280e725963634962900681e309446b082cb1dca005c24b8e690d8e03c494191691cde000c9474e6f9fb63a24965822d1cde3f72941c003251e3f52078c2cb01e2000c66091fa8d8f0b2c81f92cb0dd61b1c8204e69859609446b08ee5002e000c85690b5148a45a46a491e723c639ec05b8e68a3c7000c55b86e703fe1d3c0d281c30a313b9677c8f090b963c345358c11000645a478780e723f64b2c95b8f11045639be2898e6e9ac3172c1658ee5092e005c50b80e7169a4b2c950850f247a1ef45a98d61016e35c2772c25105963be478685cb059629ac6088511000647ec775822b1e1e4b2c7888e6f85f62c6635a86ca84a33b9424b85cf05962c640d58e6f23c60944073928284a3173c409842b22d20ddc1c482511a1d4a0e81a8d9d258a4a5a8f1c5cf216a4a7c40980b718ad39be1658ee5092e005c50b85cf000e2d3431892cb1cde10148a38d110c423c962c5925096330b2c58c8f2518f2204c7ea4b199dca173c165917d022602f424b85cf22fa485458c8c21080a0fc48a384ed09963c9463c8e0d0a8e4c242e04f25800e3c928bec0070b8e4abc8f34ee585963be47728eeb059629ac08985cf1e1e4b2c78880e705f602f498e8e5b1a9e49bc8724f2383fe443a772c2cb0b9e3b940788f089dcb0b2c53581130b9e000c1ed8f0f25964baa737d21524224a82340d17d03f50b2e16586811dca2f8e00b92c2945b28b433f42cb8d020b2c5f185d31e452f8e5f180d30d020b2c8988f2297c70b2c3408f230ba64cba340cbe30d020ab4772801725811a062e5868098cb1a9c96b468197c60b2c34082ab23c64074965901f05f242fc3b7877520e24af40d992ef1c4127a663d90be8d03172c5f18ee5002e0b2c34082ab13d22ede63d8c5293d32edc7b892cb22324a22340cbe3000e151c15590cd0c6227a408982f5175e02f45728223100207fc1358d0f0bf617f42c786810ace052c2e049e99dca005c1658aef170e06d44f48e6e97c72f8c2e582cb1f963b9400180e725064a1c7fa92cb1fe52f8e5f180d30ba644c25f1cbe318ca0b2c7e580031dca4a1600b927a98cb2f8c16585d300064a140ea82f514b52f8e165800317c6174c63280b722613c9695790cc8d131a242ff4ee58b960b2c7928ee4965f2cbc3214f25983a477a791cc8923bd3b967918ee5055a3b9416580e71e4a355293cd22302c2426e14881c321353c960018011260645d43ba92929e473b9406982cb00063c8c0739131250a49e46c24f23a2623b3a772c2cb0b964a34791932f1dc93c8e5c08007226e314c5d78f230eea088c11490cd210a343c7928405087210ac0968eb6a65f477c58a8c3ca65b0ba485f52c385564b0a995c7b90e914ca61b086c8a64f0bd497d4c2587423092539c9a10b1e1a3a30ec6a70c3a0ba496b829114e6268230ec0070c3a07f296bc6530c9e1fbc96b532589720ab437291590e46424c070811b21bd4c8e00a86eaa61f125c3a492fd9e3e1ef232ac6af0ca946be31891aea597001c89d5299a5963b52165c5cb05952cbe8ef8b01165d49de64691de95ff2bfc91e50a595de429288ed11d218d2686353927724890ede353865285970b2c1db90ab22d211ec4d080d32262)) (q (ReplayFast.packedGroup 6 0x1d943b58827232e1aec08382d30cc1274e3b181370342125c0718471201e274c35386370eea4b5c38f90b7052248f485184ff09ca38723b1c1a1092e038c0018e810ec61c7c96f829121462f0c8ef49d388e23f1c8468291201e23d631b8c6491c713fc91e477b8532474a3b1ce6f05562cea1ced21522d6103c93b41a18ef604dc0038003096a06841ce87630fb649cc8bc8f028ec706844e98762873b06843bd89d30ec6238c09b839d15d91d8e7778003183249c21cec007227645ac2e68ef283431dec4e9800305561d8c4c3839d1dfa0e9c0d0439d896a1f6c47a87b5073a29023b1c2ab0ef6296c3b1879d073633e24e9c9d30ef612d45fd8003161a49cc23b83a721592c360018ee9181649c24e9c77b096a2fec09b80030556274c4c384951e06050e31b86a70285294e8468b0d217d274e25a89d318a6294c1ce8a410edd2fee3bd8bfb03ce04dc003928722f3301c858c5cd227542b625a8a5297f712d45fd4ee18baa193a5fdc2ab0ec61f023bdc0e3026e1dec77680071433000c32b477b81c64a3477d82f5026e314c3b8875d20da3c54003916b1e2d0ede31b83b68b7316e44ff80e30ef612e4783849717cd1dee09b80e31432125c9638bfb0b9a000c965877a97f73f9425c82ad254e18dc353847705d21ed434887f717f52866069813701c6000c25c82ad1e2e1a9c31b92971431351e1088aca94e71a9c31b90cd14e528660a18eed092a45e24ffccfb096e28645f3469f85622e1a32bc1ab0b9a44ec3bd41438ca6193414886670516460c3314137828604dc32b8d4700061a7c93889fe9a8f31c405b8c488d3f04dc32b814301c61a7c94c8497254229460018987896a261c23b87b50f7a41c43bb8b0d211927fe7a380b71f151a7e7d780b71ed1195e09b86571e22125c00b80e30d3e40ba32bc65713fe005c24b869e93ff04dc32b80d300063b843a7877524024a5c77b47b18cc60f1433385ec8caf04dc071800319da3c6400b9271258e3f9a09bc1370022005c00a81430cae351c0f2816115bd195e09b85b98022005c00a80e3074e0e7c5a58d511a92378209bc14301c6195c24b8a51026e3d8c85890ad096a11dc3da907d20e21f7c3fb85b9148a18c42e4917d19f20ed41e284050bd618940e187b08b7312d435a85b906ca199c14f89ff2392479a4ffc22b19f206c44ff860ea163448c8ef80b718693d8e7cd80b71ead203e0c5880e961b0a4414390b0901f06340664137901e04dc17b8657092e050c7b180b7161a456e00184b508ee1ed43de907d0eee246c1468291034e07940ea8d6c9ec7195c528813705ee203c24b8b0d1cfb000c94b84b508ee1ed43de907d0eee246c146915b1ab92c3617b8987896a261c85f49158b9a2452407c13714a2195c0a180e300062c344078f62961b038c0a18a510cae04dc17b8003251202dc62e92711f02498c85f8b0d1cf94a2607182f7000630e49388f3d24c642fc7358b0d8ede1dd43ef90b7247a13fc87c84050866429c35a822b0c2504de52886570286000c9448b0d252a4aac287923d0f6a1ef483e8777026e02dc62892711efa12d448d908d22b635ba09bc143000611c409b92711e7212d448d908d1abe456e148915a961b4a245288657092e050c0019295161a02dc62892711efa12d415584770f6a41f483887f7076a06d41b284050446343c9524b0d81c6000c2388c3124e2134c79c82bd096a0aac23b8b210f6a1fbc252907d20e213dc279891b03662c346af5295a52a02dc891529594a2195c24b876da52e296c3b6528994a2050c941c0e31dca42ea7b1cf63016e3e9a928ce6b016e39f28fdcf3d016e3e02772cee5016e30e48ef50bb9f1e02dc7a550a79eca02dc7d54ed383ca3672729d0a7247903760c4818d01b932467e78c9123bd294644a865692a72bb4807477b9fca33a48fd46578286195c3bd89530006294457c85cd252e3b4c8fd4a51896a29ac17b82ab24c642ec4c191191ca613fc681816914a1254e32b84b71dc21d3c3fe925101a64a5c77582b117a60d94332822312a63c32928c6571dc21dd458b877aa13f1b34367867a8ef7195c0a1909f0ef548061549294a13f480425b8ee1213d48065628ef8a13f1ff43a780d3213e4a5c15686652222301c0da86b31e02088c135509fa2c2301c06992969dc31e6c85b89eb073648023bdcee12246477c05b8c028caf050c07186571e0e0bdc0a680d3252e4bec776465781c61dec77d414d9dba02dc76541438286053400b8011167a05840f28d5a829b195c0a1814d1e222cbe24b86a4829b05344f6c00324f5274e25a898718a5196e2198d0e8caf044c0a681e70626050c0718007000611c481782f51e32125c82b9273247a11dc27f8b2f09ca38f41f5813f07f605544f284a50b4e19ac4f686570cb627c44e9835b24a133ee1d3839f169505360a1814d25063c1424b9007000612d423b87b50f7a41f43bb891b1b3207941fb81a7213e3f4252dc4b505564aec23b414d8286044c07191232021050e67d8a5b05f6144c0a1814d0dd61ef49574a5b94b6144c089929322463be252dd2a925120be42e681d514b54a269879288829b00541d3814ca5134a24954800325062d0c0ea8cef0b9a06948e581bf06ae086460652a999f64acc9544143892e050a959c00324e64abe25a85aaa5534aa49878c07980e) (q (ReplayFast.packedGroup 6 0x1b625a806c83af08ec0eb81ba94a3091c52850bba4b6111285acff91f0e14547f550ada15a3fd47c285151fd142b685685130a1e3e0a856d2db1f1539f63f78e7ca14f1e9484dc7df158d0ce619c8132a12b3bd424b8ff289a7134c26884ed077d0a0e14180b0a11b082411981f8a0df18e42484f6385161dbc78ad07d05293b961ab8279071d1af62e784350d793afe080800f019d130e261811101e91ac631885fd0bf20cec2b186b09d03170c1f584910926158473ec4eb11e139be0cc85ea99eb03e41ac82b89923491c4dc90f8982f31ec1464b0d85f23f4257cc3d119ea179a44ac229045a3fc23fdc2290462400a177d0fb0ff50bae17b90b8808b038c022800b028103762168ac2808b27fc5868c911cde0aa490e86e70dca4bec3a787fd0e460bbc17580dd22ea0b2425c8895008a305c57c41af835e07fc0e181a299233244586889515e63c52648cb0d112a172c95f4b0d961a3244737c5cf01a611c494f4b0d961a324664888951df52c365fd8c9107262c3457688951cb12c3615490210b9644ec81184b9161a1bac3ff92cd25f5340e8ba838b243932461548c6584221a025fdc5cb22d12d3603991da8b6717342d9464b831e192a033c00300cd2cee1c988dc81cf172c0734b15801e47120a3c44f028d20062e588008ed3172c3b440a9831e02a2586c4b922b12be60e381c5223d2bb6118926c814b13840524ac584563afa535c1a92136069252dc73519852956114915094a308dc1c74a458c6e0c92196c32d06152906353868e819b1c74066476593fe29049928017074e0e9461087651e2512ae50b83a109550f561ea85ec94830e4c0718829264928660ea816093a70aa493c472f95de0aa439792fa92cb0ab452f47b38552297a3c1c4ff023d1dce23584ed07b11db61c990b08ecb002c3b1c0e30d491c7e11184051a1d0116332866317a606cc36682610f060112352c3910011195e39590de8b73079400d81a6873b088c67742d3800a49c20c3c011264d050e10881fb0bfa17ec1fd818682830e4c0044137885a451a071c00701c604dc2dc814105a6050c53590b51ec6125c25a84770f6a41f48378a4522d62d320a1c6570282000c0a18497073a173425a84770f6a41f448d913124e20fdc05b8b9c873b050c24b839d0cae05042dc8137000e000c25a84770f6a41f44c3906f25a245ac2e48aed25010e7632b82d3028216e409b80070006340c24b8a51073a42a232bc0e30b72050409b80070006195c8fd82ab1dca1a9485d916b214e4c84115877303ca35cc05b8d628caf000c9389297016e317230ec6a70bfd0b4e16981410b72038c7b184b514d6125c97e847685a704dc30e82d30286125c00b81370282001c00184710cae12d423b87b50f6641f438c891b0e3e02dc6268f8922b635b431b86a711ea0ba40f286910d2e0a442c28521019e03fc8cf916b18e6055c07d471f8cae0b4c0a18497026e16e423880bd1e8a39f429b91be8caf0b4c0a1849714a10b4e09b81410b72038c00380030d4a195c8b582d323f51a967b380b71f590b4e07185b9028204dc15582d30286005c0018471214e08ac8f192510d4a02dc990877303ca35ca352c0bd1ece14dc56186370862268230ec00700060e7220cc2ab170d0b4e09b800700060b4c1cec61d252d0b4e1ce8143092e05042dc81370006261c95682d30ed90e760a085b92505068631885e6829b0f942fe4143826e05042dc800702862be42e6913b14a9050e07181410b72053409b8003130e0aac25a8495028629520a0c141092e1a941ce81a1000612d423b87b70eba42520a0c6a5073a1c7c0a081371e1210642078f0f1e1a174496546a58d4a125c3b146a5873a1d8c00b86a48ec70e743b181a08e3f001c09b871f0226000c3b249538006259238fc1a1073a1c7c3b1c141026e001c0018eeb1e1e45ac78684b5251e0e9c1cf8b6e873b04dc07180070006195c07181411e0e068409b80070006005c7e9902d22761724947902a834305043b18ef9002e068424b839c8ecb11c430e80bc8ec705040d08ac5002e125c50b8cc123bd0e7650b8ffe834305041ce80e30342050477c871f802e42b21cec137022611c405e82d38006084438f8b150bae06920d0cffd1976477a0a0c14108e2044c05e8137000e000c30e41418342005c001927b02820b4c0d08497026e001c001839d130e3f24648921522d6103c7e6439d800e04dc0a082d30342125c001898725fe0e74648414185a6068407180030ec649cc91e851102823f7a3b1c0e30342254c1698497026e1d8c80486a718420fbc1f885ff0442387230ac5f90c2a1a3a169c003000e04dc2388113017a0b4c30ed27103aa173461b837f034e44ec14e42d38342005c001927b0c3a04dc16981a1092e000c23884b5130e11dc7e787b50f6618dc353907d0e324b5c48d82911afa428c0f281611c151876001813705a6068424b800708e2261c648863722d6477c2d6861c8e3f142457642d3800e04dc16980e31431142610884b18d4e17ea169c1370342044c0718007000611c43b189d324e648f427f81411fca45ac35392450c6e4b5c347832b06161afc4d041418342125c001927308ee12c491e850905ea005c2dc81370ce20aac6299137175e4c84572876f0eea097c11381ff0fee1c7c0d48291214603440678141040e) (ReplayFast.packedGroup 6 0x64451f8c89055a2b94174805509fe248c86441eb97e628fc91740bf8c4607ac61c80bf18ba327c0ff87b3197502fe31181eb1872327c0ff838503260dfc1c48377032a32ec15b8a3f055226dc6708ae509720ba44aa89db00aa13fc05f915883d708144b6882b032e06440c9837f06ee025404b82230c3e10140f592bb0b5a16d41da8bf3120614ea1dac4ff0322064c09982e921b230c451f82e909fe32a49158c9883d708140cb8191012a20ac04b84050c3e088c4b685ad070a0dfc2da8003000e171c24481eb00aa13fc29c913b053a069c0e190fe83d70e141bf8205032e064404a882b012e187c00385c70912000c202822303fe0ba4917913b053a069c0e181b10e9e1d2c3cd875d076a07ac25a8ca892db08140cb819124c2320c65190810eb61d8483881b1038630640cb819516621b9c5d3800b0091252605b8134817f02fc60a48db8322064c4e08083132923661e28ad2840b188c2d685bf087e0ddc1028d0f1057188c2d68385032e064c1bf85bf07120ddc0ca843d04a63004110882b194632b488a8c9f17ca2efc946823113822364050805917421b6400d89d4905708842d685bf0c4610f4600838906ee094c0ff8197032620ac4c188db19ca32345fc8bcf082208a44a448db93060e241bb8253032e064c94688db17c22ecc11589499382016446c48db87120ddc12981970326065491c81ef1382252446c875b00b241f48388bbd178606c446d896c905716b42df843d105633ca4c1d27917da29c4672482b8326065466e8c8317e2105c1188ab71382252405f8c188c47188c5f98a13072207fc4f9863b0b8e173c6568c8d199a31a41558a5e8c47284c0ff89830c4632b46468ccd045207bc3ad90710831188e1bb8983010208141c885ad0b9e20ac2e3863b0c4520ae1108391245e0ddc4c18081040a16fc2da84031055260e51f8982a45f16b41bf85b506ee0c3429c80549307284c95081ff25522f945f892a917ea2fa45f081910326260c9178ae505d20b2c0994983895e0aac4c18bff100a2ff2954c197032210e404b52a1832e06441c4837704a602545fc49f38b5a0dfc2da837713e5284e95081ff07120ddc3018253032e06445094a3f8322064c1bf837701762b9c8d44a13812a2f945f08bd7045607bc3ad90710ec2065c0ca8b31142644c45ca800b147d4a862d685bf0c06020422183910b764a842e585c7255218ec2689146a55316b40c8819306fe16d41bb830d00aa14e429f848902654a860759231253316b41bf85b506ee02dc4f95295985a0aac61a5239870a0dfc1c48377045a08c488a47ed832e064c91c4675832e06443f68674a51b103c2098beca4df065c0c88405082645be04b8b94a107012c8b7804897e716b42da853f25512fae2d68191032616d409a8133061214e24f9c30b26311d662dd85ad032206541c88007072a41ea313d0831975052e108814a837316b42df85cb0b9211120a5c1ff07de06440c9837f0b7e16d41bb8221080649a40a583e500aa4adc02a82e9070a065c0c8837f07120ddc07181b901764a645d48bcd19522c243738bf50ec2025411181ea837301541bf83770615052e934837f071208842da85bf080607fc1f78385032e06441bb814b01c643e404b81b90c4e14c45d48bf516122f32313c4ff0b5a16d429e80b92532189c5f28b9517ba2ffc329d26f1035189e2fb8b0917422ec45ce8b9b17460bdc8c245f7977e2f045dc8bbb05ea46120dcc113017627cc4e68b091751052e934837f044217d42fb85b50b7e100c2d6819103260ddc5f5814121f2052c31c8637061a4ab20a5d0f9032e064404b819f03364a641c981ff070a0ddc0ca85c70ca64b5c327873d08fa0fb429880f70296189c15d81b925421cf42e585d9252a1d645f9928d0dce1d849574bf397ca2bcc5ed4beba57e066c2fa85bb070a2fac95f819b24d217d42dd83850b7e2fca960c02d11394afe2da85bf04420504201528d832e064494652bb80aa4ade09a830a8eb331f45cf875917c12fce2e583d917e54ace2ed864ea55f250453489a8a5434a8464c52ad826614f2934c01b032e065493452ab802e00545da52a980aa0dfc1bb830ca54b309c5988bb0a543315c66c929f8dd2206a94cc011002e2e5a3acc417078e1d6294ac5bf0b5a11142dd83d9032e06446728bab17f20f1c946ca390eb2235404488be8eb3065c0c88758a51316b40cb81910b7e025404b824f08794a1e27f82e900a912261bf837709114a0e93781eea5030f1c3705279a4f22fe45f083798456103c1bc5279882229c41bc82291919122605d848924ef0c2c02a468d8d1a16ec2d6819103260dfc1bb8195064a0c2c0988ae720f5494692881c106ba0e3a92dc4f918c549460df8275038113c627884f7091d485614080b4a3f717340e051e79d1a3a442078e8a8b430664329435986b203e40bf459988ba0f3e20185670bf50dae1d683ce86c70eb420e41638b420dac1b185990c0a058a8f1c6310b9217aa8e9c467080547160ff91bf80360692094c12900110a0e2378282a33f08240ee81a48e371c1438d5197897211da8c1c497101d45f62e991cc858f0e541635179866a056a8adc4a120dd454600986de92630b5449842c185ea0b045345131845606c259bc239166d447e35392450d2216142ac853a8e8715f41b7874302cd)))) (q (q (ReplayFast.packedGroup 6 0x14c40ac8ba68fb716b40cb81910b7e25b404b4159832e064404b8095080a088c0ac81b48ddf03145cd8197032246b45cf8ba30552015417486ef01291bb60628b9b032e06448d68b9f070a0ddc0ca8ba90dda01541748309056e2e8c5ce82a9051e1ddc3ed8ba716022e9425b87c08fb70a3c3ba90b70a221f6c56680d712ad1bb60cb8191235a2e7c0628b9b09fe1bb429b838117462e9c1248bab24de422c8b046ed89fe2ea40cb8191235a2e7c0628b9b0b5a16d429d8b01174a1bb4174922b17451bb60628b9b16022e9425b8197032246b45cf84ff03fa088c48386ed0369241e06282b11735189e2d685b507260e5429d41b7a45200c2078c0530b7616fc0db40eb801a003c0cb819315fa2ed2062c62701e203140758cbb24d22e8c1e38c11001e0ee625787f081e306440ca80f681d703140ca81910c4e03dc07880eb085603d414f83b9095e0e4c004800b199a1b7c3fb836519b2230e89d8cd281d703140758cc701e243e427f9269174606440ca80110c4e242a456cceb036919d657781b08c4f031405c847581c6331a08bc1970326006403c40f1818a11d40cb819301e22bf45e040f1818a33042d685b501e202dc05c8c1118ae331c29d80130a22015417490e081e311d40628197032203c45f491ad246103c607884ff018a330423a8191032a189c62b811717d5189e07880c5198216b42da81130a7613fc0c88195022f189c07b40f1818a330423a8197032206544538c57115a31e48d680f717d212bc08b80eb198e14443ed87b72112230c66682430cea101407848c3882603c208bc191018a22b463c819708ea46b45f488a718ae33042d685bf197610fc2088117014246c45d148ad835648c208bc1970322064c45688c3022e241a4b6c095049210f24b5cc15027e2f0a4a4c1b90b8d200e5408a9d011228c223ac47500aa06440c9837f06ee252418546e98dd2286a1d9c1970322064c1d9880312722ad402b89be9273020c0438a6690e30f1c3f84205840a439223ac475016e21c4479c5330a6e1cea438c475016e1a22313c4af018a03ac31346898b6a16fc4158403004206440c981330d1207aa23ac4ff018a23cc663893912ca21c42578c110016125c23a47b38b7616fc1d587b292cb08844cf4939818a2f0400a88f3198e038c27f8191032a242e97880f691e7031464c85ad0b6a0e544158bc111e6008429f863b070a0dfc2df85b50806171c2ff85fd0d4e175c48548f3818a315c2988cd905f6315c27f90e3182120ae11088f28f670f644c842c786fe0ddc2988055147e0c2a062c0c510560b1c3d988710906233a163c2c70189248e1148bae91b7008403e482b818a02e41c2819106fe0ddc0ca805510560c3c65b80c511a318ec467c395222520ae0c880c5017220aa453c1911057064c09a47b3818a02e49184759a2b21b9c27f8775249e015230fc0e319fd031630f8cff018a0eac07187588c3f03141d5861f016e1d6230fc68d018a0eac3d9861f0eb11ece2dd85ad070a06441bb8195099a0ae407d461f800e42c2062c0c501c6187a062c0c50eb316ec2d68191032a41ea062c0c50c3e06440ca923101ea03dc257829f0ba60e443ac8191032604cc09a82e914ad0316611861f0322065406280b719d21f745e880f501ee004c14f84af092e11dc3de8777051e0ba402a873d89fe4562253c49708ed031663685b50b76129c30f81970322064c1bf8377032a1cf467480c50182032409f893917a2045457e830b12c103162da85bb094e065c0c8819306fe0e241bb8195092e22bc4cb8927018a19dc27f851100aa33dc1858b0115fa43e45fe8bd10856020c05089c3175a46c412c473d86fe0e1414e85b50b76129c24b81910326273c5218117022a42e230fc191032a338430f829f059603d230fcc1d059633fc30f85d307221cf40c88193051e0ba40998759a2761a3239ec01718f51cee346819103261bd61bf837723511a362d686f48c3f0b2c91843b3832e06441d9861f0d1a017445d8089119d1a360cb81910326229c04488a48c3f06440c9805b010a01644c443b38766016446d43b3832e064c468805d115902fe5c983c7178500860f580210c760e5488980be808306440ca8041129e24cc06d896a8083010458980d71491010606c80d514c1008605f8021070a0ddc94480410ba61eca010c0bf03d600843ac80410c76444a020c0bf03d606440c9929913e604cc3468134804302fc1c283770576188c1bb8385057607ac0ff85bb0b5a16fc21f84d51056088c39e89030c3e00845ed8c3b186230f420881ef096a1cea010c0bf236200846608ba317d2104425e80111609008605f91b1032e06440ca82ad097a29e41d9895511d2010436f80211729187e2dd85ad09aa0ddc1c282bb032e064465d8bed193e337461c8ce1055a12e4020861e90570ddc1c282bb23f602fa3d9c2bb24650ece83e87f70cc6199c1d983c5236d188e2e992328c3f2b940f782e90ec201548428b8e804b003c9144023832e06540128023112512261f78780876b2ddc102d073170d02fe41581970322081405f80951802187c202822312da188c1c2819306fe0e241bb819503d6240c94c89f301ea03dc0998135053e12bc17484ff21b244544d18c9e817f188c10281ff017e31d46168c79076a259462643b5985a31e463e8c75032e) (ReplayFast.packedGroup 6 0x7ac34d867d049f1b9c40a41eb802a3c8c2ff41b980a601540dc81ff049e206c95e87608373090c02a84ff0bfe1a6c0dc8053049d06e633e92bd102903ae31c83950b8e0dfc1bb830d00aa120405d87ed0c7213fc0628197032203ac5e08bbb17aa2efc17a92ab0f4e17dc3af8bb324c207ca075c1eb07d20dfc1bb830d00aa121405d804b0322064c0ca81b91822336464c8c57027e0bec07541b980aa120424280bb0fda18e427f819703220534121824f0f4e1d7c0f98223012a06e2127c24309fe2cf463890e1184d090e17a82f718e1053602583850322064c1bf838906ee065465a8c0d18a20be409f80eb9242263c06b89e6809703140c9837f06ee012c1f780eb0fda2ee4601814d18620fc40718c3b187a425c0ac8c49062230a41f582fb027e12041d089e4829b031402583ef01d61fb45dc814d017a0fc461d90972245053606280eb01761ae2075c0c501d630ec02583ef032e064c1f89235177103ae062882b1772012c1c983ef0fb6090c5ed8433029a171c0628b01187220ac5dc804b07de1f6c20280eb018a065c0c881950dd61e741d883c5078e2e6c2e68051185a02540e182230ce9090e062882b1772012c1f787db080a03ac62285ad0b7e02041218c39088a19cc31c86571609090e040804b07de03144158bb90fb60e4c2158949029b0314620804b188a16b40cb819306ee18e431b86c90e76312435a821109b9012e062882b1772012c5ed814d16122e6c07582fd187646cc00d86e50002300c8598703049e01940a5813f185205641f588e318790536062814d1882012c5ed882b177203ac0ff86e70e9e090c06282fd18760e4c61886ed185a106461a46ed818a31142e8913b24861cec35cc0e31879090e35c81f90486093a0acc0bb02b1093e0628c35185a1bb4535414d818a012c5ed814d044608b41188c31185a07e40ff80c510562ee458491b2829b03144158bb901d6012c5ed814d18721b8c87d80010f1a1c0c37d824f17360284030808f080a1bd41e283a90dde00ba37ac0c510562ee407591a5185a1bb4852424f832e065400d91aa829b03ac0628197032a105c37386eb0dc61d3c3ce90fb0762023c1e280a1173601440e181b103b630b2025c0c5032e064402591ad18620bf461d8095049e310404b8405044620ac5dc80eb0dd61b9c3f387610c2207cc0f7862b05d207fc0a680548097031417e8c3b10562ee40758197032230b4373874f0096310421986f48097031417e8c3b160230e44158bb901d6180c025819703220e241bb86b9246d03ae06280131805012e0cb819511863004075804a91871b9c3a780c5185a065c0c88b9b114e101437ac09b04461bd2453c3c715a51ae606282fd1876065c0c8800b0d722f6c0118095012e2f246248223080a310437587e7158d1ae606286b900362e6a35cc0c500161ae446e80c510562ee40508b090dbe07fc38481f90446023c20b85c918811ae6062882b1772028400586b918722c2437386df03fe1d3c38481f90446023c20b8c41048630b437ac6ed03691ae60628c03018a20ac5dc80a10006002c0c881930d7230f458480010dbe07fc381870903f20184111813f011e30a42028135228e13fc97846b9818a0bf461d8c450c7242aa08bc0190d72045a17ec0c5188a0f6c45380210dea230c46c913b1186229c1ed8021133e014c06282fd11bb172c61c48d9800a267a461c0c50dea229c1ed8021188a16fc2da86a7080617fa37ac8a706fe0ddc37a830d00a91bd645383db17e616b40c881930b6a14e405d86f4914f03144618c49114e0f843d68f1f1805229e06284ff0a2a143c6148c3d0176229a461c0c5188a1a9c1ed8197032616fc2da8afd080647423edc0c507e20fa461d47598322064c47981348ddf030c60141598322064c0ac46b98296267a17ec0c5177200643d98b9a82b314cc09a40eb880a2362011c15901d6008c89d86ef05fa334a011c02302b203ac35c46ef804605643ed80eb018a16ec2d6863b0cca000c26a91c285fb008c0ac80eb05fa1ae62e1801b0ccb065c0ca908285fb0564075913b032e06446008405235a031417e8c2d18fa42544f78c8885fb0564075913b032e06448d687db012a088c600840505fa011467f42fd818a30e43768657134505661c885cb0b76008c3b480c50b5a23742684023832e06448d680c502b2008c1c88b01012e025411185cb2276311417e84050cca1ae415481b50e9e1d34842909321be0ba45c780548d730e442e5913b19ed19961c885cb11850bf663c80c5185a172c0cb819315fa2ef448182ad191212e4006875881d70e4c3ed402382b2008c0cb8191235a03142dd85ad09aa03ac3a787750ffa1bbc17e82b1055a31e217ec6ef0ce2065c0c891ad070a0ddc06282bf0102079c0c988e905d207f49258223036a31e464684bd0cca0a2c52689db0d720c5c08a82fc91d30e141bb80c5057e065c0ca84bd21be23a44aa8c79004e06ca377c197032246b40628c2d0dde06d411181fd265a30d2377c197032246b437640eb81d60562376c0c5252903ae07586e68caf031425a84bd18790ade06284bd1851008e0ac80230dda1d3a011c0c51872065c0c891ad18fa32ec154838506ee0adc32b81b30eea008c37346578cae2f4a376cb31182905660628b9b03221bb40cb91ad173e2e8c15486ef09fe)) (q (ReplayFast.packedGroup 6 0x26a415b87f0807716fc2da8021080600742da85bf00422594201402380961b94399811c8043008400a800b032e064c03c843e804300ec025837f06ee00848cc807d0046016406081eb0616015427f80eb027e012c6088765183907ae163803a8183008c01d802123323144060853100aa0ba48cc81ea818300ec0109199070a0dfc1c4837718ce1bac3de80c1094e30120f5cf230765030625c804a80b3008c01d8021032e06441c48377032a425c1f4840500b22fd4580920319c21bac3ce83b1078a0f1c5d480510e62025202cc04b0972008439e83ea804700ec010919900960fac1f4802309fe14c4202805917ea2f743b28be880b3012c02c86eb0f7a0ddc1bf83850712319c91e8c0480fb00ec010882b070a0dfc1c483770dd61ef41f584ff0a622f3491e8bb480b34614395870a8043065c0c98059018207ac5dd807d042a00820f5c0c100760e140c8819306fe0e241bb85f709ba2b9c3f681ea8bef030401d81970326008403e861d17a113760c8819315ce2faa177c29116c90afe1488c168183016401d82bf07e2318406080210c3a33da060c19103262b9c0608bea857f016401d82bf0046008437587ad05de0ece30e8c6c85df008c0c8819315ce0bbc071868902690bbe600840507be33c215fc03b00b20afc37587ad05de008430e8cb119ee0f7c1f0840509fe0ecc02a822307470ba43ab42ef809600ec02c86e70eea1bac3d68d4705de015417490df18ad0bbe5bd8c60857f06440c98bdd057e0c24573813301c62fd215fc0210c3a2ff202cc03b009603141c2819103260ddc0ca82ef0dc6446c1d180230bee0fc402c8bd7027e212c4c9892517fa035c06a913b13fa275c3a382be80b3012c0af84dd042201622fbc04b18322fc409f811d82be047494380ea89bb065c0c8819309ba264c02b88c089bb065c0c8819300ba016c45243a38076008430e82ef19ee4c8c3d6811306fe0ddc30f877e85df065c0c984dd0bee00841d1807d178a065c0c9807d02260dfc1bb86271766187c17746278226012c1bf8377230a187e27f92768bef1374025819703262bf4373877521be2f0226ec03b05d213741d185f700961b7c838819703262bf45de81f704462f4a2fbc3a300460ba402a85ad0b6a044c29d863b0c4e13fc0cb819315fa2f145d9924122122f3a26ec1970326079c17a802100fa2f02240c01b24c910fe00b8bb48747065c0c988db177d02a627380a88623145484842fd8a2a4612177c19703221bac3ab87ad04460f8c202809a80b3065c0c88193146a262402c88ba829b0fc45b1413199c2056462e40eb82be435a01dc0eb007603c617488d2807703c401d813102b2012c6608c19002e06e2098c0f10076053427f813105de4a4c60842efa45a012a098c0eb01e204c45f5803b029a044c341804b198e2734121c01503731b9c215413181d603c401d814d0262234a0a6c19103260fac09a80bb0183038c678403b80760304005801712ca2ed2060c0eb007603040a68bdf178105360cb8193029903060758197032603040a6c21500f9030602582ad178100ee078803b053e00541f882428077065c075819101e200541f8814d235a0f6c01d804b0b5a064c2df824303721b9c3ba828d05de0354460899300ae030451a81f5238e28ec21f893917ad0bbe0cb8191009603140c98195124a24d444c805701b6251c4b981f50e8e07020a6c14d0373423c0dc42438dc642245ef81b999b20f840c8819309fe143c09a80bb198d053602592fb192a42440c8819309fe143c09a80bb191100ee2d68191032616d402a803b0265045e17786e281e30ddc1bf830f11a603ae2dd838506fe16d41bb830d01d606e414e84ad062203c46588193032a090c6368c23027e279449080c7139503c61888bf301d60dfc0dc814d0e760ddc18684dd07462c045e88197032601f408b807901e207fc93389410902090c17e92a489bb065c0c98c05176a309c605807d05ee07fc17e43a386fe0ddc186805509fe065c0c98017074601f408b81ff09024c0c9528ba1173a0bdc17e44818ec231b4689881b19610e8e06285f717650c461bf814d06ee0c340c88193026506e60758cd2829b03ac1bf8377061a015400187ed0c3e02ec2428cd3029a06e4611414d829a2efa0dcc05509fe090c6368bd114b6431a075c37f06ee0c341c2838901d61cec3f68475037207ae0718bcc837300540dc81ff01c6341c65482f7221d06e602a84ff01c6341c65486eb05ee205c33e869b0bfd03ae1bf8377061a06440c980eb026603ac1bf8377061a015427f804b032e064c5f981b903d60c4465a8bbf18a2045c17c807917421ecc0058c9f230a2c045f2431184860c444158bba8623015427f804b032e064c1888bd5022e01e45d887b3001633b48c28b0117fd0c46025839500aa065c0c982fd03fe01f418881f304460e8c215c77521bd0e8e27f804b032e064439a930113790c463b088290dcd0bf6025805509fe065440d8ae50ec21cd409180d501b61b9c4af8963074611f44b041eb832e064c66c8c991782315c03e811703fe194c5d141b986fe0ddc186805509fe06e466c8c9918ae005417d90e1182106e65f9805509fe012c0cb8191037232d4628801505f246145f28b01193e025c37384050dc61dd488d828f1bae2c120dcc05509fe090c0dc8c71002a) (q (ReplayFast.packedGroup 6 0x1fa4c1c3910d26365a4b9c63714811d062e4874087ff08841ff861c92db175c2fd46518b8619424b5c45f08da025a294c5cb078110d62948492865f1f6c55e832f02b5108e21a842291cb25ac60488e5230525ae00b8c088e031c0451b496587260e446d342eb8a1e0baa4b1c5d311ba06f414f8223192525861d283a71841257e17b8c5a92932524005893512af088498a495588d217f24a4c0170022352c49a8011002e08846a7800b128f0aac535488994ba2224021494183be069249cc395219924d600b801500223462498c2bb06e20a72494c01700223552492c0a1159e1b7a490c15d095e03f21b7c493063f123c8a392490b061564907815884cf099c18f836e8d4716dc2d78402820b0b1406c81048cbf1a8c8b6849c894f0cac253445588aa197a36ac6cf08961b52485c58308ba0562483c4f90cdd23ce169911288a7114c05148ef802623ba3a8cb310855196632c875121bd23c609d8135065e476a474c41311c70fc41ef48dd8ba606fa46dc21120ea07ec0fc81a923ae09d43c34759812a1d6404e47ed826a1fb409c407180e204e2119c1fb03f20c0c17f823291b3101456142338466052a462c5310921230e00686e49183196425e87990f764442394c629228e1acc64b4711931a1b920a4cec71d920bd406185510e5205221b1c44d06c503960c685510186039218bc6cd062e19e4673445788ae00ac56a4147828e02241a58710883b113c304814721e210721a3c3470afa05aa014c029058a139c08348bb86e20df412b48a58b06110a44cc30f06260d440fc46c586be1b1235ccdfd0d72382244ac2ab16c91f46198814a89af161429c43698fa20da41b6810989ae0422425c0150ced028e19480a2905715ec22687d8870f062c2ab838708fd10de335815887870f6421b83c288a306242288085105315f4093481389960f0a173c2e709fa043a3f6c35303091f6e8aa81248f6715843d3c46502b104c6234813086c715d41b142698b8e1a14134478f9d1e22547e5478786560d440a5475f881e08ac86c475988c648520bbc17702da024c0fe91c1061d1d1e267924709920ddc2168429091a1fbc241473d9466437a39dc50f05ee30ac23c87b70eba204497481f28e6313e422f81588e2346340b5470b85f20bd46cc46f59e7a12d47a046ef85f2305a376c4ef0341108e211815886b30d640c146d78ec21cd409046cb8d7238cc17a8e088d730bec17b8dfe88e715bc23984d91a161e1a34dc37d07060a72346c35700691a262c183c28d07174c2a192490b06056205fc0f701fa13dc05f466582da03da2f8c135065e0c320cbc5cb229e152426481971002160c2f892490a3e056219cc2ff0671195e3b787b51681194e20990a707c5187e35a861e8c4f0ecc0a0461f85f608ac36545f7853e44b22f8c48f136a124a2e0c29f06c916fe7de82f71f3d16ee1e38b4a8b6b13fc24645ad800a171a2cec32b029500860108a508ad700847724529804239f226ec0211921134601088f0899f008474044a7804224c2241c021217511d6010925085a70084169443f804249c21f2c02125ed0ece01091de871f008436b438980421c421c2c02124350dfe010878e86ef008440942178042085a10ec02104390c2e01091a0858f00848f242b7804247820f5c02123b900d60108034832f00842f84195804214a20c9c0210ad5064601089b882b300842e0414b80420e3a0a2c2c301b2009c2ce8104826301bc926411da4460584110920b164503ae0ba914c81c3104456940cb82da010c062c0f7017f0b64088407d9252276a02cc53121f1015620883de809718ec24540418a1e0f8201dd0852271008e39380e0804301642e1803b004605640898393009603142dd85ad070a16fc1bb80210006038c02a8131099e199415d83d917520f1c02040218042052c01d80230eb207e40c88193026a0f9402c838906ee17242e68c0104b1016603e80c50b5a00ec01181590b760164267811300960e140c985b506ee065407184750262307425282bb097a0ab44ed895501862c8203ec059017e008c0258191032604cc17481b900f902fe0058965255501f601d802302b2012c65d89ff198d016601d80230042052c0c8819300aa04d4099875907ca07e402c803b160200840a5838906ee150c12c86310bf6051431040598076008c0ac80c52539015601d802302b20b2c23a402380760e4c010837f06ee01642e580230b8e01f431d830f00aa0f9424183ba80fb008c02c85cb018a16ec2d684d10781008e01d80590b962c041c9802300fa2ff2011c3c5007600841fe92ab07de02fc02c86eb0f220ea42e58023019604fc462924317a1032e01d80590b960e4c03e8c22817f01642e5803b072631b403ec5c7227618e434640598096016401d802102960ff403e8bc3002a02fc0d281a300360a445d28c1512d603060808c330e3a032a05fc03b00420ff403e8bc3038607540258c7d257a0ac48c8407d8042052c240805900fa00ec01083fd255616fc2dd83d900961bac3ce80c50b5a065c0c884d5017e0f1c5cb813f0cb2008c202916e817f012c062838506ee0aec020407d809600ec01083fd25561bac3ce9269017e0a5202cc03b00420ff462e8059056e46c401d802107fa2eec00a804b032e065462687f1078a01440e1917518ad01665dd801518ba) (ReplayFast.packedGroup 6 0x1fcc3be87e921de113c0a4816395d62bc456d84d900560daa0a4c44f0c12021c20d826507b60c6a08ac6970b0a1a42084c44f0c5d03be2ed913a81cb18dc866844a81531174485819112e500a631b86a70c9a19ac2fc8083076e1f3c19982e10ce204242e386f9219a17342ec8361089604543488973063a04ac48e8581089211a426a80d3015203a41a9814b04ba00a40778aa515662a5454489b1128a1b3426f82c5153a15ec07240ef820a028c4d64029903e20840778b350c5e2a4c4a188cd00522a1a08ac67102ae26f42c5871302b213548a9844908d2034c57a80a98152165408a87eb0bba1a7454e857d1461045608a857d119623b454d4115945e1f3451140a9815226ac54788cb15362a5c54e855709be192a054c11501522abc5408147146104565148a7f028e2a8a054c149020a02a440c84df2316289453e92131191042604186370d4e193408485d90b8d042608486370d4e0edc32682e1240a478c1b085f90f9e19c41b68457089211a408a89bd0292058c54c8a2b15222a84555857d08b1058e0b185750af2289a0b1c163028a2a745578a951502200c1d6841c82c72a145148a7f152e10dc55141498312063c45c411588ae112422891e30c6e1a9c1db864d05c248141b085f90f9e19c4348812b02c615dc22a86cf029219744d28a83022a2a120a4c149154d058e54c8aad15222a845558aa902c615ec22cc4df0151115e8f186a70bf2112c8ce87ce88ab2acc32e8a8888a3478c35385f9089618dc1db864d05c21f3c4b9924513420d542d4894e889718dc35f436d8d4e17e431b81570d2225cc48f915d22f50d86639834f05710c761a880348637014c20141098c6e1a9c326866b0bf20fe41fd81590a5643e206bc18d0aea02a450e8af70aa2030c043836881131544061808911fe2d7c5b08b5715b2298c367834b01ae1142044c6d30212235447b88bf089e0d2c04488fb031a15d406b8126821309bc16780271472116c084428392e2030c5ae427f9166030c486427188fe030c5bc4263913e223444d8897137e228a095c12b15e9054e138845682932ab45598a9f156226cc26c86cf089e0e1a0a2c4d90151045626f8386820f151423941058a9e1a72054c6cf0a9e02a206cc55b0a7603562d4840281531e142ee869c81070edc3e783330c6e1a9c32682e108ca09fc0a5833f0bbe178431885f50cd60c141b08395000e0e44338816102a6020c34b869118e6161423089bd0e264ca404e80fd0506043406a8107015220fc439886d10d2211c43584e70d9e112c1c340a9815220f441c8835105a20c44198837105e0c7426f82c301b6030c0a440a98a9a02a4367836d0b3e220c42d8865109e211406181448153063c06c85dd0d3a21e442f885b10ca213c43e884509b6098c161831b0152115206cc10501b20c7443c41078a9615e4429410581b22164322884081b3063c26d845881ab153442a887b110a220443f883b10ee21bc42681890afa045426f86d481071f3c23285f50d4e0d841db83330c6e19342f0816102a6153447982e104fe052c2ef86330c6219ac1828395000e0e4c33882e906aa0d4c253835112e613fc06c853b0ada16042c180fd1266223c63585a10d3a206440f918b01de020c42a885d10c620ec06a884281b30ba41ca800707220e4c17085a5142a133444780fd050604342d0869d1032207c8c580ef0106215442e88631076221c421857f01ab03549094083810621d4424886110821364082408387220e4c26d855501b21d7c041802d059e041a2d0c88b10ca197444244658c6e1a9c1db864d05c21f3c1c985c50bf2168410e81610bd61194201855b0d520d544b943058666082c0a583050d2226f40fe46bf8b4a156c4d0443781b6051a1b0c3b70f9e0ccc31b86a70c9a0b8421b85f90d7e25440cc8360937b0d7c01a4361800e08740b091db06aa0d84099495187261a9c31b869112e60c1c2ad894f842e100a35fc6a70c6e19341db82e10f9e0ccc21b85f908ca17147374457858606b422b44378d4e18dc13f819302961a5c34886bf0a4a18cc21b491f8d4e18dc34889730ab6161c097853a923b156c2c08158911f027404b82770f0d1f3e4de80050d4e17ec31b864d0bc206922cec973248a1afc2ce475f8f9e226c4478089112103667368e711cca39ac3af8e6680fb01f448f80db01b2247249bced11d8e3b14765875f1d9924ce27e810d01fa161c0ac45558aaa036c06c8937126624744df893c8aab247c4e0857901ae15544a7895112b61b3422683869383292c5248a4f137f15d422686cf070d26f635385fb0c6e19342ea913a937317542e349b7945a437a4dad2f9045a426c3ad49a98a2644743a446d790360bec36b49a383fe12024a9c01d12a600224cfc3c7081e2b4a4cac011002a35746a48dec826309240fc81310131030600780c0927f174c0de41b3855606ca42bc46509f20f62428c6790c25060604b8181013115564ae80db127d116622c87848aa72764503865d141d15362a685530a9e154450045538a9a27ec2ab8b668a9b15342a985551419020e42888330106215a4c9c2ab1d9125a61308027220515de2ba8577153d23e64b492c111f125a6015802712d1264634d81a2931f2ce480e410581860412376c335169913b627686ec931b162c4b9498982c2488c11082dd199e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17340eb41498036467a0a3c01b2399051621c9098825f13cc3d9412b8aba23f2094c5cd230d04564728ca6821b18dc4d04105802e30fa077c80b0361039600d814081b713bc0ac40d9800610fa06bc2f50ead030e2c4858b0c4102c6237895481530aac1568f428053025c21d8028814f18cc0ac40a38c2e1b22044c4970b75021e1be8252810b1bd425c84bd1fc1020e1558f5e80fb0aac7ad407585563cb2037cf8f096a3e4a035c195188500ae24b8efa8053109c0ac4027804e18dc353864d010626e2013c083076e1f3c19986370d4e193417086710bf219ac07280a901de00a42e386f9219a17342ec8361004e1a5c348811502ae26f438a815900de0cfc224806b0e261354238915301a62bd409580d903160214061807d0ebe01d4053847f06ce0b0c410802b112501d6043893d12fe01d44a640858aa2022404380a3093a1efc3e2918b166a1ce453b8b33068e021448b40a38b2e137c5328b61028e2b6a044c5510316029c194847f0586197c40c859709be462c4738a4924262b02035c6370d4e0edc32682e10106171c2e690cd06c217e4072866b004e04540ac869708921a4438a833f0f9e0ccc05489bd00de055c2ec86f901de00a4338806b00fb43a40cf804c80d7026c051806b031a0b3c03e80a7010e082c10d80c301120524016891701ae2dfa053c6cf065211fc4108825166a1e2c39c826104da237a03ec07d025501ae3af806b014d028e376812915e901ae035826d0056208408280a3124d029e043893d12fe256c4bd894d01b601d62be814680d7098c44f84d91139009e31b86a7076e193417087cf004e0d5410e402b8de62cd40538739005625ba013c145076e18dc353864d05c21f3c03582210bf20ccc335808301ca02a418e806f0b8e173486683610bb203bc0148973021a009c224816302b1009e03a82e1063a19c4058826f0e72054c3fa87eb010227842ee812f0ebe0b3c0e688f9005a009c082890082c714ac20140b1816209b4130827f1121043608690e9009a000c04c80fd025f161c1a9812f030502c60be80b102f62712058c2c3035a02c4508865d143d02c60b1881f0ea6072c47c80c312f225fc4bb8575016105f64ac8b25018627720a2c3b70c6e1a9c32687cf0cd6020c86686f901d225cc2c084cd090a05120bdcae90186252a0b1c271014625fa0a9c6d3031e1ce40c587f30fd61774051808704160a0c10d80c30aa220ac4c24145833e002206cc20b08fe2064410918b166a1ce406c412b828a058c4fb88b5143a271c0a989de81d3162c93a406b810618dc866806b01d225cc2c589a081d301ac31b86a70c9a0edc17087cf066617e4335808301ca02a418e806f0b8e173486683610bb21be407780290ce224742c0868b0256112426684d508e2454c24280d302f605f4043820b0aa20644074821b093a1f243e29177166a1ce448b8af712d225fa10dc4e309be25c20c8c09b0321082e5ae8b79164e243c0a98aea8323062c2a8820b04de04243f987c7093a137c56d81911201082e53b8b61122e2bdc5c6834b010a137c366882882fb034c2ab847f1032207c410918b0f862cd40be873901b212742cb84df11fe2b649098a6281b32dac5368b2501b224320bec3530296082c196417b81a605ec074835302fa052c040825d031e281450e8a1f13ea22cc505892d0af6137c015854f06d1063e31787e90fe61fac41384e10bba086c082818f010d086e45788f9014d063e51089df069215ec30286ba82f7026c0a28163010e22d450e8191138d058e34e81050b2a282c50189c3028e265a0a2c8191042462c59a8739140a27744ce88b301b302141a3406b8c6e1a9c32683b705c21f3c19985f90cd6020c07280a9063a01bc17485c70b9a43341b085d90df203bc338806b01b211242d483f913420db4345812b028a154c0828821166a058c0c9825d0c5e287c4ee865d1421058e27f82e10a7644f400180b9060a0134173807d126d051635385f90c6e1934335808301ca02a41db82e10f9e0ccc18e806f219a03641fc836d013616a44d084ff00d61b3c17485c70bb2173437c80ef00520fbc0ff867103160ca423f8573104a044c29d913d000602e4182804d043a24dc0bd833f028a071c0e2878a81b31f3c35385f902c6020c07286370c9a19ac0ac852b0a5e065411080d882c71a9c2fc86370c9a19ac04180e5076e0b843e781590b3a086c0b1840282f7354c6ab8d4d14e234c20b1c9730d4e17e431b864d0cd6020c07284dc828b3bcc7768ee90db6395a058c18b0d9e0e1c0a284db16b501be234827d00de02c40ac814b02f60272035c3b70c6e1a9c32682e10f9e0c7404185c70b9a43341b085d90bf219ac07280a901de00a4043816302b215b403541638d4e17e431b864d0cd6020c07280a9076e1f3c07780290b8e176417085cd219a0d8418e80870df211242d483f913420db4345809b02922dfc599865d17190526137818f0c5e1fcc3be8162810f2d6458f8ae31212054c5ba406b8c6e1a9c32680830b8e17642fc866b01ca02a4077802902922d8448b8b7f16f22bdc26f844d005609b4043836b00d6029a0a4c6370d4e0edc32682e10106171c2e690cd06c2176437c85f90cd6039405480ef005205240c7416382c6064630480871cbd063e480891111d623841d681ad0c123f8a0a4c26f0212) (ReplayFast.packedGroup 6 0x2c0c2fc4753a48a03a44b947478c56494a39cc649004d1976207865c8e4f41e451b4191a08e06447b54725817e123a38ad0cd20051c4e86690328deb0e4487e41d78c6e075a379c41716091bb62e58b3a80e7049403987da8db73e3c1bb8f948dab3e6c1bb8fa08da70ac48524131886604c490146cf81c60502365c0b906fd1b26969836a8d83088c04c4051813e014235fd0cd1b411aee3bb828a8d730aac85246b3849207e2329c2310ca511fe05c847e8d5308c4563469d87e2185a345c3ef0dc11a0e1b386678c6217ea332c3f103fe2c2232fc2f70cbd198e8668fa08cbf4bb459587568cbb2c14623860687ab108c22641db83b60f5232bc2ad16c9193698187748c970ab497646458f560f8a1c2c15907a20e12317c7b9229518861d380e08c2f1bac62f4613878e2c52304caef24f9111e20784468c0b2bbc89845f18e82343c8a380c30d89177e11181ff0695177611181c304d60bb435986670cc10c7e264831e8bb32bec3a54385870a0f02235c26b224e343a22fc2912291029e7da85d91f4e117c05383f708d635d22ecc45f02fa35d42e98391014e07548e4829f1dbe44ec7db85d905b60acc1768f331f66176e25c84c28bb3117c0ea91c919de0d5c7ce83910ba644ec7db829f043a068c18c82910ad6052c14585e917ee1dbc3338fb30fee20222e2c0c900c9130e26183648b4312d448d457fa3c6496c176457b896e0aa48c0445f814e3e0c2bd857f1f4e006c7ce845f130d15fe1c8801b014e038c004457d85564c7a2bdcf9d1f6a3e0c6ba857b0556004431b8fb725da31947c8457b8af61be47d3457b814e11ae25a83c716de117e24b8ede814f029c1fb80a700363e747c182ab1dbe005c98f40a7814e3ec422f86391f69117e4678fb0814f3e747c182ab1aea15f47d383c7014e3ccc25e82950f321c8c2bd40a79f6a3e747c18d750022029c0e18aef0365029e7ce857f1f6202e431c848f093e124c7c182ab1aea00442be85a1014e0f64235845f08da16a48d191631f6602fc0ab90a51cfe0264111909d05d2481a053cfb10afe02e431c848f0942127c24985ef017e161c05345a18cda43a467a80be8b3f12f42cec2950e4e1f8a2cac2ad1ec515fe2bf83f70afa3e9c2ca857f095e35d448d87990f76198c33385978b9a07542f48773236d165614f91c90aff3e0c7da857f0b923ecc2be8fa7095e3e7415585951aea16e41488edf002e2d922cac3c7123622b43cc82230456424c7c8924f03f915fe9218fb0863f18e405c831f13750e161c283be8afb3ec42e592431f6915ee3f18ede8a3b14748ad457988fa27422bbc4c9017212322b9c183091a14cc44c456d85ee305a06dc58101b5157e17b8fda8abb37dc25e8e388aaf17c409d455586ea0df4186455386ea0c322a8d21f0275153e1588992870b12fc1c2454d8b1e1b022a5c2f704523a122a4c2f71f8115167338f4b08223d3229ec2f524fd14ee28785151f3d0d661ac80f689df17444c044ed92e6163c08644e7a20e452a271cac7163a0d92270c4c90172031226fc37d04b1108617c828c860b108418244d98172131c0bc80be818b031407e44d7817202fa234c19500950a062ad8561091901a60ac84ef09ea1f5201bc28108d201a401b80b4899f133c7fe91331f1d133e26b84cf05f640ba26bcf9b05ee3eba268c493091a18e446344cf85f20bd480844cb803a0502237c0bb08dd130e3fe87250fc506060c080b5228a0dd4865448788b20b2424383e88913122424ec3e507d112261fd83f9123a1342243c41f04d912162e5890285cb172c31982e484ef049452e809704ee121a23fc63b02b20654263849288e7152426485c3228d09762e9848f04ba124a225c5cb2492112c1e0446f8a66133a232c479218a0ea2230c0150022345a22dc015002e3792136c52704d911661fd83f902b1115e17b8a5488a311446bf44559b1a34e41148d7e88a335746c287651ad9113e4a0814a889b0efc8a384cb0f4d112e1e981588893073c0e8814a88770a6c0a5434d869a0b6c48383c080af015c457805b13f5015e02b805d120910de00581a5034e07fc148895e884f480c0b484330ab6297404e81790a79091625a87d6806b08d412280350f0e07ea20ec6b50c1d106e659814a878706d420288b687771bb409c43b7895e010a1d6d167224e451a1c3c33d0271081615582f704090db605d837e86d712d43e04369803205020aac1550abe456a1b3c3510fa100e601c846d016902be23480ae8697343c390840522150d26114867480f301dc03c81ff09110d1e28681330276157c26b433f878a10141dd42c9a48e0b241f54329896a2dba18dc41715a50c16218815885cf0be487142e385d21962164c3fb02b1037e32b80de858b0bec4da42c385c6489a141c283207a145481842838a22144c81b427f880a184a13ec0130dc908fe11f814a84e330cc38e8ebe84df22640fd426d8a360562133c495004e263a132c4c301f9098e0f181df0295098636586b91c360be4713412f843604ba12ec559241e1a0a10dc5a90785082e05c874683af447c0134075855a01d20e6c01d1311072e164826683430b544984197801a2492065c0b7019503ae2d480ea832302e40cb418f8b9a48ea0c6c5c909d9062e1c98952830718ec462417d803645f20bdc0b70cc9058e2e481a082a7)) (q (ReplayFast.packedGroup 6 0x12fc24344839bf637fc70484571bf90cee1898261226a291a140c06506ee14cc37b846f01760cec1f68281091a107c21484828677122403242c381a60472087c2c3021d0646376806580ca06441c885cb13023ae2131d0eb0a6a1d4a0c8c19110620cec0c88263090a172c0328827106e20a41029016904f209c19dc19104c6121407385cb00ca0e4419d8831871e202e318821123d6151c1e7433b8676202c22b8981202d0cee80c8db7206e08a4008926c83230cec03283ab1062064431c905e9063098c11888310b9601941c8880b05560f743a5874d0fc21eec27148318676209e24285cb00ca209a19dc5cb00ca0e4419d880b930240d219dc06501ce098c405833b1b660044397433b8552455c19d874f10621b9a405c83500ca172c40588379eb20c7c81a480b80ca098c24288350b9620dc102806510163dba41bcf4d063e405a41ac06501ce12141318835106e004441c86d3206520e622b8af320c120de6db84571b3920d680a8d911ffe0044576426380ca098c3aa8fec9053173c18f8829040a3d32419c017002a378a418c011002a349a417c0170da520b68529022891312fc244482b85f64ac2414c3770b9e209e7b7831f20c5207e2e585818006132492489af229e10a410585330b0209b2162c22d058a11cc58c47dd85f206e2395c9070bd11ca61c484291156121a37ac2f525611ac617b92b0864b18ec19246898a2a187a332c0171dad188651e85408c3300446b645dd9a8234d469990771a6d0ed6155800b076a07fc53545199bd608146ee447389fe1014239442389921da21a2c0111a7109a60088d7e80cb039c4a48064835f0be428a8acc82330ba483640658eaa06bc08c806507b6202c7394119835e01942e789030dea18e41348e7281231d3c3b0929080cb121404881af084601941c88ead0b962602032c9d30dd61b8c8ba926d25f648743d687050386088c174829103ee069c0d1800303fe01946e88dd525e6371a032c2e907e21dfc03284ff027a046409c83451cf10cee00e820f14d506be24283db0bba202c2ee81af01220cec7b08f5d082608c456387e50fce42148678519038605844748df0867717740d780910eaa3ddc19d8f7a8bcb0f747a845dd8b9e0e444c085dd0b9e06bc1348f5e8bbb173c1c889810bb91666108838f0b3247aa2eec091035e1b9c3a785cf04d2020c20c8c651ea506be0488423035e1b9c3a782b1036a088c8a087fa835f02442ee86390dc61c14373874f243a0a4415490a50722488c63281af22ea388c0e1857d07e2068c00d81ff0bca1c9a2eec0910dce1d3c15490a50e5e2e1c81045d9956e2dcc1a4436f994a0dba211c423012106be11481af156d108e37387fd0e9e16d219dc413046217641ee4269a29e200405c84c9072218c421182810e421ac42fc833b04d215da2dac2b117a6177493e444b8b5e169c25f844a8b0313ec1ac4579803a437217ec4950b6902461ed809104c7039c0ea8623023a172c0de88ab04c5024604882db8b96490c7ed409181ce172c1ed809103aa22ac31181bd023a098e61b914f063e138433791bb0c3217a208ec6230b9607540de83570b660aec16a82db03460bb410882568123121404840a9a5623d0a048c09104c6172c05489af229e0c7c2028b630c0e0fbc1f884ff0aee047470b40a98dc61d7437587ad1e8e399417b92ed1d864ac40f885df0151098e37290930dd61eb404885cb04c60bf41c785791b8a3a542cb8e7685fb3f4479c82fd1ef915e637587ad0b960e442e382110c723e247fd85cb025a4a2c202841307de453c3908f4285fb453c202812c84c7172c1318f39229e1f7420288e31c15098e108891303f60ba4181828d0522098c0d1409181ce0bf404840e781ce160217ec5cb055a4bb474a80d325da362c17e801d1c323bdc40f80a1197e041217ed2ed16ca362c14892230352199470c40918af202447e88e8705fa3df2048c6e521261bac3d686df0b960e3c9218f8901223a546e2859787e24a2a048c2ad21be1cac0484579817615e42c0c391247d15e605d86eb0dca1b8c3d690930e0a15e47438d7d055a437c5b282e90522488c70580a107e21dfc03084ff027a04e22bcc21103f60ba486f454b87ee165a1a2c2f50a9506261a2818887a30e6c31042e587a20b9210dc5a70435082e1058472825f13cc09745718b021a222acc5590af113be1ca84ee86c3173c394431785aa0d820c4c571062d049e0c48126904b00444cf48218c721fcc1b78385897e0e1240fcfdd1e8e362c6508ef683b7172c0ed42fd85f20bf240cc5cb15f1202e26485cb2492453c05c88a509a2110a404c413136907663378c6303b223723f9c0bb0fe5200e27a81628fe7147c8ad40df8f3241f439180de8fd712e4154921d16d2031c5f347e9978e2f2c56b47d78a6a1f348a9427792d609da3e8c27709a51a2e202868a8ee707fc17487728f9f3c3c24b903a8f7f1efc81c43858b9613141c247cd8fb6159419747c9a0561a4c81f427782da09da297c52f02ea04d23e3c2e917151f162b084a48f871ce417647c19a1e40e2393d0cd1b291a5e8668db28d1f103c393913081d31a3c07486968f7f125c786423d847a052a3dccd0f161e1c823d9caef08311eae0138d968f4f009c80744b18c3a12c41f7877d8c561cb23b9d245189e18723afc0270d4e) (q (ReplayFast.packedGroup 6 0x172c03a82bd041604b40ee812d0b9605fc22580e7204240946cb8f0302161ad4080895c825b172c0bf812d00c9082e242875501ce3e5c81282c51b2d076e2e5807503b63d0c24281dd041605fc7a2420b9e7209b479f84851e8e1ad42e58f2d05ea0c4c087925d0a2a20542028b51210a451c23e928b07422d1a0edc07503b6121410590dd0016172c0bf82ad25da3fea105c5cb00ea076c24281dd055a09b415e853d06262c44105825c84db2fec032425d9fd61ad47f7420b8a7a437c3ba90852606082c35a80e71b15082e1ed8d87216a1882096d0eb22a604b425783850aca0ba457390df02ba2a320edc075057a076c7e7420586260be458841dd9cd215348a341db9f9a12147e886b5055a172c0bf8f7d06260be41628b111afa39a43b441d994d607fc5c241918c7643ac29a915313361aac074412d817643ac29a9153027215944cd412989fe1dfa087c6b52371020e0ee91be80eb01948d78075021e400c81f87292066174c0328391075605fc0418fa11b422524643911b21121f2482082fb0a2a1ba4096812304462e62087c075021e3d44242820b1ef1043e03a810f0252121481090dd0016174c32f9068825340842428128821f1ca403a85d302fe043c522812983aa06444b185488107076c09489150cda020a087c5d302fe40547ca8a4520460be486f8775210a4c0c09687af1b29020e12582ba80eb01d42e98083021e3cc40bf8f5e821f020c24288ab00ea174c087817f03b23d4c0ea862319de17a411181a10c56068c0ff8f7b0d6a0bdc3078c8f03d9043e797820b1e6d020e24285d30106043c455817f03b240140ea862319de17a40d082230c56068c0ff81ef0eb61f7c30786b52085043e24280830e52174c455817f03b2076c087857903aa188c2f483ad0342068c0ff85f5040a33bc111820b2506370a105c2f70321081681290171c4a365c78186b507e204044ba417f81762084032408380ea05f40418d71252e188c14f8edb16da3e8c257863904b9020e03a80650ba605f424281d50c4633bc12582bb244a068c0ff92431f2e33bc111819103de0bdc3b08ee7166235ea03ac729090a01d40bf80831eb23d8428a82fb073a2c620c8c62314b233ba0bfcf4d1e923d5417c86b524ba1454202867f0a86203425787f70b82188a041c1d512c501d6041807501ce25241ce86e880eb0c9404180750ba6039c6d293030ec2410c31193170c720a7c1b78f10823b1dfc99187ac81070c941c880831ffe401c28a817d1b1a321c844877f1c364a5c5454083a52e0e44545808305f21ad411889b7095e145412e8639202d020e15690191c4e3c1459e83f101ce3664643875102024224388811b07c101d615682f5073a2b82032c07500ca082c05c84c90b96039c4008581249226bc495826d06b215dc92b8047034d01d60bf808300ca0ddc1408e8302fe020c1408e7b1cc6047403a80651cee1bb474292f318ca39e20bfc08302260474032837702fe3aac74481911d5e039c1a28fb9040a3a5a0bfc083023a01941bb82c31d2239c40bf8ec105f2437c3ba92bd13a637420bfc06506ee1b740bf8dd11d3e005499342c381060474161831f1cca312c89b8c651ccd0c7e07386710226020c0328377040a044c2ee82c585f2193486f42c38106047403282c30dda039c74a8d4520ee00443978ea28587399473a913702fe399a118c6b50e79020e03283910106132405c820b0461020e032808302fe0ddc08e820500ca14cc37b846f01760fb492384290fda15a41088159122607ec25f920f0ae508c6004892b0b020d642e184f1090d081610881b983f207ec1a884df113105fe03280a987660dfa041c083037205fc0c880650462082c05487551f4502a6032820b0172132c1bb82c301520aac1028fc1058a3822054cf95015237f2162c01521490b0e7c58f7d1f0e0bdc1168b1908e626d2118c2811e6e3cc479782051e59082e299820a810706440dc808304620b0c03280b909960ddc18f87fb06760b1450d8e2f0ec22df4786433b80ca0ddc11881910372020c161831f00ca02e42658e33002a0ddc820881f251d0c7e7ec8fdd058b0bec16242c38eaa4012118c083032206e411882f512460b0c16285cb00ca0ddc18f8ff685871d547fd42318106019405c84cb032206e41bb8231058627a400b80150a310b0e2e5831f1f9d08c608982f904c23f4481180a9802a1ae2041c19102260c4c0328377037209540bf82bd01523cec7a48f610ff60bec55f8755010502a612a823105ea248c4ca80a884633ce47a88f55055608c417c8abe8373174c032811d0b0210fa0bfc2c300ca0ddc140819108e20eac0bf81b906763dfc36a882f1db50cee22a80170cca4b3c102925e837306e400b80150676062c6ef433b855a062c1308ddb21ee37720bfc3ab00ca0644161828102fe0cec22a8f7f0da61b5222ac45524da08c411486da88ab3e2c3258f7c8677004400a848306d218646bd8d6f08ae35c20bfc2c3032201941bb817f03731b9c3a781b906761fec5e9433b9f8a3f644158fdc83730ab43ee81b905ea20b47e8417f82be1224032837703220b0c0698281057a09541898011002a05fc0738da504d211546c682b105f62afa0bfc0d3057a0a0418982ad091a0cec0bf88b109a1123603283690e16291c0bf88b1085243e2244c065098a) (ReplayFast.packedGroup 6 0x2662272d0671b7a103c51b44e3880a0262270d07d0b41137e25e87b1052913562e68b3689a71cac2f544318b5210c48a644d18b4a16bc26680c4899713fc21044c980e6112a262c717158d00f627d803d0221130e04988f0897f145425f4483807e120a25fc77f239e431a064c2f90a261bac37386e50f7a1dd439980c90e91108686391050599032609080c9084112ae2c185388483090409d4491880a045a161c2c314b912361cc913889130fc41e386d8890f0f1c242c3f123290c9e90c83270c0d120e05d853307da491c222858909a10e76208839d01c10f461e88c2a88e7169c2c4859101890dae991836a86fb0dc41be825923810d1e174834684c70ab425e873d0cb2182c5704231897a08c20c8c2630321115e3ce8a368833423c474407380e6106222ac639093e1f4a074c63b188603a4248424f85f6093a229c3ef080a0f9a127c24f0cfd112e2998491092613ac26a858907d9109623790ec88470e543e6849088370e543eb41838c7614c40c191c301d303a42b186a713351066299816d11e21bda039c3950a6601ca1fec5cd13010c96373832480e701cc37b43d58f96145a1e7cc2f074a1e821dec6eb0f3a12d467c839b17cd0ede8cc853711e10ed620783ad95a60e761cc8b62870b1014569436f8022229a1b2c3c70142105c11691f886b30a7c1db434f8452045a0b5c4bd02d5023e880808e868b0bdc35a864486770a7c4904117801a045a182c30521f10c963b082f703e61b9411190930bee47ea18fc4170d510b6e20b89e285b30bec4d4412b8256235a162c49706510856010841a82570ff42728215025617fa161d14515b90af6202809f0d810a06182845907d109b615685da84d3172c5944253900212bc065424185fe056c09a42278c620f3c390420b84460a7c3cf420587aa1c820eec0c30259076601f83911b7644ec6de41af82da1d620bac50f0efd04de37583f1080a2d52097c419076a2bba085c03f15ba451c04b817509a503de1a48ab70386471203ec49705f226a203bc497135101d600d80ab0442488c3a280770802450a033c96109550196156807d1e81010e89d903e807f01d405c84c900ca076401f842d026e48241de85c3025e123a01fc043007e019c053404383b201d4264806502f6010c27484fb0195019e0ec803f040a40d4032807509922b4401f81d903ba08142e58801229e03dc033905f226e405a033c1d9090a01d4033806481ef00fc1028fec807f00fc0d583db03b2010c10280f71f46076407b848500ca01d42648ad1007e02e41ed82050722410c81f8a8b0a2a1ad42e58e310efe187c8a787a5200a10142cc87df021503de0328075090a0f6c0ec8205007e06ac02184c915a203dc7df8fc30556172c4009119229e019c7cb40f780ca01d424281d90b9620048a78067007e0aac0328075090a0f6c0ec82050356010c2648ad101ee05740d79069226e40920bbc017002a376207bc075017213241c880f709c2135c8b2857680cf05dc270404380ca01d4264839102da04940bd804305b20ae41ba8357069e027404a8067084a02d201fc3db03b2081401f848500ca01d42648ad11ff63f6c7fb85cb1002453c20280cb24ba3e2201fc1dd00ea13242748543017201941c88009007e00f449f809301ed081624280750172132403286391376123c2b8916302da02fa0eec075099201942a1880119de024c27041db853e010a0ecc42300e9061e09f80c082ff0e0c129416b8562130a0a8c1510271042e315860c80eb019403a824102160b6c07383910b9605ac4c08f5e82d70e44108898103f2088c5e9874f1b462cc4787410b80ea042c087c2ab18c9042e085806500ea172c1c8824113023d12085c075055a319403280750b960e44073824111a626041748ef50ea2362203ac5cb00ca01d421c8ad1120605aa03ac10b021e3d241368f5900ea3cec2e58f5d090a3d847af817f0d123cc2084c78b0fea0422087c065090a061c087810b090a09b42e581d903b640dc819822b17a640d43a5817f0eba201c05341db8b96042c03a8485021e076413682b1057a0e440ed904101ce3684008903f0c7205fc331831305f614543758b0b0f5a15c48b1928b07422c1a0edc1d900ca172c0858485021e0ac41158bd3170a1d3c3a5874d03fe42143f087bb03b6138c08781d904562f4c3a7810b090a4c0c6d241db8ed21504257840506ca0f7c1f783f10e8a38ca0ecc10b021e121480380e7129209b47ff85cb03b205fc80241d99f1a145430486eb03861eb40b0877f1c35043e2428065021e061e21c8ad102d71314096410f821601d47ec810b00ea3f141368fd5090a3f742e580e704d2043c7bf817f1fb5043e17d86eb102e043a085c06502162b442628439090a04b668786c50e81042e0ed85cb0556042c096848502d605fc0c3822b1eed061e3cf8f7a82d701942e581db021604b424281dd04da0aac03a82bd01020c4c0c38f351ef20bd46298baf16221dd43b882270d6e1cd4408816b0a2a3daa0b5cacd02d60484229867c830f0aac89b8f3705ee1ad4588412d8216076c15585cb00ea0af47a8848503ba3d5435a812d02fe3d4a096cf55040a3cba085c1db0556172c085818721ba05fc005812d15e64bb483441878216076c3aa80e703b23efc0c38dbe83b32bcc00582ab04560762085c1db0556)))) (q (q (ReplayFast.packedGroup 6 0xa5c6de82f724c634fc97d87571ace088c11584271b710a5e11e8e4b05ee498c6e78bb71c060f1c15590bf0c8a1dbc1e18df4847b0f1c8a89323112a1b9c3f887910eea016c0978c53055612f475e8fbd07863dd202dc6e70eea454437e82f7225a1d5c88781ad006606dc063805b075108964a48de51aaa3c9c0e5c3c72646205c08a416589721b92083c40707c2041c1d441158dbe1bf4373877505ee44b484f8c170eae443c15282a1044a06b4101829700661de40b24089811225240578e211dfe407c8008d93078e04547c9813f16fa0be407687f10eea4bec147815d095e3d3c14f80fc822b364c8008e211292045480983f1104a1bac1b7901b0f5a10141f087411a2213fc2868556822b40746c983c7203e3bfc4a482ab0b3e3d3c08a81cb1d3a2b4c20b823d080a15ec80d41cb886205b43f789d1017d045677f8d93078e0aac2cf8f4f1956388408a8949092a126424d83a108623a742b88ad3081610544f48b09112a1f6417881ca88630aac0b6843107861dbc85f82e9157a488429186550cd60a021e1d07d20e20f0c51b44539b3214646c8423d8dd61e441e3836f08a60ea20b3c3f905850226148808902ce2524057819d182e0bd42df419d929240f46cf8f9f05f60dbc3ab8405044608ac3e04167815e06740b38e2d2062367c1f883c70db24654370903b1d5240e4202829b0532344411e8d0e833b059c81d829b053206722bdc52d025906766cf83c712920dbc3f8840521f214b425e812d1eb640e40ce84171d51154e715862f1c65059e148816684ab1ecc6ea40af92920ef2044c291129202240578254889f125c91e86a9014e143c7cc4255a03e40043778f92815f02bc77c90071b1a386c7c684970e9242cc46140af929202bc24b82551c4e1bc46fe425585be366403e8d6e815f3b643778f04811302bc12a82910e860a6c14c819d01122524227921d1e9d113e227828b05523b1c7aa8def1e9a151624b85198a1e212a227c76f0eea41f4227857b073627aa227cd5f231e37ba12ac2551df240046c682df892e0a161e3832884ab02bc148825505360a640ce86c91b263d3c1e3859484ab0a444c7901d0af605040cf82de833b48842a9825482cf252444a40af82ce06740cf8005052225240d5844f05360a640578255050a022677c90011b1a02247a44285877a195c7a74255829605bc2a884a7224902be31a85f30bfa433405782550509113e802901d131e0a442bd82df9ea62524227829d05be0b5407c84af0a322dba227c337066a0cac2ff813907de13fc28c846482cf044c08a8291129205043a1829b0532113c2a28ef92002326c8038d8d1c363a5c7ff84970b76059a2a2c3ab129248742cd8d5f0a8a0dba2cdc16f16ca0a7c89244638ea2401204dc5c90c521894286834301350c0e7cb8d97204a389480b83f1232618820fec3770371027618581fc812b027404a84630b3507f60fe830303f117062e0900a8eab00540088d248ea71b9437182f721261d744114751a0863ab496a8fa28db7143c17b81f10f0230943b044a38db6330c28883a109451d16110874524451d1e17d85150f011d1631891a68e87409480e90171c4a0fc42878015212100ee01d80908e7b08a4562473581ce3672398c0e71b451cbe4b39004883f478c48382ec811f105c04740b381ce05848bf91ff03be107c059472b976e3eea2f2c5e51ccd1ca610b81a48d73395435c8ea08e2f1ecc7594711802a3872387d00b008a3d2a376d06b1b711b6e939870e8dab0aac00a931e8da70044947448d881e02443cd9085091a0ec2360c015251d0c162d38304889f087422746b79f1a02447d042b185560ac47ac46a98e1e1d2480c46898446222233fc357043919f671e8daf1ed241540068af28cb3463c6bd4653880a34422f8c74f0eea48022e0c37720350c0e1048303029516f6097902e82a30dec0a84423816e108a2b8c00d0b81153605b8570829f02dc0a74073816e01ca285c63912711416111854c89f308a43718757156e42243b944db8a1e1b8c37590890f7a0f841d0914a885f143c32943d18c62172c2f843a58db20e9407043c988220f42117c42f0c620bb48f184f90e62116498282c8811f28dc050808e82cf10443038117032e038490c85050a1608bc0b384db079216f2326c639219908161bb85cf044e335c40082048b0f161c0c245df8f5a177a322c4bd0ff2437a310c7ad251508ee40d904082a708ec2358152884b18e4212432788220c9a30cd2450c3a0ba479144ed8c6e14dc561861909d9187e20280588c330e4c884460d882e28da16dc6eb0f3a0b6a305c547044d182627f87ec8bef14cc21a44b98e66424c25c44358c7210d483744b9a166048e17c85130b56048c147433b89724442091c33b02451776209822d096207fc5ec8a710eb60fbc3ef87470c85170605081b6859700fc16545838142045c0f7808b04021d0a025c495009516060718ea88af30e640304577881e2b1a2b9c4ff059915c60b6813287fb0e541fe414fa1d6454c29a816d0836131c260814e8ad3174448141518a4a064c0a84563804e40b22a6d085069514ae2888027092a308423c83ef0f6e4ad430e43058a560c122a4c495004e1f3a2a1d08707c115061e381b68a7b0fc48cd4519878e365a278c5b1058512ae50a84aa89d7160c07544e98202) (ReplayFast.packedGroup 6 0x31e37387751b6e0bdc931912d25f61d5c69e829f0d123592052c395129236441f886171b2e18e439340898066001c4a48089023e08f413080c7078e072c14b83ad074a1b9c8878757182e101c3ba825f05260a3c10381ad0ed602940db42979bb22ae406b86eb076a07fc11187ad0696379a11ec395047a38cc7158e310c724334717822b081e28dc22b879721b642243f081f310a20f8a11ec0bb078e0eac4a486eb0dce0dbc3f887ad0ec2101425781cb076a0e9411e8639092613fc1f083ef0f7212bc05d8639091e127c6e880cb0ab908f67288e4d25363b0a0e5c3951c8a390c17b8639219a05ae3ab822b1c81047e0448033000e0e5470f8e250c724334057c8251c45022604483c70066001c4a4816b015e11c499186e70fe21eb43c88761095e047c1f8877f01360ea427f8495091618e425e90e6823f0e5481b80a7206a0bec83686390e2502be1e380af26461b9c08f87910ec21dd400180b900b6340c4978f36815f1b9c057811f0006330a0b5c0890066001c0e580bb078e0e541d5894926460dbc3f887ad0f2212bc04d8f09206e40d431c848f219a127c81991ef019605ac7ac41cb8176252408fc3c7072a4c8c37387f10f5a1e443a784af0136047c02d90630c7243340839060823f072c7904089878e00cc003839501123ffc1f89005232a18e438a4089878e252408f86eb0dce1fc404487ad0f2212bc1818639047a000c05c85f11eaa3d342cb8f2e847b026c2499019014e13fc173411f878e0e544a480bb01121bac3f8879d0f5a1e44257809b2032405c31c90cd091e405424f860d1d3605ac0658f4c81370fc43bf82fd075102261ca8efd1e06209431c90cd1e0100ce0038949011200cc04d8d231a5e498c68b811f044b2edc68e411f8a6601cc0b48d1b25e634aa04dc0890066001c1ca809b1b4a08946b892bd05f6047c3b085c320da1afa112c46f023f490c6d1409b813625243738775176e01846bd409b929214cc05d86e70eea10d46e18061855644b2019c089000e252403080331c62026c13080c78eae0dbc111822b080a343c717409b88e22d3c2fb4033878e026c130811f044a035c37586e70dbe0dbc60b87910eea1bf4202828f07d206b41f780c7006508961ca8e070c720aac866909d0456381208fcbb71bb1026e05d853307da10d42028e51146e0bdc3ca40619292001c0448225078e4c8c37386e506de1fc43f3874f0ec21ccc20284af07da08f414b813f00c212f404d86390926123c27f90e3023e0bec0ae80bf1ec1026e2319043100e286c81f82230135018609f86e30e0a1b9439980030bb243e41f484ff07de438c08f806105f6057404f80971d5d0a5e1ca8fa318aa31647d286390cc608ac8359131215e1ad4204860f05460abc0e28203123108f61ca8f111e1e3b6c4038639219a3c32112cbb70449031e06383a8844b0dbc20283c707da1b9c3a793230f220e54057805b1f8618e48668fc1020f0aac83540af83963b9a044c0891c3637746908e27000e0e547128639248643342378e2304c205ac85f8def0ee202e440885730869022600380891b1a365c921846f1ade4af438590c08113001c4a480891df20f1c4a490050c72490c2378f8d04fa04fc3f88733095e12f47a480b90e4a10d40ae878281130f1c37586e70dc60dbc3c8874f0eea1c1420283ed011222540d982910386068c0ff83e907de17141d440899e0a3b6417c90be800f02bc04480e3000e252420581071b3e1b9c21341078112038c0578225081502be04480e3129208f405781071b7a367c0cec2ab25d9041e00189490bb2038c1e3810705e21604716819d20621b041d69039080a03ac09640af815e022211ec08901c602bc18f823d052e355211ec08901c602bc18f823d052e379211ec0e3000625243738d03198608f45c040af81c6000c4a4857d200102260448949082a10340578d9f0dce1d3c3ba8427000a294a213c74f1b7645ac15586ec881b105404480af044b08941e38949020e10c47168e3f104a0eb420686eb0dce391c20287ad0f221d843dc8427159110c64a483c7044a041c99186e706de1fc43d687910ec215d421883a9084e1522218c3ef07e2416c30e864303fe18c48579058884f101433884950932126c1d0802720b633f46808825080e0f8483287851a1e1f2c11180d70a2d041e6f28c1f18363c6c99183f1075a1fc43d68791020d08961e38949044a38b4991836f0f2210142a48426844b25242188e49004e12541128bb71c0510c61e3894926460dbc3c8840515861cac0138495084f0ea41f783e8882b0224057840b9c4240046c983c712924074133840b20260d1e1f8834688170aac5b2829111e90d1e3758791075108961e38ac3233210141f78a3710ce0ea2044c949011202bc1128e2d1b3e0f1c0ce831f20620fc48ca86e1207210143a08d0f04460d1c3ab431f9e1606744a4831e82cf059c1f443d58af643e218fd03d1b3e0f1c716915106de1fc43ef840507d243e41fc852d097a04b47ad903905860c7c7544225815e02244a48225052e0bc46de8db105ee4b841d687570e3e36e2178c2f11c9638fc17b92e1075a1d5c38f8e4685e30f1c8a8932306de1fc483e87ad0f2210142ba805b1a0a342482e83f109ca101c1f083a91a1e126424d82230f0a035c1ea405b85ee016c60b42979292)) (q (ReplayFast.packedGroup 6 0x4b8488787570dd6177c71c404b8066001c4a4804b00b6017401f86eb0f5a01847858f1102ea3c22030c03f00c201bc81e9037092e172c1f880d196c602be58e8be680df00fc0e584970c5e06dc81940618dd61e442e78061092e2f9c2578ad100de0fc45b1833f075101be75380af07a1018601f806f206101764a49027205e40b41f88cbd19721bac3d6804120520e5431c90cd00c240aa02dc9490212016c37587ad0dce1d8402e819d1e563c841158af322e21ecc3bf87571daa3b9c3e38e6080bb01740378f2080bb1bac3d686e7102a0bdc9318115221e1d5c1e281ff044605141a58e5c80b7000438c86eb0f221b9c3b0874f059600fc02d819d01a2125c5f384af00ba08ac83083f116c6172c58d40d18dd61eb4373876120ba419c3bf822b15e645c43d984ff0eae3dd47de81191d79016e00087190dd61e4437387610e9e016c091849717ce12bc568813700bb1d5c0d881b503de0a1c06780d1005a01741d44137844608a475d81371a1d048e01f905d00df0fc45b1840507a1016e37587910f5a00fc17b926300de016c8878757078a07fc111814506963ada084c9490dce1d3c091810920960fc45b184051a1e088c5c4412392921bac3d686e70ec20424825867d20aa1dfc11586d322e21ecc27f875700063ebc75a811985d229d2084c9490339012e4a4804b02120ddc01f86eb0f7a04640d6903d208248f45fd822b09fe048c75741ad86ee00fc0d681cb999233140309038835b1bac3de8377247a13fc35081ad036f08ac3ab85cb023d06b67558229024731bc08b411f8dd61ef437387e5092e48f45f384af0cf209fc8a341199e22303c60980611e190426783902f197a32e41c986eb0f7a40b4030902b219a18e48148497247a1d2427f8f9b02d20f5475280af880a0d3a030c6e70fca1d843a7822b226242bc35a8757158e07140e382030c1e0bcc084404b9292012c030915120e20ddc01f819d015e041c83340af8dd61ef41bb923d09fe1a8415587b3036a08ac76040718b96200408c406186ee1b9c3a789e905ee041c795404b9292012c0ce9057176e490c2378fae80972524373877500960184828404b9292012c02286eb0f7a48f427f86e70eea01bc2de8f69176e42fc75a8b831f5d01be37587bd247a125c23b856f00021c6440787910dce20543ba82f7225a016c281828d221e427c15282a107960f3414982010f11012e373877500c23c62019c007006638747138e1b1bba00fc71084970096387c6b0914a809700fc7108e27008a37bc2e58801218604646fe4033800e2524019804b200e3be47ff8ffd007e4b94800404b8066001c4a4804b072a00fc77d901120120fc437587ad201e1dfc945863909fe3e3c86680bb0fe6403424988e9095e3a6419780711e95012e019800712921b9c37587750ffa1ef43d6804b00de407c80983f107be1dfc2e582ab217e101433c8c9c80df0b2c4a486eb0f221eb43de806f092e113c23b84af011202bc8a587eb1ea902be3f58f4c8113172c4a488010782451c06580c5078a10140ae83a9032e0fc474d407185522db2037cf0502ea3bf2025d00b1df6404436390088067001c4a48033007e3ff4373874f0eea22540d990bf0522070c17484cf201e069c0d180bb0a6601c483740338066400477c8ffd06ee2fec74b827d0ff642cc08b8caf247900ce4a480330dce1d3c2e5804b0b820f748b48e9c8097252401985cb05961b9439986eb0f221ef437387750e9e0224400804b092e48f45f384ff095e1a848a383c1018a10141e2815d0752065c1f78ea3093a048c73c404b9e0a02bc09183dd009500ce37587bd0dce1d3c8058efb20221c3c24b923d00fa2f9c03781b309fe00cc0e190f9248e16440b6822f0889046624e83e507f61132019d00b01c648f401984ff11e1012e77d8ed91cb2012c2168166815f4a8c77d408986ee01148b485e480973bfc0228ec680672bfc8054007800e2524019804b0112348469180af1a4e0eb420790d11a5502be1b682248113012c0198007011202bc08c8d9d07e243446d0822b06f2103c0ff84b11b4504664a486e70ec2031c08c86c122e2000c32e80a682332edc8688d76818f02ec29a90d101d102be31d83950a6202bc6a78b7d0ec2368c92281190d7d02be4a486e70eea0db42988bb71af2029699692448113012c0038033014a14c46cb87ab0942127c26e8972809700cc0038949009602bc04480c71c5643444128e2e818f0f1c3f884af21d61b9c3b080c7104a43445db8e04818f029c86891711c8102be0448e1f21a202ba025c033000e2524063811f01120f1c02586e70dca1fc4784874f0ec21c74257903521a243ac0139033014e12548579131214607fc0e182910345047e04483c700961fc425790eb176e029a063c033000e25241e38089018e012e1f886eb0fe21eb43c884af0efe0ea427f804a818f0f1c31d83951dfa171c37586e50fe2405c3c8871d095e1a9c01390eb092a029c85183a905220fbc32785d50c85022630f836e8067001c4a480330112031c6908d23033a34ba063c395014a031c6d28d9d07e2368c31c86bf0456103c26240c7872a252499186e70f5a1d8406381ad07e20eb430b8405023e3b0c94582231a1e35da0d6c3951b6e029c6da88070c721a5a063d3230f3a0e5406383b5033a047e6e1864d1b81) (q (ReplayFast.packedGroup 6 0x1ecc6a1405d80ba259c696405f89e20cba02ec3910b962d1402e84970b960e444a4913b1b6a0aac3f587b307e235a46a18c21100235e408c80cb011236fa02ec6710b960762022c9491b1e017402f8da9008a358c07181ab1b5a0e4c31b80270d4e45ac47a87ef062e495c4e880f880bf0db45db8d7280bb34946a88da707e2017423880e3092e30846b98dad1b4e252427c80271a76012c30e8643043e18cc31891d91b5614bc579843d0586358a02ecd251292045202dc02d000e016c6d28d8d1a46353c6cd803f1b3e151439a83771b4208ac6a7803f1b3e25242e58bfb00c234e202dc02d000e016c01f805d1b2636646a68d2100fa125c6b78453008a01c46af405d800e00b402d805f0b96252402e9169025e351202ec5cb05ee498c02e837722d2350202fc007005a016c01f805f1a5234646978d27092e1b6c021873b03fe0fbc3908d2a80bf017c2e589490116356c6a992630a7a143c69884af228e2b4420283451aad022e4a4808b1b6e0bdc03e926305561fac57080a71a7a359411581191b65022e24b82cb12920fc40218c211af60aac09787eb1a8a35ac0b68801023203146e08089895e08ac53d87c715c1017e01f8dbd1b620bdc15590bf22e644643cf877503fe14146dc405b929235446d78d8f1a4a0bdc93192fb1a76358c02d89651b4e017c6d480731ae636b431c90cd226e36aa02fcd2505ee01f46b98167086601746d5405b9b5e0fc46d680431b520e5431c90cd021236aa021c4970067139c020402d800e00cc01680430e5e3ff2021c02d0066001c021805b12920ddc3388bfb0df2259c35c405b80b6259c712405b80b60e442e5913b059600fc4a4898f1e06405c50b8ccb1f2e1bac5f38f530f2212bc044405b807e259c80e404392923874021900907261e9c807849522d6403415590a51d321fbc182810d09fe14c4805870d1185010e37386eb0eea1eb4807877f09fe0292016c033000e252402d805f005a041c37386eb0dbe1d3c3b087bd0e12047c1bb803f0722172c5fd896700863ab439e87cf19a2335489890af01421a7c5c390e5011611e40e382030682046c2c1402d9292001c019805b00be00b4083c9671c6100b64a480070066016c02f8949020e000438c86eb0f221b9c3b0874f007e0e442e58043226242bc0e181ff03460a444b387cf206a3c3c06783f1005a0ea208fc03f12ce40ea083c6eb007e173c40287cf206a40ec1f880af815e2d5202fce2900be0e4c816916b205608ac35380270c6e3c1c8a886c10eae41c400182e917a60dfc3f78c730d223d5c4e8815701f9017e8168027204e38a437386eb0ec21eb43bf84ff0c324914351856105d212940f990d1045640aa02dc0331292016c02f86e70e9e0ddc5fd89670e7a2e2202fc94900be041a08cc16d0722051421c8276820f1bac3de86e70e9e046408f8967020e393208fc805165a11dc3d984af15a2374a08cc03f07221a4c724405f929204642e580010e061b9c3ba874f07220aac44a81b3217e06d40e281c703d208ac02f811f2276417a08fc6eb0f5a1b9c3fe83f10efe2d8c0c48405193904664a488050dce1ff43a782ab0f6606d41118361080a10e40a68eb880b700cc003894900b601bc08c8e3701c601146f9811f1c7208ac06b8e01158646641db845d02e205b4222411f929201bc08c811f1c6d04661b68bb71c0101be6f086eb0f7a38ec01381191c6e01bc91e4119a1a238e4579812280b700cc003894900b6252408c8045023e048e37387750e9e2edc15587b3112a06cc85f81b50522070c174822b03463d947d58eb1043e488208fc39312921bac3de916b141211e427f81690e2d046637387750e9e047c0918531020e0462091c1072099047e1c990d122d6413a02dc6eb0f5a0454238811f1e261dfc27f805b1e2d047e37587bd022a48f427f8123023e411c824822b0746491208fc6eb0f7a48f424b847709fe000438c880f0f221b9c3fe87750ec21d3c1f8850116c60ea408c811f045644c48578321036a0714101866880b7016c01341238dd61ef408a923d09fe11c42e48123209218c401386190ebe179c27a87c48247180c37587bd247a125c23b856f00021c6440787910dce1ff43a783f10a022d8c1d483cb079a047c190873f21de0d8c55b8349170e080c1008668823f1b3436882ab0cc1045608a90d10dce1d8408f904722e20644053411f8dd61eb437387750efe13fc08c86c1000603a208cc0a520a5045637587ad208a413c3bf802700df13fc02dc61900971a8c3e24033800e2524019804b00b638cc6ef8e29007e38b424b855306ee38bc2e5822b17f63724030c11f2561016e4a4805b00c20ddc0378deb1bce042617b805c80df01bc5fd825480df0ddc0378045092e498c17b86e70dd61d5c5f387750f7a08ac257912d0e9238146e881db1bed01be17b8377007e01747234061807e25240308de51bd6378c287826880c300fc4a4806f00c2392c7278e45092e1ecc5798a171baa37e45f382531c11018601f82f700c205aa037c03f00de392c24b8be7095e2b4412a406f8b9e00fc93180611b9a2b4421c863103b9018617b92ed182e443c3ab82a505420a4c12f82070ece4b943f4405b929238f417b805b1c72017611590d480b7378402d8e3524c6372c17b816909fe38ec2e492431c6e394c85f405b85ee) (ReplayFast.packedGroup 6 0x6ce14c81b2838b20cc0e283bd206107161d98211106601fc31c84811b3a338c1e38f59038a0c6c3f88ea7095e123c24984a109b214fa0e2c211090236749218639076638ac48981f90446023c7538175013a0a643368650816300ec0b590331c56001c7ff801b0d8100ee01d8be3008900ee03f813702d600ec12081c507e202c430b90390f7e18bc82040b182d600ec03f8241026e07141f88617007604dc0b5807f048207141ca8211090218e41f890410d7e0c4467183c70cc63d74370840523de2b7405882c2838b08447178e33081e12046918a370f2e1f840fc82230aed00ee0b58137038a0fc401d81070c2e400a01dc00702d6006c0e283f10b720a4403f83950c7209540138191092a23bc331803b1f190956003816b003607141f8813700fe18e430b839520820c4486e8662838b001c00d81c51c3505ae03f816b0482089e1088631044e16642d4812c8483084401381e3025d05ae09b8b2f000e048c0f0816a83c70ecc10885090a3a474c30e41e18a1601fa0ecc29111dd05ae04490008293078466d407f83b201fa08fc149003607e40fd91d50f0e06a203fc07f023e37a40b581e31e1d01fe8f4807e84530574120411f80fe0e3c03f811f035608a4129c37704222fec124c1f903f60d4412c8275132108a603f8229021e40b2114c07f11b6002c11492c300fe084424082df1b4508f685e871b214508a603f82291c9240ec00992c2845301fc08f82110766050c0fc81fb06fe088c1a8822905d20c3c4c581a3038606c43a7874d21262df485f8e308453120c112c5330dee130c1f64143872643343188142840f006c03042038026443208fc07f071e047c419903503c74b0c03f41cb83c647c208fc1cb023e01fc961811f00fe40ec03387cf04223e8c33b8acb0a1e410a0f7c93501ce04320f4d02901ce367a0eec2f9097d072e0e581d9871e01fa0e5c07f0396047c96141cb80fe0e3c03f90351c620fc401f902d0422236c0fc801b1b460f1c24286d9207e0924756410996fa38ca03fc07f0212062c0224109a00a01fc0c58108838f039c00340f7872a03da03fc07f1e06071c91182910396005c44a41cba00a01fe0e3801d00fe488c0b082210d360b7414e8335039607944d341cba446058416e829d06560cd41488221003a29bc4a4903513a601bc053854d1ed903de05c8a8a80ff072c0e381d902c20794911816105ba0a7400e893b2446058416e829d00fe0cac4e98335003a03dc2a681db1f5a128c82741db85961a9207bcf730ec63d9a03fd22302c20b7414e832b13a60cd40e182910442007403f83ef0076076c4a486eb0cea1eb411183e1069613fc07b81391f7d076e661806f210a228449441d9838e05840f289492446058416e829d066a070c110801d00fe0fbc36f86e716c641c404884050362088c687903e8397072c6a481c68397071c0e5922302c2088448182dd053a175c19b85fa839700fc0e3816103861d140e581d91e52252430241d9803a076400787530da641a20ecc01d1b7e12346d641cb929205843a281c30c0a40fa0e3c109008a4012084c007008a04dc084801b251d04260228007021240fa0e2c48d1c5d06de86e8f9a836b38841f89012833b0074394408b811606746aa41b383c6068a0d6c2851b2d067e0b78550833b022c0098d288313144c05341678026059a0bbc4050e8204b4286858b0b4e03120bac42302da1564392416b802600346ac4169803649620b3c00f1a4d020e0a5821d0105058e0ae87590345041e0038045020e0224022800700361bac37387910122058c09190330f7e0fc41d6838d17cd058e0919038820f006c7839029204e038c1f8811b0bb23e6c7528107205902260228089026f005400b8dde811304dc022800700360224003814d80361b3a044c6e7012240e42ec80891d5104de02281371c66377c71692e51c5504de0228137029a0ef481d414d808a001c09b801b0bb21bac37387ad0ffe1d3c04883bd207a40c4754903907e20f84945853b0b6a2e4408341458f7e41043179032826f40bc78390290a8a409a08fc015002e37a2086c015002e3782022c045021a005400b8ddc8237125c61041078036079424085b919be472c10e81730aa20c1c18e8355111e09ac2558a1522f204d2022c00701ce0112037c2f5182d011608f806f0236001c00d84810b7207fc14882c1026e041c1ca8045002e05dc6f3836d091a378a022cd030dce02440224107890207fc2dc82910582006c083801708b633ec56f8de7091a050441941378246001a07bc0e31ee101be08d80f7000e12042dc81ff05220b040378e0101c602ec71b406f8036378400b814100dd03de07b811a825f012c30e40f7800e16e4148801b03ca472c00a8d030d82305c17482f502463eac7b2922101ee3ac2091c5b903ca1f0c08441198036046208fc00700361b5208cc1190ea5046e003810d167a04660f28436822b305c40e910e821b041c0034109803607942dc91cb053a0b841764107803615f2052c9a3221d022e007800d1bc9022621981690cb61d042c286c4808f43a40b1804705d9018605b814080bb104c08b405b807e10e40a28ad1023203ac8fb40459c0a04946fb402d8c6e16b4353861d0c86067c7704007800e00b402d80451b36259c398404580b600b40038045130601744a48bfb12ce))))) (q (q (q (ReplayFast.packedGroup 6 0x133203fc50f031100ee0b684d1065e13ac29c40298502146c1644021872a43d431c87f302da1c9426384c102b202b401440078076062c003821100420aac340402180fe00ec00381ab008a013c010803586ee08440fc81fb06a2172c5fd81b303d607f41be8259056e0f9431a83d30bd5008603f803b000e0114027821103f2088c08f83b3006a377c7838f0b1a9e3c441e385a1096a1e6445690b30a9e16ac76d891300f606cc0108e5b011e3c32027c21103f607e428488f504f20a643c34035835601fc01d8007008a08440fc81fb06a2088c313800b023e0ecc0d982b9006a01841be81b904b2013c15b92dd0c6a125c0d1815b23d617ec1f783f90c8e17bc1e283d908ca169c850860880c308dc34140358356001c01d821103f207ec1a8807f03660ae402282e90446047c1d98131046a0c2c01a836706320bfc8e885fb038617841fd83f90c56195424a9255094a27442d380f9030210140d8874f0e9604243f086111c5e40e44d48fa0809f40a47168d9f2072023c7544045842207ec1d9863924860dfc212889913161abc9598318800f071c02280070036013c77c80610112024478640898d82377a030c07f000e01b401d813700c214c40414061884a3be478883150149013e03f800700da00ec0308027010614c429084a509ee13cc00d81e5009d020e4b983552489018600b806101123ff4597900080db006c0a4808280c3001c00d803b00fe18e403085b909020a440ff806d1c363e3447783a1040501b6003803b00fe006c0f0848103fe18e4030801700d9024603f80890c6e19cc01d407b82da0ce404a8551013a07d40d9406d8dc61b9c3ae809104761ada030c0610176112a01dc03b01623c2403681c5016200ec0db8f0880db00ec0588f091e26043c0228161038607946a983c700f601b478d407b807602c47898f09021e01140b081e51aa60f1c4a481c30442007477e807f08e20e5431c90cd1e3a08ac89880d701de1d3c686809f0f360c8c03d891b07de12bc87983a8821f00ec058810f1e1102c608880b1038a02c41c8807f0b9644ec088811501ce00fc1c7801d00763be46a789491e163c4428786d30c0e194c78640b182ea02c4088417580760444110848100fe04540b081c3071e3c1c77c8d4f0d1e0f1c78687210d163442088c03b00fe04441c8803f0b9644ec0ba822702ce043c7858f111e1a10bc72d4175838e04420b3c2110366234c0fc8235061600d41b3831923a217ec02585e10ca904460b3810f022105ae10881b311a607e411a830b06ce25b418c4167808a044601d8ddf1e0e044410883f102ce1b841e384811a9d059e208840f1cb61acc786411180763c1c6ef807f1df2001c24081ff07e20de478685c90246490c04440af82ea123a01dc16b021e00ec07380af02d60e3c0b381ab00fe08441d9803f2062125c0d981e9100204440f791b5057107be98680f883d302bc0b5838f00fe084401d860b2066090481b803f20621cd415885db1eb1076e2f981a2815f00ec0738391075601fc2e5913b02d60e3c0f78227021e0e4403f85cb227600fc1c783ab03b6125c0f48e331b4a0fc48c980ae83d30e3c287914b0f6e4224408877f1c5e03c416641db84220e3c71681e9207a40e435a81fb03f20ba41119193033b1f9c40b860f0cf618ac96c416b82d600ec0ce81c5803a076a0cec07f02d6045400e803b01ce25243b1803f075607a480085d90da63aa481c84391a2105ae0e3803a80cf0be4210403b80760074033822102d6251c813416b8076088400e894700760584033816b206212d424b8b6f078e3b4a0b5c161038607946ce89c901ee3d62033c03b003a019c00b857c822b007466f8217033a06a40ef843a80cf00ec033811502d635246cd416b80fe0e3c7fe801d0da6051481541158076352401d8067071e04546c683c702d60b14800416b871e36341e390d101ee400c7a4840f07621e4c37d92ef1629045601d80671a92007403f89490dd61b9c3c88091022a05ac6d09039078e125c1d4819f8d4e0884128416b80fe051635382210ccd04568688da101ee338c7ae410785ee005c08a40b1803a08844a3406780ce00ec00b801d0af9019e0338d490075019e033803b071e366c007902f01624b9481440b19b36007403f8639072a3ff400786e701224334815406780760e3c01d8d49007602c408390071b1a40040338497079216ec7c6914b1d2e3d243da907d07860d6448d4107802e007437586e70f5a02440b08221038619d4111834b028a40e2058c03b0162041c07b8f48820f36341e3807f0c720e540b090cd0386400c58a840f0e0102c601d80f7002e000437d807f003a1b9c0488639072a058486686bf0386184c7ae403b807602c40db9026816301fc0b580b1020d04360c9819e820f07140b5803b021a01fc7148241020e3ff20e2c16b00fe02c40b5807f21a200ec71483f1004e090424a8007032212042dc8f9b03fe0a4411e416b807605ac0db8e29205e1514814416b82d606de087804482d700ec03f8639072a43340868e29205e40ac1f8816b042212046cd83111f3607e41118e2923261b9c3d6874f0efe23a45e984ff1d4a108c7ab416b9ffa001c00d848103fe1d1c0db4083843a09ec04140b18482011201dc03b106602c49618044816301fc0588241016200ec0b581c52065) (ReplayFast.packedGroup 6 0x6c24085b903fe0a4432b82c11e7e04940534067814e18dc7ea8fef215a019a03dc0a500f63fa2052c6391fd901ee7ea838f1c2200347f6807b077a3f7a03dc01f1dde18dc08980df21523cfc238838f0b86125c5f3880b100201ec25780c5228e05c405240df9dde037c7ef80e71996360a06fceef1fda12dc2e182ad01be33e41e2817501f5021e04380fb1fd1021e0438eef1fde360c1e380af01fe0e3c0b092231e7e3f240e182911faa2c5417b8bef0dfd03fe07b80af9c22360c1e38011072a021c7f78fed0c723bbc07f80a7219a3f5405d8eef1b060eac0fa8ad30fe23cfc0bf84af015e045207fc395075632145be813f0eea2b4c3f88fd5097a12cc25d82f9219a0a3c87180ed1fd605fc15385070812049a07dcd83078e0b1477740879fda016e02d8f1f1ddd016e3c8805a80d702fc4e885590aca04d202dc79d1b06016c2d08fe880b71e7431b8d83078e004414a891b1e7e12bc05c848f092a127c1d4806b07de18cc321402f807e3fa400b80e30722079c7ea80e71b06172c7f6802f22762a2c7f78e1100fa0bdc053805b04ba332c79f816d10020314257862d09fe2af42ab808706ea0622067c1e5225d00be08a8fc91dde1bac3de849708ee00bc887918905ee3fac7f78805096a3f7a017c6eb0f7a48f424b84770ade12bc3c880010df6321464081ff019e007470880a1040203ec2b883a9005e0b3c0e483f507e6040c2d140fb878a0f1c2948fde819f06cc372871d0dce330c0d481a5014e0a4414d81df1d7e2d94067814b1e7e0a7c07f816f01f5066e09c85870265060e2208fe282ff05fc7ef84131fc505fe20b84111fd5054e1b9817e810f0d44043830c829b174c0ea8623042633ba045c08b03de060a045c15301160fdc0ea8149029a05841068e991a76372c75281e91d69054e0c18153038a07540a4862319de066c45d81a3036615ac2f986f8841708440aa8232838b05340458ea51d6a052467791c904163a62045c14d038a022c00583bc838b3aa40458ebd001605241928e9c8117060c5a183f701160e3c10881c503520ba4148821708c2305a045c95707ee022c23083bc81170fdc0a682171d7a3a740458752842f054c0a68eaf1d563aa42238ea707261604004421583aa17340de8c37239222ec109c56b09a5066e10c819b127e31dc46e420d927e23740d281a705ae1a320f5c1eb11b907de23a826483d724fc1ab8257043226420ddc5d303aa05243118cef069a0d5c0f5415383aa06ec088815305da478c8f68907043a0c640a541bb82221744126846b037505560e892250345053616985cd2276060a0a2c63711e504560c1820d03ee3a54013849502aa3a3c0a68e8d022a020c27f84790f6e42243bf8dc5028a479c1f14115841a3a2c0fb8e95004e12540a68e8d00da045469a8dc508c20f1c1a3420d83ee259c74a41f7829a07dc74641fd810601b20fbc1551d1e143c0fb8dc50efe1ea4859923d1cad07de7448e5702aa3a3c287923d0f7a1ddc1c7922308be3a1a0a6c14d1d1607dc0aa8e8f1d12395c24b81fd064642dc23c847709fe12bc1f583ef07520f1429441fd86ee3a440aa8e8f0ffa060c05989671b8a3a5403e833b1cee01c4732414d82aa3a3c25a8e57092e11dc0a687b509c234d20fbc0171cad05360aa814d1d1d07d625e82ad0b3907be00383fd02a907a60068752830707a40c18eb30ba6052431181d519de0d5c1a6857f03d7095c31a85e883d3001c7494183830639cc0038e9307ee350c4a481e1878e072e25e87f08307001c74985cd03aa30dc8e48cef09a6107c08f82b504f215ac0d1898b04ad05560e581831d2a00fc74583951d12078473b82f9031637147498639008a433472b8e8706263a4409f82630d6a108473284ff0172124c0aa8e6913e1078605d81cb0bee3a4a0e5ce931cae18e400b803f1d163a341ca90cd076a3a420c1c8d1000e18ec01f8e8b030602e47328e89039614c492390f9080a07a4222858f03c107a62028b3b0a6200fc0038e8b0c76186c0f0c2e30d31072e8688007030600fc74580b91cca12f47468e9123ce0f3a0c1c007072a3a4c8b581cb03063a320e5c007072a3a4c8b58e91007e3a2c72b80170cb9071e17a8b0c838b42340fb820d047d06e601f8fd6836f0d4413a825883631254013909481fb10a440940f581ea03f40e59120823f0acc08f419781c63f2a0c6c4f30949053e3188642804302dc20d8021029d043600e80b70432087c086821c831329748fa8b488303005470c41758b72079432085ec829308440fc82c703f504de00d86268263091c10a821300c207ea090c0b908a9043e0ea810e823f0ad410e411191e6075431b810f85da47b420f41098b861852077c3bd073e0e9c19440c3802a02c600b8dda815b3cf40568f390162030c01a8252818702c47a380ad1e723cf401f8f411e7e143c1c78ded0efe47f476240b19e7a259c7a240ad9e7a02b479f8f4501620ddc7a1899505ee4ac45fd8e64815b265479e8f45015a02c64b38f46815b00fc7a080ad07e237b400e8752815b010c76240ab881e4a02052c4051c223bbc7f78fe91d1a483406481970a7208a4053403b816e00ea03ccfe5004e3f9a00cc0ab0032145417d8078812b0fc410140918cce2c3c687407980f204f409086d70e6607fc3d48542811318c42e4818d0186)) (q (ReplayFast.packedGroup 6 0x33c06088f3158614dc8cc84ed262a07548e480030346264425380a38b8623c409c8591067a17ec06680a30d29030606780c081e3466482440cd860e1a541ad835f038101e60a2807901e20fdc8e4829f023e413c78b8dad22563d9a03cc3db00f2014c060c0f101be03ec0889315000603340598695018217fa07dc301060e11240d18991094e4722078c5690321037e097802680f301e4067c01d262901e603c83db11a238dc071931511e607548e480cd0c6e068c4c884a701660eea03cc0790bfe234471b80e3019b23cc3438685070d01e630e801d244617fc8eb86ad0539010e0668fe100f2383c0c58221005e3f94776861d07de010a03cc0cd0ce2033c03c802e819f3f840358eec819b0e5429a90eb003225cc0418f248183055c47840b38bfe17ec23391bc815f001c00c407987263f9c561853714e63f92036c1fb05fe0ba409b818b0eaa00640d982b7057e068a035c3f100873f9424b80331fa6010c08a80e31fce01ac489838f15960e0418485511c1e07fc104835d1612052c3bd8d8080d73f9c7e98043022a11c47e3806b1fce0f6c91185dd00f2012c0a78fe280d73f1c2ee86a71fc6199c0cc87c2808701b46c0804319963cf2021c06d01c611c40b6804300d601e2036c01901c6352470783f100863f9c03c806d06e205cc18391d90265029e8f685e8814b001c0174087805e0fc403dc38f1c25017608080cd1865015e1f890bd2252165a024c0071fa5008607380491afa0ddc0068fcd00421bac3ff801912ce3f447e2833b07423ce499580711ef9012601785cb0722047400c850f22763f42010c5cb002a1bac3c88ee9092e2f9c65f83a8803f0ba409c813b027a0574060828709d1006602480211fca039c6c48391003e3fcc7ed807b1f9e00647fb85c91dea171c318863d19961af47a288010a8e056410293090d5607fc10f8e170bf2021c1f88b090ab6476c7c487db0229012600c8ff7005e0ddc7f28021803e03bc7f9401f814a01ec7e7801f1f1200647fb90d11ff60bec01f8fe500421eb43a28e171fb6165c3a9802f0036362477a83c701f5008678f8ef4803f00fc7f280211b120f1c008801f03963d1200fc01f1b12008600d90dc803f02ec01f8fe500323fdc00f83c700920454039802101ee00bc70b83f102ee1b82024c03f1fca0f1c0088049005e0e141f64049807e3f941e380191fee1b641f890d10e8a385a00cc019009200bc02b8fe50316385c00a805d1f120db47f982db01bd0176024802f0316385c00a807b1f9e017408a822d01ae3f6a02ec019009200bc02e8f450d96033c7f9405d809200bc0c58e17002a006402b8fe513fe1e8430f8ff280af01ec7e78019009200bc5fd8115045a039c6c480b300223f6c70b86f5022e23647c4404980f63f3c0248d89014e02ac7f2839100ba00fc7f980e31516006430185cb1fb6015c0ff8219010e3e243528ef519963d140c481530219021e90b90db14d1015e7ed805707b60e4401f8ff301c62a2c3518d891dea021c6658f891e8a05b406588f105ca247202bc03f1fe60e440718a8b1c2e17f42ff83430d5a1aac0d8815b0952015c55d40a787de0fc40e68e168093017402483ef07e24b9c70b404981ce3f94207801b00320f7c3d287a320fa1c0c3c681e5090235240ff8e17002a018c04f8049009a13ec1e283d7075e0ea4257849508d2425202ec05d1b12029c6a48e16814f01746c4811500f63f3c1f889a314e1017608a801100f63f3c209805d16c6385c1f781cc80bb08b402e40199ff601ec7e780191dea041c7ed40199ff603c47f98019005e029c0578115007e3f9403d8fcf0016006c00e8d891dea385c1e380fb1f1201cc7a2810515a60af43ab40fba1c632bc569401981e23fcc01f8fe50032006c00e8d89090e385a00cc0f11fe602bc08a8ffb1dea01ec7e7803f1fca20946c490dd1f120bec00c84bf1c2d03c67fd847101e200bc77a909501c615146158e17081e00743528fe481e302bc06fc115019f2fec0778fe4815f01ec7e7822d1ff6029c0528756814f01ec2af8fce814b005c77a407b80f6029c7f2407b80f602bc7fb407b819e045403d802f01be3fcc01f8fe5074a0f1c05240df80f600bc2e480df0dd603c47f280fb1f12351c97a8ffa81f701ec90b802e81e301ec01780cf022a037c375879d0489037e0778fe501ce3624006838f1c2d033e06782110d65033e7fb80a71fca02be1c78e1700f600bc1f880ab0149029e2e5803f1fe63bd403d802f014e3e2490b85110e6e0e3c70b80f1218d029e1c8803f0422171c565863c814b47a46c440879dea046c7f9407b80f63fec09582111c2e07e40fd822305d2050c7fb86b52646067203dc07b01523fca03dc07b026e362203dc2531fca0f1c23890950651019e63185e8805f019c708802f1fd9016e02d8fec80cf3fb402d8fe91a92038c00e80fb0d4a3f7a02dc03f1fbe016c240808680b7016c033801d1faa3fbc01f8fdf041e3f2417b80cf010d016e02d8067805e384202dc03f1fbe352402d402f80a600540338fc9014a3fa401780e7090216e47ef81ff06660a447ea8c5b05820ba417b89ff014e3fbc79f812324423fac16d8114805f3f2407d8fdf005e3bba033c0530422120477782411b06089c7f580871fbe00fc37c807b00cd02967ea803f1fbe0e5470880af002a) (q (ReplayFast.packedGroup 6 0x3f441b280c1022a3fd426484351f163bdc27f90e3038e3f72069c21102d607e408a8223011d030604a86f90181025600c801101123fe42e186391fea3f740698fe7012a45a408a86f51f1601c477b8ccb1e8d034e00c86391fea0f1c19484971ded022600c85c924863fd4044802f06ee03060778fe6811318c400c8ff50182362c07385b903ca3f9c17685f301123bdc32490cd096a025c44040c1802203047f38095016a38641f880cf87b61b9c5b18761080a02443dc812d0ace0352060c8251ff203bc05c8ff48177000c3524079880a01e205cc5c92486006205ac00307222a2a04acfd10083010404a800307b60e44545803f0153059c00c409597f600ba020c211022a0e3c04a80a9005e004437587bd0f5a02e405a8acb01760fc4474804110163fe205dcddb0d8e386205cc511023a34546ed40b5805e00fc6fd811d11d242b47c38805003102a61bb80950152259c12440a983f20ddc0fd81b705d2088c00881a30522305c7ec8fdd0dd6028e35a819c812b000c04a802f01ca028c5658d8b000603946bf81f906ee07ec0db82e90446361c0d18291051a1ad43bb819c8147000c1bb81f903f60d4412c838301ca00fc22880fd22be0ae407a4095822a0f6c01f80e70032202c06f8d871b16352c2099210811b4c6c855407580463e02001c0e3000e000a02cc2f503e5000e06c805900063b3c03a894913da301a03ac4810b7207fc14882c1180d000e02c80b5018202e40548017019e000c3738cc3019e4c2c01780a30dc6446c87d809500ea04540af8c7f0442023203ac0bb00e902561d9802f1c1612040ff8094815302e406780a301a603746be80a9071e362c68f82f916fa10aa06ec0d3129227b406740d3802e033c051800303ca12042dc81ff05222ae446d81611c1623bc10183970b29033e05d8d6d0176199405185b90522195a060c059014602d405c80bb078e03040678dfb1e2a4542067c3c7019e034c1d98e0a81a7028c001818707160092067c00f0146000c55c8b730049030606780b880b3028c05a80b90176000c06c8eeb1efe01646bf80d31c1a061c14880c1034d034e77580591afe033e05181610183070c1e3802480b301641d98fc480b3030405d8f7f090207fc94f80591fb9030600b8eea817300fc00180b9087e3f4a05ec4950ac502e601f8003017210fc77640b981b202ec01f8f810006236c7e382f50006330c8978b3103ca360202cc03f1fa6028c37587a10f3a10148688fd91916016401740b7800e3f8205ac0d9000e3bc400b80a301a602f41d9819701b2001c7eb800300461d4c7fa40a3800e028c05c80e301b2030405b8f851dc6000c05a88db24d502d6001928481573e6c61090268147001c00180e30156000c21f80b5000e000c4ca83b3014502d600180070169031e0568f3a816b10fc79d40ab887e3cb405d8f40814749ec79c4025804a2c5204bc4971fe9024e137898b0345019e0038fe30d6a0e3c0038e0f04223bb400981f904461bac0ce40438a2a108201ccfd303160e3c911802f1f8e3bb4148849711523e0402182eb1fcd00b681f8e31206a121c6d14023804603bc003802d0086259c00c402d800e00e42e68a191a8e07541698111227600b456180a3085a07aa016ce31206a0fc40ea85cd028e40b481f8623127e07ac1a6822300f217a4202877c8047001c0118039019e23cc46886372075008e06380230756001c7eb83f7022228640518d9f207238b4243903080470eac6a3802d11e623440888a190c6e028c05585cd03aa0eac67780932392008c2db863300cd008e1fb80b523920a7c1ab82570586025c15d815d23da46dc1e28f73052a12f4011409387ee096c04991c9019a10f42d385890436318c8db40cd8c6625ac0c740a391e618dc0558a190b9a07541fb85371586466406685f5034a068c001922523e61e1c051402d800e00b41c9836d0a6e2b0c5398ff2819f001c0218039037103060718fd6816306142d2815a81570864031c1cf132100b6017802d00c600640fe801900c649141748949182e0a4491140839de2005c013910f0dc607fc844861d07de100489c818d094a200c7f84063803214d40d8852509fe00e431b80270d4e156425284f509ee193c14880631de2005c0418f4102f6434c08a408384e2181c6c284110b260452031c535036213fc23c87b72112067c1f040519a922522016c02d018e006431b86a701be020c10e82990cda193a016c02d002a00bc01c84ff0a4a14d40d883f10efe1e8c3d487030f1a42cc00c83a908f2009c06f83c5078e361425281ff03ca13dc0288062809702ac6c2402d807200b470989031bb643ac25780bb002e05a44388d1e805b00bc01c847113fe37b400c802701be086410f80b1073a0454910804b032600b466f4079807e0e4408580eb077e451c23687d0807301e42e5807900720e4489d8018807300e406c85d3148a0e4454581d50222188c0dd834d01ba2cdc2f48819080617d40a88155029900e62e98a45007205542ff86ad029900e62e98a45039a082c0ff8219043e030494b81d50222188c0dd8cef087e0a7c1a68223236e17a401c862b02161014049855105d20a3c3b787710fbe1d740f686112041030605b821f02fa174c08f88dd03a207da03cc04300f2051407880c10bea0fdc066c5cd03aa063c42b85e88183) (ReplayFast.packedGroup 6 0x13cc8db404f818a02dc2d785a700d900f600191c9056a10fc00e83f7186e015c0b6841b01c6147c027817b018a00f427e91b6809f00fc2a580cd01b5004e00191c9056a10fc00581d519de173402b808104ae085413c82730c72063c2f481a3078a19241dc804e8007000c06080128007021c00186df20fa1b9c3fe80130b9a07548e4829f09bd01d617781a280bb02a471e400380ba015c01f80130006286470e405d8006021c01f805d00ea252469293030eea02d470082f521bd02d60018013007e173432f80231c7901d61fb801280bb286400940258472092c0a54003800623440094003807e015c012805d2012404400980870012363c00686e70dd61dd43d68efb0b2e1dfc8e48f8f09fe0a7c001828e80130e5400d800880bb015c012803f00a61c4400980870dce1dd402e846f0a66051c6c790df00063bea02ec057004a00fc02987110dce1dd405a8086804b00fc043805d004a015c00a86e70eea01d405ac4cf21bd01d601f842520ad0176009805d015200fc03a8013010e015c1fb8daf001a01ec37584cf0f5a3c64094800280eb1734009405d807e412c012c0a90027001c02b805d002602e47e64013804a01740098087016a015c33888c1046210140e383ed1ef9017602e8087004a004c05c807501f602d207fc527005103ee17b824280eb0f6c70a80c705ee08c202ec18b0025009601f80571f8e004c01286dd011200743a9803f020100960098087007e383c00a803f00ae3f1c32580b48027021c00980ff000e01d401f80251f02383c02e8d810036005401180fa80bb00fc0128f811c1e0034373877500462c5c0444025807e383c02e800d0049017601f8d8105ea0ab44d18ae4804b00fc3738ab903fe01bc66182910036068c6c08eed0386009409f839b00b901d6003801301fe040c00e803f0ea63f9c03a9223052201ba081c013007e001c080c0171dd903fe0098057007e001c7e340138202001c009805701fe35246be401380ae040407f80071afa006c0178e0b0206022400986eb0f5a165c86e8f7c8027040402b80070025040e00380570202382c081801380263ba2081c00700ae040401780d921a23f32080c007003200bc07f86390a16040407e8d871a92385408e84ff00361d4c0fe80888203005400b89491a92376a07fc0870022078207dc7530111021e04380fb014a021c07d80571e9a02a44688f6e81f703fc1fe80fa81ff02fc07d80ff01523dea07fc0571ea503ee0578007017e142c02b8f391e863d1c17b842503163b1479680e5099637b2074c01b0125031e01780b5817e0222043c057010e02d47a8850b1ea502d604380c7016a0c9407488d11ef103a628585691ef5021e06383b5010d031e05a80c187ee252205ac007132a021c00c850b076a3d0a054c1d5086e0c92043c03f00ae3d2c00380c70152075421b80868153001c063803f00ae3d2c192808791a23da203dc6e5212625f43ab4067807e012202bc0070069012e15982b5029500d60a480348083174c8a3924901f6110a01dc2831f4900d601a8019007602241c78240807700ec00588da807700ec01a84db005d00ee033803b00f6004c778403b91b6019c7eb804b1f0a015c2e48067000a006402083ab006a00bc00e801b22763bc46c280c1078e04540fa803b1e81015e0208067006a00bc7f8801b104a3612025c067008200d401780571fe2006c043804a80af001400c804100ce00d401785c901521acc0ff838f2276384c04480571de102a62e48113005e0454869913b215901ae0118088808301ac03380a900823bc2054c04100ce02d401a80a9006a019c05a8e13002600bc0748ff108320452074c38f006a202a035ceed00ce3f8401a802f0072383c1f8806b02363e02033c03f01d200d4108838f0032078c04481fb044e0ba403340e9803247a44a483950c72171c01a802f02d603a408a40fd881e181c58284af003f13fc02240038006007a07dc00308e503e6001816481eb000c0cd40f180060892075c0030aa1026e001809a81d3000c19340e5800610d2071c0030aad037600180e881b3000c32e40d580060da2069c0030a39031600180c480d3000c03440bf80060dfa05bc003017d02760018a8a8127000c0a0408f8006470a036c0030fa9018600180f8809f000c24740458006124a004c003001100d60a48035008a006201ac06d029208440fd81f9003206cc0308ff10126244c0368149042200648f48d850316384c02781f9044600d40d980b7013a023c08a409380da052410881fb1de200648f48d850316384c027808903f20d447c2809304de2cfc09f837b066204c42fd80350d863fc42f180b70d6a27e2027c00302920dfc027801880db052403640a783a21734053406d808201b47e991e91afe0b7c775406d871e034c23882110082383c7768019009e0224036807d1f01034e001838f072648fc1b58ddb05be347a068c6731de503066c284891c25025e56183d4812b008c0eb40898006006404a8d8b01ce12042dc8fe703fe08441488fdd1fa20b047c58089005e17dc0778ff4811302546c58d491c3206040738fe701121a747fc409581123fe404a802f104a3f9c04b80b51c31025e04a802f07e202247fc88251fce172c008803f1fea3bdc04b80d0812b000c0448ff900320e4c0c58e19012a1be42e38fe701a6)))) (q (q (ReplayFast.packedGroup 6 0x36021802b001a013c0084043800200e60049029204e0fc401c902f0a8a3c1a01cc001001240a401180bd015500ae6cd8011002a36b42e682d3064a44ec6d7401f8002001c50c80391fc1004602b900f0002015c805802b0002015c80580071f8e002480485cd03aa0b4c89d81612022146470e4009800e015c1ed804b0012013402d80111f8e363c7c78ffd0046404477d85cd03aa010c806826d1e9606f461b91c9023e068c18c856b01190046008801f031638a200fc0110012013400f8f9b07b6012c6cd806300b617340ea80432056003c7528b3723920a7c89580311ead003e007822d25c632bc08b401f809200460268009000e0044011876d1f010046000801f05ee018c1ed804b1292016c0038067092e004408a86b10eae2f9c7f18223095e0214023846b00c1019e054801f80c60f6c025805b000e02246d78ccb1ed217340ea801f037e0a4408f81a280c700240038eed1dba3c1c01180a91e31016e000902900123ea400080572016001c7f0802301524142026c04d205a002402b900f1f5a008c0549056809b001c7f24009809a0024816404d80020134004811300ae40a43b6818b099e40bc71480771e0d0136024800980ae00240038fc700020f6c0258057201625243b2900f1e961db407c901080130f6c025800700220bd44a4804d24f6007437386e3221e01bc3ba870503fe0a4414781a3053e070c02d80091dda383c09f80a10af215c202dc00723920452026cd811b5a0c943b68dae802300440268daf01523602008c04d0022062c00086e70eea013c7f08e0f01120bdc60b8757221e3bb4148822303fe437c03e81a31e7a06bc7c0404f8b9a07548e481bd053e013a026c04d1fca17340ea91c9012606f414f800b009f088c01f404d80021db40c58023036223d47768e0f03b23e02025c3f7000e03a4017404583aa47b41764043845e025a01fcb650dce0a443b09081034500f61398062805b087c0d14029872644ea00fc00f16ca0a7c8e44017800206d2001c0071fb100060038017007e000402b8fc700ce007c7f382f700060e5400c8639024243347f1802d008a131c0148115101226d4052840508b20f9a014c001002e019c0018007007e006431c802d008a131c1ca90cd1fc6007c776812100ae3f1c7f382f701ee00a4707842300b6010c7c0402d800200fc00b8007072a006431c90cd1fc6019c001812100ae3f1c00f8fe705ee13fc1668b19102a060c842811501ee03fc707877f00b5005e01f8001002e0ff48164017887e002c00181d523920a7c009c11f00e900262e6807a8003004c00481ab002e0002013c0070185002600980070032142c004401789de043a009c013004e005c087903e802f004c013801f007e0e5431c84ef1e1a410400b83f703aa173435f816121560f1c717903307e21b8418891ef0cc61fcc8e4829f0b3e3d74090804f0195009e00380b91fb1004e00380130032001c00f8eeb002e022401383b5005e10940728f7f0d6a13fc127401387ee00b40c58027003e004c04583fd1b460d94718401387fa252402b8cef044603c4009402d804e00b41fb81d50b9a40d46ce8161078e38ac784836501162cdc8e4829f0b3e3d64018c11f0632012a016ca19005a38c41fb8639129203f2016c40f0c06005424283f1078a2d54383802d03a60b4400d803c805b0ff4016402780ae001c7e290050c7213bc1fb81d50b9a42ac8018d8d02c23ffc1e384851c35007e00f800711a207942dc80190e72009c24f81fd032a18cc1eb85ee803f007c31d88f3015d007e0188531011e263400f40318062000c4a480070c76142c479802f1fb203640334031804e127c35380d308fe16a41ff801f0a16037423e80b309ae008c31d805702ae1a441a9832c803f009c24f86a7072a44ec298845902120372009d0431f461ba48024009800e0006009805700023f3402b80091afa00441e38825003e0c6c08a401f814a000c02b8395013a031c0398e0b1efa3ba417c90e3003213fc07240018026007c00080c301aa2522000c3950006004c000801f009a0f6c0188115013a031c049807305ee006c68f8d6d1a9604fc02ccab901ae305c07681ff04460a440b140318de61ac42578030809b361c24080d5040e07fc0618ab91f0d007e0008013005e0e5400f84af013a030c37183b50fe21c146c38e15078a006c24081e507e200f602681ff227d007e009802f00260e5404e80c300260ed400c8e150c72007c08e400180260e5400883c70dd61eb43c887f1095e000401783b50136027470a4031811e0222000c01100261bac3ce8001022a1834371911b078e1fc425780190316109431c80d11c2a3e1c022813f05ea0a22000c3db0022004c00086fb0dce1d841e380c705ee305c0f88757052207fc11181a3038600c404f84e315a5004e001803f186e33bc009808b004a01b401e804fa392131c26080f3019a056201ec013011600f400191c9053e33bc111843f003a002c0ea85cd186e015c02780bf2156047c31c81a309a60a44315828b0eea1dc43bb875d00d201640408e091c0a0984051408187ee0c9432c406985161dbc3ef9021083a4092027c0030026022c01e803f07ee30dc677802500da013c0bc88d100d101b60ea83f7239230dc2d785b107b246dc337811f063101a6036853f008a18e445e84ad00d2) (ReplayFast.packedGroup 5 0x3baa001c01b001a0ddc0c5800717f6039c08a801f092e004c17b8e0d1afe003c0014013801a0ddc5fd8115003e004c9588002802700341d580211a3e4a9c16c8013015900860068bfb022a0ddc1d58b5325621ef406491971f0e01c4056401f800200347eb86b11fe1006e0008009000e006c0778fd680370004006818b000e0bdc00d811501d203bc6c283c70ea6443c60b875715a607fc1488223080a068c04c803707d1006e00682f7000e15b43a9910f0522006c0ff81a3038603bc0008e131b0a02842a04011800200340038019011200a42e4818b0046009c00f8021001203bc7f88e131f0a3f5c17a813f0022003417a80e900b10086003801912ce022200fc637002e1be400440178002001c0778ef0802701c46b6400d80ae001c0068ee90026003400b8009003e001c16f8d7c801b003421f401f800e0fdc00f802f000e0fdc0098d491c163ba41f88497023600cc0358f7c803f00340494017801a02ea00ad0ab22d20ddc12b86350432076a006c001001a47246778357002e173400e8005002644ec0118267022200f400a8257001245a480b8e2508f63e5a006c01d0036003200bc017001203bc00940178b9a33bc111801d0036002c0098017092e35346ee8f05003e4bd477e401799de088c2e6801d0036004c01080171b1a401c70d801f0a323ffa010c0131a9a3774782801f0a323bf200fd169071212440454017803e4724677835703aa007400d801300420fbc01582790c62005c01883f11a42389c711826d1bdd00ae2e681d5014e17a410e86010345005e0ea801304f218c40188017006900862e6801f239233bc1ab829f03aa007400d800b002600ac13c863104ae00840189169006b364480c901504da3d32010c01302360082015c1d5031e029c1e2821d0752068c3c882910d750086111862b04f218c412b80130066408c7cc80790e59007e000863d11e500560098b39003606b2006c00700263ba46be8e0b092e00341428008802700040038fcb07ee252400a8001000e3f2c8e4829f03aa004c80040158002364c8008f4f002a00241e381f51dfd00560008eff0002001c7e58a190002364c7a780071f96005400bc3770ba6188c67785b306ae45a412b40158002001c7e585d32026005c6438c330c464224391829f07be2c743f14011a5620452006c0350041002600f800d1c52001c70780111c760174000801f001a38a471b80091c6a004429580231c0100360008039002a001c006801900560224003800d001200bc00a85451dd900ae0038009005e0044011852b1f0100361fb800c802b000482780150002001c7f080110b9a0b4c89d832520a1)) (q (ReplayFast.packedGroup 4 0x402b8cef044607540b083f712924b8c008807f03fe00ec06f811103d5005602b85d303aa33bc1ab8014802747240014011a0fe0032007c003239200440078cef004a0a6c1fb8a19052213543c3833503420034677822303aa0a7c4a4854d0032004c01f8fa28027000400987cf11de3c3a00cccef0446381c718801399260032008c00f03aa33bc0d1824b0439003e1fb91c903a20b540d181ff12922dc4006400b887e002c027800c800f015c2aa81d519de47241a884a7005a0c32002c0eb016203d2001c0030002003c003801900220014778800d000e00bc009801b004614ac76b401b800e00bc044850f0036007408e8dda80371d4c0064013800e3baa002c007005e00144b380090026259c00bc0ef0011004e0068001012a0ba40038023005e3e147eb8ab9010607fc06f40058002001c04492e51fae00340008057000e004c70983f105ee07747c292ed16c604743a9875700ca101427f8005019e017c3c74013801a0004003801d0ea63f5a008c001001a001c00c800f005e352424085b903fe0a4400880130112257c7eb85451c19004e000800d090207fc88b8094802300342dc8291000e12040ff8eeb02320b0404480231dad003e0288026800700440c580270006003c00b8008801f001c1bb8ef3001a001c5fd81150d62) (q (ReplayFast.packedGroup 3 0xa7c008800907ee2524373831b01c22b4c3b08405002e002c818903903aa0244176863f0ce50046006800100120fdc4a483c707321b9c37587750f5a015400b8d9f1b6244b43b68dbc800f0004077800b2075001600080030026003c0038005087e00740058e2c800b00041fb8949000e002c029903b148a40f400a8019206200141f883111f3d001e008808a800b015c1c8809d004633bc00380048023015c0088391013a008c1fb801519de001c00c800586ae22ec00280eb0b1a010200cccef008a19fc305401187ee0044005800d0ba6252476d86e70dd63c3c3b09217148a3c24788837725723c32008c00b002a) (ReplayFast.packedGroup 0 0x6003c00980050012001c0458001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34498 : (runProg 6 (evenMask 217) (s34498,get4 s34498 0) p34498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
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
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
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
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h59 h67 h69 h74 h82 h89 h98 h116 h117 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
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
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s34498 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3859,(R Z7636 u89 89),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1098,Z5163,Z1098,Z1098⟩,⟨(R u118 Z1970 118),Z6168,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6937,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z300,Z4652,Z300,Z300⟩,⟨(R u96 Z1244 96),Z5338,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2116,Z6417,Z2116,Z2116⟩,⟨Z3132,Z7075,Z3132,Z3132⟩⟩,⟨⟨Z567,Z4866,Z567,Z567⟩,⟨Z1502,Z5610,Z1502,Z1502⟩,⟨Z2300,(R Z6643 u58 58),Z2300,Z2300⟩,⟨Z3359,(R Z7234 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z773,Z5053,Z773,Z773⟩,⟨(R u96 Z1651 96),Z5859,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),Z6809,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3615,Z7414,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z152,Z3877,(R Z7682 u58 58),Z152⟩,⟨(R u118 (R u82 Z1140 82) 118),Z5192,(R u118 (R u82 Z1140 82) 118),(R u118 (R u82 Z1140 82) 118)⟩,⟨Z2007,(R Z6208 u74 74),Z2007,Z2007⟩,⟨(R Z2834 u117 117),Z6975,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z354,Z4746,Z354,Z354⟩,⟨Z1362,Z5397,Z1362,Z1362⟩,⟨Z2168,Z6460,Z2168,Z2168⟩,⟨(R Z3181 u58 58),(R Z7115 u58 58),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4910,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),Z5687,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2329,Z6719,Z2329,Z2329⟩,⟨Z3424,(R Z7271 u74 74),Z3424,Z3424⟩⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z5071,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R u50 (R u34 Z1729 34) 50),Z5982,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u48 Z2469 48),(R Z6835 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3660,(R Z7440 u89 89),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z184,Z4084,(R Z7729 u89 89),Z184⟩,⟨Z1186,Z5237,Z1186,Z1186⟩,⟨Z2026,Z6278,Z2026,Z2026⟩,⟨Z2976,Z7012,Z2976,Z2976⟩⟩,⟨⟨Z471,Z4775,Z471,Z471⟩,⟨(R (R Z1412 u89 89) u123 123),Z5522,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨Z2219,(R Z6502 u89 89),Z2219,Z2219⟩,⟨(R Z3258 u123 123),Z7169,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z677,Z4942,Z677,Z677⟩,⟨(R u32 Z1573 32),Z5730,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2346,Z6744,Z2346,Z2346⟩,⟨Z3464,Z7325,Z3464,Z3464⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5107,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R Z1815 u67 67),(R Z6058 u89 89),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u112 Z2487 112),Z6880,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3708,Z7485,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4476,Z7814,(R Z269 u5 5)⟩,⟨(R u32 Z1206 32),Z5271,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2064 112),Z6318,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u59 (R (R Z3021 u51 51) u57 57) 59),(R Z7052 u74 74),(R u59 (R (R Z3021 u51 51) u57 57) 59),(R u59 (R (R Z3021 u51 51) u57 57) 59)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4824,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z5563,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),Z6574,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3320,(R Z7195 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z737,Z5005,Z737,Z737⟩,⟨(R u96 Z1608 96),Z5784,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2385 112),(R Z6768 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3524,(R Z7352 u89 89),Z3524,Z3524⟩⟩,⟨⟨(R u82 Z1029 82),Z5137,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6118,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2672 116),(R Z6908 u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3821,Z7598,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3863,Z7652,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R u82 Z1122 82),Z5173,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z1983,(R Z6185 u74 74),Z1983,Z1983⟩,⟨Z2797,Z6945,Z2797,Z2797⟩⟩,⟨⟨Z320,Z4720,Z320,Z320⟩,⟨(R (R Z1275 u9 9) u17 17),Z5361,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2128,Z6422,Z2128,Z2128⟩,⟨Z3141,(R Z7096 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z591,Z4881,Z591,Z591⟩,⟨Z1512,Z5657,Z1512,Z1512⟩,⟨Z2308,Z6651,Z2308,Z2308⟩,⟨Z3384,(R (R Z7240 u74 74) u89 89),Z3384,Z3384⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5058,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z5868,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),(R Z6815 u58 58),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3619,(R Z7420 u58 58),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z159,Z3881,(R Z7698 u89 89),Z159⟩,⟨Z1160,Z5201,Z1160,Z1160⟩,⟨Z2014,Z6234,Z2014,Z2014⟩,⟨(R Z2839 u117 117),(R Z6983 u89 89),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z379,Z4757,Z379,Z379⟩,⟨Z1374,Z5404,Z1374,Z1374⟩,⟨(R (R Z2186 u74 74) u98 98),Z6466,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3190,(R Z7121 u89 89),Z3190,Z3190⟩⟩,⟨⟨Z651,Z4915,Z651,Z651⟩,⟨(R u32 Z1535 32),Z5692,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2333,Z6724,Z2333,Z2333⟩,⟨Z3433,(R (R Z7287 u58 58) u74 74),Z3433,Z3433⟩⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u114 114),Z5078,(R (R u82 (R Z934 u81 81) 82) u114 114),(R (R u82 (R Z934 u81 81) 82) u114 114)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z6002,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u112 Z2474 112),Z6849,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3666,Z7454,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4152,(R Z7773 u58 58),(R Z188 u67 67)⟩,⟨Z1190,Z5248,Z1190,Z1190⟩,⟨Z2030,Z6290,Z2030,Z2030⟩,⟨Z2988,(R Z7019 u58 58),Z2988,Z2988⟩⟩,⟨⟨Z478,Z4789,Z478,Z478⟩,⟨(R u32 Z1424 32),Z5531,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2230,(R Z6507 u89 89),Z2230,Z2230⟩,⟨(R Z3262 u123 123),(R (R Z7177 u74 74) u89 89),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z694,Z4971,Z694,Z694⟩,⟨(R u32 Z1579 32),Z5742,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2351 48),(R Z6749 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3500,(R Z7332 u89 89),Z3500,Z3500⟩⟩,⟨⟨(R (R Z1011 u18 18) u52 52),Z5114,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1825,Z6074,Z1825,Z1825⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z6890 u89 89),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3715,Z7570,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z286,Z4516,(R Z7850 u58 58),Z286⟩,⟨(R u32 Z1215 32),Z5280,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),Z6334,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3078 u52 52) u58 58),(R Z7057 u89 89),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨Z545,Z4843,Z545,Z545⟩,⟨Z1466,Z5568,Z1466,Z1466⟩,⟨(R u48 Z2261 48),(R Z6590 u58 58),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3326,(R Z7215 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z748,Z5014,Z748,Z748⟩,⟨(R u32 Z1638 32),Z5816,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2389 112),(R Z6776 u58 58),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3531,Z7369,Z3531,Z3531⟩⟩,⟨⟨Z1044,Z5143,Z1044,Z1044⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6126 u89 89),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R (R Z6914 u58 58) u74 74),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,⟨Z3826,Z7605,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3869,Z7659,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u118 (R u82 Z1128 82) 118),Z5179,(R u118 (R u82 Z1128 82) 118),(R u118 (R u82 Z1128 82) 118)⟩,⟨Z1990,(R (R Z6190 u74 74) u89 89),Z1990,Z1990⟩,⟨(R (R Z2810 u51 51) u53 53),Z6963,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4737,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1307,Z5376,Z1307,Z1307⟩,⟨Z2134,(R Z6438 u58 58),Z2134,Z2134⟩,⟨(R Z3153 u117 117),Z7103,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z617 u74 74),Z4892,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1516,Z5662,Z1516,Z1516⟩,⟨Z2313,Z6700,Z2313,Z2313⟩,⟨Z3394,(R (R Z7247 u74 74) u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5063,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5895,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2436 112),Z6821,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3641,Z7426,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3984,(R Z7705 u89 89),(R Z164 u3 3)⟩,⟨Z1167,Z5206,Z1167,Z1167⟩,⟨Z2018,Z6246,Z2018,Z2018⟩,⟨(R u118 (R u116 Z2867 116) 118),(R (R Z6989 u58 58) u89 89),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z403,Z4763,Z403,Z403⟩,⟨(R u59 Z1380 59),Z5414,(R u59 Z1380 59),(R u59 Z1380 59)⟩,⟨(R u59 Z2192 59),(R Z6482 u58 58),(R u59 Z2192 59),(R u59 Z2192 59)⟩,⟨Z3207,Z7141,Z3207,Z3207⟩⟩,⟨⟨Z663,Z4926,Z663,Z663⟩,⟨(R u96 Z1549 96),Z5702,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2338,(R Z6731 u74 74),Z2338,Z2338⟩,⟨Z3445,(R Z7296 u89 89),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5086,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6026,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),Z6856,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3680,Z7461,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4192,Z7781,(R Z192 u67 67)⟩,⟨Z1195,Z5259,Z1195,Z1195⟩,⟨(R u48 Z2039 48),Z6302,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2996 u114 114),(R Z7035 u58 58),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z484 u9 9),Z4805,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1431 32),Z5539,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2238 u123 123),(R (R Z6521 u58 58) u89 89),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7184 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z707,Z4994,Z707,Z707⟩,⟨(R u96 Z1600 96),Z5746,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),(R Z6755 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3506,Z7339,Z3506,Z3506⟩⟩,⟨⟨(R u82 Z1017 82),Z5122,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u116 Z1850 116),(R Z6090 u58 58),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2614 113),Z6897,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3758,Z7577,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z290,Z4536,Z290,Z290⟩,⟨(R u32 Z1221 32),Z5304,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,Z6346,Z2083,Z2083⟩,⟨Z3105,Z7064,Z3105,Z3105⟩⟩,⟨⟨Z554,Z4854,Z554,Z554⟩,⟨Z1479,Z5575,Z1479,Z1479⟩,⟨(R u112 Z2275 112),Z6602,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3333,(R Z7220 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z763,Z5019,Z763,Z763⟩,⟨(R u96 Z1643 96),Z5830,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),(R Z6782 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3557,Z7379,Z3557,Z3557⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5147,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u34 Z1931 34),Z6138,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u118 Z2774 118),(R Z6921 u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3830,Z7614,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3873,Z7666,(R u65 Z62 65)⟩,⟨(R u118 (R u82 Z1134 82) 118),Z5185,(R u118 (R u82 Z1134 82) 118),(R u118 (R u82 Z1134 82) 118)⟩,⟨Z1999,(R Z6202 u74 74),Z1999,Z1999⟩,⟨Z2823,Z6970,Z2823,Z2823⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4742,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u82 Z1348 82),Z5391,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u34 Z2151 34),(R Z6450 u89 89),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R Z3157 u117 117),Z7109,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z628,Z4900,Z628,Z628⟩,⟨(R u32 Z1521 32),Z5681,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2319,(R Z6714 u74 74),Z2319,Z2319⟩,⟨Z3412,(R Z7264 u74 74),Z3412,Z3412⟩⟩,⟨⟨(R u82 Z920 82),Z5067,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u50 (R u34 Z1724 34) 50),(R Z5964 u74 74),(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u48 Z2460 48),Z6828,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3647,Z7433,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z180,Z4024,(R Z7714 u89 89),Z180⟩,⟨Z1180,Z5225,Z1180,Z1180⟩,⟨Z2022,Z6258,Z2022,Z2022⟩,⟨(R u113 Z2927 113),Z7005,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4768,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1408 u89 89) u123 123),Z5463,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u59 Z2205 59),(R Z6497 u89 89),(R u59 Z2205 59),(R u59 Z2205 59)⟩,⟨(R u59 Z3228 59),(R Z7149 u58 58),(R u59 Z3228 59),(R u59 Z3228 59)⟩⟩,⟨⟨(R Z669 u69 69),Z4930,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1559 96),Z5707,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2342,(R Z6737 u89 89),Z2342,Z2342⟩,⟨Z3451,Z7320,Z3451,Z3451⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5100,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1808,Z6038,Z1808,Z1808⟩,⟨(R u112 Z2482 112),Z6865,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3703,Z7470,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z262,Z4276,Z7799,Z262⟩,⟨Z1199,Z5265,Z1199,Z1199⟩,⟨(R u48 Z2048 48),(R Z6307 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u59 Z3006 59),(R Z7041 u74 74),(R u59 Z3006 59),(R u59 Z3006 59)⟩⟩,⟨⟨Z522,Z4818,Z522,Z522⟩,⟨(R u96 Z1445 96),Z5547,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),(R Z6530 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7190 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z721,Z4998,Z721,Z721⟩,⟨(R u96 Z1604 96),Z5766,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),(R (R Z6761 u58 58) u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3515,(R Z7345 u89 89),Z3515,Z3515⟩⟩,⟨⟨(R u116 Z1024 116),Z5131,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1866 u98 98),(R Z6104 u74 74),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u116 Z2662 116),(R Z6902 u74 74),(R u116 Z2662 116),(R u116 Z2662 116)⟩,⟨Z3762,(R Z7584 u89 89),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4584,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1236 96),Z5309,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6406 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3121,Z7070,Z3121,Z3121⟩⟩,⟨⟨(R Z562 u67 67),Z4861,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1485,Z5585,Z1485,Z1485⟩,⟨(R u112 Z2285 112),Z6628,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3341,(R (R Z7227 u74 74) u89 89),Z3341,Z3341⟩⟩,⟨⟨Z768,Z5043,Z768,Z768⟩,⟨(R u96 Z1647 96),Z5848,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),(R Z6790 u58 58),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3564,Z7394,Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5156,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R u118 Z1953 118),Z6154,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6931,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,⟨Z3854,Z7629,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R Z7639 u89 89),(R u65 Z21 65)⟩,⟨Z1103,Z5165,Z1103,Z1103⟩,⟨(R Z1972 u98 98),(R Z6170 u74 74),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2787,Z6939,Z2787,Z2787⟩⟩,⟨⟨Z308,Z4668,Z308,Z308⟩,⟨(R u96 Z1247 96),Z5353,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2121,Z6418,Z2121,Z2121⟩,⟨Z3135,Z7078,Z3135,Z3135⟩⟩,⟨⟨Z580,Z4868,Z580,Z580⟩,⟨Z1506,Z5652,Z1506,Z1506⟩,⟨Z2301,(R Z6644 u58 58),Z2301,Z2301⟩,⟨Z3372,(R (R Z7235 u58 58) u74 74),Z3372,Z3372⟩⟩,⟨⟨Z774,Z5055,Z774,Z774⟩,⟨(R u96 Z1652 96),Z5861,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),Z6810,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3616,Z7415,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z153,Z3878,Z7684,Z153⟩,⟨Z1148,Z5194,Z1148,Z1148⟩,⟨Z2009,(R (R Z6222 u58 58) u74 74),Z2009,Z2009⟩,⟨(R Z2835 u117 117),Z6978,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z366,Z4749,Z366,Z366⟩,⟨(R u59 Z1369 59),Z5399,(R u59 Z1369 59),(R u59 Z1369 59)⟩,⟨(R Z2183 u98 98),Z6462,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z3182 u54 54),Z7117,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4911,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),Z5688,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2330,(R Z6720 u89 89),Z2330,Z2330⟩,⟨Z3427,(R Z7274 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5072,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R u34 Z1730 34),(R Z5986 u89 89),(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u48 Z2471 48),(R (R Z6836 u58 58) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3661,(R (R Z7441 u58 58) u89 89),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z185,Z4100,(R (R Z7731 u58 58) u89 89),Z185⟩,⟨Z1187,Z5240,Z1187,Z1187⟩,⟨Z2027,Z6280,Z2027,Z2027⟩,⟨Z2979,(R Z7013 u58 58),Z2979,Z2979⟩⟩,⟨⟨Z472,Z4776,Z472,Z472⟩,⟨(R u32 Z1418 32),Z5524,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2224,(R Z6504 u89 89),Z2224,Z2224⟩,⟨(R Z3259 u123 123),(R Z7173 u74 74),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z678,Z4948,Z678,Z678⟩,⟨(R u32 Z1575 32),Z5731,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2347,(R Z6745 u58 58),Z2347,Z2347⟩,⟨Z3465,Z7328,Z3465,Z3465⟩⟩,⟨⟨Z989,Z5108,Z989,Z989⟩,⟨(R Z1817 u67 67),Z6066,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u113 Z2512 113),(R Z6882 u58 58),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3710,(R Z7487 u58 58),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4492,(R Z7816 u58 58),(R Z270 u5 5)⟩,⟨(R u32 Z1209 32),Z5273,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2065 112),Z6320,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u59 (R (R Z3023 u51 51) u57 57) 59),Z7053,(R u59 (R (R Z3023 u51 51) u57 57) 59),(R u59 (R (R Z3023 u51 51) u57 57) 59)⟩⟩,⟨⟨Z539,Z4827,Z539,Z539⟩,⟨(R u96 Z1456 96),Z5564,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),Z6576,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3321,(R Z7198 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z739,Z5006,Z739,Z739⟩,⟨(R u32 Z1630 32),Z5785,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2386 112),Z6770,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3525,Z7362,Z3525,Z3525⟩⟩,⟨⟨(R u116 (R u82 Z1030 82) 116),Z5139,(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6120,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2673 116),(R Z6909 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3823,Z7601,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3866,Z7653,Z35⟩,⟨(R u118 Z1125 118),Z5174,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1984,(R Z6186 u74 74),Z1984,Z1984⟩,⟨Z2807,Z6959,Z2807,Z2807⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4732,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5362,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2130,Z6424,Z2130,Z2130⟩,⟨Z3147,Z7098,Z3147,Z3147⟩⟩,⟨⟨(R Z613 u74 74),Z4884,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R Z1513 u89 89),Z5658,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2309,Z6652,Z2309,Z2309⟩,⟨Z3385,(R (R Z7241 u74 74) u89 89),Z3385,Z3385⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5060,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),Z5870,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),Z6817,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3620,Z7422,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z160,Z3884,(R Z7701 u89 89),Z160⟩,⟨Z1161,Z5202,Z1161,Z1161⟩,⟨Z2015,Z6236,Z2015,Z2015⟩,⟨Z2840,(R Z6984 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z380,Z4758,Z380,Z380⟩,⟨(R u59 Z1375 59),Z5406,(R u59 Z1375 59),(R u59 Z1375 59)⟩,⟨(R (R Z2187 u74 74) u98 98),Z6467,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R u118 Z3192 118),(R Z7124 u89 89),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z654,Z4916,Z654,Z654⟩,⟨(R u96 Z1546 96),Z5694,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2335,Z6727,Z2335,Z2335⟩,⟨Z3434,(R Z7289 u74 74),Z3434,Z3434⟩⟩,⟨⟨Z936,Z5080,Z936,Z936⟩,⟨Z1765,Z6014,Z1765,Z1765⟩,⟨(R u112 Z2475 112),Z6852,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3668,Z7457,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4156,Z7775,(R Z189 u67 67)⟩,⟨Z1191,Z5250,Z1191,Z1191⟩,⟨(R u48 Z2032 48),Z6292,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2991,Z7021,Z2991,Z2991⟩⟩,⟨⟨(R Z480 u9 9),Z4791,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1425 32),Z5534,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2233,(R Z6508 u89 89),Z2233,Z2233⟩,⟨Z3264,(R Z7179 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z695,Z4975,Z695,Z695⟩,⟨(R u32 Z1580 32),Z5743,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),(R Z6751 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3501,Z7334,Z3501,Z3501⟩⟩,⟨⟨(R Z1014 u52 52),Z5116,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u34 Z1831 34),Z6075,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6892,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3735,Z7571,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z287,Z4520,Z287,Z287⟩,⟨(R u32 Z1216 32),Z5287,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2073 112),Z6336,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u116 Z3092 116),Z7059,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z548,Z4847,Z548,Z548⟩,⟨Z1471,Z5570,Z1471,Z1471⟩,⟨(R u112 Z2269 112),(R Z6592 u58 58),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3327,(R (R Z7216 u74 74) u89 89),Z3327,Z3327⟩⟩,⟨⟨Z749,Z5015,Z749,Z749⟩,⟨(R u32 Z1639 32),Z5819,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2390 112),Z6778,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3533,Z7373,Z3533,Z3533⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5144,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6128 u89 89),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z6916 u74 74),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,⟨Z3827,Z7608,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3870,Z7660,(R u1 Z40 1)⟩,⟨(R u118 Z1130 118),Z5182,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1993,(R (R Z6191 u74 74) u89 89),Z1993,Z1993⟩,⟨(R (R Z2813 u51 51) u53 53),Z6964,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z346,Z4739,Z346,Z346⟩,⟨Z1313,Z5378,Z1313,Z1313⟩,⟨Z2135,(R Z6440 u58 58),Z2135,Z2135⟩,⟨Z3154,(R Z7104 u58 58),Z3154,Z3154⟩⟩,⟨⟨Z618,Z4896,Z618,Z618⟩,⟨(R Z1517 u89 89),Z5666,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2314,(R Z6706 u58 58),Z2314,Z2314⟩,⟨Z3395,(R Z7257 u74 74),Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5064,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5954,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2437 112),Z6822,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3642,Z7427,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3988,(R Z7708 u89 89),(R Z165 u3 3)⟩,⟨Z1175,Z5211,Z1175,Z1175⟩,⟨Z2019,Z6248,Z2019,Z2019⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z6991 u89 89),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z404,Z4764,Z404,Z404⟩,⟨Z1394,Z5417,Z1394,Z1394⟩,⟨(R u59 Z2197 59),(R Z6484 u58 58),(R u59 Z2197 59),(R u59 Z2197 59)⟩,⟨Z3211,(R Z7142 u58 58),Z3211,Z3211⟩⟩,⟨⟨(R Z665 u69 69),Z4927,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1556 96),Z5703,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,Z6733,Z2339,Z2339⟩,⟨Z3446,Z7299,Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5087,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6030,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),Z6859,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3697,Z7464,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z247,Z4224,(R Z7791 u58 58),Z247⟩,⟨Z1196,Z5261,Z1196,Z1196⟩,⟨(R u48 Z2044 48),Z6304,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2997 u114 114),(R Z7037 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z512,Z4812,Z512,Z512⟩,⟨(R u32 Z1432 32),Z5540,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2239 u123 123),(R (R Z6522 u58 58) u89 89),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7185 u58 58) u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z718 u74 74),Z4995,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1601 96),Z5751,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),(R Z6756 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3510,(R Z7340 u58 58),Z3510,Z3510⟩⟩,⟨⟨(R u82 Z1018 82),Z5127,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u116 Z1852 116),(R Z6092 u58 58),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2617 113),(R Z6898 u58 58),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3759,(R Z7579 u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z291,Z4548,Z291,Z291⟩,⟨(R u96 Z1229 96),Z5305,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2084,Z6348,Z2084,Z2084⟩,⟨Z3108,(R Z7065 u58 58),Z3108,Z3108⟩⟩,⟨⟨Z557,Z4857,Z557,Z557⟩,⟨Z1481,Z5576,Z1481,Z1481⟩,⟨(R u112 Z2279 112),Z6614,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3335,(R Z7223 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z764,Z5023,Z764,Z764⟩,⟨(R u96 Z1644 96),Z5831,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),Z6784,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3559,(R Z7380 u58 58),Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5150,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u34 Z1937 34),Z6140,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u118 Z2775 118),Z6923,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3831,(R Z7615 u58 58),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3874,Z7669,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u118 Z1137 118),Z5186,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2001,(R Z6205 u74 74),Z2001,Z2001⟩,⟨Z2830,(R Z6971 u89 89),Z2830,Z2830⟩⟩,⟨⟨(R Z351 u67 67),Z4743,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u82 Z1351 82),Z5393,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u34 Z2154 34),(R Z6451 u89 89),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3158,Z7110,Z3158,Z3158⟩⟩,⟨⟨Z634,Z4903,Z634,Z634⟩,⟨(R u32 Z1522 32),Z5683,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,Z6715,Z2326,Z2326⟩,⟨Z3415,(R Z7265 u74 74),Z3415,Z3415⟩⟩,⟨⟨(R u82 Z921 82),Z5068,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u50 (R u34 Z1726 34) 50),Z5966,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u48 Z2462 48),(R Z6830 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3649,(R Z7435 u89 89),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z181,Z4028,(R (R Z7715 u58 58) u89 89),Z181⟩,⟨Z1181,Z5226,Z1181,Z1181⟩,⟨Z2023,Z6262,Z2023,Z2023⟩,⟨(R u113 Z2936 113),(R Z7006 u58 58),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4769,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1409 u89 89) u123 123),Z5474,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u59 Z2206 59),(R Z6498 u89 89),(R u59 Z2206 59),(R u59 Z2206 59)⟩,⟨Z3235,Z7151,Z3235,Z3235⟩⟩,⟨⟨(R Z670 u69 69),Z4932,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1560 96),Z5712,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2343,Z6739,Z2343,Z2343⟩,⟨Z3452,(R Z7321 u89 89),Z3452,Z3452⟩⟩,⟨⟨(R Z984 u81 81),Z5101,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1812,Z6042,Z1812,Z1812⟩,⟨(R u112 Z2483 112),(R Z6866 u58 58),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3704,(R Z7471 u58 58),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z263,Z4308,(R Z7800 u58 58),Z263⟩,⟨Z1200,Z5266,Z1200,Z1200⟩,⟨(R u48 Z2050 48),(R Z6308 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u59 Z3009 59),(R (R Z7042 u74 74) u89 89),(R u59 Z3009 59),(R u59 Z3009 59)⟩⟩,⟨⟨Z531,Z4819,Z531,Z531⟩,⟨(R u96 Z1446 96),Z5549,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2247 48),(R Z6532 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7191 u74 74) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z723 u74 74),Z5000,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1605 96),Z5770,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2376 112),(R Z6763 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3519,(R Z7346 u89 89),Z3519,Z3519⟩⟩,⟨⟨(R u116 Z1025 116),Z5132,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1871,Z6106,Z1871,Z1871⟩,⟨(R u116 Z2663 116),(R Z6904 u74 74),(R u116 Z2663 116),(R u116 Z2663 116)⟩,⟨Z3763,(R (R Z7585 u58 58) u89 89),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4600,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1238 96),Z5312,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6408 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7071 u89 89),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),Z4862,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1486,Z5586,Z1486,Z1486⟩,⟨(R u112 Z2286 112),Z6640,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3351,(R Z7229 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z770,Z5045,Z770,Z770⟩,⟨(R u96 Z1648 96),Z5852,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),Z6792,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3595,(R Z7396 u58 58),Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5158,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R u118 Z1958 118),Z6156,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z6933,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,⟨Z3855,(R Z7631 u58 58),Z3855,Z3855⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R (R Z7640 u58 58) u89 89),(R u65 Z23 65)⟩,⟨(R Z1119 u54 54),Z5168,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1977,(R Z6174 u74 74),Z1977,Z1977⟩,⟨Z2795,Z6942,Z2795,Z2795⟩⟩,⟨⟨Z309,Z4688,Z309,Z309⟩,⟨Z1250,Z5356,Z1250,Z1250⟩,⟨Z2122,Z6419,Z2122,Z2122⟩,⟨Z3137,Z7081,Z3137,Z3137⟩⟩,⟨⟨Z588,Z4869,Z588,Z588⟩,⟨Z1507,Z5655,Z1507,Z1507⟩,⟨Z2303,Z6649,Z2303,Z2303⟩,⟨Z3375,(R Z7237 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z775,Z5056,Z775,Z775⟩,⟨(R u96 Z1653 96),Z5862,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2430 112),Z6811,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3617,Z7416,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z155,Z3879,(R Z7686 u58 58),Z155⟩,⟨Z1149,Z5198,Z1149,Z1149⟩,⟨Z2010,(R (R Z6224 u58 58) u74 74),Z2010,Z2010⟩,⟨(R Z2836 u117 117),(R Z6979 u58 58),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z377,Z4751,Z377,Z377⟩,⟨Z1371,Z5401,Z1371,Z1371⟩,⟨(R (R Z2184 u74 74) u98 98),Z6464,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R (R Z3184 u54 54) u58 58),(R Z7119 u89 89),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z645,Z4912,Z645,Z645⟩,⟨(R u32 Z1533 32),Z5689,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2331,Z6722,Z2331,Z2331⟩,⟨Z3428,(R (R Z7275 u58 58) u74 74),Z3428,Z3428⟩⟩,⟨⟨(R (R u82 (R Z932 u81 81) 82) u114 114),Z5076,(R (R u82 (R Z932 u81 81) 82) u114 114),(R (R u82 (R Z932 u81 81) 82) u114 114)⟩,⟨(R u50 (R u34 Z1731 34) 50),Z5994,(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u112 Z2472 112),(R Z6838 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3663,(R Z7443 u89 89),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z186,Z4116,Z7769,Z186⟩,⟨Z1188,Z5242,Z1188,Z1188⟩,⟨Z2028,(R Z6282 u58 58),Z2028,Z2028⟩,⟨Z2984,Z7015,Z2984,Z2984⟩⟩,⟨⟨Z473,Z4778,Z473,Z473⟩,⟨(R u32 Z1419 32),Z5526,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2226,(R Z6505 u89 89),Z2226,Z2226⟩,⟨(R Z3260 u123 123),(R Z7175 u74 74),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z679,Z4950,Z679,Z679⟩,⟨(R u32 Z1576 32),Z5733,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2349 48),Z6747,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3467,(R Z7329 u58 58),Z3467,Z3467⟩⟩,⟨⟨Z995,Z5111,Z995,Z995⟩,⟨Z1818,Z6070,Z1818,Z1818⟩,⟨(R u113 Z2513 113),Z6888,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3712,(R Z7567 u89 89),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4508,(R Z7827 u58 58),(R Z272 u5 5)⟩,⟨(R u32 Z1210 32),Z5275,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2067 112),Z6322,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u59 (R (R Z3025 u51 51) u57 57) 59),Z7055,(R u59 (R (R Z3025 u51 51) u57 57) 59),(R u59 (R (R Z3025 u51 51) u57 57) 59)⟩⟩,⟨⟨Z541,Z4833,Z541,Z541⟩,⟨(R u96 Z1457 96),Z5565,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),Z6586,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3323,(R (R Z7199 u58 58) u74 74),Z3323,Z3323⟩⟩,⟨⟨Z740,Z5007,Z740,Z740⟩,⟨(R u32 Z1633 32),Z5788,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2387 112),Z6771,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3527,Z7366,Z3527,Z3527⟩⟩,⟨⟨(R u116 (R u82 Z1031 82) 116),Z5141,(R u116 (R u82 Z1031 82) 116),(R u116 (R u82 Z1031 82) 116)⟩,⟨Z1899,Z6122,Z1899,Z1899⟩,⟨(R u116 Z2674 116),(R Z6910 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3824,(R Z7602 u58 58),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3867,Z7656,(R u1 Z36 1)⟩,⟨(R u82 Z1126 82),Z5176,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1988,(R Z6188 u74 74),Z1988,Z1988⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6960 u89 89),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4733,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5368,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2131,Z6434,Z2131,Z2131⟩,⟨Z3150,Z7099,Z3150,Z3150⟩⟩,⟨⟨(R Z614 u74 74),Z4885,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R Z1514 u89 89),Z5659,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2311,(R Z6690 u58 58),Z2311,Z2311⟩,⟨Z3388,(R (R Z7244 u74 74) u89 89),Z3388,Z3388⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5061,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),Z5871,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),(R Z6818 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3632,(R Z7423 u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z161,Z3976,(R (R Z7702 u58 58) u89 89),Z161⟩,⟨Z1164,Z5203,Z1164,Z1164⟩,⟨Z2016,Z6242,Z2016,Z2016⟩,⟨(R Z2865 u52 52),(R Z6985 u89 89),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z383,Z4760,Z383,Z383⟩,⟨(R u59 Z1376 59),Z5407,(R u59 Z1376 59),(R u59 Z1376 59)⟩,⟨(R (R Z2188 u74 74) u98 98),Z6478,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R u118 Z3193 118),(R (R Z7125 u58 58) u89 89),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z657,Z4917,Z657,Z657⟩,⟨(R u96 Z1547 96),Z5696,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2336,(R Z6728 u58 58),Z2336,Z2336⟩,⟨Z3437,Z7294,Z3437,Z3437⟩⟩,⟨⟨Z941,Z5081,Z941,Z941⟩,⟨Z1770,(R Z6018 u58 58),Z1770,Z1770⟩,⟨(R u112 Z2476 112),(R Z6853 u58 58),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3670,(R Z7458 u58 58),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4168,Z7778,(R Z190 u67 67)⟩,⟨Z1192,Z5252,Z1192,Z1192⟩,⟨(R u48 Z2035 48),Z6298,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2993 u114 114),(R Z7031 u58 58),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z481 u9 9),Z4795,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1426 32),Z5537,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2236 u123 123),(R Z6518 u89 89),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7180 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z697,Z4977,Z697,Z697⟩,⟨(R u32 Z1582 32),Z5744,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2359 48),(R Z6752 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3503,Z7335,Z3503,Z3503⟩⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z5117,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u34 Z1833 34),Z6076,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6893,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3739,Z7574,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z288,Z4524,Z288,Z288⟩,⟨(R u32 Z1218 32),Z5294,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),(R Z6338 u58 58),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u116 Z3093 116),Z7060,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z550,Z4848,Z550,Z550⟩,⟨Z1476,Z5571,Z1476,Z1476⟩,⟨(R u112 Z2273 112),Z6598,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3328,(R Z7218 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z761,Z5016,Z761,Z761⟩,⟨(R u32 Z1640 32),Z5824,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2401,Z6780,Z2401,Z2401⟩,⟨Z3553,(R Z7374 u58 58),Z3553,Z3553⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5145,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6134,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z6919,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,⟨Z3828,(R Z7609 u58 58),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3871,Z7663,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u118 Z1131 118),Z5183,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1995,(R Z6198 u74 74),Z1995,Z1995⟩,⟨Z2818,Z6967,Z2818,Z2818⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4740,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1330 u58 58),Z5380,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2136,Z6446,Z2136,Z2136⟩,⟨(R Z3155 u117 117),Z7106,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z621,Z4897,Z621,Z621⟩,⟨(R Z1518 u89 89),Z5671,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2315,(R Z6708 u58 58),Z2315,Z2315⟩,⟨Z3397,(R Z7261 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5065,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5958,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2456 48),Z6825,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3644,Z7430,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z178,Z4004,(R (R Z7709 u58 58) u89 89),Z178⟩,⟨Z1177,Z5213,Z1177,Z1177⟩,⟨Z2020,(R Z6250 u89 89),Z2020,Z2020⟩,⟨(R u118 (R u116 Z2879 116) 118),Z7001,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z405,Z4766,Z405,Z405⟩,⟨Z1403,Z5422,Z1403,Z1403⟩,⟨(R u59 Z2203 59),Z6490,(R u59 Z2203 59),(R u59 Z2203 59)⟩,⟨(R u59 Z3222 59),Z7144,(R u59 Z3222 59),(R u59 Z3222 59)⟩⟩,⟨⟨(R Z666 u69 69),Z4928,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1557 96),Z5704,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2340,Z6735,Z2340,Z2340⟩,⟨Z3447,Z7303,Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5091,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6034 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),(R Z6860 u58 58),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3699,(R Z7465 u58 58),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z259,Z4232,Z7793,Z259⟩,⟨Z1197,Z5263,Z1197,Z1197⟩,⟨(R u48 Z2045 48),(R Z6305 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2998 u114 114),(R Z7038 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z518,Z4816,Z518,Z518⟩,⟨(R u96 Z1440 96),Z5541,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2240 u123 123),(R (R Z6523 u58 58) u89 89),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7187 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z719 u74 74),Z4996,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1602 96),Z5752,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2363 48),(R Z6757 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3512,Z7342,Z3512,Z3512⟩⟩,⟨⟨(R u116 (R u82 Z1019 82) 116),Z5128,(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,⟨(R u116 Z1854 116),Z6098,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2659 116),Z6900,(R u116 Z2659 116),(R u116 Z2659 116)⟩,⟨Z3760,(R Z7580 u89 89),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z293,Z4564,Z293,Z293⟩,⟨(R u96 Z1232 96),Z5306,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6402,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3109,Z7067,Z3109,Z3109⟩⟩,⟨⟨(R Z559 u67 67),Z4858,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1483,Z5580,Z1483,Z1483⟩,⟨(R u112 Z2280 112),Z6616,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3337,(R (R Z7224 u58 58) u74 74),Z3337,Z3337⟩⟩,⟨⟨Z765,Z5028,Z765,Z765⟩,⟨(R u96 Z1645 96),Z5833,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),Z6785,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3560,Z7382,Z3560,Z3560⟩⟩,⟨⟨Z1070,Z5153,Z1070,Z1070⟩,⟨(R u34 Z1942 34),Z6142,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u118 Z2776 118),Z6925,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3832,Z7617,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3875,(R Z7670 u58 58),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1138 82),Z5188,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2002,(R Z6206 u74 74),Z2002,Z2002⟩,⟨Z2831,Z6973,Z2831,Z2831⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4744,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5395,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2159 u58 58),(R Z6452 u89 89),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3179 u54 54) u58 58),Z7111,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4904,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z5684,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,Z6716,Z2327,Z2327⟩,⟨Z3417,(R Z7268 u74 74),Z3417,Z3417⟩⟩,⟨⟨(R u82 Z923 82),Z5069,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u34 Z1727 34),Z5970,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u48 Z2465 48),(R Z6831 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3651,(R Z7436 u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z182,Z4044,(R Z7717 u89 89),Z182⟩,⟨Z1184,Z5230,Z1184,Z1184⟩,⟨Z2024,Z6266,Z2024,Z2024⟩,⟨(R (R Z2942 u89 89) u123 123),Z7008,(R (R Z2942 u89 89) u123 123),(R (R Z2942 u89 89) u123 123)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4773,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z1410 u89 89) u123 123),Z5508,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R u59 Z2209 59),(R Z6499 u89 89),(R u59 Z2209 59),(R u59 Z2209 59)⟩,⟨Z3251,Z7157,Z3251,Z3251⟩⟩,⟨⟨Z671,Z4935,Z671,Z671⟩,⟨(R u96 Z1561 96),Z5720,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2344,Z6740,Z2344,Z2344⟩,⟨Z3456,Z7323,Z3456,Z3456⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5105,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R Z1813 u67 67),Z6050,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u112 Z2484 112),Z6868,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3706,Z7473,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z267,Z4400,Z7802,Z267⟩,⟨Z1201,Z5267,Z1201,Z1201⟩,⟨(R u112 Z2058 112),Z6314,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u59 Z3018 59),(R Z7045 u74 74),(R u59 Z3018 59),(R u59 Z3018 59)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4821,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5560,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),Z6570,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3317,(R Z7193 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z724,Z5001,Z724,Z724⟩,⟨(R u96 Z1606 96),Z5772,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2377 112),Z6766,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3521,(R Z7349 u89 89),Z3521,Z3521⟩⟩,⟨⟨(R u82 Z1027 82),Z5134,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1873,Z6110,Z1873,Z1873⟩,⟨(R u116 Z2664 116),(R Z6905 u74 74),(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3764,(R Z7587 u89 89),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4616,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1241 96),Z5330,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,Z6414,Z2110,Z2110⟩,⟨(R (R Z3130 u53 53) u57 57),Z7073,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z564 u67 67),Z4863,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1490,Z5597,Z1490,Z1490⟩,⟨(R u112 Z2287 112),(R Z6641 u58 58),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3352,(R Z7230 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z771,Z5046,Z771,Z771⟩,⟨(R u96 Z1649 96),Z5856,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),Z6806,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3613,Z7411,Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5159,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R u118 Z1960 118),(R Z6158 u58 58),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z6934,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,⟨Z3856,(R Z7634 u89 89),Z3856,Z3856⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3862,(R Z7642 u89 89),(R u65 Z32 65)⟩,⟨(R (R Z1121 u18 18) u54 54),Z5172,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z1978,(R Z6182 u74 74),Z1978,Z1978⟩,⟨Z2796,(R Z6943 u58 58),Z2796,Z2796⟩⟩,⟨⟨Z310,Z4692,Z310,Z310⟩,⟨Z1255,Z5359,Z1255,Z1255⟩,⟨Z2125,Z6420,Z2125,Z2125⟩,⟨Z3138,Z7095,Z3138,Z3138⟩⟩,⟨⟨Z590,Z4878,Z590,Z590⟩,⟨Z1508,Z5656,Z1508,Z1508⟩,⟨Z2305,Z6650,Z2305,Z2305⟩,⟨Z3380,(R (R Z7239 u74 74) u89 89),Z3380,Z3380⟩⟩,⟨⟨Z777,Z5057,Z777,Z777⟩,⟨(R u96 Z1654 96),Z5865,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),Z6814,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3618,Z7419,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z158,Z3880,(R Z7697 u89 89),Z158⟩,⟨Z1159,Z5200,Z1159,Z1159⟩,⟨Z2013,(R Z6230 u74 74),Z2013,Z2013⟩,⟨(R Z2837 u117 117),Z6981,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z378,Z4754,Z378,Z378⟩,⟨(R u59 Z1373 59),Z5402,(R u59 Z1373 59),(R u59 Z1373 59)⟩,⟨(R Z2185 u74 74),Z6465,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u118 Z3189 118),(R Z7120 u89 89),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z650,Z4914,Z650,Z650⟩,⟨(R u32 Z1534 32),Z5691,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2332,Z6723,Z2332,Z2332⟩,⟨Z3430,(R Z7277 u74 74),Z3430,Z3430⟩⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u114 114),Z5077,(R (R u82 (R Z933 u81 81) 82) u114 114),(R (R u82 (R Z933 u81 81) 82) u114 114)⟩,⟨(R u50 (R u34 Z1732 34) 50),Z5998,(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u112 Z2473 112),Z6848,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3665,Z7453,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z187,Z4148,Z7772,Z187⟩,⟨Z1189,Z5247,Z1189,Z1189⟩,⟨Z2029,(R Z6284 u58 58),Z2029,Z2029⟩,⟨Z2985,Z7018,Z2985,Z2985⟩⟩,⟨⟨Z475,Z4779,Z475,Z475⟩,⟨(R u32 Z1420 32),Z5529,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2228,(R Z6506 u89 89),Z2228,Z2228⟩,⟨Z3261,(R Z7176 u74 74),Z3261,Z3261⟩⟩,⟨⟨Z680,Z4957,Z680,Z680⟩,⟨(R u32 Z1578 32),Z5737,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),(R Z6748 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3498,Z7331,Z3498,Z3498⟩⟩,⟨⟨Z997,Z5113,Z997,Z997⟩,⟨(R u34 Z1822 34),Z6073,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),Z6889,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩,⟨Z3713,Z7569,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z284,Z4512,Z7829,Z284⟩,⟨(R u32 Z1212 32),Z5277,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2070 112),Z6324,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3052,Z7056,Z3052,Z3052⟩⟩,⟨⟨Z542,Z4839,Z542,Z542⟩,⟨(R u96 Z1458 96),Z5567,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),Z6588,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3325,(R Z7201 u74 74),Z3325,Z3325⟩⟩,⟨⟨Z747,Z5011,Z747,Z747⟩,⟨(R u32 Z1636 32),Z5800,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),Z6772,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3528,(R Z7367 u58 58),Z3528,Z3528⟩⟩,⟨⟨Z1042,Z5142,Z1042,Z1042⟩,⟨(R Z1919 u69 69),Z6124,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z6913 u74 74),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,⟨Z3825,Z7604,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3868,(R Z7657 u58 58),(R u1 Z37 1)⟩,⟨(R u82 Z1127 82),Z5177,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z1989,(R (R Z6189 u74 74) u89 89),Z1989,Z1989⟩,⟨(R (R Z2809 u51 51) u53 53),Z6962,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4734,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5374,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2133,Z6436,Z2133,Z2133⟩,⟨(R Z3152 u117 117),Z7100,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z616,Z4887,Z616,Z616⟩,⟨(R Z1515 u89 89),Z5661,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2312,(R Z6692 u58 58),Z2312,Z2312⟩,⟨Z3392,(R (R (R Z7245 u58 58) u74 74) u89 89),Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5062,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),Z5872,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2435 112),Z6820,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3639,Z7425,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3980,(R Z7704 u89 89),(R Z163 u3 3)⟩,⟨Z1165,Z5204,Z1165,Z1165⟩,⟨Z2017,Z6244,Z2017,Z2017⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z6988 u89 89),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z401,Z4761,Z401,Z401⟩,⟨(R u59 Z1378 59),Z5413,(R u59 Z1378 59),(R u59 Z1378 59)⟩,⟨Z2189,Z6480,Z2189,Z2189⟩,⟨(R u118 Z3202 118),(R Z7127 u89 89),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z660,Z4923,Z660,Z660⟩,⟨(R u96 Z1548 96),Z5697,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2337,Z6730,Z2337,Z2337⟩,⟨Z3439,Z7295,Z3439,Z3439⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5083,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6020 u58 58),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2477 112),Z6855,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3672,Z7460,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4184,(R Z7779 u58 58),(R Z191 u67 67)⟩,⟨Z1193,Z5256,Z1193,Z1193⟩,⟨(R u48 Z2038 48),Z6300,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2994 u114 114),Z7033,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z483 u9 9),Z4799,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1430 32),Z5538,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2237,(R Z6520 u89 89),Z2237,Z2237⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7181 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z706,Z4992,Z706,Z706⟩,⟨(R u96 Z1599 96),Z5745,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),(R (R Z6753 u74 74) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3505,Z7336,Z3505,Z3505⟩⟩,⟨⟨(R u82 Z1016 82),Z5120,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1843 u52 52),Z6086,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2613 113),Z6894,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3756,(R Z7575 u58 58),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z289,Z4532,Z289,Z289⟩,⟨(R u32 Z1219 32),Z5303,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),(R Z6340 u58 58),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3101 u123 123),Z7061,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z551,Z4852,Z551,Z551⟩,⟨Z1477,Z5574,Z1477,Z1477⟩,⟨(R u112 Z2274 112),Z6600,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3331,(R Z7219 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z762,Z5017,Z762,Z762⟩,⟨(R u32 Z1642 32),Z5827,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),Z6781,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3555,Z7376,Z3555,Z3555⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5146,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1924,Z6136,Z1924,Z1924⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6920,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3829,Z7611,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3872,(R Z7664 u58 58),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u82 Z1133 82),Z5184,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1996,(R Z6199 u74 74),Z1996,Z1996⟩,⟨Z2821,(R Z6968 u58 58),Z2821,Z2821⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4741,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1333 u18 18) u58 58),Z5390,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨(R u34 Z2145 34),Z6448,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R Z3156 u117 117),(R Z7107 u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z622,Z4899,Z622,Z622⟩,⟨(R u32 Z1520 32),Z5680,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2318,Z6713,Z2318,Z2318⟩,⟨Z3399,(R (R Z7262 u58 58) u74 74),Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5066,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u34 Z1723 34),(R Z5962 u74 74),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u48 Z2457 48),(R Z6826 u58 58),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3645,(R Z7431 u58 58),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z179,Z4012,(R Z7711 u89 89),Z179⟩,⟨Z1178,Z5217,Z1178,Z1178⟩,⟨Z2021,(R Z6252 u89 89),Z2021,Z2021⟩,⟨(R u113 Z2924 113),Z7002,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4767,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1407 u89 89),Z5459,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2204,Z6492,Z2204,Z2204⟩,⟨(R u59 Z3223 59),Z7145,(R u59 Z3223 59),(R u59 Z3223 59)⟩⟩,⟨⟨(R Z668 u69 69),Z4929,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1558 96),Z5706,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2341,Z6736,Z2341,Z2341⟩,⟨Z3449,Z7306,Z3449,Z3449⟩⟩,⟨⟨Z967,Z5097,Z967,Z967⟩,⟨Z1796,(R Z6036 u74 74),Z1796,Z1796⟩,⟨(R u112 Z2481 112),Z6862,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3701,Z7467,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z261,Z4260,(R Z7795 u58 58),Z261⟩,⟨Z1198,Z5264,Z1198,Z1198⟩,⟨(R u48 Z2047 48),(R Z6306 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u59 Z3005 59),(R Z7040 u74 74),(R u59 Z3005 59),(R u59 Z3005 59)⟩⟩,⟨⟨Z519,Z4817,Z519,Z519⟩,⟨(R u96 Z1444 96),Z5543,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2241 u123 123),(R (R Z6524 u58 58) u89 89),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7189 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z720 u74 74),Z4997,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1603 96),Z5764,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),(R Z6760 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3514,(R Z7344 u89 89),Z3514,Z3514⟩⟩,⟨⟨(R u116 Z1022 116),Z5129,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1863 116),(R Z6102 u74 74),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2661 116),(R Z6901 u74 74),(R u116 Z2661 116),(R u116 Z2661 116)⟩,⟨Z3761,(R Z7581 u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4568,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1235 96),Z5308,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6404,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3115,Z7069,Z3115,Z3115⟩⟩,⟨⟨(R Z560 u67 67),Z4860,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1484,Z5582,Z1484,Z1484⟩,⟨(R u112 Z2281 112),(R Z6618 u58 58),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3339,(R Z7226 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z767,Z5032,Z767,Z767⟩,⟨(R u96 Z1646 96),Z5837,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),Z6789,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3561,(R Z7392 u58 58),Z3561,Z3561⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5155,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R Z1948 u54 54),Z6144,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2780 118),Z6928,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3852,(R Z7627 u58 58),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3876,Z7672,Z141⟩,⟨(R u118 (R u82 Z1139 82) 118),Z5189,(R u118 (R u82 Z1139 82) 118),(R u118 (R u82 Z1139 82) 118)⟩,⟨Z2004,(R Z6207 u74 74),Z2004,Z2004⟩,⟨Z2832,Z6974,Z2832,Z2832⟩⟩,⟨⟨Z353,Z4745,Z353,Z353⟩,⟨Z1360,Z5396,Z1360,Z1360⟩,⟨Z2165,Z6458,Z2165,Z2165⟩,⟨(R (R Z3180 u54 54) u58 58),Z7114,(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4909,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),Z5685,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2328,Z6718,Z2328,Z2328⟩,⟨Z3418,(R (R Z7269 u58 58) u74 74),Z3418,Z3418⟩⟩,⟨⟨(R u82 Z926 82),Z5070,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u50 (R u34 Z1728 34) 50),Z5978,(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u48 Z2466 48),(R Z6832 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3658,(R Z7437 u89 89),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z183,Z4080,(R (R Z7727 u58 58) u89 89),Z183⟩,⟨Z1185,Z5236,Z1185,Z1185⟩,⟨Z2025,Z6268,Z2025,Z2025⟩,⟨Z2973,Z7009,Z2973,Z2973⟩⟩,⟨⟨Z470,Z4774,Z470,Z470⟩,⟨(R Z1411 u123 123),Z5521,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2217,(R Z6500 u89 89),Z2217,Z2217⟩,⟨Z3253,(R Z7167 u58 58),Z3253,Z3253⟩⟩,⟨⟨Z676,Z4936,Z676,Z676⟩,⟨Z1572,Z5727,Z1572,Z1572⟩,⟨Z2345,Z6741,Z2345,Z2345⟩,⟨Z3460,Z7324,Z3460,Z3460⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5106,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R Z1814 u67 67),Z6054,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u112 Z2485 112),(R Z6878 u58 58),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3707,(R Z7483 u58 58),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4416,(R Z7812 u58 58),(R Z268 u5 5)⟩,⟨(R u32 Z1203 32),Z5269,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2061 112),Z6316,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u59 (R (R Z3020 u51 51) u57 57) 59),(R Z7049 u74 74),(R u59 (R (R Z3020 u51 51) u57 57) 59),(R u59 (R (R Z3020 u51 51) u57 57) 59)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4822,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z5561,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2253 48),Z6572,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3319,(R Z7194 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z735,Z5003,Z735,Z735⟩,⟨(R u96 Z1607 96),Z5775,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2378 112),Z6767,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3522,(R (R Z7350 u58 58) u89 89),Z3522,Z3522⟩⟩,⟨⟨(R u116 (R u82 Z1028 82) 116),Z5136,(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6112,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2671 116),(R (R Z6906 u74 74) u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3820,Z7597,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4628,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1242 96),Z5333,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2113,Z6416,Z2113,Z2113⟩,⟨(R (R Z3131 u53 53) u57 57),Z7074,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z565,Z4864,Z565,Z565⟩,⟨Z1500,Z5603,Z1500,Z1500⟩,⟨Z2295,(R Z6642 u58 58),Z2295,Z2295⟩,⟨Z3355,(R Z7231 u74 74),Z3355,Z3355⟩⟩,⟨⟨Z772,Z5052,Z772,Z772⟩,⟨(R u96 Z1650 96),Z5858,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),(R Z6807 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3614,(R Z7412 u89 89),Z3614,Z3614⟩⟩,⟨⟨Z1095,Z5160,Z1095,Z1095⟩,⟨(R u118 Z1966 118),Z6166,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z6935 u89 89),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,⟨Z3857,(R Z7635 u89 89),Z3857,Z3857⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34498 ok34498)
