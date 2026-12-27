import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s41370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 7748380190965030502422) (lf 57349)) (node (lf 26940786663461) (lf 927837191689322542) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377247941) (lf 9371783745845017919518) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587295) (lf 1157554856941944858) (lf 17114587295) (lf 17114587295))) (node (node (lf 1206988891270283268) (lf 3473717) (lf 1062934181837635610) (lf 1206988891270283268)) (node (lf 7583703087) (lf 1135039058432458864) (lf 7583703087) (lf 7583703087)) (node (lf 990906280989769924) (lf 9297996778346138517550) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68727060930637) (lf 909834887673495620) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47830836387863) (lf 3375473) (lf 9003074048749571244070) (lf 47830836387863)) (node (lf 12282388631) (lf 9372080975723843518480) (lf 12282388631) (lf 12282388631)) (node (lf 134704470319301) (lf 8855365009061525962828) (lf 134704470319301) (lf 134704470319301)) (node (lf 1675407239156768820) (lf 6125012661583527231496) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 52228882915351) (lf 981874339165716504) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091061) (lf 8855220867485170778140) (lf 16980091061) (lf 16980091061)) (node (lf 67626072629275) (lf 738678859104550926) (lf 67626072629275) (lf 67626072629275)) (node (lf 9372081034555501134010) (lf 9224065669270903930894) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 1351813) (lf 3277079) (lf 8707773012386257649686) (lf 1351813)) (node (lf 11342749833) (lf 1135006073083625524) (lf 11342749833) (lf 11342749833)) (node (lf 12101460473106039078920) (lf 8043618178033072422952) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2105567) (lf 909817289648668705) (lf 2105567) (lf 2105567))) (node (node (lf 87420906365067) (lf 3227973) (lf 7748434241857140441124) (lf 87420906365067)) (node (lf 16174686353) (lf 6420169578360718196752) (lf 16174686353) (lf 16174686353)) (node (lf 122609439694991) (lf 8855419035764380090414) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104396091597) (lf 111061479833674) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117658348617879) (lf 3539321) (lf 8707809056576439468082) (lf 117658348617879)) (node (lf 12416639157) (lf 7379409281792660979736) (lf 12416639157) (lf 12416639157)) (node (lf 14564384979) (lf 9298140911126400680014) (lf 14564384979) (lf 14564384979)) (node (lf 9298262528114529304756) (lf 7231871349203642138632) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8191210140627843104918) (lf 1134996726765027356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 7600977378459460927516) (lf 12819325103) (lf 12819325103)) (node (lf 138003407790235) (lf 88520216395790) (lf 138003407790235) (lf 138003407790235)) (node (lf 139104664527069) (lf 9002758783581515202574) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 22541666230281) (lf 3490077) (lf 9002749782979330211866) (lf 22541666230281)) (node (lf 7315234853) (lf 1135009371618508858) (lf 7315234853) (lf 7315234853)) (node (lf 120410416455883) (lf 9297996777246626889772) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925283) (lf 1157522971909570598) (lf 1925283) (lf 1925283))) (node (node (lf 1140973577) (lf 3227987) (lf 945846089083928612) (lf 1140973577)) (node (lf 33538661834789) (lf 7379409277394614468624) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948559) (lf 9372080995515052818484) (lf 16174948559) (lf 16174948559)) (node (lf 69826572574767) (lf 1126029660020228204) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 50029859676187) (lf 3441023) (lf 945863681269973060) (lf 50029859676187)) (node (lf 8254906427) (lf 9298140881439586730008) (lf 8254906427) (lf 8254906427)) (node (lf 5973401685) (lf 9372081028500401651824) (lf 5973401685) (lf 5973401685)) (node (lf 2039929) (lf 9002893888271801679880) (lf 2039929) (lf 2039929))) (node (node (lf 29140078370853) (lf 1134996726899245086) (lf 29140078370853) (lf 29140078370853)) (node (lf 466977) (lf 8043537107742221467678) (lf 466977) (lf 466977)) (node (lf 8389369885) (lf 909809593067249686) (lf 8389369885) (lf 8389369885)) (node (lf 17114587327) (lf 909805197436993550) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 900812294652502148) (lf 3506473) (lf 9224173762259030786074) (lf 900812294652502148)) (node (lf 7449468967) (lf 963883580894396494) (lf 7449468967) (lf 7449468967)) (node (lf 44535388921925) (lf 9371900847131911159852) (lf 44535388921925) (lf 44535388921925)) (node (lf 16711983273) (lf 1125991177113255974) (lf 16711983273) (lf 16711983273))) (node (node (lf 14295474329) (lf 3375457) (lf 7453367402570055188518) (lf 14295474329)) (node (lf 16443154597) (lf 7527055287578597376016) (lf 16443154597) (lf 16443154597)) (node (lf 119861130461395) (lf 8855364999165921312826) (lf 119861130461395) (lf 119861130461395)) (node (lf 1153054011597390000) (lf 6567680476157833232392) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 837756402579759242) (lf 1080953530431176720) (lf 1098989367538335818) (lf 837756402579759242)) (node (lf 4094124085) (lf 9150296715071022415900) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 909815644542287880) (lf 14564368537) (lf 14564368537)) (node (lf 13946306041455445753914) (lf 6124994650483552600078) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 1368103) (lf 819749701120606252) (lf 1368103) (lf 1368103)) (node (lf 2105529) (lf 8043564129339985739806) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 747682203089248282) (lf 6376087583) (lf 6376087583)) (node (lf 3252619) (lf 7748326147769501958166) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335435) (lf 3326221) (lf 9224119716864478986262) (lf 1335435)) (node (lf 89462576903014139050622984) (lf 1116988376039227438) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1026937276696404100) (lf 8855355976573503766558) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 778273) (lf 141297579835418) (lf 778273) (lf 778273))) (node (node (lf 1171471) (lf 3359035) (lf 1125984577426145306) (lf 1171471)) (node (lf 3288670225) (lf 5756068777307456864272) (lf 3288670225) (lf 3288670225)) (node (lf 1062970472298815684) (lf 9298077843139431333934) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1639378441600868428) (lf 1062957275004371012) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 47832447049751) (lf 3482023) (lf 9224471006431507546150) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 6420169582758764707864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368581) (lf 9298122895628379537484) (lf 14564368581) (lf 14564368581)) (node (lf 139104664576181) (lf 693629116787933192) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 52228882882575) (lf 756694358065217564) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564735) (lf 8043600157037493141532) (lf 1564735) (lf 1564735)) (node (lf 138003542139091) (lf 1157516373229092878) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372076526007534436538) (lf 7453223274187839537166) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 1543577607) (lf 3424537) (lf 9224317875248083648534) (lf 1543577607)) (node (lf 3959808045) (lf 927841589735833654) (lf 3959808045) (lf 3959808045)) (node (lf 13490495625) (lf 9372080988917983051816) (lf 13490495625) (lf 13490495625)) (node (lf 2105565) (lf 945846092506480676) (lf 2105565) (lf 2105565))) (node (node (lf 113810124972175) (lf 3424585) (lf 9224173767756588924964) (lf 113810124972175)) (node (lf 168228903354419) (lf 7600761199080276983824) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436465229) (lf 9150666020136072118318) (lf 5436465229) (lf 5436465229)) (node (lf 139104127590573) (lf 1126010965704917025) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253401) (lf 3277179) (lf 1062947375977168946) (lf 1253401)) (node (lf 12416622745) (lf 9297870665461944008728) (lf 12416622745) (lf 12416622745)) (node (lf 14564384919) (lf 9372026966613175435342) (lf 14564384919) (lf 14564384919)) (node (lf 16712097975) (lf 747672312316477448) (lf 16712097975) (lf 16712097975))) (node (node (lf 270367) (lf 783715955963707422) (lf 270367) (lf 270367)) (node (lf 12819292319) (lf 8043708243428550230044) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029609626) (lf 1157559254183215118) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 7748434229762512535566) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 79791760605869319544422404) (lf 3473695) (lf 7453232287984164061210) (lf 79791760605869319544422404)) (node (lf 103365905588388) (lf 954873083104755784) (lf 103365905588388) (lf 103365905588388)) (node (lf 120410282221707) (lf 7822338316140471222316) (lf 120410282221707) (lf 120410282221707)) (node (lf 2007269) (lf 909818394999078950) (lf 2007269) (lf 2007269))) (node (node (lf 5435957257) (lf 3391829) (lf 9003074047650059616292) (lf 5435957257)) (node (lf 64325524299813) (lf 8855148803294062952464) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027432081) (lf 9371864823832450269238) (lf 14027432081) (lf 14027432081)) (node (lf 7449731119) (lf 141303619682414) (lf 7449731119) (lf 7449731119))) (node (node (lf 1270064574955225115) (lf 734170311808974864) (lf 9003074065242245660740) (lf 1270064574955225115)) (node (lf 8254873627) (lf 6346391615862070296604) (lf 8254873627) (lf 8254873627)) (node (lf 5973385289) (lf 107762945105988) (lf 5973385289) (lf 5973385289)) (node (lf 13872528070710125068344) (lf 909801898902110216) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1315075283132653572) (lf 810740302842593320) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 96718788214909369626001440) (lf 7379472335485979164702) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853149) (lf 1062931982679547926) (lf 14832853149) (lf 14832853149)) (node (lf 1056893) (lf 945833994456023054) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13624369291) (lf 3244331) (lf 882790196742488090) (lf 13624369291)) (node (lf 97318524477583) (lf 1135020366734786638) (lf 97318524477583) (lf 97318524477583)) (node (lf 6241755211) (lf 9150666019036560490540) (lf 6241755211) (lf 6241755211)) (node (lf 16174882985) (lf 909824992068845618) (lf 16174882985) (lf 16174882985))) (node (node (lf 12147990661) (lf 3490145) (lf 9002893904764476096550) (lf 12147990661)) (node (lf 31339772796951) (lf 9371765723749927010320) (lf 31339772796951) (lf 31339772796951)) (node (lf 1744981) (lf 9298113878533520130106) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 639585921259388936) (lf 16443662515) (lf 16443662515))) (node (node (lf 981886983952621706) (lf 734172511369134104) (lf 9003074072938827055186) (lf 981886983952621706)) (node (lf 4094074925) (lf 8043537106642709839900) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 1157554855733985288) (lf 1794139) (lf 1794139)) (node (lf 140204713140459) (lf 7748308128972945932302) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 2751782919) (lf 927836092177694764) (lf 2751782919) (lf 2751782919)) (node (lf 9445588753034933305504) (lf 8043591150937750011934) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 801729254693158938) (lf 8523604047) (lf 8523604047)) (node (lf 3326211) (lf 6125057705276382412822) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 2483101701) (lf 3293455) (lf 9224173760060007530518) (lf 2483101701)) (node (lf 11342766245) (lf 837768497676632116) (lf 11342766245) (lf 11342766245)) (node (lf 1687752) (lf 8855419026968287068190) (lf 1687752) (lf 1687752)) (node (lf 1056857) (lf 1157562553523453978) (lf 1056857) (lf 1056857))) (node (node (lf 43432789811215) (lf 3408193) (lf 7453232293481722200100) (lf 43432789811215)) (node (lf 11879702697) (lf 6420151563962208682000) (lf 11879702697) (lf 11879702697)) (node (lf 12322848423588720623630) (lf 8855364992568851546158) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139104396091627) (lf 1098986072023400516) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10256777044238889312262) (lf 3277173) (lf 882803390882021426) (lf 10256777044238889312262)) (node (lf 3825655833) (lf 7526974227183351070744) (lf 3825655833) (lf 3825655833)) (node (lf 16443482325) (lf 9150666036628746534988) (lf 16443482325) (lf 16443482325)) (node (lf 136905641074869) (lf 7231862342004387381256) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 87421577519247) (lf 837759151358033948) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341883) (lf 7822257242551085383708) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066955) (lf 882794047180668942) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727329366077) (lf 9002749776382260445198) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2617434119) (lf 3195163) (lf 9224470997635414523926) (lf 2617434119)) (node (lf 19998916652) (lf 900822190994817082) (lf 19998916652) (lf 19998916652)) (node (lf 14027399365) (lf 9297942734051098345516) (lf 14027399365) (lf 14027399365)) (node (lf 1777825) (lf 1157554857613033508) (lf 1777825) (lf 1777825))) (node (node (lf 113811198697611) (lf 3162443) (lf 882795694300626980) (lf 113811198697611)) (node (lf 133602945179827) (lf 9150287701274697891856) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436448841) (lf 9372080992216517935150) (lf 5436448841) (lf 5436448841)) (node (lf 8855504637150434525356) (lf 1157554860700041298) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84628054252200188107210760) (lf 3391869) (lf 1125997771565678642) (lf 84628054252200188107210760)) (node (lf 16711622809) (lf 7600842268271616311320) (lf 16711622809) (lf 16711622809)) (node (lf 1761491) (lf 9372081013107238862932) (lf 1761491) (lf 1761491)) (node (lf 17114751191) (lf 7453286321284087955464) (lf 17114751191) (lf 17114751191))) (node (node (lf 1319071) (lf 900809546275553310) (lf 1319071) (lf 1319071)) (node (lf 17114325151) (lf 9150566931048665137180) (lf 17114325151) (lf 17114325151)) (node (lf 6241869909) (lf 738672804677034006) (lf 6241869909) (lf 6241869909)) (node (lf 69827243663455) (lf 7453367389375915655182) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 92919001325701) (lf 3227941) (lf 9002758790178584969242) (lf 92919001325701)) (node (lf 129754989961380) (lf 1144024267454660680) (lf 129754989961380) (lf 129754989961380)) (node (lf 129206509461643) (lf 9298077842039919706156) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906676933) (lf 1062940782329954342) (lf 15906676933) (lf 15906676933))) (node (node (lf 114910844559503) (lf 3359063) (lf 9224471005331995918372) (lf 114910844559503)) (node (lf 134702591025331) (lf 6715389541134645952528) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 9372026953419035902006) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 1126034055449444385) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 102815008792731) (lf 774708755769425936) (lf 9224471022924181962820) (lf 102815008792731)) (node (lf 138001260109979) (lf 6862900449926877265948) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973286937) (lf 725162012505718792) (lf 5973286937) (lf 5973286937)) (node (lf 2039993) (lf 9224317867551502254088) (lf 2039993) (lf 2039993))) (node (node (lf 95119098552453) (lf 927833893154439208) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564833) (lf 8043555122140730982430) (lf 1564833) (lf 1564833)) (node (lf 16980353229) (lf 1098960780235382806) (lf 16980353229) (lf 16980353229)) (node (lf 2105597) (lf 9003074035555431710734) (lf 2105597) (lf 2105597)))) (node (node (node (lf 5167521797) (lf 3457327) (lf 8707773014585280905242) (lf 5167521797)) (node (lf 96768768655502) (lf 1144030864524427348) (lf 96768768655502) (lf 96768768655502)) (node (lf 7315497029) (lf 9372080991117006307372) (lf 7315497029) (lf 7315497029)) (node (lf 131956697792680) (lf 1157554858552557618) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 98966516727940) (lf 3424615) (lf 909818391576526886) (lf 98966516727940)) (node (lf 11437260579666835947542) (lf 8043618164838932889616) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 64327403610181) (lf 9298140900131284402234) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315731) (lf 6124994647185017716744) (lf 16846315731) (lf 16846315731))) (node (node (lf 10478164998020239958042) (lf 783715955561054232) (lf 1099008059236008044) (lf 10478164998020239958042)) (node (lf 8389107757) (lf 8043555121041219354652) (lf 8389107757) (lf 8389107757)) (node (lf 67626206978075) (lf 1157559253780561928) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067163835) (lf 6051225688587089690638) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 3691307015) (lf 1116987276527599660) (lf 3691307015) (lf 3691307015)) (node (lf 46734412128261) (lf 7379535385880762466334) (lf 46734412128261) (lf 46734412128261)) (node (lf 14967070927) (lf 882794047985975322) (lf 14967070927) (lf 14967070927)) (node (lf 3482023) (lf 7748371183765775745046) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 4630814725) (lf 3490065) (lf 882787997719232534) (lf 4630814725)) (node (lf 11342766217) (lf 954862087988478004) (lf 11342766217) (lf 11342766217)) (node (lf 44535120437257) (lf 9298239963929923944478) (lf 44535120437257) (lf 44535120437257)) (node (lf 106390194915959185433296928) (lf 801730904430362660) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 9961448981879765196806) (lf 3522881) (lf 9002758795676143108132) (lf 9961448981879765196806)) (node (lf 11879686289) (lf 7600743184681767469072) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300559) (lf 8855392014166615818286) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127639725) (lf 945866983227408458) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118208171548823) (lf 3424633) (lf 8707773027779420438578) (lf 118208171548823)) (node (lf 8120639541) (lf 9371648634557661675544) (lf 8120639541) (lf 8120639541)) (node (lf 52232641470487) (lf 9372062994310682837068) (lf 52232641470487) (lf 52232641470487)) (node (lf 9298276040563618513108) (lf 738665113061720072) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 105014031999119) (lf 963859940924637212) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 9150422815860589019164) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356763) (lf 1157540562485264398) (lf 138003676356763) (lf 138003676356763)) (node (lf 139105067245805) (lf 7453232281387094294542) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 22541129293831) (lf 3326235) (lf 7453223280784909303834) (lf 22541129293831)) (node (lf 401453) (lf 963872585778118714) (lf 401453) (lf 401453)) (node (lf 50033081294923) (lf 7379535393577343860780) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925349) (lf 1157559255659610148) (lf 1925349) (lf 1925349))) (node (node (lf 927837190414786698) (lf 3342667) (lf 909817292064899108) (lf 927837190414786698)) (node (lf 1089973376486105250) (lf 6420178585559972954128) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 5436416017) (lf 9371783757939645825076) (lf 5436416017) (lf 5436416017)) (node (lf 8523751535) (lf 1126015366369067090) (lf 8523751535) (lf 8523751535))) (node (node (lf 14563877001) (lf 3539325) (lf 909834884250943556) (lf 14563877001)) (node (lf 67624059232283) (lf 7896044216647034552344) (lf 67624059232283) (lf 67624059232283)) (node (lf 14967038103) (lf 9372026973210245202010) (lf 14967038103) (lf 14967038103)) (node (lf 139654621708470) (lf 7453367386077380771848) (lf 139654621708470) (lf 139654621708470))) (node (node (lf 1351843) (lf 963859941058854942) (lf 1351843) (lf 1351843)) (node (lf 516129) (lf 9372080982320913285148) (lf 516129) (lf 516129)) (node (lf 6241820749) (lf 1157516373765963798) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186097745982) (lf 9002893891570336563214) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 110512261243017) (lf 3211559) (lf 7748434236359582302234) (lf 110512261243017)) (node (lf 3288719375) (lf 1080976071694614604) (lf 3288719375) (lf 3288719375)) (node (lf 1053955576194228362) (lf 9371873825534146887724) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 15369543845) (lf 91268123050022) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674638256168252850312) (lf 3391835) (lf 8707664934791293583398) (lf 7674638256168252850312)) (node (lf 16443154611) (lf 8043555114444149587984) (lf 16443154611) (lf 16443154611)) (node (lf 185823505580115) (lf 8043699252721969889338) (lf 185823505580115) (lf 185823505580115)) (node (lf 16175177937) (lf 5534662808028219293704) (lf 16175177937) (lf 16175177937))) (node (node (lf 120409073885339) (lf 900809545336029200) (lf 9224317903835385970762) (lf 120409073885339)) (node (lf 1126004373065261210) (lf 7822131141761518780444) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885015) (lf 747686057956655112) (lf 16711885015) (lf 16711885015)) (node (lf 69827377979451) (lf 1125974681821495304) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8412526040113757855906) (lf 1134999476013858856) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1548449) (lf 6715398556030482104350) (lf 1548449) (lf 1548449)) (node (lf 1826911) (lf 1157562553255018518) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 6051225692985136201750) (lf 3187075) (lf 3187075)))) (node (node (node (lf 3020136453) (lf 3309875) (lf 8707809043382299934746) (lf 3020136453)) (node (lf 1450033) (lf 1117012565295038554) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 7600896323561772761134) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 1125997771565187105) (lf 16846266603) (lf 16846266603))) (node (node (lf 116560313417860) (lf 3342701) (lf 945847188595556390) (lf 116560313417860)) (node (lf 12416639143) (lf 9371864802941729341456) (lf 12416639143) (lf 12416639143)) (node (lf 12544308438262711230532) (lf 9298276008120105762874) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727597867093) (lf 675614718278418440) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 990895282853224602) (lf 918823944382414872) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12685107357) (lf 6862972507520915324956) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195803) (lf 725164211931660302) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578660539) (lf 7453178238191565750286) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 95668787273890) (lf 819750800632234030) (lf 95668787273890) (lf 95668787273890)) (node (lf 1459212463588810756) (lf 8043618172535514284062) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 17114587351) (lf 945844442769276954) (lf 17114587351) (lf 17114587351)) (node (lf 3424519) (lf 9224110709665224228886) (lf 3424519) (lf 3424519)))))) (node (node (node (node (node (lf 17314136068) (lf 3195149) (lf 8707610882799672016918) (lf 17314136068)) (node (lf 31338833174565) (lf 954858789453594670) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026937276964864197) (lf 8043681222930297585694) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 778333) (lf 84669777584154) (lf 778333) (lf 778333))) (node (node (lf 1207006483456327684) (lf 3506485) (lf 9003074042152501477402) (lf 1207006483456327684)) (node (lf 3288703017) (lf 1144046257687216240) (lf 3288703017) (lf 3288703017)) (node (lf 1062963875027697860) (lf 9371783754641110941742) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68727060930605) (lf 1157536168062566468) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47832447000599) (lf 3408241) (lf 9224434977634488516646) (lf 47832447000599)) (node (lf 105015642742935) (lf 5829873772398985314328) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916741) (lf 9298086866831360507980) (lf 14295916741) (lf 14295916741)) (node (lf 1675405039931916340) (lf 7231817306008113594376) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 34636696870927) (lf 1116982327987077144) (lf 34636696870927) (lf 34636696870927)) (node (lf 12684992669) (lf 9371729701549977747484) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961242) (lf 738668412871671822) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372081034555501002938) (lf 6125057700878335901710) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 1613957) (lf 3326231) (lf 909809595483504662) (lf 1613957)) (node (lf 11879653513) (lf 1144013272338382900) (lf 11879653513) (lf 11879653513)) (node (lf 14027399365) (lf 9371783751342576058408) (lf 14027399365) (lf 14027399365)) (node (lf 1826977) (lf 909817295487451172) (lf 1826977) (lf 1826977))) (node (node (lf 96216999387275) (lf 3260741) (lf 8707664933691781955620) (lf 96216999387275)) (node (lf 1466419) (lf 6715317483540607893520) (lf 1466419) (lf 1466419)) (node (lf 14966972559) (lf 9150566940944269787182) (lf 14966972559) (lf 14966972559)) (node (lf 139104396091565) (lf 141300801060938) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117659959230615) (lf 3187075) (lf 945853785665323058) (lf 117659959230615)) (node (lf 12416639145) (lf 7526983234382605828120) (lf 12416639145) (lf 12416639145)) (node (lf 14564384979) (lf 9371927887421373104206) (lf 14564384979) (lf 14564384979)) (node (lf 9298276040562678857908) (lf 7453232278088559411208) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191210140627843104910) (lf 1144003926019784732) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 8043699236229295472668) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675210) (lf 141296774529038) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527037) (lf 9224119712466432475150) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 40133852274697) (lf 3359007) (lf 9224110711864247484442) (lf 40133852274697)) (node (lf 499757) (lf 1144016570873266234) (lf 499757) (lf 499757)) (node (lf 129206509478091) (lf 9371783753541599313964) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990819) (lf 882796790993436705) (lf 1990819) (lf 1990819))) (node (node (lf 3288473615) (lf 3277139) (lf 9002956954059747770404) (lf 3288473615)) (node (lf 64325524299827) (lf 7526983229984559317008) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448465) (lf 8043618185729653817398) (lf 14027448465) (lf 14027448465)) (node (lf 62129856700463) (lf 1157562559026380908) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 50031738724379) (lf 3473791) (lf 9002956971651933814852) (lf 50031738724379)) (node (lf 3959840795) (lf 9372026936926361485336) (lf 3959840795) (lf 3959840795)) (node (lf 5973401673) (lf 9372081032898448162936) (lf 5973401673) (lf 5973401673)) (node (lf 1693423836756607064) (lf 9224254817156718952456) (lf 1693423836756607064) (lf 1693423836756607064))) (node (node (lf 29139809902597) (lf 1144003926154002462) (lf 29139809902597) (lf 29139809902597)) (node (lf 1056825) (lf 6420241643651337650206) (lf 1056825) (lf 1056825)) (node (lf 14832853205) (lf 909815645481811990) (lf 14832853205) (lf 14832853205)) (node (lf 1153061709118423230) (lf 9002920913168100835342) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 900812294652559497) (lf 3522857) (lf 7453367395972985421850) (lf 900812294652559497)) (node (lf 7449468943) (lf 981897979403911246) (lf 7449468943) (lf 7449468943)) (node (lf 5436448843) (lf 8855419034664868462636) (lf 5436448843) (lf 5436448843)) (node (lf 15369576617) (lf 1157562554328760358) (lf 15369576617) (lf 15369576617))) (node (node (lf 12147957893) (lf 3408225) (lf 7748515307749944885286) (lf 12147957893)) (node (lf 9002857885867424759972) (lf 9371729694952907980816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 133055269994707) (lf 9298086856935755857978) (lf 133055269994707) (lf 133055269994707)) (node (lf 2007283) (lf 7231763262812585050120) (lf 2007283) (lf 2007283))) (node (node (lf 981871590655615114) (lf 1116982327450206224) (lf 1126010965705211978) (lf 981871590655615114)) (node (lf 4094124077) (lf 9297870667660967264284) (lf 4094124077) (lf 4094124077)) (node (lf 16711885001) (lf 945844441561317384) (lf 16711885001) (lf 16711885001)) (node (lf 1702428837122097210) (lf 6567716508253387145230) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 30239724216359) (lf 837764099630121004) (lf 30239724216359) (lf 30239724216359)) (node (lf 1450145) (lf 8855220868584682405918) (lf 1450145) (lf 1450145)) (node (lf 6376054863) (lf 747686059164614682) (lf 6376054863) (lf 6376054863)) (node (lf 3260675) (lf 8707556839604143472662) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 10872766596) (lf 3211535) (lf 7231925400095752077334) (lf 10872766596)) (node (lf 10920724719606218145800) (lf 1135002774548742190) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1026937276964839556) (lf 9298077834343338311710) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 761945) (lf 1098966830100152346) (lf 761945) (lf 761945))) (node (node (lf 17043571204103) (lf 3391803) (lf 9224470999834437779482) (lf 17043571204103)) (node (lf 7583703081) (lf 5829855753602429288464) (lf 7583703081) (lf 7583703081)) (node (lf 1695823) (lf 9371864819434403758126) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868396) (lf 1157554859760517188) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 47832446984199) (lf 3506545) (lf 7453367409167124955186) (lf 47832446984199)) (node (lf 1515577) (lf 6641530511643681980440) (lf 1515577) (lf 1515577)) (node (lf 16443449557) (lf 8855419052257054507084) (lf 16443449557) (lf 16443449557)) (node (lf 139104933028069) (lf 9224065665972369047560) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86441664369572614550798358) (lf 774708756574732316) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341815) (lf 9371765730346996776988) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139083) (lf 801729253887852558) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 7748371179367729233934) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3473689) (lf 1062931982814380054) (lf 2617319431)) (node (lf 163831125229612) (lf 981884785264377910) (lf 163831125229612) (lf 163831125229612)) (node (lf 1712329) (lf 7527055302971760164908) (lf 1712329) (lf 1712329)) (node (lf 1810593) (lf 1157540563961659428) (lf 1810593) (lf 1810593))) (node (node (lf 113811198713999) (lf 3457353) (lf 7453367401470543560740) (lf 113811198713999)) (node (lf 168229171789875) (lf 7822122127965194256400) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465225) (lf 9298239972726016966702) (lf 5436465225) (lf 5436465225)) (node (lf 139104127393965) (lf 1126010968322555978) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10330428900450345598984) (lf 3309947) (lf 9003074055346641010738) (lf 10330428900450345598984)) (node (lf 16711622837) (lf 6862963498122637312024) (lf 16711622837) (lf 16711622837)) (node (lf 14564384919) (lf 9372062995410194464846) (lf 14564384919) (lf 14564384919)) (node (lf 17114800343) (lf 9002758780282980319240) (lf 17114800343) (lf 17114800343))) (node (node (lf 270365) (lf 810737553727979550) (lf 270365) (lf 270365)) (node (lf 17114325175) (lf 8043735265026314502172) (lf 17114325175) (lf 17114325175)) (node (lf 9224362949183415074970) (lf 1125988427059118094) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445872513899808129212) (lf 8707664921597154050062) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 84122371432581) (lf 3490079) (lf 7748380193164053757978) (lf 84122371432581)) (node (lf 1062952877965025444) (lf 963880282359513160) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 129206375243915) (lf 8043699245025388494892) (lf 129206375243915) (lf 129206375243915)) (node (lf 1876165) (lf 1157536166049300518) (lf 1876165) (lf 1876165))) (node (node (lf 82209907429036952849072136) (lf 3424597) (lf 9224434976534976888868) (lf 82209907429036952849072136)) (node (lf 11363716799950966136882) (lf 9297870661063897497616) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16174948553) (lf 9371900852629469298742) (lf 16174948553) (lf 16174948553)) (node (lf 69826438094895) (lf 137449758998638) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1270064576834273307) (lf 734172510832263184) (lf 9224434994127162933316) (lf 1270064576834273307)) (node (lf 94905178124558541550665754) (lf 6420178592157042720796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901717) (lf 137449759055994) (lf 8120901717) (lf 8120901717)) (node (lf 2040053) (lf 9002920909869565952008) (lf 2040053) (lf 2040053))) (node (node (lf 1315079681179164676) (lf 819747502097350696) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1564861) (lf 7527046288075924013086) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 1062938032812687382) (lf 14832804045) (lf 14832804045)) (node (lf 1056889) (lf 9002956941965119864846) (lf 1056889) (lf 1056889)))) (node (node (node (lf 111061010333835) (lf 3260715) (lf 9002893898167406329882) (lf 111061010333835)) (node (lf 105015105872015) (lf 1144027565989544014) (lf 105015105872015) (lf 105015105872015)) (node (lf 7315497035) (lf 9298239971626505338924) (lf 7315497035) (lf 7315497035)) (node (lf 16711753897) (lf 1157536166854606898) (lf 16711753897) (lf 16711753897))) (node (node (lf 14295474309) (lf 3514795) (lf 9224254833649393369126) (lf 14295474309)) (node (lf 34638307680279) (lf 7527109330774125920272) (lf 34638307680279) (lf 34638307680279)) (node (lf 48933972369477) (lf 9371900854828492554298) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056435) (lf 9002650693891923230728) (lf 2056435) (lf 2056435))) (node (node (lf 1286173) (lf 734173610880778264) (lf 9224435001823744327762) (lf 1286173)) (node (lf 4094074909) (lf 6420241642551826022428) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978131) (lf 88519813742600) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204713140443) (lf 675618016813301774) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 30239724199943) (lf 954857689941966892) (lf 30239724199943) (lf 30239724199943)) (node (lf 1613893) (lf 6863008537417445982238) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 801725404724740122) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 6567779563046216957974) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 4630585349) (lf 3375377) (lf 7453367393773962166294) (lf 4630585349)) (node (lf 97318121824393) (lf 900818892459933748) (lf 97318121824393) (lf 97318121824393)) (node (lf 1753288) (lf 9150566932148176764958) (lf 1753288) (lf 1753288)) (node (lf 729121) (lf 747687700647411745) (lf 729121) (lf 729121))) (node (node (lf 43433863553039) (lf 3440961) (lf 7748380198661611896868) (lf 43433863553039)) (node (lf 11879702673) (lf 6641512492847125954576) (lf 11879702673) (lf 11879702673)) (node (lf 100949364644900102929465358) (lf 9150512897748741242926) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873101) (lf 1157559257807093828) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 84023517546408279848181766) (lf 3309941) (lf 9002893911361545863218) (lf 84023517546408279848181766)) (node (lf 8120639543) (lf 7600761203478323494936) (lf 8120639543) (lf 8120639543)) (node (lf 16443416773) (lf 9298239989218691383372) (lf 16443416773) (lf 16443416773)) (node (lf 139104664461525) (lf 7453223270889304653832) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 122606218076311) (lf 900809546141335580) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228309039) (lf 7896044218846057807900) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356819) (lf 1157532865903755278) (lf 138003676356819) (lf 138003676356819)) (node (lf 114852675792889672658288700) (lf 9224110705267177717774) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9666265043505212620807) (lf 3244315) (lf 6125057707475405668378) (lf 9666265043505212620807)) (node (lf 19998916654) (lf 918836589504331834) (lf 19998916654) (lf 19998916654)) (node (lf 13490495625) (lf 9371729710346070769708) (lf 13490495625) (lf 13490495625)) (node (lf 2105553) (lf 90167335747617) (lf 2105553) (lf 2105553))) (node (node (lf 113811198828687) (lf 3244363) (lf 9224254832549881741348) (lf 113811198828687)) (node (lf 133603213615283) (lf 9371648630159615164432) (lf 133603213615283) (lf 133603213615283)) (node (lf 7583965261) (lf 9371765743541136310324) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368015970476) (lf 115459526344786) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10330573028833030774792) (lf 3416479) (lf 9224471013028577312818) (lf 10330573028833030774792)) (node (lf 1531963) (lf 9371765728147973521432) (lf 1531963) (lf 1531963)) (node (lf 14430134423) (lf 9372026971011221946454) (lf 14430134423) (lf 14430134423)) (node (lf 16309215415) (lf 7748434226463977652232) (lf 16309215415) (lf 16309215415))) (node (node (lf 1319069) (lf 918823944785068062) (lf 1319069) (lf 1319069)) (node (lf 9371806279240076607646) (lf 9298140883638609985564) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869901) (lf 738678859641421846) (lf 6241869901) (lf 6241869901)) (node (lf 69827243663423) (lf 7748515294555805351950) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 92919001391241) (lf 3260709) (lf 9224119719063502241818) (lf 92919001391241)) (node (lf 1062952877965025444) (lf 927853684363739212) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 129207314768011) (lf 9371864818334892130348) (lf 129207314768011) (lf 129207314768011)) (node (lf 15906676901) (lf 1157554857747251238) (lf 15906676901) (lf 15906676901))) (node (node (lf 792721505079378056) (lf 3408215) (lf 7231925408891845099558) (lf 792721505079378056)) (node (lf 134702859460787) (lf 6862963493724590800912) (lf 134702859460787) (lf 134702859460787)) (node (lf 50033618231379) (lf 9372062982216054931510) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991998988336) (lf 1126034058066739316) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 120407194837147) (lf 783715955024183312) (lf 8707809069770579001418) (lf 120407194837147)) (node (lf 855787295844221082) (lf 7379409283991684235292) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120901657) (lf 725164211529007112) (lf 8120901657) (lf 8120901657)) (node (lf 16712114393) (lf 9003074032256896827400) (lf 16712114393) (lf 16712114393))) (node (node (lf 99517413499013) (lf 981877088682983464) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105535) (lf 8855211861385427648542) (lf 2105535) (lf 2105535)) (node (lf 14832738461) (lf 1098966829831716886) (lf 14832738461) (lf 14832738461)) (node (lf 2105593) (lf 1098956382189502478) (lf 2105593) (lf 2105593)))) (node (node (node (lf 3020136465) (lf 3162419) (lf 909811794506760218) (lf 3020136465)) (node (lf 104465417232526) (lf 1117010366271782998) (lf 104465417232526) (lf 104465417232526)) (node (lf 114912724082885) (lf 9371756733043346669614) (lf 114912724082885) (lf 114912724082885)) (node (lf 136354744303784) (lf 97867340300338) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 116558702772356) (lf 3178861) (lf 9002920926362240368678) (lf 116558702772356)) (node (lf 11437260579666835849238) (lf 9297996761853464100880) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 64327672045637) (lf 9371927876426256826426) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 6567716504954852261896) (lf 16846315699) (lf 16846315699))) (node (node (lf 12684861595) (lf 810737553325326360) (lf 1126029657402884204) (lf 12684861595)) (node (lf 8389107741) (lf 8855211860285916020764) (lf 8389107741) (lf 8389107741)) (node (lf 52232909905995) (lf 1125988426656464904) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067032763) (lf 6125012664882062114830) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10846928735012546469894) (lf 1135001675037114412) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1459212463857270853) (lf 7527109338470707314718) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587355) (lf 909811792090505242) (lf 17114587355) (lf 17114587355)) (node (lf 3514795) (lf 8707601875600417259542) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1122437) (lf 3522833) (lf 9002893895968383074326) (lf 1122437)) (node (lf 97318121808009) (lf 981883685752750132) (lf 97318121808009) (lf 97318121808009)) (node (lf 48933166948361) (lf 9372026940224896368670) (lf 48933166948361) (lf 48933166948361)) (node (lf 1827037) (lf 882795691481792545) (lf 1827037) (lf 1827037))) (node (node (lf 9961593097067841052678) (lf 3547567) (lf 9224119724561060380708) (lf 9961593097067841052678)) (node (lf 16174686381) (lf 8043465042451602014224) (lf 16174686381) (lf 16174686381)) (node (lf 14027448463) (lf 9298113871936450363438) (lf 14027448463) (lf 14027448463)) (node (lf 130307900154029) (lf 1157540566511796298) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782161559) (lf 3449251) (lf 909824988646293554) (lf 118209782161559)) (node (lf 3825541145) (lf 6346391613663047041048) (lf 3825541145) (lf 3825541145)) (node (lf 12617996333166656897046) (lf 9372081008709192351820) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 9298276040563618513076) (lf 9002749773083725561864) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 122606218043535) (lf 981874339434151964) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341871) (lf 9297996768450533867548) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855819) (lf 1062938032275816462) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245789) (lf 7748380186566983991310) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 40133315338247) (lf 3375389) (lf 7748371185964799000602) (lf 40133315338247)) (node (lf 7315267629) (lf 981886984287633466) (lf 7315267629) (lf 7315267629)) (node (lf 181424653697099) (lf 7527109346167288709164) (lf 181424653697099) (lf 181424653697099)) (node (lf 1990885) (lf 1125990077601628196) (lf 1990885) (lf 1990885))) (node (node (lf 927837191354318991) (lf 3359055) (lf 9002920925262728740900) (lf 927837191354318991)) (node (lf 1089973376620322978) (lf 6641539514444890226704) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7583965201) (lf 9371864822732938641460) (lf 7583965201) (lf 7583965201)) (node (lf 7584211023) (lf 1157562557281550418) (lf 7584211023) (lf 7584211023))) (node (node (lf 7969822190145161576584) (lf 3359103) (lf 9002920942854914785348) (lf 7969822190145161576584)) (node (lf 4228341811) (lf 8043618169236979400728) (lf 4228341811) (lf 4228341811)) (node (lf 14967038103) (lf 9372081016405773746266) (lf 14967038103) (lf 14967038103)) (node (lf 136355683942582) (lf 7748515291257270468616) (lf 136355683942582) (lf 136355683942582))) (node (node (lf 1368227) (lf 981874339568369694) (lf 1368227) (lf 1368227)) (node (lf 499761) (lf 6346436652957855711262) (lf 499761) (lf 499761)) (node (lf 8389369941) (lf 801729254424723478) (lf 8389369941) (lf 8389369941)) (node (lf 14093889002892771967038) (lf 9224254820455253835790) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 756688309946753156) (lf 3309863) (lf 8707664928194223816730) (lf 756688309946753156)) (node (lf 7449485359) (lf 1117004868713644108) (lf 7449485359) (lf 7449485359)) (node (lf 1053962173263995018) (lf 8855392013067104190508) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 909351) (lf 141298385141798) (lf 909351) (lf 909351))) (node (node (lf 936845490254913672) (lf 3440987) (lf 801732000519438374) (lf 936845490254913672)) (node (lf 12416622757) (lf 9297933711458680799248) (lf 12416622757) (lf 12416622757)) (node (lf 185823505596499) (lf 8855355991966666555450) (lf 185823505596499) (lf 185823505596499)) (node (lf 16175177905) (lf 5682236760618164142088) (lf 16175177905) (lf 16175177905))) (node (node (lf 102815008776331) (lf 918823943845543952) (lf 1062960570116702282) (lf 102815008776331)) (node (lf 1126003273486450842) (lf 7895918118056491204636) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14564384921) (lf 882794046778015752) (lf 14564384921) (lf 14564384921)) (node (lf 68727731871803) (lf 9224470989938833129480) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8412490009117514285188) (lf 1144006675268616232) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 2105533) (lf 7379481342685233922078) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 738675003700289562) (lf 6376087639) (lf 6376087639)) (node (lf 3195139) (lf 6125012669280108625942) (lf 3195139) (lf 3195139)))) (node (node (node (lf 5167620101) (lf 3326259) (lf 945840591525789722) (lf 5167620101)) (node (lf 3288719405) (lf 1135026963804553306) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629963) (lf 7896044228741662457902) (lf 130306960629963) (lf 130306960629963)) (node (lf 15906726091) (lf 1125997774183022642) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 3285391) (lf 9002956955159259398182) (lf 1237015)) (node (lf 12819292339) (lf 9298140877041540218896) (lf 12819292339) (lf 12819292339)) (node (lf 14564368595) (lf 9372062984415078187066) (lf 14564368595) (lf 14564368595)) (node (lf 68727597867061) (lf 9002686722688942260232) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1302559) (lf 927831143637172248) (lf 1302559) (lf 1302559)) (node (lf 16980091067) (lf 7527055294175667142684) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694859) (lf 693632416597884942) (lf 67626072694859) (lf 67626072694859)) (node (lf 138005018534075) (lf 7748326143371455447054) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 100066833784994) (lf 837765199141748782) (lf 100066833784994) (lf 100066833784994)) (node (lf 1459212463857246212) (lf 8855274911780210950174) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14967038111) (lf 1157540563290570778) (lf 14967038111) (lf 14967038111)) (node (lf 3178761) (lf 6567788570245471715350) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 1138821) (lf 3244301) (lf 747680008897871894) (lf 1138821)) (node (lf 22542605918217) (lf 981880387217866798) (lf 22542605918217) (lf 22542605918217)) (node (lf 954875284611965060) (lf 7600977379558972555294) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 778329) (lf 88521021702170) (lf 778329) (lf 778329))) (node (node (lf 1207006484530069508) (lf 3359031) (lf 9224434971037418749978) (lf 1207006484530069508)) (node (lf 3288702993) (lf 1135043456478969976) (lf 3288702993) (lf 3288702993)) (node (lf 1062970472298815690) (lf 8043699246124900122670) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 62129722466349) (lf 945863684692525124) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 30238650327047) (lf 3441009) (lf 1098969576329035814) (lf 30238650327047)) (node (lf 12819292327) (lf 6198808653873847435288) (lf 12819292327) (lf 12819292327)) (node (lf 16443416787) (lf 8855392030659290234956) (lf 16443416787) (lf 16443416787)) (node (lf 1675407238955171892) (lf 7453178234893030866952) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 52228882915343) (lf 1134996726496591896) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091053) (lf 8043591149838238384156) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 1157515273717448718) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9372081034554964132026) (lf 6567779558648170446862) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13221798021) (lf 3375385) (lf 9002920917566147346454) (lf 13221798021)) (node (lf 12416524425) (lf 837769597188259894) (lf 12416524425) (lf 12416524425)) (node (lf 14564270277) (lf 9372026945722454507560) (lf 14564270277) (lf 14564270277)) (node (lf 1810649) (lf 1157536165915082788) (lf 1810649) (lf 1810649))) (node (node (lf 113809185431691) (lf 3293509) (lf 801730901007810596) (lf 113809185431691)) (node (lf 32439284441139) (lf 6862891436130552741904) (lf 32439284441139) (lf 32439284441139)) (node (lf 999913480378728590) (lf 9298140893534214635566) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 132507057627309) (lf 1098989370558283850) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 963870386419859607) (lf 3219847) (lf 9002956961756329164850) (lf 963870386419859607)) (node (lf 12416639129) (lf 7600770210677578252312) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748119) (lf 9150666037728258162766) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114800371) (lf 7748380183268449107976) (lf 17114800371) (lf 17114800371))) (node (node (lf 8191210140627843072142) (lf 756694358199435294) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 8855355975473992138780) (lf 17114325179) (lf 17114325179)) (node (lf 8191345281055680184474) (lf 1098966829294845966) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131228) (lf 7231925395697705566222) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 40134926016521) (lf 3408159) (lf 6567788572444494970906) (lf 40134926016521)) (node (lf 892973) (lf 918844286085726280) (lf 892973) (lf 892973)) (node (lf 113813212455051) (lf 8043681230626878980140) (lf 113813212455051) (lf 113813212455051)) (node (lf 133056612303010) (lf 882796797234806822) (lf 133056612303010) (lf 133056612303010))) (node (node (lf 5435957263) (lf 3293523) (lf 9224317882944665042980) (lf 5435957263)) (node (lf 64324987412517) (lf 7822131135164449013776) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432137) (lf 9371783759039157452854) (lf 14027432137) (lf 14027432137)) (node (lf 8523735119) (lf 134148204118049) (lf 8523735119) (lf 8523735119))) (node (node (lf 50031738740763) (lf 3506559) (lf 9224317900536851087428) (lf 50031738740763)) (node (lf 8254873651) (lf 9372080980121890029592) (lf 8254873651) (lf 8254873651)) (node (lf 8120901719) (lf 88520216551438) (lf 8120901719) (lf 8120901719)) (node (lf 13872528070710125068344) (lf 7748542312855034740744) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10773132750418941878276) (lf 774711505823563816) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 401441) (lf 6641602572536254922782) (lf 401441) (lf 401441)) (node (lf 14832853197) (lf 945844442500841494) (lf 14832853197) (lf 14832853197)) (node (lf 2105473) (lf 9224281842053018107918) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10403045515) (lf 3162411) (lf 7748515301152875118618) (lf 10403045515)) (node (lf 61026049777679) (lf 1080977171206242382) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 9298140892434703007788) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712081609) (lf 882803394304573490) (lf 16712081609) (lf 16712081609))) (node (node (lf 14295441541) (lf 3440993) (lf 8707745999584586399782) (lf 14295441541)) (node (lf 1499191) (lf 6862999522521609830416) (lf 1499191) (lf 1499191)) (node (lf 133055538430163) (lf 9371873833230728282170) (lf 133055538430163) (lf 133055538430163)) (node (lf 16846332147) (lf 7453124191697502322696) (lf 16846332147) (lf 16846332147))) (node (node (lf 981886983952629915) (lf 1134996725959720976) (lf 9224471026222716846154) (lf 981886983952629915)) (node (lf 4094124061) (lf 9371657643955939688476) (lf 4094124061) (lf 4094124061)) (node (lf 14564270233) (lf 1157540562082611208) (lf 14564270233) (lf 14564270233)) (node (lf 1702429936633724986) (lf 7231799294908138962958) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 3154452519) (lf 900814494413422636) (lf 3154452519) (lf 3154452519)) (node (lf 2105521) (lf 6862999530218191224862) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 747682209196195866) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 693636813369327638) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1089541) (lf 3244303) (lf 7453286328980669349910) (lf 1089541)) (node (lf 10920724719606218129416) (lf 1144009973803499566) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14430101705) (lf 8043735266125826129950) (lf 14430101705) (lf 14430101705)) (node (lf 761937) (lf 1157559254988521498) (lf 761937) (lf 761937))) (node (node (lf 25839664226311) (lf 3350935) (lf 6567788577942053109796) (lf 25839664226311)) (node (lf 7583703057) (lf 6198790635077291409424) (lf 7583703057) (lf 7583703057)) (node (lf 52232104534031) (lf 7822347324439237607470) (lf 52232104534031) (lf 52232104534031)) (node (lf 1639371844329504812) (lf 107762944950340) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 10256632915856673923078) (lf 3539313) (lf 7748515314347014651954) (lf 10256632915856673923078)) (node (lf 3825655861) (lf 6862891440528599253016) (lf 3825655861) (lf 3825655861)) (node (lf 134705007206597) (lf 9298140910026889052236) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028053) (lf 6125057697579801018376) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86441664369572614550798350) (lf 783715955829489692) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228341807) (lf 7379535384781250838556) (lf 4228341807) (lf 4228341807)) (node (lf 121510733373595) (lf 801718807654973454) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084845) (lf 8707601871202370748430) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1543626759) (lf 3490073) (lf 9003074039953478221846) (lf 1543626759)) (node (lf 163831125229612) (lf 1135007172595253302) (lf 163831125229612) (lf 163831125229612)) (node (lf 1777865) (lf 7600842279266732589100) (lf 1777865) (lf 1777865)) (node (lf 1777873) (lf 1062939679260966945) (lf 1777873) (lf 1777873))) (node (node (lf 96217938911371) (lf 3490121) (lf 7748515306650433257508) (lf 96217938911371)) (node (lf 168229171806259) (lf 7895909104260166680592) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965263) (lf 9372026949020989390894) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368016167116) (lf 1157562556744679498) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10330573015638421454856) (lf 3342715) (lf 9224434984231558283314) (lf 10330573015638421454856)) (node (lf 12416524441) (lf 7527046284777389129752) (lf 12416524441) (lf 12416524441)) (node (lf 14967038163) (lf 9372081009808703979598) (lf 14967038163) (lf 14967038163)) (node (lf 17114800311) (lf 9224119709167897591816) (lf 17114800311) (lf 17114800311))) (node (node (lf 270361) (lf 819744752982736926) (lf 270361) (lf 270361)) (node (lf 12819226783) (lf 8043744272225569259548) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956382669815962) (lf 1157562552718147598) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872510601273245884) (lf 801718806379905038) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 92918464454789) (lf 3522847) (lf 8707610884998695272474) (lf 92918464454789)) (node (lf 129754184655012) (lf 1117002669690388552) (lf 129754184655012) (lf 129754184655012)) (node (lf 129207314800843) (lf 8855355984270085161004) (lf 129207314800843) (lf 129207314800843)) (node (lf 1876133) (lf 945847192018108454) (lf 1876133) (lf 1876133))) (node (node (lf 97316511015049) (lf 3490133) (lf 1098968476817408036) (lf 97316511015049)) (node (lf 11363716799950966136868) (lf 9371657637358869921808) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027399313) (lf 9298140897932261146678) (lf 14027399313) (lf 14027399313)) (node (lf 13503584177088541343790) (lf 137447611514990) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1270064576834289691) (lf 734173610343907344) (lf 1098986069003452484) (lf 1270064576834289691)) (node (lf 138001394393243) (lf 6641539521041959993372) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385241) (lf 725157614459142152) (lf 5973385241) (lf 5973385241)) (node (lf 16712114393) (lf 9224281838754483224584) (lf 16712114393) (lf 16712114393))) (node (node (lf 1315079681447600132) (lf 837761900606865448) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1564857) (lf 7600833264370896437278) (lf 1564857) (lf 1564857)) (node (lf 16980353237) (lf 88520753266710) (lf 16980353237) (lf 16980353237)) (node (lf 1056881) (lf 9224317870850037137422) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1946296325) (lf 3309867) (lf 9224254827052323602458) (lf 1946296325)) (node (lf 855780697969049742) (lf 1117009266760155220) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436448837) (lf 9372026947921477763116) (lf 5436448837) (lf 5436448837)) (node (lf 136355549839560) (lf 1157540564901183538) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 14295670941) (lf 3539297) (lf 7748542329347709157414) (lf 14295670941)) (node (lf 30239992635415) (lf 7600896307069098344464) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995625029) (lf 8855419042361449857082) (lf 51132995625029) (lf 51132995625029)) (node (lf 1990867) (lf 9224011622776840503304) (lf 1990867) (lf 1990867))) (node (node (lf 4093878299) (lf 756694357796782104) (lf 1126015363751723090) (lf 4093878299)) (node (lf 8389107765) (lf 6862963500321660567580) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278171) (lf 74775448633352) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204713140411) (lf 9002686725987477143566) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 3691372583) (lf 981879287706239020) (lf 3691372583) (lf 3691372583)) (node (lf 46734412161093) (lf 7527091324072197799966) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 1157522971104264218) (lf 8523603999) (lf 8523603999)) (node (lf 3416479) (lf 7231862349700968775702) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 303109) (lf 3440913) (lf 7748515298953851863062) (lf 303109)) (node (lf 11879653543) (lf 918833290969448500) (lf 11879653543) (lf 11879653543)) (node (lf 1753294) (lf 9298140884738121613342) (lf 1753294) (lf 1753294)) (node (lf 1056849) (lf 747687708901818404) (lf 1056849) (lf 1056849))) (node (node (lf 43433863536647) (lf 3473729) (lf 8707610890496253411364) (lf 43433863536647)) (node (lf 16174686383) (lf 6862873421732043227152) (lf 16174686383) (lf 16174686383)) (node (lf 12322920488879407095822) (lf 9298086850338686091310) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 132507057873069) (lf 1126007669787672644) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10256777044239291965446) (lf 3252619) (lf 9224254840246463135794) (lf 10256777044239291965446)) (node (lf 3825639465) (lf 8043483061248158040088) (lf 3825639465) (lf 3825639465)) (node (lf 9003002018649834406084) (lf 9372026965513663807564) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461493) (lf 7748371176069194350600) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 105014032031887) (lf 918823944650850332) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309023) (lf 8043618171436002656284) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356811) (lf 909815644944941070) (lf 138003676356811) (lf 138003676356811)) (node (lf 114852675792889672121417788) (lf 6567788565847425204238) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1122313) (lf 3277083) (lf 6567779565245240213530) (lf 1122313)) (node (lf 1417261) (lf 927843788759089210) (lf 1417261) (lf 1417261)) (node (lf 14027399305) (lf 7527082324569524437036) (lf 14027399305) (lf 14027399305)) (node (lf 1712289) (lf 141298250924068) (lf 1712289) (lf 1712289))) (node (node (lf 783713206245908618) (lf 3260747) (lf 7748542328248197529636) (lf 783713206245908618)) (node (lf 8929061901273753084066) (lf 6198817656675055681552) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436448785) (lf 8043618184630142189620) (lf 5436448785) (lf 5436448785)) (node (lf 9298226494919463764140) (lf 141301337931858) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268893321) (lf 3441021) (lf 7748542345840383574084) (lf 10268893321)) (node (lf 33539064487963) (lf 7527109335172172431384) (lf 33539064487963) (lf 33539064487963)) (node (lf 14430134423) (lf 9372081014206750490710) (lf 14430134423) (lf 14430134423)) (node (lf 17114521783) (lf 801715507845021704) (lf 17114521783) (lf 17114521783))) (node (node (lf 1319065) (lf 927831144039825438) (lf 1319065) (lf 1319065)) (node (lf 516153) (lf 9371927859933582409756) (lf 516153) (lf 516153)) (node (lf 8389369947) (lf 747686058896179222) (lf 8389369947) (lf 8389369947)) (node (lf 14093889002893577404478) (lf 8707745986390446866446) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 110511187435657) (lf 3309861) (lf 7231925402294775332890) (lf 110511187435657)) (node (lf 1433647) (lf 954875282128011340) (lf 1433647) (lf 1433647)) (node (lf 1053962173398221003) (lf 8855364991469339918380) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16443547845) (lf 91266847391777) (lf 16443547845) (lf 16443547845))) (node (node (lf 936836693155233928) (lf 3424599) (lf 7453286337776762372134) (lf 936836693155233928)) (node (lf 12148170917) (lf 7527046280379342618640) (lf 12148170917) (lf 12148170917)) (node (lf 1522266157846528083) (lf 9372080996614564446262) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 13577380161132323012656) (lf 1126034055919255668) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 102814874558603) (lf 810737552788455440) (lf 945866979804856394) (lf 102814874558603)) (node (lf 1126004373065261234) (lf 7526983236581629083676) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564384981) (lf 738678858701897736) (lf 14564384981) (lf 14564384981)) (node (lf 2056315) (lf 9224434961141814099976) (lf 2056315) (lf 2056315))) (node (node (lf 125906229502117) (lf 1080956280485314600) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548473) (lf 9297933719155262193694) (lf 1548473) (lf 1548473)) (node (lf 16980353181) (lf 1157559254720086038) (lf 16980353181) (lf 16980353181)) (node (lf 2105585) (lf 1125977980356378638) (lf 2105585) (lf 2105585)))) (node (node (node (lf 5167620113) (lf 3227955) (lf 9002920919765170602010) (lf 5167620113)) (node (lf 855780697969049742) (lf 1135024764781297750) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306155323595) (lf 7600878309163263246382) (lf 130306155323595) (lf 130306155323595)) (node (lf 136355549610152) (lf 141299190448178) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 116560313417880) (lf 3244397) (lf 9224281855247157641254) (lf 116560313417880)) (node (lf 12416639155) (lf 9371783738148436525072) (lf 12416639155) (lf 12416639155)) (node (lf 12544200349672429731908) (lf 9298239979323086733370) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16309182643) (lf 7231799291609604079624) (lf 16309182643) (lf 16309182643))) (node (node (lf 14832345243) (lf 837759151089598488) (lf 9224471044914414518380) (lf 14832345243)) (node (lf 12685107381) (lf 9297933718055750565916) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905947) (lf 725162012908371982) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578791643) (lf 6567734522651896659982) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 100617059377319) (lf 1144008874291871788) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953868503918762827780) (lf 7822257243650597011486) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14967070879) (lf 909815645750247450) (lf 14967070879) (lf 14967070879)) (node (lf 3547567) (lf 738672809643114518) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 11074084997) (lf 3211543) (lf 9224254824853300346902) (lf 11074084997)) (node (lf 11879653541) (lf 1080962877555081268) (lf 11879653541) (lf 11879653541)) (node (lf 12101460473106039078920) (lf 9372080983420424912926) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1827033) (lf 882795697723179044) (lf 1827033) (lf 1827033))) (node (node (lf 9961593105863934074886) (lf 3178821) (lf 7231925407792333471780) (lf 9961593105863934074886)) (node (lf 11879653521) (lf 5829873768000938803216) (lf 11879653521) (lf 11879653521)) (node (lf 14966972619) (lf 9371900848231422787630) (lf 14966972619) (lf 14966972619)) (node (lf 139104396091621) (lf 1062960573539254346) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118209782210711) (lf 3473785) (lf 9002920932959310135346) (lf 118209782210711)) (node (lf 8120639529) (lf 6420178589958019465240) (lf 8120639529) (lf 8120639529)) (node (lf 12617996333166656897046) (lf 8855392031758801862734) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 9298276040563618382004) (lf 9224110701968642834440) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7010483411371519295630) (lf 1080953531236483100) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 9371783744745506291740) (lf 8523341855) (lf 8523341855)) (node (lf 120410684874907) (lf 1157554856136638478) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245757) (lf 8707610878401625505806) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 40134925950983) (lf 3391773) (lf 8707601877799440515098) (lf 40134925950983)) (node (lf 4094009381) (lf 1080966176089964602) (lf 4094009381) (lf 4094009381)) (node (lf 181425459003467) (lf 8043618180232095678508) (lf 181425459003467) (lf 181425459003467)) (node (lf 1876131) (lf 1157562554194542628) (lf 1876131) (lf 1876131))) (node (node (lf 927837191354310794) (lf 3457359) (lf 9224281854147646013476) (lf 927837191354310794)) (node (lf 1482805) (lf 6715326490739862650896) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 9298113875234985246772) (lf 14027448525) (lf 14027448525)) (node (lf 7584210991) (lf 141303082762348) (lf 7584210991) (lf 7584210991))) (node (node (lf 1269787) (lf 3383707) (lf 9224281871739832057924) (lf 1269787)) (node (lf 34638576115739) (lf 9297996766251510611992) (lf 34638576115739) (lf 34638576115739)) (node (lf 1761431) (lf 9298276037806919712880) (lf 1761431) (lf 1761431)) (node (lf 139654621479094) (lf 8707745983091911983112) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 1466531) (lf 1080953531370700830) (lf 1466531) (lf 1466531)) (node (lf 499745) (lf 6862945487022662680606) (lf 499745) (lf 499745)) (node (lf 6241820701) (lf 882787994900373526) (lf 6241820701) (lf 6241820701)) (node (lf 17114816735) (lf 7748542316153569624078) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 900803498022609028) (lf 3424553) (lf 801725403449671706) (lf 900803498022609028)) (node (lf 4228243495) (lf 1135019267223158860) (lf 4228243495) (lf 4228243495)) (node (lf 1053962173398212746) (lf 9150539918246993887276) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 24025874470) (lf 1098969579348983846) (lf 24025874470) (lf 24025874470))) (node (node (lf 10537345157) (lf 3539291) (lf 9002812839971183280166) (lf 10537345157)) (node (lf 134702859460773) (lf 9371720687753653223440) (lf 134702859460773) (lf 134702859460773)) (node (lf 120410953392339) (lf 9298077849736501100602) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507057660081) (lf 6051171642093026263048) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120409073901723) (lf 927831143100301328) (lf 9003074068540780544074) (lf 120409073901723)) (node (lf 1126004372998078618) (lf 8043492070646436053020) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564368585) (lf 1157532865501102088) (lf 14564368585) (lf 14564368585)) (node (lf 69827243499579) (lf 5682272792713718054926) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8412526037914533249156) (lf 783720904101576748) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1515697) (lf 7527055295275178770462) (lf 1515697) (lf 1515697)) (node (lf 6376087631) (lf 738678859909857306) (lf 6376087631) (lf 6376087631)) (node (lf 3219847) (lf 7231817313704694988822) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5167751173) (lf 3391797) (lf 9002956948562189631514) (lf 5167751173)) (node (lf 3288719401) (lf 1144034163059310682) (lf 3288719401) (lf 3288719401)) (node (lf 130306960629957) (lf 8043618181331607306286) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250187) (lf 1157562555134066738) (lf 16846250187) (lf 16846250187))) (node (node (lf 17044108140551) (lf 3309935) (lf 9224317884044176670758) (lf 17044108140551)) (node (lf 100617327796375) (lf 9371927853336512643088) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206611) (lf 9372026963314640552008) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528305913909) (lf 9224047651573859532808) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 17044242358287) (lf 954852741401444376) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685058221) (lf 7600842270470639566876) (lf 12685058221) (lf 12685058221)) (node (lf 50033349713947) (lf 1157509776159227918) (lf 50033349713947) (lf 50033349713947)) (node (lf 138004481663163) (lf 8707556835206096961550) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 100067236438178) (lf 900815593925050414) (lf 100067236438178) (lf 100067236438178)) (node (lf 117111747322053) (lf 9150422816960100646942) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 1062934181702803482) (lf 17114587343) (lf 17114587343)) (node (lf 3211529) (lf 7231871356900223533078) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 1335429) (lf 3293453) (lf 9002758787979561713686) (lf 1335429)) (node (lf 26940786647049) (lf 1080959579020197934) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026932878649892996) (lf 8043699237328807100446) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 778321) (lf 84671053283354) (lf 778321) (lf 778321))) (node (node (lf 1207006484530167812) (lf 3424567) (lf 1098962979259269146) (lf 1207006484530167812)) (node (lf 7583703085) (lf 1144052854756982908) (lf 7583703085) (lf 7583703085)) (node (lf 1062970472097464516) (lf 8855355985369596788782) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792233005) (lf 1157540566109143108) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47830836371463) (lf 3457393) (lf 1125991174495911974) (lf 47830836371463)) (node (lf 12282290327) (lf 6346382606463792283672) (lf 12282290327) (lf 12282290327)) (node (lf 134704738771141) (lf 9371900864724097204300) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664576213) (lf 7748326140072920563720) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 52231030431771) (lf 734173611149213724) (lf 52231030431771) (lf 52231030431771)) (node (lf 16980091037) (lf 6863008536317934354460) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439179) (lf 747686058359308302) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 7231862345302922264590) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1006706695) (lf 3408153) (lf 9224281846451064619030) (lf 1006706695)) (node (lf 6789194545579406164104) (lf 918834390481076278) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646789) (lf 9372062974519473537064) (lf 1646789) (lf 1646789)) (node (lf 1810641) (lf 945846087204503585) (lf 1810641) (lf 1810641))) (node (node (lf 96217938927759) (lf 3342661) (lf 9002812838871671652388) (lf 96217938927759)) (node (lf 1378133375436881971) (lf 7526974222785304559632) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1712209) (lf 9371927869829187059758) (lf 1712209) (lf 1712209)) (node (lf 139104127590605) (lf 1157559258209747018) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117659959279767) (lf 3244411) (lf 9224317890641246437426) (lf 117659959279767)) (node (lf 12416622761) (lf 8043492068447412797464) (lf 12416622761) (lf 12416622761)) (node (lf 1777879) (lf 9298239990318203011150) (lf 1777879) (lf 1777879)) (node (lf 16712098007) (lf 8707610875103090622472) (lf 16712098007) (lf 16712098007))) (node (node (lf 1318945) (lf 774708756708950046) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 9371864809538799108124) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675162) (lf 1098956383061966862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131196) (lf 7453286324582622838798) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 79791760605864921497911300) (lf 3440927) (lf 7231871359099246788634) (lf 79791760605864921497911300)) (node (lf 7315234853) (lf 927851485340483656) (lf 7315234853) (lf 7315234853)) (node (lf 129207314784459) (lf 7600977387255553949740) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941733) (lf 1157532867514368038) (lf 1941733) (lf 1941733))) (node (node (lf 3288473609) (lf 3342675) (lf 1062939679395774500) (lf 3288473609)) (node (lf 64325255864357) (lf 8043492064049366286352) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948557) (lf 9371846809433940754486) (lf 16174948557) (lf 16174948557)) (node (lf 8523735087) (lf 134149076582510) (lf 8523735087) (lf 8523735087))) (node (node (lf 1270046982769180699) (lf 3539327) (lf 1062957271581818948) (lf 1270046982769180699)) (node (lf 67623924949019) (lf 6198817663272125448220) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401625) (lf 88521021857818) (lf 5973401625) (lf 5973401625)) (node (lf 1693423836756377656) (lf 8707773004689676255240) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 1315079681447624741) (lf 783718705078321192) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1056817) (lf 6862963501421172195358) (lf 1056817) (lf 1056817)) (node (lf 16980353243) (lf 1157540563022135318) (lf 16980353243) (lf 16980353243)) (node (lf 1056895) (lf 8707809036785230168078) (lf 1056895) (lf 1056895)))) (node (node (node (lf 13624270987) (lf 3195179) (lf 8707745992987516633114) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 1117005968225271886) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5167996997) (lf 9371927868729675431980) (lf 5167996997) (lf 5167996997)) (node (lf 16712081577) (lf 1157532868319674418) (lf 16712081577) (lf 16712081577))) (node (node (lf 14295670937) (lf 3473761) (lf 882796793812254758) (lf 14295670937)) (node (lf 31339772796967) (lf 7527082309176361648144) (lf 31339772796967) (lf 31339772796967)) (node (lf 133055538446547) (lf 8043735281518988918842) (lf 133055538446547) (lf 133055538446547)) (node (lf 16443662547) (lf 7748272096877392019464) (lf 16443662547) (lf 16443662547))) (node (node (lf 981886983818403978) (lf 1144003925214478352) (lf 1062964968163213394) (lf 981886983818403978)) (node (lf 8389107771) (lf 6862945485923151052828) (lf 8389107771) (lf 8389107771)) (node (lf 16711884953) (lf 1062938031873163272) (lf 16711884953) (lf 16711884953)) (node (lf 140204713140467) (lf 7453160223793056235534) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 3691323431) (lf 918828892922937388) (lf 3691323431) (lf 3691323431)) (node (lf 2105505) (lf 7379508364282998194206) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 1157516374034399258) (lf 6376054815) (lf 6376054815)) (node (lf 3318163) (lf 9224065673668950442006) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 73733) (lf 3260687) (lf 7748434234160559046678) (lf 73733)) (node (lf 92919941079177) (lf 819754099167117364) (lf 92919941079177) (lf 92919941079177)) (node (lf 14362984648) (lf 8043744273325080887326) (lf 14362984648) (lf 14362984648)) (node (lf 761889) (lf 1125988427864424474) (lf 761889) (lf 761889))) (node (node (lf 25840603766799) (lf 3375425) (lf 7231871364596804927524) (lf 25840603766799)) (node (lf 11879702701) (lf 6346364587667236257808) (lf 11879702701) (lf 11879702701)) (node (lf 61028197556239) (lf 8043708253324154880046) (lf 61028197556239) (lf 61028197556239)) (node (lf 1639378441399271468) (lf 141300398407748) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 10256777044239291973655) (lf 3178869) (lf 8707746006181656166450) (lf 10256777044239291973655)) (node (lf 3825655849) (lf 7379400274593406222360) (lf 3825655849) (lf 3825655849)) (node (lf 14832804037) (lf 9371927886321861476428) (lf 14832804037) (lf 14832804037)) (node (lf 139104933028021) (lf 6567779555349635563528) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86441664369572614550765582) (lf 810737553593761820) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228341791) (lf 7527109337371195686940) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139035) (lf 882783596853862414) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732084797) (lf 738668411596603406) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 2617368583) (lf 3522841) (lf 1098960780236013590) (lf 2617368583)) (node (lf 19998818348) (lf 1144014371850010678) (lf 19998818348) (lf 19998818348)) (node (lf 1646729) (lf 8855220876281263800364) (lf 1646729) (lf 1646729)) (node (lf 2105561) (lf 1062939682818326564) (lf 2105561) (lf 2105561))) (node (node (lf 113810124955787) (lf 3539273) (lf 8707745998485074772004) (lf 113810124955787)) (node (lf 102816619602099) (lf 8043483056850111528976) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465169) (lf 9372062977818008420398) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007368016167084) (lf 1062964971585765458) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10330573028833030774806) (lf 3375485) (lf 1098976173398802482) (lf 10330573028833030774806)) (node (lf 16711622825) (lf 8043555118842196099096) (lf 16711622825) (lf 16711622825)) (node (lf 14967038163) (lf 9372026969911710318676) (lf 14967038163) (lf 14967038163)) (node (lf 16711868599) (lf 7231925392399170682888) (lf 16711868599) (lf 16711868599))) (node (node (lf 270353) (lf 837759151492251678) (lf 270353) (lf 270353)) (node (lf 17114325167) (lf 8855419025868775440412) (lf 17114325167) (lf 17114325167)) (node (lf 1810525) (lf 725164212468531222) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 9002812826777043746830) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110510650499205) (lf 3178789) (lf 747682207921127450) (lf 110510650499205)) (node (lf 129754989985965) (lf 1135017068199903304) (lf 129754989985965) (lf 129754989985965)) (node (lf 120410416439435) (lf 9150503889449974857772) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443613413) (lf 1157540564095877158) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697059465) (lf 3539285) (lf 1125990074984284196) (lf 114908697059465)) (node (lf 12416622771) (lf 6420241635954756255760) (lf 12416622771) (lf 12416622771)) (node (lf 16174948497) (lf 9371927874227233570870) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 141304022384750) (lf 1974385) (lf 1974385))) (node (node (lf 87421711769739) (lf 756694357259911184) (lf 1126007667170328644) (lf 87421711769739)) (node (lf 138001528610971) (lf 6715326497336932417564) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901705) (lf 1157503178686709768) (lf 8120901705) (lf 8120901705)) (node (lf 2040025) (lf 945830695921139720) (lf 2040025) (lf 2040025))) (node (node (lf 99517413531813) (lf 918826693899681832) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564849) (lf 7822194193255813709854) (lf 1564849) (lf 1564849)) (node (lf 14832803997) (lf 141297311399958) (lf 14832803997) (lf 14832803997)) (node (lf 2105599) (lf 1062927584767868942) (lf 2105599) (lf 2105599)))) (node (node (node (lf 3020038149) (lf 3326251) (lf 7748542322750639390746) (lf 3020038149)) (node (lf 104465417232550) (lf 1135023665269669972) (lf 104465417232550) (lf 104465417232550)) (node (lf 6241755205) (lf 9298276000423524368428) (lf 6241755205) (lf 6241755205)) (node (lf 136355549839528) (lf 1062947379399721010) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 14295670917) (lf 3359079) (lf 8707773021182350671910) (lf 14295670917)) (node (lf 11437260579666835947558) (lf 7896044212248988041232) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 64327135158341) (lf 9150566947541339553850) (lf 64327135158341) (lf 64327135158341)) (node (lf 1990835) (lf 6051207670890045292552) (lf 1990835) (lf 1990835))) (node (node (lf 6241361947) (lf 774708756306296856) (lf 9224471030620763357266) (lf 6241361947)) (node (lf 4094009373) (lf 7527046286976412385308) (lf 4094009373) (lf 4094009373)) (node (lf 67626206978123) (lf 141296371875848) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067163867) (lf 9224047654872394416142) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 3154436103) (lf 1080958479508570156) (lf 3154436103) (lf 3154436103)) (node (lf 42336097181701) (lf 8043600158137004769310) (lf 42336097181701) (lf 42336097181701)) (node (lf 14967070935) (lf 882790193923629082) (lf 14967070935) (lf 14967070935)) (node (lf 3449251) (lf 7453223278585886048278) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 565253) (lf 3457297) (lf 8707745990788493377558) (lf 565253)) (node (lf 12416524455) (lf 927840490224205876) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 9371927861033094037534) (lf 1646665) (lf 1646665)) (node (lf 663585) (lf 1157516374705487908) (lf 663585) (lf 663585))) (node (node (lf 43433863667727) (lf 3506497) (lf 747687705479266340) (lf 43433863667727)) (node (lf 11879686313) (lf 7526956208386795044880) (lf 11879686313) (lf 11879686313)) (node (lf 14027448523) (lf 9371873826633658515502) (lf 14027448523) (lf 14027448523)) (node (lf 139104127639757) (lf 1157562556342026308) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615985504407) (lf 3408249) (lf 7748542335944778924082) (lf 100615985504407)) (node (lf 3825639449) (lf 8855139800492854706200) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 9298276018015710412876) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 8707601867903835865096) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 122606218076303) (lf 954852741669879836) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341879) (lf 8855274910680699322396) (lf 8523341879) (lf 8523341879)) (node (lf 122610245001371) (lf 945844441963970574) (lf 122610245001371) (lf 122610245001371)) (node (lf 114852675792886373586534460) (lf 7231871352502177021966) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13745036271623) (lf 3293467) (lf 7231862351899992031258) (lf 13745036271623)) (node (lf 3288703013) (lf 954865386523361338) (lf 3288703013) (lf 3288703013)) (node (lf 1663051) (lf 9371765739143089799212) (lf 1663051) (lf 1663051)) (node (lf 9445732885817342951584) (lf 1098968479837356068) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 927828394321764490) (lf 3293515) (lf 8707773020082839044132) (lf 927828394321764490)) (node (lf 1089971177462849698) (lf 6346391609265000529936) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 7583965257) (lf 9297996781644673400884) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007367613317292) (lf 1157559258746617938) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 119307280507017) (lf 3506557) (lf 8707773037675025088580) (lf 119307280507017)) (node (lf 4094124059) (lf 7822257240352062128152) (lf 4094124059) (lf 4094124059)) (node (lf 1827031) (lf 9298239996915272777818) (lf 1827031) (lf 1827031)) (node (lf 139654621708502) (lf 9002812823478508863496) (lf 139654621708502) (lf 139654621708502))) (node (node (lf 1319057) (lf 954852741804097566) (lf 1319057) (lf 1319057)) (node (lf 516145) (lf 9372026939125384740892) (lf 516145) (lf 516145)) (node (lf 6241869853) (lf 747680010172940310) (lf 6241869853) (lf 6241869853)) (node (lf 14093889002893577273406) (lf 882783599672721422) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 110512261177481) (lf 3326245) (lf 7453286331179692605466) (lf 110512261177481)) (node (lf 3288719399) (lf 981896879892283468) (lf 3288719399) (lf 3288719399)) (node (lf 981897982156300426) (lf 9298086849239174463532) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16443547813) (lf 91270270533670) (lf 16443547813) (lf 16443547813))) (node (node (lf 936845490254913678) (lf 3359067) (lf 7748434242956652068902) (lf 936845490254913678)) (node (lf 134702322573477) (lf 7600833256674315042832) (lf 134702322573477) (lf 134702322573477)) (node (lf 185823237144659) (lf 8043681238323460374586) (lf 185823237144659) (lf 185823237144659)) (node (lf 13577380161132188794928) (lf 1157562559563251828) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 120407060603019) (lf 837759150552727568) (lf 9002956974950468698186) (lf 120407060603019)) (node (lf 9224227824150620029082) (lf 7600770212876601507868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384969) (lf 1157515273314795528) (lf 14564384969) (lf 14564384969)) (node (lf 69827377979483) (lf 1098953083654619144) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 6641602578041397330052) (lf 1116985077504344104) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548465) (lf 9371720695450234617886) (lf 1548465) (lf 1548465)) (node (lf 9298154428528259072156) (lf 1125988427595989014) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3162371) (lf 9224470993237368012814) (lf 3162371) (lf 3162371)))) (node (node (node (lf 5167751185) (lf 3277107) (lf 9224281848650087874586) (lf 5167751185)) (node (lf 104465350049934) (lf 1144031964036055126) (lf 104465350049934) (lf 104465350049934)) (node (lf 121509793849541) (lf 8855256906177794457646) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117024664285675688) (lf 1157559256599134258) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 116560313385092) (lf 3309933) (lf 8707809049979369701414) (lf 116560313385092)) (node (lf 101717107859607) (lf 7600977371862391160848) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262711230546) (lf 9372026955618059157562) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2007157) (lf 7453160220494521352200) (lf 2007157) (lf 2007157))) (node (node (lf 14832607389) (lf 900809545872900120) (lf 1126034055449444462) (lf 14832607389)) (node (lf 12685107373) (lf 9371720694350722990108) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 1157507577135939598) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578791611) (lf 7231817309306648477710) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 819750800968704162) (lf 810743601377476654) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1459208065542299652) (lf 7896044219945569435678) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967038159) (lf 1157536165243994138) (lf 14967038159) (lf 14967038159)) (node (lf 3383707) (lf 9002749780780306956310) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 13221568645) (lf 3227927) (lf 7748542320551616135190) (lf 13221568645)) (node (lf 12416524453) (lf 1116991674574110772) (lf 12416524453) (lf 12416524453)) (node (lf 1477229061658451976) (lf 9371765736944066543656) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1827025) (lf 1157532867380150308) (lf 1827025) (lf 1827025))) (node (node (lf 9961593105864873598982) (lf 3195205) (lf 7453286336677250744356) (lf 9961593105864873598982)) (node (lf 16174686377) (lf 6346382602065745772560) (lf 16174686377) (lf 16174686377)) (node (lf 13893197967) (lf 9298122879135705120814) (lf 13893197967) (lf 13893197967)) (node (lf 132507057823917) (lf 1157554860163170378) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 100066162573463) (lf 3506553) (lf 9224281861844227407922) (lf 100066162573463)) (node (lf 8120639513) (lf 6862900447727854010392) (lf 8120639513) (lf 8120639513)) (node (lf 1540282755513507862) (lf 8855419053356566134862) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 9150688575524852891828) (lf 6567788562548890320904) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8191075032088930599054) (lf 1116982328255512604) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325111) (lf 8043681221830785957916) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855771) (lf 78072707817486) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067180221) (lf 747675610851360782) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13745036271621) (lf 3440925) (lf 738675008666370074) (lf 13745036271621)) (node (lf 368677) (lf 1116994973108994106) (lf 368677) (lf 368677)) (node (lf 181425459019851) (lf 8855274919476792344620) (lf 181425459019851) (lf 181425459019851)) (node (lf 1990891) (lf 801732003941990438) (lf 1990891) (lf 1990891))) (node (node (lf 1187857) (lf 3162451) (lf 8707809048879858073636) (lf 1187857)) (node (lf 31339638579237) (lf 6862900443329807499280) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448521) (lf 9372026952319524274228) (lf 14027448521) (lf 14027448521)) (node (lf 69826572574799) (lf 1157559260491448428) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 32437673631771) (lf 3408255) (lf 8707809066472044118084) (lf 32437673631771)) (node (lf 4228341787) (lf 9371783742546483036184) (lf 4228341787) (lf 4228341787)) (node (lf 1777753) (lf 9372063014101892137072) (lf 1777753) (lf 1777753)) (node (lf 139654218825910) (lf 882780301137838088) (lf 139654218825910) (lf 139654218825910))) (node (node (lf 1351717) (lf 1116982328389730334) (lf 1351717) (lf 1351717)) (node (lf 466993) (lf 7379454321087469649950) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 882794047717539862) (lf 8389369933) (lf 8389369933)) (node (lf 17114816703) (lf 8707773007988211138574) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 900812294115631236) (lf 3457321) (lf 9002812833374113513498) (lf 900812294115631236)) (node (lf 3154436111) (lf 1144026466477916236) (lf 3154436111) (lf 3154436111)) (node (lf 1679437) (lf 9298113870836938735660) (lf 1679437) (lf 1679437)) (node (lf 16711983305) (lf 1157559255793827878) (lf 16711983305) (lf 16711983305))) (node (node (lf 12147990681) (lf 3318163) (lf 9224173768856100552742) (lf 12147990681)) (node (lf 16443220149) (lf 6715398548333900709904) (lf 16443220149) (lf 16443220149)) (node (lf 133605361377491) (lf 8043708259921224646714) (lf 133605361377491) (lf 133605361377491)) (node (lf 16174948529) (lf 6124958618387998687240) (lf 16174948529) (lf 16174948529))) (node (node (lf 120409073868939) (lf 981874338628845584) (lf 9224434997425697816650) (lf 120409073868939)) (node (lf 1548349) (lf 8855148809891132719132) (lf 1548349) (lf 1548349)) (node (lf 16711885013) (lf 909801896485855240) (lf 16711885013) (lf 16711885013)) (node (lf 1702429936701104186) (lf 6051207674188580175886) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 8412526040113556504708) (lf 810742501865848876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1515681) (lf 7822203200455068467230) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 738675009941438490) (lf 8523604059) (lf 8523604059)) (node (lf 3227907) (lf 7453178242589612261398) (lf 3227907) (lf 3227907)))) (node (node (node (lf 5167751197) (lf 3424565) (lf 9224317877447106904090) (lf 5167751197)) (node (lf 3288719377) (lf 1117024659922944112) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132676) (lf 8855274920576303972398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 909834881834975265) (lf 1941613) (lf 1941613))) (node (node (lf 30238650343447) (lf 3342703) (lf 1062940778907402278) (lf 30238650343447)) (node (lf 12282388647) (lf 9372026932528314974224) (lf 12282388647) (lf 12282388647)) (node (lf 14832804051) (lf 9372081006510169096264) (lf 14832804051) (lf 14832804051)) (node (lf 68727329169461) (lf 6051225685288554807304) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 34636696870935) (lf 963859940656201752) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685058205) (lf 8043564128240474112028) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694811) (lf 738668406630522894) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372081034555501134042) (lf 693632415322816526) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1384489) (lf 918829992434565166) (lf 1384489) (lf 1384489)) (node (lf 112713432342661) (lf 9297996769550045495326) (lf 112713432342661) (lf 112713432342661)) (node (lf 14966972575) (lf 1062938033081122842) (lf 14966972575) (lf 14966972575)) (node (lf 3326217) (lf 7453232285785140805654) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p41370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32cc0ef86fb06da0c6434d82cd199221fc2df87ef126a1e5a662d2b3257a19e433d86390f9e1f4c66987d50fa2335431983db07a60b541aa8cc5256e1be466592bf24f61adc960c1cf0cdd4afe3e987d50cd94af631f86390fa61f44170871aa5770d5466252b982861d6c70852b38c724aca95bced7068a39da959c7cf0fa6334c3e88cd50faa18cc31483e507b6092435786b70c7e19ec336848107fa1c6466586f925654ad611f8e30a5671f3c1f283db1c72092411f8c36a56306f437983510575465632b86e923294abe1a291c2a55b01940b452a989b6230e00188c311f61f8a951c35102c14a860c88162916f08cc434d18911811fee49187fa8fc34a8475187e11d791f9e29984148fc31f543e886ad0cf23b3c35b8235045e21a43f088c110ca1f64427889d10ea21b43f388b725463a3c011840b09d2140c95452ab80ca002a954ceb5254f15ec26c52a38faa1f4435686791d9e1adc11a863f0fa64a8c764871b057a4a9c8de8e34a54f1f4c3e8871b057a465473a92a5868a0aaa951c7d50fa21ab433c8ecf0fa61f3c2338017087a0fec3ab86f91a314a863238ebca53f1f3c2fe863682af17240ab8178a53b0e8c0ad81a2a5370e4c18683c8a5334a641b3836316e94a665b6837117354a5e1e9862103454a560aa800aa527055c005528b8c324a2c47252918c321edc49d88e0a4fb06cc2e4927c90fb21f41665289874e4a22947c3a70e7d4a361e4889325171fbc48c8746a5130a44943c1f504e94a160d98379073e0fa2941c3a724e249a2940c64d03b949fe0498091163949f62f88636a4eb17c493c9274a4f70ff42e58480a4f3170c2e2840a96632c940478b30a4ef22441e45275897e109431b525ba4b60f22939c1b90376089a938c6ef057149be3758736a4db0d14156526b8fea23b2934c1f50611309e3e387cb184d499e3f78918a4cb06cc2e98178a4c724cc46448e98fe623a430c52618452051a92fc30d24bb0f24904925b911e24ee49e893aa4b3157407b483190622076492881ca4af089c0fec1bb03f94956862857d2179494e499887ca4a31364927c14d118220ce48a8832a49b387c70e83e8a497192c20452498ca6093a923c54b09f1491633c86b4a487144c1715241852e0df40e78248a47f38ec71e83e8a47b06d4909862f07d148ee48d887ea4731bac3225237839e48d61be82e2a4670c9c07852318cf2191c322419d83620672917c84107921fcc44b522d84c6436a915c34321a948a61cf8352a44f110c3225225837a002a911c835244323ec435521f8ac2484a90ec2d501e1486e21d9219a34608c290bc6510c89485637986449017027c40587dd10ce08aa909c1b50275484621e920f91662302906c91510191eee3e385e50f75222649e8888a4171f1c2f487baa4131f1c3dd5207926620f2902c7cd0daa480e1e4890712122252900c8c1124f245449351ff8c32235c49e88e0a3fb195c32251fb8dde19128fcc93d11a147de48088bb927a22ea8fac4d9118b231438287e7122547ce43288f3924623ca8f6c64d23d947c611788650fb223cc34751ef8fb223cc34451ed85c2077a410c8fb104147ae3ea87d10f9e34b43608d26995b1f543e887cf196232b43408c8aa3d30f941e9826ea3cf0f941ed802504a5479631983e707ca035a8ddc6ed237546ae8d5843ea3c7478411947df8fbe000a437c25f04651fae3f5886ea3c321b43f2c0030fce1f928efc43f23bb468c11951c5924a202a8c3c021001522ce48a88b2a2f71f443e7917b230e46fe375877ea37b00640e65187a2f61f443e78569237e46f48e2863b0f020ccc32d8eb51d1e191c75e91870c923b228edc01923b321a40e487e110a1461e27784d911821f84434864d230d215e3f58856a38b45ec37591d8a37b47148bd864b23b21bcc8de51d98fa21f3c1ed83d30f0219140de8352a3931f543e891c8a3af46d443251d5a33622fa8c5c003231607328e9c0ef0015474637d86f9239f0aac8e084d8a39b237c46251cb91f6230a8e2c6eb2389472623c86aca38b46fc2b4917b0fa61f443e78781066647148e3c2e50e7147163e987cf0e6e145c8e1865b1d69470e26d82ad2383231446f8878a37f1bc48cc51bd8cb639d28ddc7d30f9e0f841e987370e7214d418451b9804203e28dbc873236b248c42751b3858a0aaa400c923100146c63e987d10a0a1c628d7c8fb10ed46b621e91ab800622cc8d4c9150fbd469e00c81c8a32b1f4c3e882d70e35464e3ea87d1232a464a8d2d19d07ed468e43691a191be22da8cfc465087945ee3e887cf0c52188431f867d22f61e0c8cc85a4a33b22c48cdc923113946663e987cf0a621cda8cbc3fd08fd46563ea87d10d0a1a1c655519398621a04617517b8cfa19e431f87d30f9e45ec39c51918faa1f3c6508ca70d7e10fa8c7c1cb231b000c8c5c84f12461f5a8c3d183046246061208e34a2f70f6c1e9835305460ccc31f86390f9e1f4c39b8517230214c411988690fc2230432d917b230e136a8c0c2611d463af43e987cf0e6e145c3ea8531230e460426d88c10fc219b44598427087a11947475189922a21a28c3ce091d4615f475a51858d0a1a1c69b4859924a21628c1c261046546063e987cf1cda45f417f8738a2ff0ccc153517d9d6a0984727517b9cda3ad417f865b1c9d45e625b828b0da9) (ReplayFast.packedGroup 6 0x19245c581d50c921f543e9866f0cda105c65992fb038a3a2c977884f8faa1f443e78d07259235020e2c3e503fe19240ea87d30fa21f3c31983e7109e1c6c38c92e3057a0b8427480db1ad238c40e2807f00ee2aca427c1ff03aa1b9497f82bd05c2213c6b4c3e507b6094c6839242909f35a47618e310026072c42787d910e64a9297fc6e70dca18fc3e987d10e3a13a497e8d691d623b0c00983f9113a1f6445f84d90ad215fc2bd8e011d3e01a422d52fd88e2075297dcccb03aa39c42388e6699971f4c3e88cca99670f943ea87d107b61acc65992f985c2092297bc57b255d4bd62bf92ae838b00640e292bba5760fe2979c63f0e314bc606d8afea5df0b8457452eb8372195c0ee52e78fa61f4407080df0e394b8e3e987d10e364b860768718a5931a1463852438fa21f3c31983e707ca0f6c06d82531602346603b8c709a0f1f543e78d069a2b1f543e986749a0f1a043438c6c99a7144c9704cd187c20f6c9214ccb8dd20b6438d4cc98866101a65dc3fb174f4aec0e5481b8faa1f4c10c866e8d6f1fd440d41d587ca1adc3e781d50fa2346c3ea8d1507b6094c629868325692be631983e707ca015c06d46b783aa1f4c3e78d190fa2346c3ea8d150d6e32ec6648ccb039e2be46298ba70d063afc07686f91a0d332e32692c499931f3c35b82e119752be63e786b7197618cc1f383e5039e088462980db00e62be2645c64d0faa1f4c108866e8d6f1f4c3e882bd0c9a2e2c3e787d11a361f4c68c86fb0c9a1f543e9866f0422397c32d8ec883ab1adc3e887d50d661f4c59981cf03aa19ba35bc6b70fa21f3c52f87d31a32346c65d8cb30df62ccc32981dd04223b243e783e507a609bc72f826119152cce3e887d516661aca663c3f7198b4aec0e44cb38faa1f4c3e8864f0e3618fc3564c37907a24cc41349078fe2241a35bc7d10faa30dc359c6b70c721aca61bc02116670f941ed824895d30f941ed824a945f1f4c3e7873891572474391c90911551c76391863b0e392466377873890fb191c33646778faa1f4c3e887cf0f8a33546688cd3145e331c25b854f10fa2ccc0d6831f0cee30dc14386830dae24143f7882915d204ca33bc7cf0fa6334c51789190fa233541f283db198a1bec659824b0faa1f4c0ea81cf0ced218e3fa8862998b1f3c3e98cd310fa2ccc18f8ccb0faa33445178cc70a9e12dc48c87d119aa1f1431986291d7e1d24340891d19921fc44558ae925ce1082574c7cf10fa2ccc5178cc7006a010c9648ae890fb33143e787d319a628bc663854f12321f4466a87c507ca0f6c97592e301ce32cc1b683190e92245c12987ed037e21f2971ccc50f9e1f4c66987d125c63352975cccb198a1f3c3ea8cd10fa6334c48c87d119aa30dc3418ebf25c71bec0738cb299971f543e98a2f25d533165178cc50046492a662c7d10f9e335466587d519a228bc66389190c6618a49718cc4a5db1f543e992eb8c9219b2971c68107da3a2a970c655183f008c2054a2f8f9e307c6648a2f006a18cc1f383e501b64b8c5744c1f923218cc31492e50f9e1f4c66992e1183e0c7448c87d119aa1f14319862919961be42a585bb0e92245c3f688c909f24b9e1f58488a5c34b8448c92e71d7e18cc314866325ca1f4c3e886e30e314ba600983f6a5cf24643e787d319a61f4466a86330c521be466592e587fa1222970c9190c6618a424487cf0fa2335497087d319a61f141f583fd19961be42a585bb0e92245c3f688c909f14b8e3e7891907ca0f6c03b824f186d4b760bc8ccf80d2002a517c9190f9e1f5466887d119aa18cc3148ccf0d02332496e8a2f09114b863e787d519a21f4466a8683186e24643e98cd307ca0f6c18e8319183e32cc96fc1cf04a54b763e787d319a6332c3e88cd50df21f546688ccf0d0630dc48c83e507b64b746b886490e464b069608252a5bb1f3c3e88cd50faa3344667868119922464319862925b710cc24452d58a961d22667c919085e35a2662c489199128be48c87cf0faa33443e88cd507fa332434084331ad124663238cc50f9e1f4c66987d50fa218bc31486ad145e24642a5854f0aa6332c6638b3307fa14540738b8b8dc61c6a48cca2f0faa1f4466286ad0cfe1f3c3e98cd319aa1f1431786290c42246437b86f90df6332c659851501ce03b423c8b33171606b42e0837325aa1fb441e893102e21e5409e85a5199e15fc96cc5811d354b563e787d319a60c7c3e292d1922e1d1a48cc67f0f9e1f4c66987d519a21f4466a87c50c660f9c1f28919171617041b992cf0f2e0efc18e831f1262307c59987ed12061b5c25b84bb198e2ba402c80da92331f5433f87cf0fa6334c66887c525a21d2448b8919123e1fb43f787f31262241441692d5166606b4099803525922ba496bc28d09761b5a96ac7d10f9e33543e280e101be332c65985bb25a70db43cb52d1863e0c6459980df19654b3e1b985c10e921e5c966c917259724cc49852c98c660f9c1f280daa58f13dc9318916945f28bc96252c380324b0c1fd52c58fa61f5433752c3914e215c0e652bb90aa229646f88a4945f1f543e88cc50d5e1f3c3e98cd319aa28bc1f083db07a64b0c32286f50de248dc65986fb256e4aea961c6e70c894afe43f891b12694af63fa882ea5670a2c36b4cc58c7219fc3e787d319a61f4466a8a2f0f8a4acc0df8021198a)) (q (ReplayFast.packedGroup 6 0x1f3c3ea8d4106e617040d587c50c6618a42578d1516864c4c0b88e0d108207143f989370f2e03149854d15895e1f3c3ea83d30c42030c07d83e70342306c3e88d410fa634fc314810101fe34cc33b8d151a5234bc26e85a70cfa1ccc3c04d29863e154c1b985c103561f1437c8171264220f268ac0c30f9e1f541e9862101f60f9c0d08c1b01fe04043e98d3f0aa612bc2b487d11a820dcc2e081ab066610044988d2f0df238340b8871d05b220fc6f687ef2386334646584f6895f1f3c3ea83d30c42030c07d83e70342306c1ed8181027e33dc6688d2f095e1d541ac4cd18f9e1f541e98621018603ec1f381a1183604fc67b840112622d0c0be931301ca33440338449038a36a2668c7cf0faa2cce541800a92631f3c3ea83d30c42030c07d83e70342306c54187d11a821f4c69f87c50c5e18a42a9831f020203fc699867709ba169c39987550c8a24c437b86fb0a2a32fc32c82af19a124c61b985c10f264b343a244af8fa21f3c3ea8d4106e617040d587d31a7e1f1431983e707ca1be42a58793126224d43f687ef104e238c465861909f211b40ea84411a5212bc2558aff19fa036c57c8055006a30945a1831d026523261ed83e504921f543e881d50d66213c95a440187b60f4c33e8358818b0dcc2e087c50c52188437b8655264a4c3a061c7cf0faa0f941ed80c50186092463640c38fa21f3c3ea8d410b82030c3f687c50fa634fc4988b330cfe4b4c65f83730f2e1be469780ef11922a0c31983e707ca08d40398aff01ae002c976840126192cce59987cf0faa0f6c1f280c504a609146364b338f9e1f541ed83e5018a094c95a8c6c919303143ea87cf07ca0f6c0ea88c904a601fc63648c99666031606187ed126220f43e887cf0faa35041b985c10fa634fc3e288c90cfe194c9698795197e0314356867b0eaa1f443e787d51a820dcc2e081ab0c5218841ed83d305aa05c41aa813d19ee16a498e40c58faa1f3c3e88d410fa634fc1b980c30fda24c42e087c5119219fc3cb86f91a5e3454062801d15060ff499448c99a2a030c3f688c90fa21f3c3ea8d410b821f4c69f86330c524cbc24483eb07fa34bc37c9246a65f07543ea87cf07ca0f6c03f824f18d94cae32c8408a64f19fc319862907ca0f6c034824f263f121442781d4a5db1f443e787d51a820dcc2e087c50c6618a431083db07a6019403384850cfe1abc3ca86790b520d6498f4d15818a088468a52d58df60c6416640c58fa21f3c3ea8d410fa634fc31983e707ca036c57f92ed0df632fc0398c6d039e34543e787d501861fb496a80c51a5d4bb63ea87cf01861fb496a8d2f126220f43e88d4106e617043e287930f2e19fc3aa87cf0faa18cc1f283e701b62bfc3e88d4106e617040d586290c4205c403a813d03aa122428985030b4e3adc2bf8d38a5ab1f3c3ea863307ca0f9c06d8aff126223243e88d4106e617043e98d3f0f8a18a437c854b0f2e19fc27c807507d612240ea40c58f9e1f5431983e507ce036c57f80c507fa1d2603a81d4818b19343e787d50c660f941f380db15fe030c3f689310fa235042e087d31a7e1f14314866f00e601d463681d5039e122465f867f25a5030e3e787d503561f4c69f882701862d0c2a9831f025d030e3e787d5018632fc48b87d31a7e0f941f083db07a6031491e931301ce3754697854b264e0c74612805925d903163e787d30faa18cc1f383e5018a2bfc06d805300aa19d2062c7cf0fa61f5469f92d51a66151447188450fa235042e081ab0f8a1d241da83130cee045c60d85e70c3203140c74749922e1f3c3ea87d31a7e4b5469985450e914c9e3e787d30faa34fc3a4c7c526261d2296ac7cf0faa030c65f89170fa634fc3e2811b0cee0c4c98980e725aa34ba061c891108a209c3e887cf0faa35041b981ab0fa634fc3e2863307ce0f9437d8319264e2d0c99586050a8a152c2a78d331a5e33f499781190236306c33b83950792063c04480d701862bfa997c7d50f9e2a0c6ea80e5038a4cb6289932881871f543e7862f07c20edc14480c3184a063c02c8c1b0232484a995c7cf0faa1f4c69f83190fa2350437d89170f8a1d22994d30d00154c9e18c81ab0aa604ba48cc7d30f9e0bfc48c485f9212217a992c7d30fa2140437387189053246c414532391260f22990c7ed122e1d2298fccf7263b1d6c69c531b8c9619b298cc8291236205298bcd2f01da32fa8d8c6330c5207148d8864f0caa11fa466c7f311994c56326866ca6271f443e787d51a821f4c69f86f90df634bc0738cbea623098c72d4885927a2212987c5a70eaa1e4a986c7d50f9e18cc31483e707ca0f6c240844900ce01a42228d3901ae05e494b8d2915fe2edc60d8091028235f2985c67f09114c2648f930791d620b2982c2810dad4c0e74782611c8d4c06033800aa5ff046c90952d38df64b4a97dc7d50fa61f4432787190c7e1aba43ec7d50fa621f296ec62907ce0f6c96e80f2a5df1864964c8291236239240bc4e901e51fc63f8881690871fd446e481b927a210a0e2ccd3038a4b24324881aa5c71f4c3e887cf0dc61cdc39c871b0a2e0b9415e91c189ae47041544cb38fa61f3c65952c9a4864afe3248ccaa54b4afc16552438dc6341c5174d698fa61f4417086570e35341e3e987cf07c20f4c18486e3196714f439b4b8b826a048a0e2c7d30fa2) (q (ReplayFast.packedGroup 6 0x35042998d411acb1bb465f4d419aba01ac6b887d10f9e18bc3148d651a7f14542778d309a731f3c3e8863307ca0f9c69980d9160206bc099882d11d6242c06187cf0fa218cc1f283e71a66036458084bb051a00843e286d71a5e109c683c7d10f9e2a1c31986290cfe341c2448bb900ea346a18ec31d041934ce2178d2f8faa1f4c98a4d298dda466268cc89b115d341e1f3862907b605e4993800a99fb346468d4cf78fa21f3c69680c319621b0c3e887cf1a5a32c40498da299a3242c40cc8eb103132fe3e987cf0e6d31b60398c70984b1b8c0f5c6490c8907163e887cf150e002a035c7d30fa201ac61281c503d6195428980230e32190c0054c37803e33220f5c6330c521204244867b03d530960358bb787ca0f6c1248b838372461a5bbc5c106e61e5c0b88b43926e2106475884095ff1b8c3224ae38dd21912448d2cb11212b7632a86448cef19dc5da8b9d028a2d9233bc67718020504679489d8dd206f416c82b8818b03141a483431cf91fbe3e887cf0fdd1fd63e887cf0c5218842d485a50cf21bc43c047dd8fea2132062ce11068a37b2035c06b00ce03120f5c7d50fa22b8a035c62907b60f9c57f81790faa1f4431983e507a6035c0f5806b0fba1124222844b04e62b7444e8ae38c9e1aba56ec62907b60f9c0bc80c30fa21f3c56e8bb90d062dda56ec3e7252e18cc1f280d701861f443e78add0d0601cc5804add81861f3c62c8c3317ae319c36181411c1122761f283d304e618cc1f380d70f9e367475e826315c62e0c0398c328fbb1f543e881d50d662b7238ed2030dad19de0a1813f182d07ae1f283db0492322c57f862907b60f9c0bc83d307ca09248ca835300d61f543e8824f0cf6193c35684490f9e1e1413987d91a0e19dc0f581e31cb6098c6c441eb87b60f9412491951a0e19dc57f83d306a61f3c127806b0cf61f543e8864f0d5a11243c2844504e618a41f381790fb2117c8e48235001200143e98bb70e3a077427480f108220164094841703d51f663e78b43170507ae981801707ea227444f87d90fba21943fe8c2504c207ac0248d6e984b398c6f38c1b869208c25dbc3e507b64be25a1c7d10f9e32c465392b919052cce0a18e1095ff01a40624add8f9e0f941ed824f0e931d24559807f15b91d2603a807716ed03163e987d10c6618a41f283db038a121424085130e3a4be497d40c38faa1f3c319862907ce0f941ed8a8301862edc0bc80c500361d2497381c50016019498680d7126310a402e474987b618a41f387cf0faa030c5db80c500361d240bc8a830fa235040059295264e055c67b8ebf1a721d6c76b87ef8cf21e12062c7ef018a1f3c3ea80c3176e2a0c3e887d310fe24c4996871c92631f3c3ea80c3176e0f6c314887f25ce0314541863307ca03b417092dd090a092497d487f8fa61f4407480eb0e391fbe06287cf0faa18cc1f283e701b62bfc3a4862907b6030c5db81791ae203046d480650fde008c24084890cf6127c22e8153016d1fbe3e787d507ce18a41ed80c3176e05e40328b32818b1f3c3ea863307ca0f9c06d8aff0e9218a41ed80c3176e05e454181c51ae203046d480c500ca30940208b4301ba002a3a4c7cf0faa030c5db87d11a821f4c69f86f90df64c5a062c7cf0faa18cc1f283e701b62bfc06283db0c52030c5db81c502f22a0c3e88d410fa634fc9208cbf0df635c40608da900ca002c0108248818b07543ea87cf00ee31b2061c7cf0faa18cc1f383e50fde036c57f87490f9e1f4c3ea8d3f07ca0f4c1ed83e1018603ec3f7923d16860c7c2a9863307ce036c57f80c50fa235041b985c110fe1be4697893124f633f402187ec90ff18cc0628629090a19fc3e787d30faa34fc1f283d307b60f8406180fb0fde48f45a1831f0aa61f446a087c5259d1fbe3e787d5006a334469787ef16861f446a085c106e624c43e98d3f0aa630da3f9c46b1bed1fb60d587ec8fdf24c406287d10f9e1f546a083730b8206ac3e98d3f0f8a18cc31483e507b64c4c0738cbf02e220fc42087ef0fe621fc49b92d50f2e06fc33f8253263d24c606280c301f61f543e786330c5218841f383d3027a068460d813f028233dc69c85a90b4a1df43bd893116864c4c8d885031d263a9c240846703a9334606280c301f61f443e787d51a820dcc2e087d31a7e1f14314862107ce0f4c37c854b1a5204f40d08c1b028234e42d485a50eaa13443c989350fde3342694c7cf0fa61f5469f854b0fa2350437c80c506e617040d587c50c6618a40b8883f10821fbc3f988cb126e13e43cb83eb09024bf261bc1ab063e1fb60998c3702e103163e787d50fda03140348a83107b006c00547ed8faa1f3c062813d0fa634fc1f283d307b60f8406180fb247a2d0c18f85530fa235041b985c103561f140b8883d0fda4b4268ac2490d5d1fde011800a819306ac06444af83561d54064c58511ae1fdc41d8170818b10dc06180fb0faa1f3c31083e707a6068460d80c51a7205042f084af16861f3c3e987d51a7e0c7c2a987d11a820dcc2e081ab0f8a18cc1f383e502e220f43f6882711c604cc30c803501924bc2257c7cf0faa0f4c31080c301f60f9c0d08c1b0bc205043e88d4106e617040d587c50c6618a41ed931302e2383441d8841038a1fdc3f988d7126e16143cb87550eb619fc67b848906ae195466540c58fa2) (ReplayFast.packedGroup 6 0x1f443d24cc5836e3312935c38324c9224e10583c91126217648d885ca48f0ab443b823091330f2430c926b1131223e27484d691130f241a58889111d488644783c891370f2444d8898a40b0ab41198877a44221da8dfc191016d35060c892ac84ef01946a0427184e20f3c13b4ce385ca0ab23f1c7e3000520b63e887cf1059337e66f8d2119c5338606187d50fa23382671c7d10f9e338a670cce10eb2349a8d8c0c1013946a63e887cf0b4246fa408c8df1021466606e811ea30f1f443e78c79192e325463a87591a5734ac7314e398df23272494c8fb125137de2d0917a9bb316843bf4da984be4c426cecd9d25b237ea6cec57f0af637da6ccc57f19e5364e3ea87d1018634dc3ac8cec9b0b1a040ea4d7d9cb639d41768dce9a5739f41768dd8992734ac64986c11a4935963b2920109b5353e0c8812699cb2e043ea87cf19c21b046724d4398fe1d646554d41832202f2690c75d0eb6038a671ccdf1a461d646904cdf8fa21f3c66f8ce50eae338a69fc7d103aa33743ab8cd8985f1f3c0718ca70eb6320a616cc2f0d7e30b269ccc3b1a6b2db403a8ad29a671afc6504d2d8f9e316431984370c5212143ea8c4718aa30b43608d2c9a631d5c6204d2f848a3af2696c46b1d79346e61e875918c934662358ec296672ccc5c0c6cb0d86030a599c7d50fb21afc63f8b810eba2cca686ce0906923b3a683cae115ee025c5614cff9a1a342c3418c4a99fb05f4016880d813e000c8d4880c99ef06ac18d8132905f04cc20f8d19105d1c1e38387130c8933563e692b299930a6406b4cc5899e0a8406c4cc1870e1eaa638c4c50b8a18da36ac7cd0da931b60da8119034930a626680d697731c5c2e687a8968b0a641274ae986e61e52468c01f0c963322464c651080d22462ab85f7097e18da427c36d0f9209ec343929b1122141220ec54907da1072426c1ab06ca050c0b848438316160c421884c8fff008494045058f9216ec37f879687cf1b9c28284e4838b0c7c2a98619259204ba071c7ff003618a431980e507ce12040718067038920b6375878087cf038c3ff87d10f9e2a1c1f3862907ca0f6c68d882d049e31c4464807f003a2ee49558178905b1f443ff87d507ca0f6c35982490ca6088496247ff8fa21f3c1f3863307ca0f6c06d8b010ffe213c416824e909f1f3c3e88cfc905b1f3c3e887ff1a360f9407287d507b60f4c359864704921ab4645867b04de32c498184671c96098475147ff8c660f941f380db01ca038c3e887d50c520f6c1e984810912019c33d849f017209bc3238c8b1a29146e12e92048277101420486510909038e07180e58faa1f4c213931a81c71f443e783e70c660f940718b0101b200d4217884e81c7038c28d84e90ffe04ec6c28d9300321f443e7801b01ca03ac6a78b451772010c0208073198a0fe2071c06b027636a43ff882d0fa21f3c3e98d4307ce18841f283e107b60f4c69886fd19820b8c37a84e30a6606946bb8c1d0a36006c0718d4f168a010c02080ff19fe30a466a840d044e07d467b482d8276364c0358da90fa21f3c31786291a7e366228dc7d10f9e04ec28d8c1d150e341c6ce800b02761ffc3e887cf07ce18cc31483db105a05e46be8bb9028201d469d8d1b08921202416c7d50fa218cc31483e507b601a43f3c24909021aca28dc7ff0fa21f3c54383e70c420f941ed83d30346002c0a78bb9049231b209dc7cf0fa60f9c31783e1105a10bc28d813b0fce046408b873c8fcf20b421783e70f9e1f4431983e501b22c041e98c1d011e32c413a87d10f9e3074416863307ca0f9c21780d916020244696840d0ffe0f84317851b0276049c0478cb100d60f6c17e81f505c630a49628cc10c8e1f9c0708ae918da2ee23f3c7ff0f9e1f4403587d31a8634c437e8e3903822ba4638451b8f9e1f4431983e507ce20b421780d91602109c3ff806b0c5e18a41f083db168a146c6a08515008234bc61482e31232089a28dc7d10f9e1f4c6a18b450aa60c7c416842f0c660f941f380d9160206bc31083d309a234cc07d85330fce04bc69a8121104a068c49e88d10a36176c69d859d094934ce3e787d10c660f941f3882d085e0364580862107a6069460e80911a5a10346b24d2f8f9e1f44660882d085e18cc1f283e701b22c0403587d31a8634c437e80c11ae120b6416884f8fa61f5433686470c961f443e784110826030c67f84b71a86153c20f88ad11d6242c48f85310ffe1f443e787d31a862a1c06187c50c6618846a0801b0e8e0efc36b800b15d2213c68d8445094920b63e887cf07ce18cc1f2803523311ffe697882d0252461c69c806b0fa61f5420b8c8b0c9a109c33781ff1a6636a46c48d930056004c02487ff111a229c1fc84ef1b3214cc6b24d338fa21f3c69c863307ca0f9c699919981b20304580482d8fa21f3c5a287cf0fa218cc1f283e71a66036458081af230e03ec3e98d430aa60c7c097882d11d6242c69c804319fe008406184bb051a1f142138d070dad461e69c87cf0fa218cc1f283e71a66036458081af0c5e18841f083d3027606945a28c1d0086010467f8c29230e10346968cf7012235dc07f928719a9461e3e887cf0fa6350c2a9831f1a6a04042f3812f104a37b649e88d10a3d34e669987d10f9e1f4c6a183e70c5e0f846f6813b168a154c18f8d389bdb37b42138d2e9bdb)))) (q (q (ReplayFast.packedGroup 6 0xa440fd53eb875a068a9b5c6f126d54fa605e80b727cf0a4c06d53e5a39a136a985c25526154f8e0ed81dd046a0af49bb4195832a09ac05e4809810e202445c53e18f264f7e96592768077021401d83f6a7bb0b940fd53dba3c208c29ecc21103f54f5e3268221085e4e740ed841105364d5a9eac211272a07ec9e9c25505ca48129e8c2d505714c3e98781dea79f005c1fd53cd802e4e1a9e5c64d0c894f261ba8352a78f00b49c353c58fc620d40a453c3834202f29e0c37d051e0fa26fccdfb1bf20fa29dfd1f70da94ef68f0822ea77713bc382535f89de0fce1f988a1116610ec245935f08294ee617293b4a76f000c8cd938aa76b07740ed82bd046a0aa443b822ea7670a6c37053b1a4ce1d129d7c13501ed47fe8ff8582a75b1e442da8898a7571304208525ba4b61ee29d4c8b308794e9e16b82b6a74b21b443c9268a74701945c143f387e6105c209935f8a2e4d7a9d0c24501094e7e15c87710e414e763268221085e19c29cdc4d72733105c9cbc51708254e5610881f8a72712f42525349a69222e2671cce303f94e460098f0ca68310cc9a0538f852a4d5a9c6c01300521f7a9c5c46507f54e2612a8232a70f1f7c9ad88b30b254e161569383a35e1f8a9c0c3a704e54dfe1a182aca6fb0e043d6537b885610429bcc851231208c29bbc23110ee0aaa9bac42908254dce2b4845f0879210e2f08842a6e3192c9b7c427080d4db6274932da65a0fea9b5c59f09c94da627f84e4a5a721b445291a107ee164e969843a8b1316242c98636a6cf438c12f8fb2a6cb140427153638de2139a9b0d19b07ed4d7e26b88c1117e22cc8cd843b25a60fca9aed21109b54d6e99683f6a6b3131c370535789821b829aac43f241e13629a9c21503f14d4601692fc9ecb009c7b2534f8dca07aa408c81110d94d3627484d8a6970fdc0428809114d4d263f5822ea68f0c7c44c5345884610423c2c42708211e0e3c2863f0f054c36102930ca687098c1175341803e492a99fc01503994cf600892f0a677212c1e45339837a485299bc1bd0de64cca99ac42708254cce3258644a66304d400d8060a33b467421d532f80320044790532da336000a15ac2bd06660ad2995c25f045d4ca601387e8a64f21b4117532582224c8641087e2a63f009c3f2531d8fca21e4154531b8fd222e421d434f869a0d3a98bc65916650d3e1a783e8a62b1d9c3224917922e4b2c3c9531387520692974c46525d14c460608084a61f0af4155530d80220722985c2e503f94c1621f851709161052981c57d0822104c2458517087e483c48d52fd8fbe000c8c491b504620734491c33312454bee20888c1091622cc21f52f180521f92976c80710d94b9e17291d983fa07ec12a81ff23b14b7695c81cd05ca21440fe92d9a312095411752d78afa246c1a188c123864624172823325ab09540fe52d3882e4b462458410a3b3476411752cf804e030400787df100a0212964c2c525730aa48db81cca5670d0c923529d9142239c347529b845e4a0e0ff825503f149fe00a81c895bb1b9456e52698686497e1558231057a08d40ef51fd89de135a344c78b0d9e1a228d4c26710e21f5a67bc659004a102a5bbc6f306a20ae2599c02503bd2cc626b91d507f52ba60dc86e523f924f6235843a926715f41a1843f055a21ec45c49258ad2122c21f4923857a0ae248dc57d09b5245648388e092230e5c92f482f8aa220ba487c5691665210e0d48842838b06b40e2490986464a0a47dc1ab16ed23d693f8b3091e3153467b441d89621072477c7c915d123ae3e592d291bf1f3498248ad864649a23a3c7cb0e8d1d0e3e5874282e306ac0b847b78f8e1eda3dcc7c70f711ed63e387b48e8b1f2c3a246d78f9a1b5a099c1ad026504b60d6812c825f06b4097412b835a04aa098c1ad02611e4e3e487928f2f1f243cb47958f921e52369c7cd0da5223647588ac909723ac42547e9911a1fa243dc88d10f520e64468838904722344114809911a202241bc8df106d201e46f8806917b242445e4871921221c2471c91b11c500ce48d803291ab246c46a48cb9236232a454c91b1151221e48d888691b324cc46c488b9266222a32ec93d0cb9235e49e88d691db23ec488483591f620d2473c91511e9201648a88048ffb24943fe48e59246243a32ec8ef0cb9238e478865c8c3323b430c48e191ce186244bc8e50c31225647186188ff3238430c43c9912e0f223ebc895079100ce3fc803280071f5c00147e98fd2000a3edc7db0005062e0d4818a831b06a40c640cb835e032a0c7c1a9031d335633e91a8896f12dc66a4c6d8bf631b25dcc7d1177133063e88cc0999306dc6644c29836e30a294bc02526551ffe0dc87fea4e306f4938450586da14128f6c02123d921362db884ca50f1f3496b41578366055a940c1b1253949ee262927aa46f0c9c91b51eb970247aa06dc1b701b503560db80d481a706dc06940d9836e036206bc1b701ad05e60d98178834b06c40d241a183620682370c7d50dc145e63e6917883f306ec0fc51c98cf647223d6c7d10f590aee0de82ba83f706ec0fd41f7837607da0edc1b903b507760dc81dc83af06e40eb41d9837207620efc1b903bd0ade0de82b6856b06f415a42b9837a0ae20cfc1b1033d068e0d881a28f871f3c3e147ab8fa21eaa3d4c7d10f511e9e3e887a68f4b) (q (ReplayFast.packedGroup 6 0x4d2421d4c8fa3d201aa646d19d07ed20b61ed83d3105a33541a94c7f991609ba639c65b1cbd30be24f827280d7191c03547339cda2464727406b80d619ec3998d150c8928be8e18e668fcf1ae464841d3941a1afc503406b81ca1f9c0e9806b0e6606e432986450cf21fd632d8c8b1cc5074e03580e50e661f443e78ecf1d1e19e43c0833303a638d4359c1b90ca619120e9c1d30d6608d43f0d1db04611ace3ea87d10c8e1aba0e9c1ff258901ae31986210fc2129424580e500d63a3c75187550e661f543e8862909021f9c23386b3037208d490d83331a1a0d140328e7503a6002a3f0c0e50fc2322c3f347e181ca01ac7478ea308ce1d543148621193e039403587e11b52368ca088ea30eaa0f6c1e98c8d037a1fd464b83588feb06f420a87550e6634fc15d8c731a191f8603587330cfe3a8c3aa87d30fa21f3c31486211a521cdc2d18eb50a2e15ec9ae8ca508be1f82035c7f500d61d543198621145e129463f8b81185e347a63fc06b0c421d543ea87d10c5231fc35f8cab0eae327c6504c7f8c6618843fa8a2f094a1d540728c7f191d327e69485a2921f1f543e88d428feb01ac3aa87d50fa20f6c1e983590fea243c690875719ea1b04640490f8fa2364c360890f18f9074e0e982b8945f28bc0de8065001630be0728c7e80d734a43aa83d307b630bc1ac8a2f193e0abc31486210b4606f4072806b192f01940058c7f8faa1f44319862909021f9ca0c86b298e70194005863307ca1044a09804f01b501ae07180e50f9e18cc3148621094a31fc17f940b194e31cc64b848100d61bec0ea84391d4d328e9658894993f28bc0728733056e4b143ea87d10c6618a424092410d65243e360890e945f1d541ed83d306aa1ccc3ea87d30fa21f3c3148621185e34a451787370b460b9428b8c8d1cd63a6c95787570ef6327635c8caa9937322c1844c2f8eaa18a43108d290b461dec6174c9985c60b1465c4c9388be13a467b4c8d8e6628bc3e787d30e6e145c1728d290faa1f446468eb51cda0d149029247055a2e0411a88790d66468422f843a991b15ec9578e7509b62304459843f1702464263fd4050faa1f4c3e78c9298ef15ec26d47d98d7e32aa399cd7d0e661dee36386bd01851cce07287d903fa1dec3ea87d10c7618fc3568c770dc63a4c3e8862f0c5234a437586ef0e663a1c28a8e971cce105463f844119461d5c64f84d3193531de3ec81f903fa1dec3ea87d10c7618fc35787d30f9e038c6578c7700d63a4a63bc6f70df631cc15892368fb31dec3e987cf0c5e18a43ec80e3195e34a437180e51d26145471c47d98dd61bbc3bd8d7d0fb21ccc694841508261fbc63b865b1c8d31fe74386290c423a0c2d1857b194531de31d87d10faa18fc35686430c6618a431083db07a611e41ff84a50b464aac1ab8d9d15f331f4487c75919491fbe32d8e628fb31f6429e87d30f9e1cf23ecc77b1afa18ec3e887d50c7e1ab43e987cf0c52188469486e30e7a1f644878d2b0d7232ac65487570fde328473384790b45243e73b8dd505da397a3f7c75723a2371c1768e4e8fb31f543e98c770d7e505463a477b8faa1f4431d863f0d5a505c57c877b088a2e0a3bdd1870de2243c3ec94170dc635f431f83db07a61fbc1a9877b00d211723f7c62907d618bc28a8c8d0fde168464c8c7998fe31e264cce0d09de39b41a18dfa991b1f543e78c9d19321afc6464e0d9cee0d0c706518795f2243c3ec863b0fa21f5431f86ad282e1b8c6be86af0c861f3c1ed83d306aa4b1491b81d123921054399853d03fa461ca028c7f256e1b1407186fb18e531fe3ea87cf18fe320a57cc3db0c761f443ea863f0d5e0f94124490fa82e18ec3e887d50c7e4b1448786af07ca0f6c57c8c8b049134ce20b866c95f3502c6be490f80ce127c05c8af908211f66a0b87d90c761f443ea863f0d5a1114a0d47d98c520fac31786e30dea1454379863b0fa21f5431f86ad282e35f41ed83d3283a01a4033844902f20d643ec8cdf1d763b5c6d684ef04c632323ecc7d51702243c69987d8a83b18ec3e887d50c7e506e357864307ca0f6c005824928330744962541787d61f543e8863b0c7e1ab4a08c6330c52120263fc6bf18fd4726222800a9afb18ec3e887d50c7e1ab4a088ea323923a3c00b8d7d0dde39d422f8d290dd61b8c75a8ecf1d9213bc1fd88a7114621ec8e582ad1a4213626bec2e503fa1bbc17287d30f9e35f429e873c99471f4c3e887cf194e328c65291d18eb24742a08c43728215056206866ca82718841e980b90176019408e81a0a8231f543e8863b0c7e1ab4a07c6330c520394240540d847e46d493f540b84c609846c44c2d8faa1f3c6165409920e250a68ac7d50fa20f941ed81b90c823452a03c20f03f1347e8f587d507b60f4c360875714ca3384a038d1e991f1f4464a87cf192e28041ed83d30eb21d5c63c8c8f280f0d640af800aa80b2e043ea87d30f9e32a435f8cae98b319e45744c338d7e321a3f3c7d50fa218cc31483e507b61f9a616cc55185a30ca62acb810faa1f3c62a86c118b1500e1a29246a39319448e454018cf61162962c64725894ffe14684bb12161b5a9fec00501ae035414e8060a7f705e41bf80f6a7f3173c1bc8178a7ef170c2d453f581664faa9e8c6f327a14fce0128406a7e30e0c12753ef852a1b829f6c27104e6) (ReplayFast.packedGroup 6 0x3a8a67fc3452409339629984e6997f01ac6be8ec299771a0c6824c6182822f2a62dc7d50fa233fa627c46b189d1a2e62d86630d15313e03584671d151a2e326868a945f18cc31083e507a612941398c2c8d1701ac3458a2f1d3e38941208ea318b607fc32586491d063a9c8d3885510a647348d784130a2e34a48fe8d30945f316c0ff868b00d618cc314864b0c92193423f8cbf145e0f6c1f2806b04961f4c3e88ec91c6a3a3c232824118a232ec6274a2f997e28bc232864d07b60f94035824b0c661a2c314864b08fe34040358ce4945f19341ed83e500d6092c65f86330d1618a4325847f0c920f841e9924d0482340441883e107b60f941e9924d04823a4c3ea87d118c21e345178e96990f07543ea877b0d72321a65fc64d00d60f941ed824b0d1601ac62d81ff0c9a18cc314864b08fe192475f8cbf1d1534768da81ca9977006437d86f9197534060ea87d50d72313265fc06b1c6200643e987d11b8e469c233885518a2313c45286f907f5325e3e987d11a2e1a0c6274c5f8afa136262dcc5f192e038c35c8c971b0a18ec3ea87d30fa21f3c6938c5b0e6d325e6c28cbf18be1a2c31d806b0faa1f4c31986290c9611fc64b86490cea37643ea87d30f9e18bc31487371a52103428a8d251a02347423286f91d253766319868b0c5201ac23f86810d72075264bccbf0d16325c756878d0c923a9a64bc7cf0fa218e431d878106661dfc2b4868b0fa61cdc39c8d290a2e0b9474d8c97238639aa6c2c64b1b09362600c83f69b0b18cc345862900d611fc65f8c5f1bb236146c44dd98d8a038a6c2c6bf1b09362636280c2997f01ac3268e3100d61a2c74f863b0faa1f4c3e787370e7234a428b82e51d6232fc761857b09b622fc8cd864b0c9219d47458ebf082e006427783f8997f01ac758868b0c7618e43e887cf0efe1e0464b856906664642517c7cf0fa218e431d878106661dfc2b4868b0fa61cdc39c8d290a2e0b947438c97145d325690c843c98bf192c74787d50fa619d420b864d1c6a00643458ea300d63af423283f71146472c3248ec90c7632fc28b8c5da3fa387a62dc40d0ce91a2e727868a8fdf01ac75e468b98b632543f7868b1a521f4c31786290c96192474785151d9213bc62e4c5b8fde1a2c62d8c951a521f4431786290c9619243268e8f0a2a3b2471a84ef0032135c62f88bf0df633568da81cc992b01ac3458ebd0482193471a4c5b8a2e18ec65f47ef9c3e1a2e345824519a91f6607187d50fa21f6464a468b99aa1a2c41881d500d618cc314864b09111a2e3f78cd51a52316c6c486b90d1619243c68eb69b1334a447c887b1a631f4c3e7863b0e720b9432d87330c9219341548eb7058a38aa62dc7ef19aa316c6988d210eae1a3c47c87eb0ef608b2698cd310cb636226dcc8e70d1936263e987cf0c761cdc28b8d890d1e1e346dc4d31923234c26dcc6491cbd36269f288f69a6318ec3e787d30e6e145c26d88c111ce1a3c3e987cf0c761ce417287370a2e1e343ac91c30c9239da62dc06b07ca0f6c723863908be18a43f787551a52188462d85a700d2116466a87d507b60f4c69886810eb230fc1aa891923d2127ca0591929a631f543e88c618d7231aa62dc75500d61f441f283db07a6116c0348359049e346c6908d309063030c34080e28fdf1fbc03583e507b620c4325824b0f9e1f4431d86390fde1dfc69488311baa192474b8ebb0faa1f3c31786291dae14542778c610d72316a418c7cf0fa218ec31c877f0fe91fbe2b48d290c761f4c3e787370e72145c17288311d761fbc73e84db118e21ec15487f51c7a19241628ed68fdf24643f748318fa61f3c31d873905ca1cdc28b85690c721f4431083d30f0237dc6ec83331cce0684416891923d2379c6dc88311b12127c8c3c067017920c60be802d029a20c408a4e678c7618e441687d30f9e0c0439c4dd98c7618e43e887cf1bb133560358e671c0218ec6948eb10fa61f3c39c8cd505ca3b0c8ce8e71068a461a8cec06b1ca5461e31d918700d60ab443c91cd0c96192426b8e8b09de3afa8c8d1c31ce1394e48c865b1ca5461e3e987cf0a2e1cda733c13d00d634a4758863b0c721f443e783db07a6399c761877f0f0237dc1a989191ca5399e09e87cf0c5218841ed83d30eaa15fc1a485a706b233cc35c8d929023204404f4e6397ee2fac0818b1e98031d5c6004e4f80d60f941ed8e478c9a092a672c64d1b8d31e66728c7899bb1a143418cdc9a5b01ac1f283db049e09146964e3987ca0f6c035824f091e34bc56a80931855387e6948eb49c1b1a1c1174c978de61f443e786290c42325a6fdc1bb0c89375603583e507c20f6c1e98ec3048248fa6e3c2452569367649d87b690fb007443e4d7d9d5a119474b4d5d8316355e3ee86189a87145c26d4d3f80320fea68ad1dd087532be3fa8ece90fb083c0ed406b80d6105c43e406b81ca01aa647d1a1087501ae68a845f0fa61f54323866f00d6323c0fa8c8b0cda10bc3e887cf1a7e387c6ae8011195e476269fc7d30faa191c337806b191e07d4645866d085e07fc3e887cf1a7e32be11a8caf0d5d34fe0358255198e355c009822f1a570fdc68fd19b10c9331e00c8cc69a2b1f4c3ea86470cde01ac64781f50fa21f3c3568caf8c7e1ce2655d1d509ad32a60fa826e9943193c3224c978f021dfc1a885a49923))) (q (ReplayFast.packedGroup 6 0x18cc314862107ca0f6c1e98065090a093c0d291e51aee11ac44f40eb83aa01ac3ea87d30fa20f941ed80eb0f8a318461a8d3c98c31f4c07587d50f8a075434083e507b601ac343824f18d131762f6839d2521313e1ce87b8986b1a141278c6e8f8b18cc314806b0f8a1f4c07581d50faa344464b83e507b601ac12740ef8d7e1b0464840eb81ca1f9c62780ef123203ac00692bf0dde0f941e9826f0c6618a4035847f186a321c7474c358d161f543e98c351a660fda61ac7cf0fa61cdc28b88a32396321c62e8ec8976f13bc59840ef81d62edc371868b0fa61f440774bb781d6008c3f38c4f01d600343f38bb71d264e1c00d80291ae12ede314863300d611fc002806b0fa20f841ed8021176e0b8c6e38c510df630d2075c0fb01d631225b9c0e5197d22de5d18c07027e33623fec59f02c503ae3fe80eb16e622dc3998065145f47942b783e507b601ac12781d50c6618841e984a504e631846d18245145d318603586330c5212140ea87e71c7234b2399c6290fa21f3c31087330f0634a42d247f398762dbc09f8bca8e6745ec1f283db00121a2c1e983530de619143be8733123209ba399c3e507b601ac12781d50c6618a424287ef07a60d4c15183330fce1fcc2be8d290e6530ce6308b6e8fe701ac3198629090a07543f38e090fe60914619921a916f22dc024806b0fce346431486210b523844319848503aa0f941ed83d3049e0d643f7824517a2051461d4bd196922f440a18bc6974b1bcc3788ba498ab13742d24b7387b62dcc62a81570fa21f3c31483db0f0605540bc4c338faa2e046194c5596e6315400587d10f9e1904321877e98ab002c3e887cf07b60f4c0de86410c861e040ac8352974b16941a9878296e718a41ed817901d603ec62488b783aa01243f3806b0c6618a41f283db00ca093c24280d71a3236b444fc24517962b5443fc091011e3242075c0e501d5057632086430efe05743c040eb8c6618a4035847f01d603ec31083d30342069403287e70fa22e0c5db8c4f1b8e3142075c0fb0c420f4c0d081a500ca075403587d5116e0dc41b980eb189221fca07889f23ce2dbc3408b72913f01245d28cbf113d2e9634587d30fa2315245bc0fb0c420f4c0d081a500ca1a2c3e987d1116e3124a0780eb10fe2e9462ac6e501df1c6c0778718974b03940ea80490faa32fc5d28683113f2edc5b7487f81f618841e981a50342019443f8c4881d703ec31083d303421f443e780eb113e05440a98782913f03ec31083d3034a06840328c49281e07543f3806b0faa0f941ed80210046313c1298ba50d062dba075cd2900923b5c37c80fb0c420f4c0d081a500ca3124035862907ca0f6c2d18c5510da32140b380eb1706094c44f4c8583aa31961998c5b848a08c262ac00d03aa01243f388a52716008c74b4c498fa61f3c1f083d3189122de07d862107a606840d280650fa61f3c1f283e107b622dc91e801b1893002c0de81bb0c860c2439c4c0b926e2b9e4208170916f03ec31083d303420694032806b0c6618a424285c102d604f402487e707ca0f6c5c1817104a6210449b87930dee1be437d889f116e03c400d802301b6313c5738073186922de1f083db05c606f48e9489f80d618cc314848503aa1f9c34587d5183e313c65d8c488ffb18cc314806b03aa20c43e2c0e508fd1b4612a8ce283ab01240358ec30fa61f3c1f083d30dd632cc39c81d5193615160358e531d7907563e787d1009201ac76186eb03aa34a43c1856907b60f941258eb10fce1f4c39b85171d7a136c4609189116610fc2458dc718a907560358d291d62012476186eb0fa61f3c39b85171d7a07540728e8a83ab0ccc0ea84d70ef622da0eac68b00d61f4c3e884e909de1c6475f40498fce01ac3ea86330c5218843aa80e508fe01242a2856f03aa34a42d1889f1d6115be3f380e5189d151607287e7189e1ff402486330c5201ac072847f0eaa18842a28c9f18b515163fe80490c6618a403580e508fe20c43d987b10d161f543e9866d0fce1f443e283e507a615bc2c087571a26345c36086d10d7e32246818275016610340448c0b1a1206a40c685451aad316e41887d507ca0f4c68586c104de321244fc57b0d72342a418c83103a91ff664586330c5201ac072847f0eaa18841f283db0ffa092c64f87ef8faa1f443f78c4b18ca1a0463147fd809218cc314806b01ca11fc3ea87e70fa215ec6948d3103aa1d5c35c8d128fdf08d43ea87d1230a316a024c6330c5201ac072847f0d161f543e9866d082e19bc0ff87550fce18843f780490ffa119471a8e1f198e13442bd82350b46316a3fec0e51d1d01263f380e50d161f543e9866d085e19bc0ff84170c6618a4035847f0fde322c6be87d50fa61f447648e8f1ade396c3c68465002600ac9748d131a2e227c3fe8049008e0c7c2a984bb051a1d1c36a8907123935f664591952485350e8e684d89a6301ac75884651d0d349e21f848b1a861052680c349046532f600891d898ab31541174cad85da0aa23f3cd0100d63a7c3e8862f0c520f841ed8c8b01ca389474187e71a52246437586e31d3614547358ead1d4e0b8c3c682c509de32f23f3c6330c5201ac072847f0d161f543e9866d0cde3a8c6808e9f0f9e1dec39c873703ea103465686c50fcd349603291be9a0334047254d0599e204fc5d94d018cb6) (q (ReplayFast.packedGroup 6 0x1f662fd819e8fab15543e9c5f701c51f462cd845a8f9f1bcc15c47c588ca10ea3bdc6f3056d182e30586110c261d641c893e08e0b0e2c18692768dfb0c6437d87448d7702ec05c85fb023a0ea403281a08d1711e4a004637870a1aac3d546338542036a317c5570aca048a314c6630c89188629e84148b1309149d092ed045d15be32681d888a718f433743e98b361bc427243e58b8a172c27243db842e0be40fd404980924f021e9c0490b110d3e024834e86bb0124638435b809222420eac04924e903ae024927c81cb012494240e3809218da062c04907d101ae1ad83cb06b90126024806b0cfa20b4024806b0cfa1a2c99c40c3848232f2035c0c50dc603141ed83d300d61bbc1aa406b81d6039407181d5018a030c03586ef256d01ae07580e501c60754061806b018a1e341a2856e83ab01ac2298ebc8187039407180c300d61f3c1f283db07a6075475f86831886092c645826f1cbe15161308c8283ab1f4c3e780e519f6038c2a284d101d601ac06280490f1a1be437d81d519d632e403480ed02ce15a48e7856f8dde39c2072c0c50dde03941ed83d306aa03ac02483e50ade1dec3628633185e33822b7c6b901cb0f6c1e980c50dde0d54371854509a203ac035868b0faa1f4c3e8862f0c523af47648e750f1a0d14337856f19d2039428a456f8fa21f4c67c8ec900d61bf465b92371a5e31022a2c0c50dda03ac03580c507b60f4c7588eb50dc61bbc75b83551cda0d143e244538f1a3b22226cd051829110e0a08b9a83ab01ac70080eb0f9e18a43108eb10b4e3662062c06b018a3af40ea8e710ef6110a200c4011901110e07583450fa61f3c8e392048803320c3ab8c7c83ab1514062c0eb0d1603140ea84010f1a332c7644401889a0314024868b03aa06f4322806b07ca0f6c229824b2302100422f84430add100602487d1188210043e88c510d7611c40118e8e8d770124034922488a71134062868b03aa06f4322806b07ca0f6c127804900d6114c22f84431a5e15be07187d50fa231ac3478c5711f212b43f5822d07360a0411d920a88a74654764868b00d61f446978c51046211c44328e8f11ca009420581df09d20af4382444d818a1a2c0ea81bd0c8a03ac03587d50fa60f941ed83330572113496083331a1a03ac690806b1a5e038c15c80490d1606f432280eb0fa2346c223859d1d6a0af495f8ec923ea1a2c27484ef183e3a3a226cd21009201ac3e783e507b61e343ac8ec9018620c48ca845283ab0314075868b00d61f443e783e507b60f4c1aa81d5089a19140dc824b13c627d43ac89f2889b03ac06283db07a60d540ea868b00d61f543e987d107ca39d41a2844d0f1a3b2438d856f258230fa2b7c0c5009203ac226878d1d9239d41a283db07a60d540ea87cf0d0215bc6218c3b0eae111c61e456f8fa61a2c3e8871b00d61f541f283db2581113606280eb1cea0d141ed83d306aa075403587d107ca093c620423ba8121b520eac0490faa1f440ea91811cea0d1411d844d19ea3374221844719be33c42ee8c8b0fa21f5467a84ad009210dc8f48c811b524efc249444d80921f5434186870186336c3ab84471b250756345864503724602062c0eb0d1601ac3ea87d107ca0f6c1e980c51a42075432281b9037a092c1aa89e3147a1a0c52041d581d603142b4804907b60f4c0ea8757018620c4221844d06aa1aec66f444d81d6031469081d50f1a1d5c0618683009220c4221891900d60f941ed83d304de30b463c824b06aa465463941d581c61f543e883e507a61dec0ea826f1939075607180eb018a34843ea87d107b60f4c48c83550add0316024868b0faa1f441f283d3018a06f432287e7123209bc0ea91950fde1f642268ca50d8234da3ecd1eb0fb11fbe075878d18e507561f283d3018a2464137868b037a191403583db0496075461682410cb6385a3f3c04900d61f3c1f283db07a6030c07188310d06110c2238d2318ce2e041258c7f194d114e125868308a5031607580c50f1a038c1ed83d306aa1f4c3e787370d161f543e986b90d8a505467047c58f1a038c3ea87d10adf1ae467a40c58fa61f3c062873688a7111c63343e190f60aaa062c51701d61f4c3e7873905ca031473b92af1a523ada062c7d30f9e1ce41ed83d306aa1a2c3e886290c420f941f087190e3613a4229826f23760c2408e856f0f8a169c0628c7c8f8b012403480ed02c118ce48780c28adf46ec345826122fa4b8c72044538fa61a2c3e887190e3601240dd86450ade114c8e9456f83761a2c02486450fa61f4438d871900d60f941ed8d6923a6092c22587ee83ab0124221844d0fdd074600c8ba707f103ae34587d50fa619bc34587d50fa619b42178ecf0fea0f941f081ff044e01ac761868b0faa1f4c33680e51916105c74b8e3d1baa11c4663404981d601245b981d1009203ac34587d50fa60f941f0866f0cda10bc657822683a30744075804901ca3a5c6458dd501d6012434587d50fa619bc64581ff198e38f20e8c68b0faa1f4c69940eba81e18cc345806b0faa1f4c1f283db01d6094c0e8866e81d718cc2b787c503aa1f54626883101d61f9c3758cb301de373a3e2c06b0042371a319c6330f8a190c65947c58c66002c517806519661f443e786290c420f6c1e98ba48e6709141174633a81e07544188c490e6603ac0ea87e700d6) (ReplayFast.packedGroup 6 0x6cc1c5839117de1cb433b431d83620bc409f81b7158e0d9473681a703660ed45e083f50cee3a3c60887cd17660e2c5f7872d18260c6c1448041036206cc1ec83e300e62f440998253105606fc42f831c97670c6c68c43f59cda0c6c0db81b1027e2b1c1b281a70f8e0e4468c43b583620bc409f81b7158e39b468d81a703660f643158bb307ea0ed4188831f062e2fbc6098be90cce304425d872d0cee1cbc60785e50f6e25144748e7117c31c3c3d643f585e204fc0d883f5071a0e2c5f08bef119f07d438bc3e307a209ba331ce870f590fd6178813f036e06c4563863507c60fd4146866287eb0bc409f8bb3036e06c456383651cda069c99188291d2e300c1fa866b18250fd6178813f03620fd45f48e6d036e2b1c0d38bb306ca4c8c4148e97180619a4608889b119e24e41ec862b1d361eb437b8717181a16f474f43f5834e0bc409f8bb306ca4c8c4148e6d07ea04ca74fc13300ea13e401b803f26b53a6e1788365027e346c0d881b307b20f8c7388c1511de1e4c37d868317d24b7c5e84e97808604ca5d9c1b10f9a1f2c60886671825198e3708c1087eb0bc40d8813f1cda06dc5638037007e1fa4453804318060af44dd8d1b0c6206cc31a862b00ea22dc5d88c0d07ea0ff474a847f0cc619f4322934f0de214525d8c1b3036a13a407a42f183660f6431581b505e22ecc3d68bb11d271c3c38680f49a3301041448d1902652ec60d982f1176639b45d8831f0aa606cc5d887cb0c560f643d686f703622d741c781b7155e069c31a83e30c921d143708921175e0a3444d836306c22dc49608b849d0f1da461242f1836206cc5ae838f1cda0d9c1788bb1063e154c7434e8f8c6a0f8c3704e878f9206cc0db8aaf034e18d43a3892111360a141468b7127662eba178c78b1cda0bc43c18d1b1d8206cc0db8aaf03623a1c5d786810d0622dc5b88e8b1ae6010c0208b9f0cd62da2745c6350c564b6c0db83d907c606d4031822104a53a1e0d981b7155e06d4333866516d2018c0208d7285e30d9c3e481b103662d741c781b7155e39b40d3863507c61cb45c480ff06221b845d7828d0686488444282f09a37188c1e887550f86346a44bc8971d07235428e4e7d836206cc5fe81411731110e0d881b3088539de0d881b3036a2c340a08b1e9ceb2ec409f8c129ce304fc2e08c149cdb06c40d981b5164e04fc58a4e6b8f960c7c2a9928a9a3718ac1ec87550f5606dc0d881b30c6a19dc72d8e5315e239ac7368285051a346c9d98cec9cdb06cc5ca862b07b21d543d58cf10b820dcc0d88bf90bda0e743e381a724ba06c45fc85ed036a2cec0db8af10f8e069c18d831f184233bc3338ced097619ac36a8cd7121615444744e6b836206cc33b862b07b21d543d58e5b1ca618d41f186e10d7233b2733d221110a0bca72fc0ff06224cec0c74e5b836206cc3ae87590899394e0d881b30eae110e2218bfe9c9f37d4725c46b1bfd391e2088415082e145c65c4e41847e072271ec1ab035e06a454e805516a538e60d581af010114362e48178823b04742fd81a08a0f141c28680e29c6b11e422d4e31848208c2715c413097e1052712c2311c3f475c0e64e17800205f40864e118dc63282704c385051e0922700c6eb0cf21e22408c811046537de67a857f249d379e22d84bd08b9376633c86e50f321e1a6eac01f0809373e2e284849b8f09142358c949b5b1b9c3594da9804e123c8d54da389d203e26ccc24d13cd364e00292a0985b0e7c0ef8c2d25d51f5625e86f107ca1bc49b187d509c9361629884149afb136490087629aef109c32586709ae306ec13780b49adf091c93f4d69836206d429e81209aaf0b8c07a4d3d8c6a18ac99986450c8e1222699c1b7036234c624f80b69a5f105c02e4d2d8cb63682694cde30cb63812691c74b0e3520ee0b8818b103620ea690c1ff0ce5346641493229a2f17b41ce818c9a270dcc3c94d118dd20ada686c38d0791342e24580b69a1313a415e80f49a071ddc3e14c7f898631fa67dc327064207ea67cc2d50ffd31562e185ef18a933d62bf84da84a310bc208424d849a0f5c1284ceb88ce4d2a674c3dd07aa0c840ee924903ad338e030805b0aae13340714ce1851a12ec36a4cdf863e154c09893190195337625a85b9112d336e18f8744999718040d24cbf8afe1362169c63f03fa07ec15b82bb07420a4419382d3018932f62ae8555082532ee30d8627094932e626b8cb7a3aa0fe2659c381177132be033849f08b1327e33e9238993b0c0c0fe4c9b898e4fba64bc20f003a19349ca81dd10fa322e0fd83a706420122644c65903b9321e19281fa990b0ec430081a29907171c3d54c7f852602ac06b490f89de243a63ec7830f121b943d64c7988221054620c5ef188131ce32986b498e315ec9aa4c6f99461e4a635c8391171121e00e820f090d31a62e580e2890f076c1be81dc8907121c313848298cf17f43e14c618af630d262bc5f10bee139a624c59b26c531062ab835c987f123c21f4c35887e483c26d4c2f88ee10940714c2d86462e925d3c3a9023a17ec0d24ba5852e0ddc0624b81842219ca5b9cdb31aa228be0db81b5003a083c02d4919804206cc0da921c921f0fec8ea84d8913f0d540b04891a3363622418c02301e520b60d981b501e51fd600d805a8fdf1bd427147e78d5e1ac41c085d10f51))))) (q (q (q (ReplayFast.packedGroup 6 0x19f41298c108c1718d41f186e103620f6431589bd0cc630622bac183036206cc0b286350c560f8c3c586e118221bac3c3867d04a737d421c84851811061e0d881b30c6a0f8c0c386e116bd061e0d881b316ba2d440b281831bfe18d4315818716c61d6c3408e0f16aa1bac3c3867d0909073e12a80b4830f06c40d98165030638144c383d90c561eac3d68e870d722d920c1c1cf0366061c0c18145036e06c40a18a9d1d1e2d7c25d87cd036a2c0c4c38d1b07b218d431582530f5a2d8c2da85750cee1e0c1c88ec11d961a0435f8b5516ae15dc2a685470aa2154c5ac8b5b16a62d841fe865f0e4e489c23f4577834e4a422bac1b3030e060c0a281b1028618ac1ec87ad16c60d9c2da81cf036e2a747478b5f09761f3468d8623034e18d41e887c3076e1bac3c388950cfa4b2c3ca8681090a2d521dbc1b3036206d458185470aa62d6c3958b6084a7073c0d98187030605140db81b102862a747478b5f09760a343e681b51606346c0d386f704a62d8c2da83670f2624dc474854d0a8e154c5ac8b5b16c21c443958b4d0cee0c5c30542538c560f643d581cf0366061c0c18145036e06c40a18a9d1d1e2d7c31a83e304a631f433e8485049e2d54178c07717a1094e0d981b10c560f643d586e5036e2a7425d81b51606261c0d387690c8a1c1c3858b5916c216c473541cf830e060c0a281b30362050c0da89870c460f6431583d10bb6177c2bb857516b619dc3e1873104a619f432287870f5a1c4c38a80f4830706dc0d8863507c6060c55f81cf09761b845fd41cf8c6a0f8c37081871cee073c73e8553034e06c40d9818316a216dc1db82f10cee177c474890b036e2afc5fd86b919c10bc60c38e77039e39f40d881b303062d442db81a705e239aa3c8d2bd02650bc60c381cf1cfa06c40d9818316a216dc73b85db0aee15d45fb8553036226bc31183d90c560f443e1873104a619f43c386450f5a1bdc3898cdb258e2fd2129c5311d31073e1db81b10306061c0d9825305e2073c2ed85df17ee1cac33b43b78362060c4d78d1b03660f6431587c70f92352c33b866317fd0bc60d88183030e39dc2a6855117ea2fc40d881b7157e06cc5a886350c5601d49728bf284a706c40db8abf097612e45fd866517e1073e0c381b10366060c5a885b7036e2afc73b81a711d2225430c893710c2498c95e81cf17f6199c3328bbd17e20c6c74b41cf830e06c40d9818316a216dc0db8abf1cee346c1ec86350c561b3c14682f10dee1eb422188ef0d021a0c5f98bd1076e2fd40e78be5062e3a5c9728bf0839f0f6431a862b07c6094c244864d039e0ff433843b7836206dc55f83d907c61bfc5f28253037e073c5de804106360832178c1b1036e2afc0d98b5107b218ac6898bff0f5a1c343878bf517ca0c5c74b8e9e8307061c0d983d90c5606d40c187ad05e23a4c73e42f18366061c0a08e8f0bc206c417886770f8e18ac1ec81830f5a1bdc3d58c7d0cfa39dc18f85530c721d040db81b3154a2e5c25d81a70c6a18ac3368745123e23a42d985b1171e465c5c84183836e06cc0c38141154a3a3c5cb84bb051a06c417886770f8e060c2f08e771a36069c22187830b6a3b04341868116da2e3c1db8e7d063e154c44c88e90f22247c3a243b7836e06cc5528e8b1ae6010c0208b8d0cd62d9a178c1b3030e050431a83e305e21b845cb42f18306061c0a0862303660f443e183b71cfa233c2da8b9b0ed20bc2467c1871cee06dc0d98141154a12ec2f081a71cd50ede0db81b302822a9425d828d0f9a178473b81b1034e0f6431581b50e5a1cac5c38125172603fc1888dcb0a8e1d2c3d68dd3275a110a178c1b313220f6431585b50b622e6c5c887070f59060e0db81b3030e05045528e7703620edc1ce818302fe0e641ca867716f22e1c747872d172e39f425d8cdf0082233c5b3418785e218d41f181870dc233b21dac5ed189d0c7648b8744830f06d41788b3b063a33bc2a9831f076a06cc5ca81b715e206c45fc81a707b218ac3088d050f561eb4478816d030d23c651d81b117f206cc1ce8e870ced061e0c384bb051a05be0b78898830f0a340c34611851a154c18f83730c22061e0c3818107924c1c097461186e6170425d828d0aa60c7c44c817f03890c761da82f1036a2cec0d98b95036e2bc40d88bf91a36069c1ec862b17c20c7418d8311062e30846618cb50cce1cb46768677097617b430887ad0cd6341466b85c10aa23172308c1b5167606cc5ca81b117f2069c37b87110e1e339c68285bd0a9a31ba1dac2f1147606c45fc8d1b03660f6431587c70f92352c33b86631a090c761788c1317c20c740da8b3b03662e540db8af103622fe468d81a707b218ac1f183c924ee4c8c98386112596217466b8bc1184201044788ce7076a1eb468286650b8223bc1068ced037e1a0c1298c3c97830bc46098be1063a2f02609c1b117f206cc1ce83950cee1cb46614be183660bc45ca81b117f20f64315836b06e632d45f08d04978306d459d81b715e2069c1e486110cd6335a308d3070aa23a5a1dac6f70e1a34142e08792863b06dc5788289051a30843338cec85e3346c0db81b1034e06cc73682f1027e0d94563831d0c0a18442a385510aa6303c6018c13076a1cac33b83f51766226c144828d178219a46084bb383620c6c3358bc087eb251c3db43b58362) (ReplayFast.packedGroup 6 0x6c40d981651c0a1d6465282610e62378a116c22d07c60f44398826e845b06c40d981651c1e37a41a287150a8a382c1ec862b0f52060c12a83e307a206d4702827304de02240f082ef1076177c3ab87b317362cf45ff818d0b6e08b4422884710d6481c44391af11e20a9c161817091e303fc18882f2907706d459f883b145e354c0208211184520ee6f48e0b07be0f6464c8ddc845b01cc11642ef8e2a0bbc67947318dde2b32177c1b10366059470783d90c560f8c1e881b50f5e15143d4873106820d143ac8de9168230542f6818d108e221c13781e105fe333418882ee8e6306c40d981651c162fe45ca8cf1073a17b42e0878f0e61151637185448e930a3436945458a8a032432781830e9228ec47886450d261a5441d8c3c8e9315140c181b10366059470781b1036605941a28de90e921d640de80c90c9e0f8c1e88e05153e1d2c39c82ff1bc609bc1308ca50d2219123a4c1bd0192193c37b81b1036605946a3867f176a19143a488fb1a751d2606481b3036e1a5c34c87491a1d2a7e0d881b302ca23c41a28de9037a1d6432281b10366059470280c915ca2a7c11486c118c61a6469b4ae5836206cc0b280c90cf637d421e843f0d7e01d45d74a9f87c60f4445c87eb045e2a7c566826e953f06cc0398b7e91e303240d881b302ca28ec6798ced0c8a19ec6fa8e050d821afc8ef45458192193c0d881b302ca383c1ef83d907c60f4437188f11bd206f45728de315ea15143ab86450cf637d4702826f0af609846408a9f1bf115166f183e307a23814137854495eb06c40d9816511e237a40de8e0f0dc6032432783df07b20f8c1e88afd036206cc0b28e0f0eb61d7457288f11bd21b8c1ec8a9f1bc60f8c1e88e0504de09846584ae5836206cc0b288f115ca37a2579c553268d2b963718acd85fe0aea478c1b10366059470786e301920f7c1ec83e307a223c456683450c9e19ec359867b07b20f8c12489e30c8923c60d881b302ca383c1a28183036620ec37180c90c9e01cc4c88b9d0eae2e6c34b8644907706cc03b870980e62e3a0c1c1b10366059470781b707b218ac579818311e21ea457287090dd220ec6f44ae5836206cc0b28e0f15e623c4580883b057237a241dc1b7036206cc0da8345157e2a545528af515ca17842db839d06d620ec07f924696030f6431581b10366059470781b715e6060c3d488f107c62c046f4834525f22b4a580c0c907b218ac0d881b302ca383c0db8af303061ea432783df07c60f440de8a9f15fb37e42bd8df515f719ec3224af3836206cc0b28e0f036e0f643158af115fa0d143ac8de915f622743d448f1836206cc0b288f115b708fc6ee4acd9bea15ec1f38df8953f0ae45dc84e491e30f6431581b10366059470781b703061ea4257c23507ff06e48f641878c4618d4252418383061d6c3ab8af483072bcc3ae8b0081930ffc0c181b1036605946ff81b707b218d431583e3049e091406484851c9e2b52064c1b1036605940c183ff07c60f641278dff048a06dc5698ad9095e1d5454f83650b6e061c2f08437019112be0db83d90c561eac707875b15b50ffe0c181b1036605946ff83ff08be392c6fa88f1095e354c23888d11be123c622f83d90c560f4422d84570cfa1eac7078c671bfe06dc0d983d907c6093c03a82450e922dc43ab8b74895f019c0608d7887ff06c40d98165030637fc12286350c5612bc24283d907c6093c25781b1036605940c181870c6a18ac2448acd11e22db403683ff046221b40da8b5916550ffe0da8b2b003e0ffc6a9804318712b360d981b516e22cbc0368acd122e08bc4368b6f003e0ffc6a9804318892dbe0da8b2f16b32d346a980370fc92d360db81b512612b360d98b7100da35e4047808b277923c60c385e1071e10dc0d881b302ca060c6ff88f11af2063442288d911fe47c448bc067036e06c40e748ff8b6a1d6c2c248f1830606c40d98165030e37fc047822f10ca23cc347875b11e219f470748fd8442076a478c1b103660594707878b119f1bac3c344af830606c40d98165030e0f641f1824f16de312c61d85b70bc20e3c1b288cf095e0f6431587ab1c1e1d6c62848cf90fe1cc60c68845240e05c238ac62307a21f0a389c6490e9619b2383c6490e9619ba2bacde304a70bfc0fe4187830606c40d981650aea061c12987690c560f643d68dff03620f8c7438ae91bba092c12089a684a715d412981b1036605940c18dff0dd61e1c33e82450e0e1a040d883d90c6a18ac1f18485049e2f2a385c48f04c63242383c1b107b20f8c1278bd48d9b0c7c2a9928c830f06c40d981650306094c1ec8187036e0f8c3668acd00e6093c5eb46cd8d7238122bac183036206cc0b2862307a2383c2ba86638f86182e305875b0eb2305a305cc0117f115d60d881b302ca060c707862b07b21eac31183d1182a2ffc3ae87c31839094e0c181b1036605941ec86350c560f8c12987ab1c1e1b845fd8c110eb63062129c1b1036605940c18dff04a615d43d7866304aa381430586eb0f161b343c388fd11fe19f48d087eb1bea383421d46638362198c7478be28cc706c41ec863507c61b843318bfa8aeb094c0c181b1036605941ec862b18fa1e0c33e878b0ae9198e114824f17a515d66fa8dff1c9e10ec8f788b084a7060c0d881b302ca0f6431a862b07c615d43058c7d0dc2)) (q (ReplayFast.packedGroup 6 0x16cc2d8808b002e4cb2226c16d0306032433f81b7036206cc0da8145153a2c0c5af8b5309764a1c2a88043078f242c1dfc88d083d0d960b68183036206cc2ef85db0cee1cac5ad4339836206cc73e814516c10ac60d982b10cce2e62158c16d030606c40d981450cce2d820b6c183036e06cc0b68b95155e0ce4144828d16d2221c30280c902da0ce40c181b3172a06dc557828d110e151448b844d050a2dc43528ba30b7e12d434f869505122da413f8b7f077e0f1c0d88b5d036a2c544cd867f034e0f442a98365026203ec07f8181171223a4456893711d62e14158864486cb05b419c8917089a06cc0db8aaf050a2dc40648183172a0a3444386a5174616fc1dd867f104e4b2c1b28794830b05f40c292ef026115160d981b7155e0a245b481b5162a010c3348b9e867306c40d9816d0cc60ce21fac3e307a209ca19cc545036605b45ca818303622d741c781b5162a069c1ec862b07ea1d5419c87a90dee1c5433b87c7118a1ecc2a9831f27624c8a1fac1b302da2e540c18337036a06cc0b68b150a8a06dc55783f500822da40218b9f0cd61ecc18f87cb172a06c45ae838f133603240d3932324ce16ec33c86150ece18a230ace01019116ee0da81b302da2c545b48b9f0cd61ecc18f855307b218ac3d486f70e890fd60d981b702da2abc1fa80cb102624ec40c8b9503622d741c781b5162a060c2dd87b319be03fc080818117122eb43db87350ced16ee2a281b302da2e540d88b5d071e266c06481a70b7618541e4836306c22dc45c286990d522b3439286448c2b06cc0b68b951336060c06481b10f9a1f1c6a588870cee19e43b3869d0c8916ee0da81b302da2c54188831717122e143968acc8a8b0fd40d9816d172a060c0d88b5d071e06dc557844d0c2a180c2df85bb116e2eac1b285450cee1e0c38b8ae5019636744094ae5836a06cc58a81b7155e010c01f8037173e4d6c3ebc3fd1d291c5e0d881b302da198e5ae81b7155e0f8c1e88089011e09cc5bf4545836606c40c1844d0c2a16fc45b816d16ba06dc557862307a2198c0478b7f0e2e15143e1466382da06cc3318ba9089a18540d88603172a0d9c3e483f516ba0e3c0da8b15036e2abc0d38e5f17121cb43d9831f0fae0f243f8884b0196063c0218101173e10345d64663836605b422686150b762eac0d881830b7e22dc3018b9506ce1f241fa8b5d071e06d458a81b7155e069c0488e5f17121cb43d9831f0fae1fc445e80cb00862e7c93d843709211856226861506cb1d5431183d1036206cc0c1844d02da0d945ca4615836605b45ca83670f9206c45ae838f036a2c540c180c90cfe069c3ca892f127224ec44d8311063e2e243d9872d0cee17b43db43f5836605b45ca81b116ba0e3c0da8b15036e2abc0c180c90cfe069c30a860d096a12ec45b88870d4a1a84226929907ea1e5449c889b06360c7c5b486058cce1eca1fac1830c4606c40d983d10eaa0d963ac816f8f8619da0b6c18302da0d941fa833f02dd0fd60db81b1030605b409f8ac701921f343e48887182a1a843314365836e06c40c1816d027e2b1c1468887019206cc1428bd10d4a198a0b7c1b1030605b409f83651cda069c0d983d90c5605bc30285470a9a154c2a88c0f181a1ecc601872b176619dc44d83f50eaa396c38687a882df06c40c1816d027e39b4064867f036605bc188831f062e2fbc3d98be90e5a19dc566844d1ce2396c477892f12761edc2f2872f181d2b3606483d90c561c3c486ce010f51198e03a8c0682df069c0b68365121a226c49c81b70362060c09f8ac7019219fc31181b307a205bc301807300ea2f4445b86ab089a1e543aa8662921b06dc0d8818302da04fc56380c9036612d425d88b7110e2116352807317a11cc635387c28c231bc4322416d836e2bc40b68073187905b60db8af1019205b4146861082db2b9422681b715e203240b6861199da1a94566416d8b821f240b681b715e206d459d81b117f2060c064867f034e06cc30884bb0f66304c943890d120e226c422831118421cc4335872d19ae19dc2a885ed11c12b960db8af101921aac566c07519b105b60b68182953f1e5c25a8ca28e3b0a3425d871c922f06cc0db8aaf172a060c0648285051a2dc43518886922b1a8472948f18976245494348c5836206cc0c180c91bb21c5433b8b5d071e39b437b81a70672396c1a3870f170a0c5c93b92530595221e0d881b3175e04fc6084845863605b444d47b383061ecc677444d830606c40d9844c90770e443db47b3836206cc73a4731830606c40d98cc317d605045c342c3858a231426b4183858606ec06481830d4f1bac91845458dd6032433c87870f1206ec200c6790d4e4c52177c1b703662b6403a8b70858706c40d981651a5108b63b39332830708b40d881b302ca383c31183d90c560f443e181830a8a1ea4161873108021d7417747319c0a0f7c1ec83e307a2098c6bc89171bea15ec6fc86cd8dda14c427342ef88021d6c65842c3836206cc0b28e0b1c0a351c0d381b5058637a41a28401167633c4679839b04fe1b04130878f19da378c0fc86cd0cce33ba161c1b10366059470286ef0586329c13082bb05fe378a161c1b10366059470282c304c62be2161c1b10366059470287b10f66351c0d381b5058610045fc8b3b19e209fc130878f1cbe378c17f8cc28587) (q (ReplayFast.packedGroup 6 0x182e3e488fa807f154c01f460589761d222dfc5c11a2516ee33d8e348b6f19540118513081116b60338d308b5719f43e845798c9a2e022bbc5c111dd04761d4811c8ae3019c699456d8762332a2a2ca2f192d113626786328887174431b44018dea0aea1dfc65927e50eee37a82b886cb175466043398986035a178c385056317343d54185879e0f7418441838b5a186c2d5416f860e07f20b6c6ef06020ada095c5c70f510496147826c81931b0c36a408b8efa0d5201fc31f0e8d00de31181b103660f440648183007e19dc01b87c30cf2233a01bc1b10366060c01f867702da00dc0a281430192261c0db8a9d0e2a19e43b384010c8a2d5435482f0807f022c0c1816d006e050c0d881b503660514581831f0aa606dc54e87cb019219fc0d3875d0bbe0e4401f8b630b6a0d9c3ca8937127223a444d84b509760a145aa8b5f0d4a2f4201fc037072205b40458183028606c40da81b3028a2c0c18f81b7153a1f2c064867f034e00fc2d98b550d421aac5af8bd106c61c7201fc0c9030605b401b8143028a00fc1c885df0eba022c0d881b503662c0c2a987cb0aed00fe0d981b703622a7425a84bb16aa1a845af403781161f2c0b68183019206dc0d881a7036639dc2a9831f024a376401b81410b6e2afc38a86770bbe0ce40b681b10366060c06481251bb200dc0a087150cee177c0db8abf0b6e1bdc0458e770aa61f2c0d3803f096a23a448f8cda807f05b40c18037028206c40d980c9024a376438a86770bbe06dc55f85b7011639dc18f85530f9619fc5f9803f108a06c40db8abf034e2fec25d82b0807f06c45f881b7157e154c3e5804102562ef201bc0c9024a37640c1816d1cee06dc0d98aa502de010c01f8037171a06142d985b10ae22e3c9ad87d7172106160b68183036206cc5a881b7154a39dc06481251bb21c5433b839d0bc21bdc045831f0aa61f2c0d381850512247c49088e9113612d425d8b8f172e1a9435092988513154c66d4185836606dc552818302da39dc0b78043171a01045b3828d0cd22e5a0b7c1b10366060c06481251bb21c5433b816d16a217840db8aa50dee022c73b831f0aa61f2c33f81a702de0a245cb818507760a145b686a50d462e3c54f8442830b06cc0d38e77036e2a940d88b510bc20a245cb839d030a12d41b28915171d0a2614684bb030905be0c180c9024a37640b685710ada0f9c75c4125836e06cc0b68183024a05045528e7701920f6431582890b6a16cc2d8856d08862e3c5c887a90d2e05bc020844d16cd05be064818302da04940a081b3036e2a940b78b970cfe0efc044808f07ea2de2226c1b3171e26440db8aa5008600fc01b8b8d26b618a41fe86f11d090efe0db81b3154a12ec14680cb10324ffa144c1b7036605b40c1812502822a940b78b970bc2022c73b85530f96032433f81a711e105be0d9816d030604940a085e1011639dc2a987cb0192069c226816f16ce0efc30c92bd036e06cc5528e77063e154c099804305110efe0b68183024a05040d9816f16ce06dc55284b9051319a45c6416f8192060c0b68141089a06dc0d98aa50bc2022c73b831f0aa61f2c31181b1034e0f441df84b5171e1a8422182890eaa1d5c0b74289828206cc0db8aa5034e39dc2f0844d077e12d45c786a108861a9494c8041051219fc1b2879502fe24d44148130889b06cc2da85b308861a845c743bf80820a240c2c1850c321adc0654365836e06cc552867f034e183425a8b8f0d4a1a8494c8443113624e43ca4125830603240db81b103662afc5a8812506ca12d425d8bf3108a2fea092c1b1024a2ef40db8abf011605b40c180c90c460f441df84b509762fcc5fd87c30d261a8446743bf9cee06c40db8abf008206cc5a885b7135e0c7c2a987cb0cfe069c1ec862b0f2224e430c857911de110c3d48767246104960b681b103662d442db81b7157e022c0c18e77063e154c3e580c90cfe069c09286770bbe0ce40958bf086cb060c0b681b1036619dc1b285df16a216dc0458e770aa61f2c064867f034e0f6431588e9126e23bc486844286cb0f6431587550f52394a095c1b1036e2afc0d3866902550ce602184b905631e4430c4125836226bc09280c8825723c45fd41258c460f44398408b830605b40458143036a06c40a081b7157e2ff44d780c9036601cc03a8bd117e61aac34d8d3d08861c9439487270dd6182c73181251bad022e0b68183019219fc0db81b30672022c1588e77154a04ac1b284bb09722e5c3328b8c86cb06dc0d98aa516ce01041448365019504ae0db81b3154a2d9c020831b03622d4433f817d077e2e5c943890b260e04aa1dfc1b7036a19940318d51076f14f42094365836e06cc5528b6700820a2418d8815103220a448586d7172e19945c6855102650ac60b68183036e06c40d981b5028a2a745818365168e0c6c144804105622d7c332806316a635ac2a884b9076e218410583bf019620544148132877f07840d881b307c60f44044826504ea2d2a1dbc1b3036e06c454e84b9036a2c0c2a883be856306c40da81b3030605b40a28b03036e2a7402080c90cfe4a1c480890b12760ac41db86770eba20ea158d307063604ca045c18302da0ce4064867f056219ac22681b70362069c0d98e77154a2d445cb8b8d0bc21f3414684bb250e1544021890b1032223447480cb0842) (ReplayFast.packedGroup 6 0x230475a88c6a3031444390517d802e30328bdc51710763c62895c6e320e71d2c39b502d8cb642e2811c86d10dd3f463a581df05e31c7c178871a9daf10ac370487d8cfa4852243c487280e083c43e81fb03ba0a3c1d38cfb01893b3e01593869d970d148294ec9893e0942645d3950422077464581da9d87053408282ac809333ec0244ec1a35e21b49344ebf805200c47914ebd87560c22651c73b0e6e328c20a4ebb8ba2122275cc48f08753ade45c843c9d6b462443d92689d6332bc7d14ead8f163ab2308c67d0c213ab615e8720895f12bc64a4ea7a30600c48f04ea3805e30325eac02f17a93a7e1d78c669d370d0c2be92d70a2e105424589332616477a74bc3430fd6460c74b43e1858a0f846664d57836a18ac1ec81b307be18c428a8d569d2f1fac43d8233055a095413182e503fa3e0a749d1e110dd1b461a186d09d1f0ccc1564e8b8c924262743c7c30e7d39f632d90229cef0bb498e4e758cb6421a738c65b218139b61a18e6b85da4e12731c65b214922ae3a388ab083d397e7258be29cb709041174e5390ae21ec5664d1d83fe347267ec26319f9393e7ce864f1f4135ae3238d6a9c9711942c94e4184c608ca71ac65b224538c6251849b01c5387e29b84a30829383620b930298d710f4635814c97df2fbc1564b9197220fea6dcc57d1b7138062be87e91b73231c45c9305123536763f48ccc96872d0c2bb4d998b42116a6b5c6491fa1352e0da83d903660f7c6ab4d3b84822f8269bc65b21e534ce32d90729a63437c32d91309a5300a476e4bd58fca2f5268dcb9b07f5346623283f2953f119454f4d138482343e0168d0584c64ef2678c65b20b919d633a883a99df4354676c65b223533a60a681090559339e41a814c953f2a7c98188b1082e4d8266fd303005210bc7954cdd885e4c0a448ca9f260622c420b889099b720fc454841e99b30e9c1364cd782fa494238ac71507f51c5e2b88716999b231c4538b869997196c81f4cc79a7e1c5638a84d8998700b4660c7e510da32d61228bb2996309045d94cad80322d4a655c6492209329e01687e8994b1cec651c3ab18cd32662168c978a4e104a38bccaf093e1c5a640c57d233d31f62328c2298f30e8c0d04c6f8c9243ca631c64922c12f463258bd098bf090443bc343176621dc8d94c5d8ada1e2261ec647187931461a28232983b193460e4c4f8c9a19248204c458c8e3112625c34327b530f63268c3c988b19248804c3d8c92432261cc6470c9a42da608c647182130be3238649205930b6323864922b9308e2be9211184313bc62f4c1d8c9242ea60cc6470c9244aa60bc015047e462a60ac41700c1304e3238649210530463249168981f116c22f8086981b11c49964c0986862f5a603c29d0671300602d8c2900c12ffe0be8bbc97fb15a422d4bfba36e0aaa0e3d1b5038d2fbe0a6883710f12fae28a80f497d3168422e4be58f162d8a05fc0bf00bd1b46368823297c7090442a886d17c34a6c8d34bd790da08c25eac86d26550f861a183e097a319243239148978341b41a19114977b0d1c6fb4bb991b2209a5dac78d27752ece1a18230975f13bc9964bad868608640fd93d303f12eae6558d3e97530af40e542c389de0b0a5d1c05d00b6105c0ff8cc6973f0c1c0fd4b9d90f624b235bc57d0d6d2e6e6dc88a097330a4c0624b9580622e525cbc261045d2e5613093bc97270eb40d04b91a75222825c7c5f127ed2e3642a8593914a46842c98d888ceb094410c81f903f61cbc33a4b89914a47345c3d39b07f12e1628b883a970311949c34b7f88ba11642f785c50b4d2de67d084ef1f352dd61be824a96e30b8c1bf80f296df05ac0a54b6d86ea0b8a5b4c32901e52d9e3c6876296c70734473c68f11ce21425aec30125612d6e1a1887b0fd2042c1564b59a7060aaa5a9c34304824764172924696a30d0c3d94b41886a017a330c63b03f607f410a866104e62cfe1d78738967b0e7c0624b2f843207ea57ec39f15f9148631d8521160332f427147d388ba379c3e94afd874207f2578c1b515e12be67d682c51fa52bc60d980f08ceb1034578840d26ae19d257ac29304e507de17281f695e70ebc3e14af1852a19d23d2c5c70f491ebe3d7873895cb15f498184d9082e32da566c2c5123d2a962be8343239d2a7e2be843c924321e448fc91f03950b0e162801909ae0b0c45f91b5233607343438d3e923f07fc9ee82a8922f197c39d491585fe0ada488c8fb1f4124367c884ef1f1523ee32d8fd2919f233c7c148f1858a3eb2477c42d0a52104a467c65b1f1d23162e185cb08b522de3f488c7123522b62458250910f166c2d587d508b921862e180e2908b46d443991b28f231e44154483b885e104a417c57d235920661628cac8faf230c65f47d186864e0c8d947b38482387c718479185ca1cea3bec34323651d9e1a18f728e9321e42b488a508b6117c69f47318b4e00da394c2c50e4f0d1c2bf91ce8e4b0a54136471d81e2487c07c47158ad21c5238bcc7908b91c5622f845a8e0b117c20b935a8d6f230c26c469f835a2bca34ec1ad1cbd1a6e3e389108d331f344784697835e1c7234ac1a918b91a4e0d6882e8cef06bc66e46638cae30b231bc3610e09108e2118c2e838b1f2c0e246338dce4d92064c281019118a600a8e408c330c8c674461583723662306c00f2621)))) (q (q (ReplayFast.packedGroup 6 0x127c5bf91c8890f004c78e410b87ea1934085848718c61ca485c44878c8e19243268639177a0784983848709de238a243ccbf090e231c7c78d3b1f9d2ef666b84ef1d61042e1fa86470c92193432d8bbd17fe19d408584ef185a307400c923d17c5042e0858d6497ff31bc3949090977b0d1c2bf86470c92193431c813d01f60a8c5ff8675260e32641ed9287242601ac7628ec702fa2ef40a68b1f1066040c43a82ac9d8f13bc268890d00324d22762c10b26092ffe98383470cb615fc2688ec5263a2de428b8bfe9d8b0d1c2bf84871afa24443c68f9c87eb0fd47629163002e3b1c88381bb233e333427484ef22ee1b8c57f871f0cf60af4170917316a2433a8cfcca70fd23f54014849f04a23d62763c0171cd93b161fa919f03c20d1c2bf929109d213bc5ce88e3868e15fc7638ec523a621b443c892b11c6306c11982ab055a1d9413d836907360ba4991519fa33e43c417692f50a2e20ec7a4801323c9467e1a3857f19ae13a42778b9d1d630d1c882803105da4814963825f0a2e47247e94cd7868e15fc65f88c710f60ab417684871f3e127c12892df1e51121e1a3857f19ad0fd624384e909de0fd475881bb233e3aac8b286e30e962bfc38f92db07b64bbc1c08305018a08540fc82950e0d467e0dd80fb19320f6c40886e315fe1c7c96d867b07020d9498c91bb0f56320c21785d12426115c00280f290230d0c8cf8fd7005a05f41318233102221b4245925304a23d6a8cfc067093e4c1c99c8b8304a219ec00690d1247a2f8c8ba4eb19d6204f42688ebd0dc61c7c96d8381233e4adc01692e500320b849a352e58fc646bc97252b78cb63e8a8cfc067093e15c48e48e1f082232645bf842b0cf6467c0714ebd8cb644221fac48709de13a42bf83470cb60fd45ce90f3002e33a47a58cfd84a210bc10c801b256d2e76371871f25b60af43c582ab173a1d8a1fac4ef1d7a359428b91c9107610542458d1d19fa003400c801307ea3c6a67eccfd26930d1c2bf8ce91dd54ce60dd93009d7b0d1c32d857f09d203ec1518d650a2e4c74371874b0e3e1cec39b83211d794c76277883b25be3caa758c65b21e9121e758931d0a2e042c99c800d0032004c41d84871e39042e1a38cbf118e21ec156810b25894c7698e8eb0a68f196c84d531d8a2e196c98e883b1e5a004c99ccb5b19994c762bf8347197e23048c489270eca1b1c6804eb1a60a3ac298ac49f08214c1e0338716a60b4a3426b4eb18cb64c54983864100123ac46b290f49d63196c09e84d1260a2eac758845f08b611642f885a7118a171c96d531589ae231c43d88c1231200849345311868e3b0a983c65b260e43d4848857f068e1c9c3948d7d057a43cc3c58d238dc6348a983c65b260a32e420b9307262a4c4498cd1b708214c5639482c322054c4632d8d6522114c1e33d8e111d614c1632d8d6521353ac626b88c700322eac653845f195e1ca47584caf995e3e82922c7992489366615e918a9973006465c4d738cfa36625f4c67d17d1223e15e888e890f121c6b98c8aa5f31f945f1525fa31246bc92f52f1860a09ac0fe410d835206b4086475f8f8e1f243af52ef8c7e07f439c873b0bf22bca976c67325d30a7c37052e5868639b41559109057a4652971c67b1849474e8e6883723a646b296fc01319d14b6e37192d78e961c62756d1af12520aac7568762a5ab19ec37052c799ea231c962c0170fd14b063cc86aca57f0b5c0ef52bd89de391a95bc1f918fe017a90ec29d01b147be33d921c9a3b1b8c8f748bf9a3a22fa95ad2d51a014ace01687e4a55f097c7e452a1868a00b494dc26323c54a663729230a52332fc946d1cd0da1394e00c84ef1ca63332945c77f0f0e0e941a952878fb2067c24e8414a50b00bc3f4527d8b4a00da93ac21103b549761a28e6aa4a7004c97852519ce2424a927c17d029949362339386a49321ec761524388b600dc23d80e2a47f21ec666523d906e47343f291d300523d6a91bc031005a3e72735c0311cd539b60188e6ca44f4cf4368c87910da1b428f2d1631e920d1c2bf8ce980524e343f192a9106646bc6744e47a3ca391a90fc4ef1999487624b849d01c611ec2c6845aa433119c1f952158fd24aa445c9304a423118444c520b88ce08fc64a4b8789de2e1a447c63f237e1c7c28b888ea4030d149c251fd8d961d928fac57b068a477a8f8c78b0d691ca62778728a3df1d2c65151ed8cb642228adc65b22b538360f682ac9843383461042f187fe1d2c1784e93805e0d1474951eb8fd636e265bc0271e5930862778cb718411cc61e8862b07b20d5c39851e98af636a28f3c57d21e947962bd848b26a9476e24f8620a2c317e43e14d3b8fd6215c69d4d379a6e45828eac65b22a946ee8dd8c24a3a715fc1a48cf5020e05328e8c65b21d9472624f8414a38f090495951c38c7e470a673c02d02fa339c3f151c3a3761c7c3a5871907021eac8cfcc83233d46fe31f874b24de1da438d51bb8c7e46dc3a5840d194b329439b4be5857a2f928dbc74b0e2619cc14f9356a35b005c3f251ab89da13ac44c4d65869215fc67a8d65118246243638232a33f174422b43f599160fd49ca519d8c4e187c26285a708ad3b063f187e51d81121e5178486a32f1b8c84c51958dc61c7a8c9d209031e46463ee89468e3f1d2c38f5185891618828c1ccbf1d6b) (q (ReplayFast.packedGroup 6 0x196c467903f04be3a4c90290cf0666168403486eb18ba05a238fc33302d104460888693840a0bb401492531cd6215442d930d045207ca28cc65b1dd112c63ed857910b2097c0f981c117a9045619482e28223042c088800900d2019c08a90331ee608fc687904e822b042c6658579057a39ac21b810b057e0b1432d8345022a145c8439089184a096632491be822b00c43f188210fd2231c176810b25524c9426b811509da13ac2f08585177204ca088c10b0962044412c8f8320663c340168ca704a220ec84b87db0fbe231c245851704c647148c484db0466027c2b482eb866605ec0b442598222196c8bd88e2822312c408882590a2e08fc41d8edf1a1e3ca212cc111001618f412c823f25720b0415f82bd0c82042c268872909da13ac175802d0fbe4aa4349932485d713a428c8b7884b3042c26887290e3e0bac174823f005a305c3ef800305820a944029189236a08ac71c862904c6096472c88928e3f3dcc6c38b791dbe20e4128871f10751ca60858ccd19722eac3f48ca7082e11c47b98d870822104c91b871f8a4e47ba28cc6430c7a1c7a088c2ed0062044428b85190826105c60b8e6b0fd21f6c001865b26b60afc160833b199a20748da846d021a18a410091ab107635b2088c00b0c820bb4018810b022213b4275823f182e1f7c9549325057e0b04349c8050ad21fb460744b1921a002a088c72919722eac411887b0962044415483170d252436320930691c700c417685790fd24c9415e88c70252135c27480f6917f097c90248b78dca19e43278dfa911f0a5c1c2824e90ef0ddc1a9482f8f321dfa3d7c0211c6d1e4684a864f21311df621786728ee30af411a876f86860aac43a918917651d863268c8a8e9306ec33e934e8e2f4634986433d858a15e2161c4ef247e2062085c2c31d36042a19ac0291c010b0e00b82c3021603ec19a8649067a326457284e925b61e643cd8a9f005200c491b8e511e4e38c4128433d8e96192437582a3116e1adc28b84e924de1cec38f87bf06420c2219ac10b184215f419a88b70a2e20ec19e834319d119860dc9230867b39b479543358062337a161c10b1d36042c00b83350afa308419e86490dc60b0c274871f0cc20af42bc82e121350cf63b08e6d22110cd62be8019067a0cd432486e30e960b0c274871f0cc20af42bc87491e5a00a49298717116d1d2641d842f0a2e19cc45f891a8587192416186b7006200a466e8f2c867b0064610433580321d2427684eb0ec23b54768910900620bb47358579116e1f9419e8335057e145c28c885510b620ec7ad8205261a07cc13d9211105d1d862be83471cd633a466e8f2a8e9315f426c86b71182231c018883310f64c4488446618c92198238bc51710f21e42330c347173915e60188e768217042c37586610ec21c5c0dd92310af2193433a8c1d1e2613bc00980291b3915e600b871703761bac6fd92310ec21d2441c85791e260d0c01492530fd221e4463888f055515e63a59395042215e4383842b27dd1d261a193d5217642dc27787ae8e2f1d8438b864d1872307484884ef006245f238bc7610e2e0034009876f0cb61d2427484ef1a6e4b6c3cc88391e911dbe37590911e4606e491893d68e930d0c176865b055a21e48e684d70a2e20ec7a447178ec21bac3b787170e923334274871f1cda0b84848476f89de333443d83431cda1fa415590911d7e0af4110801d03b91d8637580190ec206ec9188e530ede19243be476f8ec2394c1ed8c990dd606ec91880191bf61df43a5883910ee13a496d87690ede1e743cd87710e6e1ce401b8537060a038c06286df08561c4a43bc019199a2d4c3f480291e8d20e6128842f236d1df65a9915c8ec300643b086490e2e0f8627783e0817f006c05f476180321bac3b08ccd09d213bc38b871f25b60af43cc8e6d16a243ba3b0c01910f61d243be87168e93329c43d8c99068639b43f482ab1c923e6475f82bd04a21c7c2888e308e2f39b4879466189a219f438b864d0c921d24983866105ca21dc00b88390ec2333243bc343047e491a3b0c87b26fd1d2638b87490ec120e6277890d198630f2408c8c7114e1c523b0c6490c9a19f4983881109de21da3a4c0190e2e191c324867d260e1d843a48ccc8ec3329c3f48031246e317c7d0474989de39b47d091011a2632aa38bc67d0dd648e46fd81b90e2e1d243b088e309d24b6c3cc80171cda3e0c66190948ec319f491c871700121bac6fd80190ec213a438f92db057a1e641a18b51055648dc9c147618cfa333441c887b06861d843f4845f17fa3b0a3a4c1b90e92204427788e38cfa1c5c0dc8877802e33347368e97212d204684c865b21991d2609e80fb0cfa1c5c943800909a200643a484ef04e239b48828b7902fa098c4d44749803219f4666874910211c5e00487169023329c33e8e6d0ec2117c65747af88e21d861fd8b3116b6229a3a4c343058a473c3a491b28e53231c4538cc68e4f08fc43b465f85c20fd611087fe85871d2c37183470afe32fc39388c1118e0af4493887b1a460ab43c582e50f5e1d82085c3f50c9a1924323810b0586433c8bb8c5f22e50b0e08583f50c8e1924326872922ca42f48af82c30a2e197a394c6490c9a18e439488110cbe13bc28b93048cbf18ec209865f19451ca609e84d11d7a4d1c00c8729256e00b43e8472980ce) (ReplayFast.packedGroup 6 0x1324240450d80362d1414c86a9021e09220abc2990491043628683ed10390006000810d0f0605260d4801b01be470c46b83830532014c5a282490ca60772086c001035a06a408680df02ad04360008be70f060c940a4801b02f204d407088d7019e0154419810d2672002c0de83cb061105263c180010b9e174c0bb8149106708d40d4804b00a601540eb8405103e20cc46583ed1366002a465c9b7001520ce4d8800a8f0700040d481ad02af25ac41e400197ce06b40d381af035200040ab8a8b019a028c58e8229163e0de459e919e87df2fc41148bda82af06a40008be707de028c19280cd01ca001403380cf00aa04342868053046a04d406f80e103ae101440183cb0756055c0bc85d50f06207440f83ed177e1bb49b4481f847e386a40ecbf504522f7a401d271235514365ee822917e50fbe0008009035e06a40a48379070e0dfc5658245035206bc55f822915722aec1e083bd026a03844848ac5156a1bfc28281c1038724d491d82cc8293184c30783c1077a06bc0d4817901be03842e985d515762b145618acb0d0e1bfc28289352476232c16684f903820fb455a8059158100060d681af035200045458ab7070649ac286400197ce019c00281ad034e06a406680a500020e0c93593f10492055c0bc86190ca6175407280c507561e0c0878b2516462c9c5948b1f0eb6300a087c05301be0772000cbe7014a033c0338005035a06a458d805300aa0004086c5d30902038409d4001835206b458d8be700ce00141728bcb103a000409a8802800306a45e48bbb179a06ac087800107de070c086881f1066052421c8e211cfe2f1632c81da903b37cc233846b1bde23246fe48039b82119c2358dbd119237220e1c1a9035a2c6c0e180df1789043e71c81ad0352200c40e810f0a2e103a5f3c1a905ca3aa46648e170096014c02a813501be03840eb91bf17922f3c8e9840517960fb46c78dbd1c3600545f351d3899249941eb80d6a37f08fc0d581af0352376c6bf8db1005a46fc08651c3934e002a8ddc9af0015385e0d781a919922adc754832505ca006c09a80df01c2385c9448ab904522afc1bc80e502f246ec2e98ac29c2f06a40d78abb156e06b40d58ab503ae07046ed8d7f1b6200b45f38e17237f207c906883324c202628ddc1af03522b1422f805904262b042028e4387da363c12f8e4299933aa40d781a9046a0e0c9358cc90a1b143456148d7835e06a44a6800a8a1b183c1e083bd035e06a4286817901be038456385d515762b1456586ff11ae2afc1cf835906a61d5415192a50f25235e37f86130c1e0f041de8609035e1d6c3c9892f126a235c91d88cb059613e41a183ed126223fa754c1ad035e06a45458ea919930e0c664862702f13aa60d781a9035a2a2c58d91bb163e08a47548b1ca3770e7c1bc8353055e467a8d8c2291639467e9fc801b01ed3aa61499380980710e47544745a59a1d125f3c02d198d2efe5f38bc9177e467c60151ab83f20c2266bc4cf19ad467e0e08e6c8cc71ba416b8662a33b00bc3f24ed58706031414b8ed4a2f70a5c9f8517385320a740eb515f82a20de49144ed58532016a663d321021913f627e8cc69da306b40d581af03522c0c0258a9c9d8f0c9497f4ec58732063259ec32116790b3e17a82cf056d3af60078bd49d6303c407b85cf02f10b4e17f82d29d2f1ba415c4e779cee3a5c2be857f22793a5e8a28581226939de83690650af6418a736ce6d208640ec2bd90389cdb49542c0857f216932260128c889cb343bc23890e09c03441c827858121e135ce6b990fd209616048764d739ae615fc2bd90489ae7479c8294d6d8dea1392655c8c5195535962e284410b5134ee81e878d208134de20082bb0de6060a691c6ef057533ae2ea817899d30c549104cdf82fa3fa266bc2a101ad198e33182b8998f1b9c2724cc3874e0a540624caf8d621ab41c285cd0f5132ae2aa87d29917170c2aa85ef01c52ffe5ff840898df131c3364c69898219b2631ca5d0c2a1a0c52c4c5f800e03da62ec467087930e63398c218cda0a7c9394c1d80d60d541d18162981f17e43c44bff881631042724bfd89de32e25f4c5f709492ef631e8327065619ca5dcc38105c52eae20484070aaa31a25cec42b275619b25bcc25f04c643e25adca0713ba1a0c5054b518376002a598c57f19cd2bfe90691b095c719245714811847e2f52394c01702211a4e277881085e30b8497542c3893e1fb2088c11109de00c46ce4111858619ec33e863f0c72044432d85791cd60af41a282f122ed076612f8bd503e608d40ff81d8858700c4161856f89de3672161c11103720bb40188aff04be2f542bc87e5046a0af442d81f303fe15ba088c111058619f432d925d219d0b0e088810b260e0784394411182222cc425882c30d2619ec33e86390cb600145a891c9093e145c20884171972006c27491c31ead2d4600d8ee8966312c4003833d15ff196c9838afe89630bb401884b095ff30947e9411183c2044234ec3950d391a6e2f2869a9073192441c4ae5897e467254fc06923dd1a660d786988d2f1f3434b4931802e33aa34ac7c70d29246e0dd8afe910f19f4443490d8c92348a471c64925b5032625680c89127007c498482380d235ca3f6c06917d1044608887ed0c8219f4980865b119e3a4c86747eda60e042c394c2ed01f6))) (q (ReplayFast.packedGroup 6 0x4ac76886130782499c0ad8b5702aa2d94396814e82b706ac0d48987035e2a74052800a82ab00040d581a9169604ac0448617077218243659209128622f424a414f8e8e2d82095c04f0002185c1e281ab035e06a401a812b153a38f40298cd7168e2d7c0a78b5706720a645a4815510ba241412286d682ab0f141e0823f0419053e0d781a903562a7430b8613029e2d941d583c701922bd45a5414f8c2e0f141dc86090d7e1b54480893b2411052636a94090f7104ae0278117075206945d380eb8bfe1052027c00101d606ac0d681a916062e9c0d78a89009e2c1c14c8596809f06b40d5800112d206a458180eb009e002c0d78a890256015c2668b0519ae035c58b83d705262c241148b0d2502056c91486010bfe0abc58c8b13161645cc35f81c11c6504ae0d681ab000225a40d48b0301d6013c00581af1512018414e9289161208a458692810c3e035a027c1ab035a06bc54486170c2600d400e804d009e335c5828b0f02562c1c0a486470ce104ae66b8b17049a19fc1e384b681d706ac0d68001035e2a240d48b03014225a441e400180020ea4075837f034e0c840628209019a083c0a7881d053204ac0aa83bc841f068c30d81788413006c0aa800106fe06b40d7812b0752069c19080c509f23b54107412b855e457a075c155000206b40d78209025606ec07583790426186410980eb06f20fba109c0eb06f20f5c104812b0376055400083a9035a06bc1099289041e035c026861f059a053c0d1421382aa3004002883c81d70824095815500020ea40d681a7084213840a78213043603ac062421b87520f7419182f70435084e0aa84e100021084104812b0752069c0c8821306460b2c05387f4859713840a784210779084e062821304d2200a095c15500020ea4165850d0d521084270819102551aa6286820902aa00040d681af06f20fbc4a48619841e02b441e43ef841205541f780008a1b08240aa8001035a06bc5d3850d07ae0de466c820f0b2f30a419c840e8a1b0004165820902aa0ea40d681a708421384062814f01d7006c04c80eb052613e6148805a859708240aa800105ca0f741ea83230596006c60042cb89c210840c882ca89c3006c758442182a2467a165c2cb07df029c05083bd835a006c166c09901d703ac00542cb835a06bc5498a8d151e016c0e0800d003a384c6d88031198d086e0d2861f0036035c02d420f95222a3c1148a948413055400083a9034e0e0c104801b1da908261ee8249003a18620ebc01b16a105560008155029e0ea41928117021e20f20aac00107520c9408b810f033a006c0aa80ad0015055600083a9064a045c0d0861b01be05e41bc812b0432200a0a4c245047e38b2095d2710611043e0de81bb061103ae4b7822912e102664ba800a800306bc0d481ad01322a2c00080eb003a043c58d82990256305459093a3185104ae11080ea821f03ac00e81a9035a02644b5800102564a5458f810f236104ae11a80eb003a18640d781a9035a0264545896b0002069c0eb837f103a2c741149295163d03ae000817301d5043e087928881d7000404c81a9035a006c4b59295000202640d481ad01d6043458d801b035e2a2c4b581a7163e08a458e881d064630545908c29021f4a4c956410d87060922075c1af035206b404c8a8b05320a4c58d8b1d04522c7c00d8001035206b404c896b2529026600081a7064a006c0b9813501be0264029881d01d60f3c40191ab02aa4892075c001013205cc08781570292069c192881d00aa038406f813902ea006c0d480e507de04344198169099203ac089c0bd01ad043e02980df0036043c0eb86531689026608980e101be04d400d86130c1e0f141e083bd035e06a4172803515762b1456586ff025606fc16688811106217c46684f901322ad497582091ba200c400b8cc681330ef430780df035206bc55d81131596038456286ff078204ac0df82cd247624d43cb867f129a000400d821b252a4fc404c8ab68257037c0d481af1576044c56580e1158a1bfc4a68135000205cc00d812b252a026455b813b852e0922095c60f07820ef40d781a9156a04ac55b82450382070c3cb412b864a183c1e083bd049209341e7828f0cfe1e5c49a923b05960a8c8d5411381be04d4000817302ea006c19281af035204ac4a68113156e04ec02c8421252a382412483cf100504ee0d781a90256044c55b80e1158a253406f8135000205cc0ba801b0c2e184c01a8ac102764a5c2108297041e235c94a93f100ca24243558ab91c862b0a210d2eb03ba1aa43d6413b8492093414d82970cfe1aac5648ab5096e2b0c48583ed111a1082089c1af035204ac4a6800100364a5404cc235035e03840d48ac501be2aec4a681350002006c0d682e5157e08a455c8909156a075c0e08db111ae4a4c0328ac71afe00b404c880f1042044c28b84d309c2389a095c0e101be00040b9817500360c940d381a900a6015428681d7029220740958155021a0fba095c1a7064a207402a8053027204d400d88330992038c0958169073e48948d5412b8b3204ac2cb85b70f0504360d4815500d204ec40f8783021920761d38b9882773754264813a8293015402980e102ea185c30983c5078206a401a814900d2019466b8bbb17922f3c5e9881d084222bc44688631216082c32d9178903b0fac1f68bcb0f07) (q (ReplayFast.packedGroup 6 0x2240588a95116222e48cd858507f636fc4a487e88b0b188c31a8584952b35a46e180b10c4618d42c2843a877b142415e8d691b66005454a8aa900d208fc1de8dc2952b35a46d980150dee14241ec8aaf12120af431881b7036218ac1f18daf152a073442a8851100e46240408085156636fc28a84671b86092460d8ab71bae05042cd8ad8956725243f24aaf8a120af46b48aa71b6620b400d8d511557009c60b4aa9802a06c40d98161066608fc7124aa7836606d401080f2921335a40608d51003620b428484e91ad203046a8801b057a06dc0da88931b7e016c02e801703fe105c0e8890907f12a566b4823f1b652a3600a918a9213229c6b48b7309ea1fa22cec1b103661672284c50900422bc2284c909151a2a546b48dbf08e2372c33d845f0dee18c40d983d90c5606d407a85150a122bc400285ab0f522a8632386b4952b35a46df84671b852a366b48a8d1aea2ec44848dbf002e2bc41fd801b114e4ca46a84a8d976224246b48dbf036e06c45788005016e122c5468467152715c46e14a8d802e35a41fd88a1116615c421d8dc2923b06c40d9891c929335a40db81b5004e23f248ec06502c116762ce891580d2058a485c1bd255524260118af0920b35a4994890196e613d247ec8931aa12366375873a91af35a46f88d9119ce36fa466c01b00b91fbe27487ee919724647144783836206cc3c14585894a1612464c01f169922be2528596913f06dc0d88c7b17ee023c577488d801e1fa235dc1b703621aea2cbc1b7036206cc2cb8d07111a30ac0398b7a911b023c0498c04910715a421e843f0916165a440c01903951c8e2ce85a10f71022e315863507d6120473480b10ad206c40d981610e460ccc3b9808b2416371c70c8c731cdd1aa61ec83d10b3600dc1a9885d0d5121c603286a890c7193493a485f85c62bc242ec3d907a201a41a9408b87b20f440454831836606d42818830906711e44644821a36600449c14817836606d415e8817239d207e3988c9f09f1203e95487e50ad221e474780369007109c92547f58c6218ac28a81b3036a03cc0108d568f731cc40d881b307b20f4430c83550f5701a40b047318c461cc236ac427076d18260028623036206cc315803702c216922cbc1b70362165c30486d500fe2adc04b8ace8dab06dc0d881b31542025c54e4609836206cc03b809100ea2d222cbc58500ea1b522c2c1b703662b5c03f8aa8824b1bac33040b1824a165c29884150b0a1eac28486230c6a12949ca80b10c121c8a2cbc5090b0a1eac2cb86188f571bb437586188f4f188c0d881b30c56185c2d1878380ca058a19cc3391b851dde1a8859f006d1dd66968d868e47185c35486188dab06c40d98b7d011e2d5a092c3d907c6093c09286170a121b5427c86d78de2198236ac509024a1b5430bc62307b218ac1e88722824b04942c2c9190a1104962c2862307be06dc0d8863507a2185c04481251cae39cc252825f0c420c246e682ed0d7731d456f809117b1185e2c286168c33188c1ec862b07a20d542d180368c2f06dc0d883e307a209bc6d0861380ca02d227cc62307b218ac1e884f88b0b185c2c2861900ca184a354c1b103660f641e887fd113d185e35483e307a2142431183d90c560d4c01b85a90b4a1bc430b46a98a12188c1ec862b07c60f4435486bb00ca093c36b86f50d6619e4391c3590b5200da36bc5090d521aec03283e307a20f6412786230c56169401b83590dab1bcc33046bb8b0a184a354c5850c330f8c1e8826f036e06c405a86138cb6361a2c2c5091232188c31a8089094a18841ef83d90c560f4418486130f860d542c2873f006e14c42d146178cc2093a309c6eb0c11183e3bb8775006d1826284859783720f641f19231049d161631183d90c560f441aa80370b46137c20a450d844e19c21dec1cd10aa21448d09189077a10fa284c3e307b2092227ec21900b513e61a9927c89eb00bc0168db4896f00ac38b4421857a2bc2159c631036618ac0da86e905661bd45f5441f80420b8457843ef90fa0d4a1e3cd2f26b50f1631881b30c5606d457880f305c214521e0ce4d1d663a9c6e243bd84620ee62b48333006d0ce66e6870b1ae90bde0db81b517450b368e691a11a4d0b2e284850f01c50a660de91fa84cf1bbc15b421b8dd24e9a109c64b0ce5083e2338b90841b0bfc105c1fb052207f2104c7a7190613f43d5415b86f60d620aac55b0ac2138a0a7c6ef122904ae14e80da815b0d241a290348147193447e40a18aaa173407140518752048c0cf404f82460682025c4390b66225446c85848003013c192812b01460ea408b810f00960004028800b015a02bc35d84148003006c05183a9009e0c9408b810f025606bc00081ab0096022430b86130c1e0ee4304800b00be02b4057806500ce053c55086bb155206841308aad0c36187c2fa8601155e2acc904893f1286498c45e849308722a9c93d848115560fac26984f48097012c050800a829f0ea404483c5077218240d581af015a02bc03280a115420684554860115661b2c133887112864822051c12b000206ac0d781a9153a3b444c3814f0146002a0a7c14f128200040d581a91696013c0d78a9d00a62d1c71e86170c260f141e083b90c1200d40aa891d0e8e2d8420f88af10c6082c13092090e5a2d920aac723083d053e0d481ab0002) (ReplayFast.packedGroup 6 0x13a45c841cf8f720f641e88355006e15a402381cf0e4621c405883c707e23994734841f1b150fc60588047006e15a41f88e951d5636ac20fc467194e3ada1f8c1b703660d141f88d911b2a119c61d870915d50fc61a28047006e15a40d3802d0fca21b443c892b046208cc93682ab0eca08e4121825504c61a6c298889e878f005c00a83ff1c390b5e985926c84eb4cf45eb4265808e00dc2b481b51836491c436886b106e46bc0a68ec301fe04243f28b3516720fc426e8b36839f185c1ec83d106aa00dc2b48047039e399473d82099bd2005c1a48ce70ae2362a0e7c0470c2e1b9c1ec815f039e37c400b8e6b1bc60994104864f0cf637ea132c3d907c60f1c1328dff0c9e19ec35a41cf82be185c01b8569008e0b5c13a8e95083e01e40e787630cf647c203cc92b125a20dc3f5887b029608c476180790fc9107e1ec83e3078f107c12442758c2e057c16b83d907c609d433d83c71b5a09221e3c15f006e15a402381b703661ad43c582ef078e08fc69c43c79b5a38ea177c763125624b441b9249235909d601b8569002e0f641f1824f04ca09d216bc0370ad20f641f1864f049e073c132801704eb011c67385711b35099623882451875073e02381b1036a3a241229247178e03fc595415f86860d14707406f8a26102a023cd6900de374c13a8655039e370c023845f016211ac6e5924502be08fc6d98cf716660b5c280861882bf35a40378dd3008e117c13a8655039e02c46e1846b1b9649146eb86230c56057c002840b0a0237142d1857b05dd057e0e78d6900de374c023845f04ea19540588dc3036611ac6e592450c2e375c1328d7503620f8c1e8815f02c621b48d0833984e6220a13acd69039e370c02384671b7d09960e78d6900de374c32a8dc3008e117c0db81b1016211ac6e592450c2e1e9c03285010c66100c20680b6839f35a40e7806f1ba6144c6b4806f1ba61954023845f183d076e0de887c839f35a40378dd3039e1ba437386e50f71073e6b481cf001209920e7cd6900de374c0238dbf08e2372c327867b036e06c41f183d1039e35d40ed8d710c8909960378dd3008e36fc2388dcb0c9e2bea0e7c089008e35a46df84711b9619ec0378dd30c9e06dc0d983e307a237340ed8dfb039e36d413a8265131a01d44a941db9ad201bc3718dd2839f35a40378dd3008e36fc2388ca11b95057e6b481b1036608c460d833302c236ba077c86d11ee1ccc35e868c808f011c0af83d91ad203bc6e1867b07c6093c1e8806708a2112c6ba82730b2d057e6b480ef1b86011c33d8dcb048a0f641f1824f0cfa37341e886230f8618d496a81b10366057c223803702c60d620afcc4d0d72314a023cd691b9a35a40af8d7504c635a40af8d7500de374c0e7864f0672073c6b4815f1aea03bc6e181b707c60f440da804708f2224c6a880c104e62b82023cd690a06057c6ba87df241a000c8cd87fb0fca21b40378dd3039e193c6df83c71aa20304967809d046a122c20884171b12011c6d981ff0042076a1e3c503036e06d41e38d69003a36cc1dec23f045d073e6b48dcb039e21b439941cf9ad2057c6ba806f1ba619240e78339923613d20e7c5030fc9057e6b48a9301df0ce40e781bd1ad201bc6e9815f0dca10dc31a862b01de121424082f78cf2485a077cd691b9a0bdc0af843701620ef431a83e30cf21b8462680ef0c1e314a1decd690672073c0de806f1ba64d3c0af433985ee10dc6b48338839f0bdc6b48dbb036e06c41de80370ad210f464a88b906861fac6d7822f00ca073a1dec1b703620f641e8833306a6486c0328d0a85ef35a40af8437016201bc6e986350c5608fc1228db31b9606e432b86790f321ad456e848082bf10dc0588d6900de374c0d881b307b20f4430b815f006e0d540b180050b0a057c01b8d690666375c0378dd3192a15ec1de415f886e185c6b481b7036206cc0da8569087a22c445c88010fd6057c0b0891d000a35d4284823f0c1a354417b88931b7d14266b4806f1ba6107c6d9415f9ad2185c0db81b10666057c11982550a1202d46ba4585847e36cc32b92be8a1335a41318dcc877b0f9c6e2406f9ad216146e183bd1aea142415e81b703660f6431a862b07a206d435b8db3123200846dd88171b5e0d4c27c83430ede20c415580f31b7e120443c84e908ce2bac452806f07f5205e6b48509057a0ef46ba85851b861adc6d989191b7600843c1891d10e215a419988171b891ade0db81b1002a08fc0e6885510a246848c48231045e0ccc12a8037124a02ea2c2cd69077a15c46ba43bd8a0623f41de848b0a120af46b485851b7e24146d989191b7624043f2932d10f2117c23382ab0d6e370c03483431b5d24066b48027120124166b481b7036a305c0138d510036016c02e81ff082e07422c2c50311fa142415e8d69129220c46e287e90fca231c43c84d90ad200dc19982ab1b7624642c245039ad206dc0da850291fb13a455746b79ad2119c2388dc32802372a2c2cc171b650ef66b481b7036a0ef4281c017001e23f46df43bd9ad20ef448c8dbb121206dc1ec83d10b0a36bc2818dc306a60d0c01b8aed089e2e0a281cd69077a16146d781bf155e13a428189051b7d140e2748d691292140c35b8dc4920b119c1fd932d120a229a2c2c3bd12321614391c1b1036601a439181628b0b35a455784e91212)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28e031808b1046028c2b88d788147018c0458823008e06cc0da80a3000a019c1048d970216362c284c0f309eb18c41ec862b036a145416c8eb0841319f46b483df036e06cc1f183d1036a1aa42cd8c49006e1154199820904e607f420682af00ba1c72104c0471b0e3a9c6d040a380c6022c2d580a30ae2365a051c08b008e0f8c1e8810b0ae2362c1398da10cb613d2045c0a3008e0f641e880b107ce08241dc80fd0fd21f7c45c9189011637d421e8569006e0ccc1a9823112322b6a045c04701620f9c10483b901fa018c045936d26d5022e02380b107ce08241dc80fd0fca21e407f8063036206cc0da841f265a13a407a80f3057a0b64002860902c645fc04542098162028c03181b1036606d423384711bea082474e8503083e1ff43bb859f000a39a401b80f106660af45ac441f8c6206c40d9862b036a14543fa80f3000a4a8a1f3c3e70a110ee60d981b5162206dc0da8b2d00e62a5a0a3c17d028e0ee420f43e7836e06c40d983e716aa01cc56143e7836e06c40d9807f00ee2a72051c0a300c602c42c2850307fe4b1445c81b10366165c2338c5d0ad215f461983e7047e38a22cbc1b3036a3a74711917d1a12305a2c2c0a3258a22e42cb8aa70c26388c2c28e371a9613bc7148d6d1c4615a462e4613836a06cc07a82bd182d165e05192c5114e018c318862b09d214548be86f10b2e34fc2338ea5047e1f4497e8e688b2f4cb42338e230cc23a722c2c4672659140e327924489fb24641a940a3827a018c311862b016208240518333006e169419981b10366119c3f986f1008e00a411f82450a0613f46aa86611acd140e3788047006238543308e5089fb1bc40dd8a2f246238ba104c1b70162011c0148031036a35847248a2f1c4608fc28480fd0a05028e0588047005200c427e8d5908ce082411f8e15003a028a27ec1b70b0a06c427e80b5016e122c23382551a2913f6058800510c602c4023802909fa3554233823f041113f600281b7036a13f22c2c047005a00a401881b7036a361c6a68d95145e36042c2800500b601740ff841708ce36244538af110ae2ea22c2c047005a00c46c3802903ae3532280c029005a3532227c2bd15190fc61ac82e880f3006c980406380c60fc40db81b10a02185c7408079089e3642281c503151d11460db81b10fd2478c45c8255087e122c05d407980f2018c0c383f108a114260db81b103662f2c5a48075156d114622885088a03011c031807907e215c46c8802d030e478c228c2631d19061e00a844a80c70fc403c81b70362114430b8585030e36543d38065121602dc05a8255046621b443288a5236a018c2808d6080c7005c0db81b5003a388c31481ff00c6105c1fc840d0fdd140600b89191c4608fc0e6930d057a053c72441878c2e02c400b84670412140421d85971172061c3f593888a0306dc0d8848b0a021e0c05d856904aa477462e4209808e06c40da8231165a2f2c104886c8b2f06dc0d98af7188e01cc5d041878c2e06dc0d88613030d161622880b1002e0fc4023802d0b0a095412f8597091618cc233931a8c6739240fc81ff0c1e4e54711460f847e4de43144503836606d458380751659114600b83f1008e114428180790ae211440de83d90c560f8c1e882730dde183c33d8e110d661ea41248aa08c1f0f641f1824f1b3609142388c2a8b0b005c284c0470a0700b48f14501923208fc6c0445184aa15c403c845104c6098427ac2531b0d114612a8da104be094c72b444f80ca1e0c05b80b50ad2122c12a91de880308d49ed43f180f20ccc01b82e907e2167448e85690802112c00b844f18ba22e422889191b0111466538046889f2464711444b92323872200c079066600dc17483f10b3a247405883bb07c60f442008d911d02005411f8339057a108666a88b088030af400c859d0dea15a4023823f039a21548d08c5d26a236521f8c079066600dc1f886230c5616a42238067089e0ccc17483bb057a011c20083491b5600b448c8c170841100615e8d79080224646ee4401802e0f641f181bf047e09240e6859725b221421f8c07906660ba420082ff036206cc199807905d205841f8891908420eec15e80470062305a223cdf106923a52210ce3b0692377220fc02d02fa4f121f8cde306923982177c2611c090ba601b8623036206cc31585a70f56168a132c1b3036a1fa43f288c710f2136468482aa841303f43f24071836e06cc03d80711545073e57f87de80f308243dc81cf07b20f441aa83df036206cc03c81610e4621c400280b115e20b8c1f88017001e057e0518d5a80f3185c02382090c560f640e787a907a20d5401b856904ca3a446f88e9502be01e45b38e890cf61c9c70e80210ca62bc43b886b484cb185c02387b907b20f441aa80370ad2005c1748e0b1da60d0c67382651cd6369411f8e5d0f5e4ce2174c6170f720f641e88355002e011c01b856902be39ac1778ce705d215c46d542ef87be0f646f182ef1aa628bc00d885e85df011c0149253104221e46ee82ab00421082174c017008e00dc7358569036a0bbc132807919ce1f243c782390eca0ba441b91ad0296053407e807f16690ba602381a710da21e4119926d0d8e0e6c17491a884130f641e88355006e15a40238e651cf6107c1048616883f00dc2b481b1036606d40b08723000a39a4079801708ce) (ReplayFast.packedGroup 6 0x207c003936e8177011c0418775005a018c05183d907a20d4c01b856900da0f8c2208479049e02ec07e8e3f1c9a0d0c13240fd87c60f441378047036e06c40d9817d04be2ae45a58073178502ee1f183d104de35a41ef8309008e35e46f18de905de0bb435d40a389f2022e41880628107018c0dd8831103d01b6031806d002a003c4648d5480db018c2138063077e246441887b90dd6018c32c81b90c6a18ac64f86610909018e031806d011606f43914063836206cc045806d00d2020c2ce92a305d2028c03182b31a79028e04580630c6a18ac04dc67b0911020e045872300db022c03183d907a2052c33d815f010634f403686f10dea0d5c01b844109be103a036c0830116052c33d806d269e026a041c15f0116018c1ec83d1037a0d4c2088441006d01b603681bf0296191c045867b0c6218ac28a80fc80db052c05d80830116018c05180470ae201b422f8d811c6e38a40168bae8107020c045814b0cf601b4023817f1c52042c70c8181837a2b8a0bfc1b915d2026a0afc08b00c6028c2b8806d08be105c217807126b5026e5718730810706dc0da80831aa62334036808b00c6005c02385711af200b4382408380da011c04585711af200b403180170fbe48344028d4708be069c96780c101060dbc9ad932d082e106420d85bd02e2481c44a818925a2026a0a5c0630c6a18ac24440fd8532352a05dc08b00c6191c33d81b91a7a0a64376881e8147005c036409f8de248c2038c501008d01b603186350c56120404f807100da15a401b83d907a2061c3918352813f018c02386350c5600b404f8d9080e301b42b481b1036601c448a808b80c618d4315848080e3018c31a862b0902022c245806d0ad200dc1ec83d106b20d4c33e845d000a246470e823f00e1022e315863500c61204244806d0ad206c40d980fd0ca6022c7428915037201b42b4803707b20f446f8857f07de3a52045c0fd0c5618d403184810fbe462490680470b3a37c405d8d91014605f404d80731232022a07ec62b0c6a018c240814b0ae203f20a5c06d0ad2051e0d881b3122903f66c88e1d0fbe483400191b5008e0f640da8df1014605f404d80730182356c00d81cd057a3ac2038c3d9036a113c758406d80e23a1403180471ad20f7c0db81b1036618d431583d1090216746f880fd001a00540c3800f1c3a39946ad81b9260228bc6c88e45061205f41768b4f00da2af207ec0711d0a18ac31a8063090216742b888d70666111c2cd8036811716746f886a918363a52038c0630c6a18ac240857100c601c46c8845f046a4b3c6ad84d107b20f8c00d83c5049101c6315863500c6120407e8071089200dc199808a80e318ac31a8063090215c407e8071002a003c0af8e1c80e3364407e84d100e237c446b83431cca13d441640718c5618d4031848100e206c40d9816281fb018c22f80bb1b22006c0108d5b1c3a08fc96740bb8c5618d4031809f8ae21202045c4d10c6206cc31581b515e203cc15e84e90a2a473c16c8e6480e31104023802d2552145c20a406380c6027c41180bb07b20f8c1e880710ad200dc27e824880e3011c0458063013e208c6f880fd1b2205f46b483df03620f440a38e65029600540078e1d1ab628bc722830905da01c45f6414b811603f4031809f104637c41a188d6828f011c04580fd1b2200b4031809f104602ec11a818711ae0ccc48c87cf1b32387207ec571013d02ee0458063013e208c6f8804707ce05f42b88d90813f011c0db81b501620f9c04f80fd07720ce403a807f151d027e04f8147041215a404581b70366052c6c880b1030e011c6f883e702fe06047408d49036211443f487e506660cdc09f88b910da34dc19c843d087e04042318469091602ec12a822f047201dc34f8aad0e5e2ac2104c09f0116052c6c880b1030e0f9c74081471be2011c01b83330412050419c80fd0fca21b4118823f08950ce60db81b3036a0ee458380771511082601b8333008e06dc0d981b508a203f41dc8b1500ea2a6a0a5c08b028e37c4023817d01620f9a0a3c063013e022c7408047036206cc1f183d125460d4403280b1006e36440c38ca711720ce204fc0b1013d028e023802d0fc620d40a3409f813e022c7328e81036e06c40d983d907a2028c0a58df106a60d0c69a87f28297022c740809f01460f9c7328063008e06dc0a58e91078e140c744846b07722b5407f80fd020221fc4078d9110e23a120a5c08b1cca018c0d981b501e21bdc15e841f0b3e00dc19993768147022c031823f048a3874744850301461b5c20f40a3847e38741228e890ca639941ec83d11be20d4c1a193a5006e20dc8d08569087a01fc0a5409f8116027c00d8d5a813f022c74080b10042387400680471cca00a499e800310aa200404f8e8908d6091c93f83b90082021204fc08b00c6140c74882c5182d022e00b804707b20f8c04580a3013e05f41f38249049e082401083c48413194c0dc861100c5027e05180630116208c04f86f10d520fa40de84e9008e00b460692311bfd027e031808b1046011c051802d0cfa06cc0da809f000a16141048569006e142442e4585808e00b43ed91c50a2e104c20a8e05082e122c1318d0f26b601dc04e409f808e00b43ed91c508b2116c2458569041238141318d0f013a027c11a807702020ee2104c3d107b20f7c1f192a91bf1)) (q (ReplayFast.packedGroup 6 0xb8c1ba856902ce1904321840f0f0e0f2c1be844b089e278c520845114861d5c22444518c361f0a227c1bd0286422c1a2905e8897190432185690f0e06e44c589a113221d6c224d175048e434221fd07520fa15ec845441f8482420a207c07b000e06f40dc83810baa103c5b482e2881f171c32080090ba2116c321807b09ca17541be86f70e1e1e6c207843f083e058c1d18166883f06f40dc806b083d111e4cb83ed132910fe321807b0b8e13942e8879b06fa0e042ea86f70e1e06f40dc840f0c82002422d835502ce107e736841f084708fc4c5441f847e27ac4f889e30a96213441f92670e85106e03f8a32881f27b452b807f1335016602c927287e301cc03a89e686fb06e41be83f10f4209321bec37d037a06e491a83dd04910fc61be836f06fa06e412483f1081d106631e8670881f0a5c3834401837209321f8c1b905361a945ba436f8c7a19040dc836f04990fbe33f824c80f718f432081b90b9617340e2807b07de09321b7c36f0d590fbe356837d06df0a6c124404b8bba12a402541c58c4e186c157407b86de173c4c585cb13ce01d44a883ef0b8627b4320863d0b9a1ad400481bb00f6119c21c90e513d231fc4ee825f1f6a02a44d381630282419a03dc1b90c820024462863d0b9a172c35a83ef06de279c1f385cf131601ec2e189ed09d20af42d781bb037a43bc88c913708da073442a8853239a46bc476851122ba13fc073881922a625bc38181c50bb6135a1f7c5cf06de262c2e689f30b86172c4f380090c82231415e86270c36144415786430c8206e4238846b00f642ac89d87b30f1a0ccc3c3913c86df00242e785cb0b86173432088c50c4e186c2d782af09fe0914320863d0d6a0dbc4ca83e9837208fc1f3d0af08ce42da1b7c1b90c8218f435a836f07ce01fc52b823f217e42dc2be857b168605c21f3c07f14b90f8e4d0868713290f7e1d193c885030a0468643d9851a032a1e9c4151c5617c405d4383800a04d4078838309c10f462bd920a878f08fc0e643c5860e14f420a841303fa07ec33588d91d3e1cf21e0c13502410efe8ae82c5216d0ee625e835d8862101a159c5f7080e12f4159435b89c62e3c2734359885e017a1abc5ff0152130c0d183cf01ad0d3e83f834520b10ce6514800a866f13a48e042ef8cfa4c1a169c2d309c50ba615d82b715fa0dd405840a38c76339429980a2806f00dc33142d3806e2ffa024c03700910b2e01b881c856700dc5d542af806e0b2a050c0370141099601b8cc284a700dc6554243806e1f4a11cc0371915082601b8b3c83ab00dc16941b7806e1d820dac037153d06ce01b8e30836300dc44341a7806e141a0cbc03719c5062601b8c40830f00dc3ea417f806e2e920b2c0370845057e01b83d2829700dc1a74147806e0d7207ec03706b5038e01b81d4818b00dc94f40bb806e038a058c0370189028e01b84150be238ac271852110c1022e23c8651183d01c62bd935c80db0c0469140638d4a19c2023c065032e4fa201bc0bb00c601b401b804700ca028c3f488b900e2117c245843a80c701b401b804700ca028c034806310621fa446381b503660014079807107fa13a474c939709ad011e0238037036206cc2b4816280e301c4051803700da06c40d980470ad20594199808b23c6011c2b481470162188c31a8255115d022e0238569028e01c407e808b1b2d051e0a3803681fb028c03687e510f221b46a281b1036600dc2b48165066604f40d38d95016215ec2b983e71b56478c118835104f60e6476282431b16206c91082ab061a0ab2051c063036e06d40a54071806e01940d881b302c615a4023c0470a2e4cd40314047806e03f4034859d00c606dc0da88930ae201c4051815f030e0304391803700c6011c0db81b103660f641f181b525460ba40bf88cb004603c448c823f055e092456880ff156d061e01b859d0ae206d403181b7112601c405180c100c606dc2b881b5112601c401b806d1536168495480370b3a0ba419981b3036a06dc54480630ae2224c038806d08022a3c122807f1d5e11e454b414b912601c207ec14b006e01b40db81b1036603f403287fd030e1fa445c80b709164aa421f8e98830f00dc0328063008e06dc0d881b5005202dc24588931ac630d46b040fd8116018c0db81b5112601c403181b3036a008c07984e901fa365c6b18e9900da36a4759417f80da4aa20afc06d2552358a0a5c08b036a018c0db8623112618ac2d18037036206cc30c81630f0602c40028071105a13a405180fd1ac6232c060823f15b103f603688c309a9028e03692a91b2d020e15e9316806f022c05180830dde06f4031815f01fa020c311862b0b4a00dc199804700da018c0db81b51126354c01491e304aa0bbc2ba40fd808e020c03680631ad2188c0db862b036a03f40bf85a5006e0ccc1e082ff112607f40a58d6282ff028c04180630dde06f40af40fd80c6020c37781bd014603f40afc67d266503f604186230c56169401b833300da018c02381b7036a03f47508ea71c920bfc44981fd1ac2052e12a802923c503f601b833300da018c0238623036e18d40da857d0176122c252889323be114412a80310052094c6ac40bb8f0a018a051c3d907a2022c1f8408380c6192c05d80a31ad20f7c1e8808306121bb431183d10a621cfc35487c28177028c2b880630176) (q (ReplayFast.packedGroup 6 0x16bc2838a21131e28441b9853306760cfa283c5cb0402080c29083410a0e07944fd43418012170c0b386410c861e1c2d78361067e0b141a183450a22422a19fc00902ce19043218787037a0cfc1a087c90a66266c3ad87951cf24f7a299c7c9035649dc96592070aee0d240b84341837a268453d81ab028621346f5922e867f0cfc1a090608a430f2c1b74509800e18f423e840a8a0f06ec147826e8a0310bc1db44fd837a06e420f813d068608fc4e689c506ee0d4c1e7824888d301ec51086430376002432085c3143613d423484f98b96111a27ac23f13bd120603d8a15069a01fc1b789de88d31e1c50881670eb6414a227c07b037606f4227846909aa120428890dc89030d0c3208009118a11a4313861b0376144415784ff21d243ec879857d241511a603d80070376002432081bd08d2436416280f909fe13a446290f7154a43ba234c07b000e18f432084810d6a11a407c81bb037a189c30d80090c82231486a82af09fe434c86b8467184511a603d8343058a111c508444f80f6190c0dd80090c8206f4227846909020dbc1bb84df0b861e1c0b39053208a0d14270c2c51421137e03d84d5800e03e2240c07b08db001c228446980f618f40dd8641037a08fc4ef89f3058a1bfc86c89eb0b961ad2228c5cb01f1113e227807b000e06ec880851101f1113e03d80070c7a06ec004864101f214442e585c320a21ad40b3844786ee0dba20fc9d90c16262220dc25f16b5103e0de844687c7443c233911886fb0a84370431d9466297c3ac8245037208fc865407b881e01ec321863d25ae103c1be807b0b5e18f432081bd03720f8c1bf85d30b9205d406f82e30d6a0f34185832b064e0d4c20d89f313da25bc4f589e313e21d6c2a683670df20c7220dc6410c861e1c004845b09ca18f4003840b037606e42278451083e106c49a83e91052295452b8979139e35cc736854d040a04ca228c6410012116c0dc8a5d14f60fa41238e6c889f18f4003840b146611a41f4441f8c82002422d836308360fa43ca875b14ad106e320800908b606e412386871cda295a1f1c1b9037a103c1be807b0c4e190c003863d0c8203cc19482e307ae0dd420d87870b8a1ad41f189f314ba114434286e115010f8e003837d0c8206f40dc807b01e60ca417183750c86103c20d87870b8a163c1f1835f07ae0f2c313861b0b5e107c49b884102e20fc4236807f1466256c09f80db089e26ca236c6270c36278c4a8813f01b6269c227c1350341107e320863d06fa103c0de81b900f6001c079832905c60dd4321841b0f0e171435a875507c60f5c3138577083e113c4f3441f8c4e1a1c34186e114b1106e1f1841f037a06e403d800701e60ca4171837506be0f5c1e5840f06fa18f4004841b24f211b220dc3e3083e06f40dc807b000e03cc19482e306ea0d7c1eb83cb081e0df4004841b0b8a11b653d816713da28ec3e4846d00e6257a236c1ab0c4e186c2d781bb037a036c09a8053061206844e98a2b13760a0c1c5830f027e118e57383c88837106c122846288d329043438a3288c7106c320863d06fa103c35a8007037a06e403d80f306520b8c1eb862713ce27cc227c6810dc227ba20dc6410c7a0df420786b5000e0f8c0de81b900f603cc19482e306ea0f5c313841b13ce27ac4f1807512a2036c02a89e507da111e8a58345221d106e320863d06fa103c35a800700f60f8c0de81b901e60ca4171837507ae0f2c20d86270c3601cc03f895b01ae036c02a8447026a04f409f81a11365111e004844f02c202a420843e3883e06f40dc807b000e03cc19482e306ea0f5c207837d0c7a19044c5899b1322171493c86b5132a0f8c2288447089e16341f44451800e18f493c858b07d1113e0dc823f2079111e00380f3037a1144223844f132511468a58347221d113e4ca845100aa113a228c62701b6113e03b894a8893023c4c6441f837a06e403d800701e60ca41718375081e0df431386250c36190c00486410ad213942eb878702ce107c921847d1cda39dc211864300f615a42728641037a06e419482e306ea103c3c386270c4a002430d92431cda0df433f8449089608fc4f1444b8286113c277834e889329bc51b884d0eb62d0a20fc009037a06e403d800701e60ca417183750ad2059c3208643081e1e1c1eb83cb06fa186c224844b083e27ac5378a3702861d6c231441f865219040de81b905c60dd4321840f0ad21e1c03d84e506fa107c4f98a4102860d3c23184d30eba29d43958a86883f0ca432081bd03720b8c1ba8643081e15a43c3807b09ca0f2c1be861b000e002422889e3083e05048dd81a10232045c743441f8372118c3ab8d3b1486107c395878d1472134c83c44518c8615a427280070286113c3ad834f09de200c836444b801215a40b386410c861e1c272800701e606ec0dc898b1342265c4c8875b08c605144c381a1026a046411389991312134c87e90c5040a3d42224c009037a06e403d800701e60ca417183750ad2059c20784490896267c4d086f9132d112e03d840f06ea112c32086430ad21e1c272837d0286213441f926708a227cc5428a6f0a96118c3ae8a87069e134c53a8735145a0c4c3a3434f837a0d3a231c1b9210a0904821445183721d6c8429043048227ac37c89f08897290451f86f9146d112600481bd037201ec00380f30652) (ReplayFast.packedGroup 6 0x40dc1b783430afa1ad452b8dc707cd080e1bb82030c86172427286410012174c22d863d000e102c03d8721026606e40ba817706de1ad485f90c9207a0f9c61142038c8200242e485d308b618f409981b9040642da1bbc6430b92139432080090ba6116c31e807b0e4204cc0dc8377217642d4277847114a90dde32185c909ca18f42e9807b0e420ddc09981b908ca297452b8a550dfe430c0ba857d20810dde1f7813300f6190c0048641037a06e41bb844b0ba6172422d8a1b09ca05d40bb928b1cd9112e03d837709a90efe05681bd037242a41a1904286ef04cc03d8643001219040dc85c30b9e0ddc50883bf02ce1e1c1a1834520850dde03d85cf131e172c2e1863d0c82112c1bb86b4889701ec2e7898f0b962854200807f13bd071632180090c8206e40b387871cd904ce03d81b9026619fc0e28241049a277a0e2c07b000e112c0998241038a0b1433f807b0c86001c31e80090c8206e4126861507de27cc34089ef08a211a4205872108e244ec22d85c901f111a633f861508e206e433f824d0b9e262c3208009118a0fc44a8844d11a2144489d4451858e04ca1f7c07b000e11420e2c07b000e0fbc0e284518b9a113e2ea80f887df04cc03d824107de277a225c5d308a10fbe0dc83ee877f28444c78a210c86002432081bd1436059c3c381430eb64182163c67f048e11ac30a42018b020d2451d41c5826601ec003863d001219040de81c501f205dc2e985c906de102c22d820108d611c488542018482279a0e2c1c50eaa170c2e785cb0c82002446281330c4e186c0de8511055e13fc100878d14ba29ec1639117048215fc4f99057089e059a163c4650af64432100c1bd2226447489284650af6295a0e2c641001223140de8201038a144488e41c5837a07142e184e90266190c3208511222644cc12083be84030b24163820087cb00649c54201826609042e185cf0b96190400488c509d2189c30d85af0c8606f415784ff0402449c88b910d077f1e1c00c833304620d0668f938a840306ec0de8cef037606f410090d30503196c8884201848200642328c7d2716346c4ca88a10f9a06ac0b89189108208c4140822e826718f432081b90266174c2ea820104071ab435a829b0219080609985d30c8200242e4845b0c86173c272863d000e102c03d85d50e4206e41008175049a11b416283bf22d2420c11f857d13d9080603d81b9049a13d2099c07b000e03e41008341040601ec09985cb0b860f941bb84f487cb286c510864300121904508878702ce050c3ad9084840304cc1a082030c7a190410085cb0b861ad41f283778c8619040de837709fa1dfc1d2848087cb01ec09983410406190410085c314360024510864314221e1c0b381430eb647b423442018682080c03d813314420804321863d037619040dc87210a1228642838297049212cc1e583e50d5a28543338669143e284c13786f907da27dc874826122990f9603d864307ca171423d844a8a0f01ec09984f4896706e414b84b289bf06e4259c3770491112e50d864300121904508878702ce112c73b4133840601ec321863d230204cc101807b0c4e186c0048641037212cc26a88c50b960abc23682c5077e452411f84670c2911b60de846c896701ec003863d0c821144356446d847e0f8c30a41338682080c100829f026611b4196927300a625940dc807500e629744f986a5049911b603d8423800e03c2099c201053e0d04101807b0cce19a42118a4d0966137c49a8829026611b452d41338c4e01d44b1812b006a014c4c183170265137e1b585af000e18f40048641037a14142bb879714da1d5416288c50b96170c2038a5b14f21d6c51f84fd06ee1ad41f144b3868208042a4855114da260c2e5832d14b649cc029807512c5113e1bb84fc884716bc211854f0aa6152c4bb8a49065a172c9398a4500a601d44ac4341840201ec2d7898f0682080c4d086670cd2267c4c9854f08470c6447586fb0e890d0603d898f0402190c31e80090c8206f40dc820313420d0435686af0b960f942e2847b052e1c844cb899b04921bfc1bb878702ce264421f875b068644ca1a0c07b131e080c4d0836d133a08042d780090c8206f426a88c50b9626541a084b307960f5c1ea927311a2108c48192cb0f2e0b141f144238376237c137898c868301ec4c782031342080400381bd01e203e4288832d0b86266c1a084fd13221d6c89682c522e90d0632186410f0e1dfc1d2817f0845080603d80070402173407c433f870a06e4351829b0495080e00385cd00f603e2100c07b089e137c2e585c3067e0d04510898f13920dcc0d582010406141c28d84fd06ee13d228dc07b14421f242d78643037619043aa877f0f2a0e9449c889b04ba09bc4fb450780f6263c0de83cf07ae13f4240c48106a50d0619f84df0b86172c320844f0b5e18f41a082010406070422386b513e6262c4f387c906da06ac28d850707ae13f43aa87951272226c12e807513ba0a4c4a8451b93da27cc3218641037a27d43bf875700d644b409e82c50c15141e1b68627074a06ec370826f13de277425982610a3513f600481bd18390d0611f844713890cfe26f85c3089e01ec32180090c8206f43c38167067e27244ec8989139a274c0a1875b20c20b1427e433f80f60804101833f09ea07041a089e2867f080c10085c300f6)))) (q (q (ReplayFast.packedGroup 6 0x1b7e4ee807712a514867e784711f6d106e0de81b916d9039e31e864124de1d4432187810efe1cfc1cf84470d6a043c090856701f6001c0dd8009037a06e441f84070816213433586df11a210c415780e70be216641a983d704de036c05a87af0a421eac8638f8f0836425a426c64320e520fe321907324de190432187810e7e0e7c3a8810f0efe04842b3807b000e145441f837506f203e241fc751000e06f40dc82e3107d21064d3807f130d20fe1a9815901f11b7e03d81bd10620f5c36f83530b3202ea418c07b001219040a586e126ae187c22c85a482870de41a941418282050c09f89ba905f279c0398994905b1f343e58a7e90530ebc1d087809043078c3618f9e903f1e1c2f98780903b0ec405e45c58b8a17bc05d48198f32238a40bcf731f2a3d840858f968d3723d454c8a8b012e2a421cbc69b072d00fe01f8553102b4c24097460d848a1832344c8e30d121c4a1d2c1bd06021bbc03683a50c89203e18282f901611da61228f8c845b1da411647fb8aea104a3fac8a5239a2e1a3f9c6ed09cd1fbe27491b88f3722c440093a08cef0a441d38ca8890b1e643cd848482cb127424b8023055e19dc0b2840a8ea7109c3a947b9826a1ee23eac0b7172602e23e9c011263d1f3e400919b010e0fec0b58da28f77250446a851e8f73001402e45d1835e23a223fc5d108fd0cae1c0832a88ff1a8423f47af9446285c4d5862313ed1eae28481c1134e27d44f486238732188a3d3c7c724b51c064728700872f0e5c3dd469b8d361472387c77319050cae195870f05c51e7e1ce87b68ef7131c05d417fa7a20b540bf877a8f2f17c42fa80bc8f1f1d2c31c87130ce60a7c11347838dca19e44174777892e4d123bac64d004205fa3b8c471048e4a741fd4765897e133405b4761893211623a9c64b08260acc208474791de02ea35dc64b0d751d1609a811e8d734dd435c84108c5f01ec2098e2b0c5e02ea3a1c8a7170d1cf616c8d108e6306e49e5472385aa49c2390c74b0a291c262f785a88e0b162c1d681608e070d149bb46ff998a0364167c4c90d610aee0bd8517024d0836377814f859e053c17f820d0576162c0fe46fb8a62139c31bc4e30b87105471585f10b8632f405d43a58c7e105439f85fd074a340a1a5c361054a18dc445834a84130dd410445058be212f405d41c38dfe070c282466f8ce63b5c33746f98c960ee600f883b268230dc12885550b9617dc1dc80ba8deb1d2c32486e3194a10348db45cd8e961b8c8ca85cd0e3505fe1cf81df03ba0c8c0bf46e788e2091434746d78ca6413235dd3350f0a109c35cc5f70ced161e37684e509c6161c35bc52301751ace005863d197a1022354c6e90caa1c840de80231d2e03e41bd929519d51a8e1628015047e4ae2136c291044e0f34136469f891e119c21d406199120184073929685e30084178469b91aa2502345c0c108d6162233bc023080e102425e82ae8607327418183ad023d198e42a88808cc32dc407b465188e2091c5b145cf82c6173c0b3463587ae0f741714633a7f603ca318c4151c560312315c00f0fc5171e1d885c68c4f045c0d246258cfe1b82127c24f0cc209222cec4ab0b39188e2f680970d96464a24ac32d044d032625686c3019247dc24a427387960f5c139461b8852104230cc6ad1c121ac21ecc55701750f0e1cf817e8437338466883d8806f00dc10d4131902a1fc441488e1078604c2197c32f0161185e3a780ba8c270f5c1e587c30f3e1b82308c7530175182e35086e08b2f0f542cb460984fe032a2ebc4d30bb6225a2eac63925e50cc619885672425107633b88a90839173e1d181a48b93045c2e3c601034116f66c992aa8b5f172c2d5c4c5017516762f1849487b312ec1ec452f8dda14bc273459787ae0e041c282270042077a2c7cb791f35162e1ba83a1016116168d791cb12520aac26c86ff0ec5012601281f903f632245e283a70091038e34586510b76038c419412b898604aa2bbc57b068a31c426c88c12312249c8fe82328aeb158c25f80ba8ae714cc05d4571a20a0b1486d428b85160a0c4f74551940229943608a6a8247047c2fd81228a9b28a40f18a0086db0d841b68a408a9725c402089528a5b3c642968f348a671304338452d858a3d5a290c9d5129e27440dd8009037a06e44ed86bf04de271c05c809315f23e3a28dca47099a257218ec9e7063a2972287c5f90efd14264e381c113b9141e1e6826e89ff0cec2f68343068a13f60c591910f6d13e63e6828b244112062f385ed14ed11b61208c9088d30bb44fc4451837609c2227c42b0175112e3218b0087df190c27185ef09c90efe321852d082a17c42734377847e00549de41c580324aec0e64141800e002451d8141237505de31e84c518dd04e6003813901e504ce31e8565065a3082028c051034501ee320807b0b9a18f42e58177038a1ad400488c509d204cc313861b03720ddc85b82af09fe0f9c85783f3217d0dde03d850f02ee0714320800900f623142e58133037209144f3847108d642aa1b7ca430d9627ea0bbc07b09fe05da0e2c07b0b9a13e20bbc641001201ec46285cf0b9a170c099864302ce1e1c0e28203147501ee03d8007089e01ec003817701f1080e0de81b9077d05de321863d0266001c0048641037a06e42e985c90816116c2728203215a4274855817502ee) (q (ReplayFast.packedGroup 6 0x5441d882cb0c8606ec0de87728f2b0e1c2df477383221ad6184873a825b04b401f8827150a267c96585c10f291a56715807b072202ec3a7926e87230b2c02c8643037619040de85f50c021ad43bf83a306f60d4c0c983090e7d0b2e321875105961d44321839106421cea1c8c3910ea238ac02c807b000e1a5492c80ba8d431a8422943918ea218f4339832307211b2e31e86728d6b190c32085f50c021e2234ac6430c021cda342c3a90e7d04560de81b902291a0e31e86412581054e19580f082a3190c320815302a21e22332c1bb0cc91a0632187368ccb02cc138462393ea27bc36089dc8b3306ec1d68598807f0c7c01f404b93ae253c4b689cf13a6154c02546079f7e119c7da4605899a19b2025c1af0095180e1c38cea8b7f190c32081530b7d0e2e342838a8bd3131433843f1849a01fe2f483f1129601fc4a843f180ee0fc44c545e9905e256a029c1bb03720a7402982268baf253c4e78075131117460dd829504dd16fe0a88786871727bc34089f286970e2c1a54493917a241c249846b0c0916e62df85c118151666148826e8a8306ec2a08f60812302444d480931299024604b809112a5165e0dd81b9200a3fd41028ef88b0718f433644fd801202d426180bc80b338ac02c41378c7a190425e84c10d59016602c813709f915061308f6a852706ec004826f04e20a4c05b44fd80f6190c3de86170e7504de02c807b026e1d441918321064a1ef405d80070c7a4964339413780b20eac03d863d037606f418481210f7a1cb405d8565026e04ce0998672897718f433984cb08a5120625d81bb037a12047ca44bb837606f412f922c890309847d643d38c8618f40de81b906fe4b8417143918ea2190c39d42cb864a1cea146c65b1fe903960728a4281cf104c2b180e684cb0c9c20d41c388261594073415f857e0b043d340e780f60f4a02cc643000e00243aa873f24de1d4402c841501ce26e44e185e50f8e057c4db854103861dcc8dd83910f6e25143a785f100f6141405d89b3094e130c2dc85d11299070e2a089c30bca190c32081bd0eaa1e244dd837b073e0d4c2d884d3021e04f42c180fb1d06236a0afc0e7138626e42f2841500b249bc3a886430e7e002432081bd02be1e241bd839f06a6043c0b180e10241057e2af87c7037a06e419589ab00f6001c00487550ee617c428291bb017626cc1c883610982130c3db89bd129a251c14681af113601d418b898701c225aa073c41524de1d44321873f00f6070c1d3810f0242159c07385f10aea02ec26087510c7a19c41e0829124e5039e321873f24de1d4402c841503860e9c08781210ace099424080fb001219040de87550f120dec1a9813d02c6039c0af4265874e043c07d807b0c8619040de8755094e02ec2f8878906f60d4c1658265027a039c54184bb12cd1206321873f24de1d440e183a7021e03ec0d480590c8206f43aa84810f120dec1a98265027a039c53b8a7d150615042d887cd0bad120632184e909c649bc39f875103860e9c08781210ace03ec24081a9082a016403d87550ee617c428280bb0982147c2d2813d01ce13f453b8a43150616e42a0838f0f9a357228fc1bb093209c20e1c41524de01643a886430e7e01ec31e81bb0c82070c1e5837b021e1e2409085f10ace15d405d84c10ce204d42cb41c3a4de1d44321873f0a3e0e7c08780fb0385147e937841500f6190c32087890be21fea1ccc1ff0831070e240841524de1d44321873f00f6002432081bd0eaa104c2ba85f10f120e7c1a9810f027a058c09080e714ee28341cc818b108e235428f854102bf03845384159840a3e7a072c9f50452283202cd26f0ea2190c39f807b0c821d543c0877f073e043c07d81210ace039428280590286057c2cc85e90386293c53a8159138117a64c389990b32264c0acc79f0a861eea0a1c1bd02b2050a2ccc6030b31070e02c807b0c82190c3bf926f0e7e1d443c0839f021e04842b380e50a0a1d542e0815f0386166630385e50bd21a5452541c3a4de190432187810efe1cfc1cf8751021e04842b380e500f614140af85c106e606ac02c87c701f606f43aa81c301ce0e743cf893f128a4b2c4258795031e04f41a9887707ae022433f863d037606e466c935916b619c4311808f044e014c4ae41c3937226d422389b082bf06f40a385990b2a21dc262863d0c8219943578dce80b301ec32086430efe49bc39f87510f020e7c08781210ace039428280fb037a29dc4e18a8714d6179c0d487c90d6a0d4c43b83d706be0dd41bc89f51446268c2e0844714a2131402c815f13b60c540e08683038629c41fe90730a291a0e34186651505111e2a184ab088d1ad63e4807b0b3205640a380bb1346294425385c10a86111e6f687f881cb190c39f926f0ea219043c0839f021e03ec3bf81bd0eaa111c07283d706a604f40ac84fd1082039c4fa807f134513f64d98a5f01cf12041ce84fc81cb039c31e864124de1d4432187810efe1cfc1cf84470d6a043c090856700f6001c0dd80e5041209bc36588310aa217c42ba84070e961a1e28a84d48d0b1a143438a808dbf1b7c4ff46cb8c861cfc3208781073e49bc3a8877f021e04842b387aa8aa315440e9c1d30d961b0c541469594c226d453585430d29039e320926f0ea2190c3c0877f0e7e0e7c08781210ace039c3d5ce2b02bd) (ReplayFast.packedGroup 6 0x2406880b50cfe000403d84a70c5a016443b8179019a175c03a815d032e0c6c4a6895312c225540d4838f04c61f3418f431b8cfe06bc18d838f011e26344fb8a0706d60c5434b431b809e00043aa89bd13561f34211834b1d8e26b20cbc31b035e065c4de89a913561f34131838d063f0c541b092030da50c6e4a6813f1295065e09f844882bb26bc4ab808f13f501d60dc824d0c8218f4356838500f605e41e781bd10ee034430c815d032e3e141a1899112ae01d45194197837206f431a829700f618f40dd8197040a12ec3388f9f0e5603f42a84197837a3b84775834309c105760dd81b91ee63b6c1028f70819b001c5a04059894e06e40de824d0d06190c320863d0d5a0e141278635052e013c30c80d1046a000403d87551046016420c80fd0aa2054421a807b01fa105c00480b5037606f40dc84310976033439781590122285c2a6857082b3056477441518aa226944a789d1138e276c4e789d50bda0ed404b84931285033678c90b921623e3c060893080b3013c004876d0ed605a2027c04f019a000402c800700f617ec06b812d899a104202cc0cd009e00042fd807b098602ec02c85290fb1016600085fb009e033426180590b42129206bc0bb0ab6035a02cc0cd02a2013c1d8800118da04b42fd807b000e057466282a1032e089402c415d82a203342b6804f000217ec03d863d0e5614ac30280ba82a3190409680010bf601ec321878902a202ec02784cf099a18f40ae814b0ea219b20aec63d099e133414e867081af035c06a829d032d05460968151000e033400086410c861e241d18c6d02af1554079412d819a00042fd86430c82068c64283a30f1103460dc838502ad033600080d10aae18f42ac866d009e04b40668007000217ec068855b00f6065c3168555037a06e4370822510321982096c04f000203442ab8559089a160a068c04f000217ec03d80bb099a133c06880cf0635017e395866c80b30024058814b0f2a059a027c05f000217ec03d80590ab602ec027844680bf00042fd807b00b2156c05d81190c86001c0048641037a06e4395812d0656017c3ec81a118f21f541e587890932315467580f880bf06f40dc800100b20464027855b0e5604b419580070662017c3a8807b0c8618f4320815101f21c34111814b0f12167c35c8514825b057400085fb0c8619042e38c790f01016600086430c8206f40dc812d063e0164195835707bd0c7e027800700ba04b431e8bbd187104b662f812d07a6054418f8387009e00042fd807b0142113c3d6872b0c7a1b64336444f800217ec18f80a1009e1c34223d3ab0b050f4e0968603063f04b402780010c8618f432085bf18be0f4c38d831f07bf1cac3c0431f87460c7a1e9c0010bf601ec2aa80bb0b7e190c003863d0c820e443bf878707620c7a1c8c55507a504be14b8670825b013c00085fb00f6190c003863d0c8204b42118357072218cc2aa80bb025e1e1c1e9c4dd18aa14542398406825f001c09681bd0372108c027805d025e18f41e94391825a108c027800700ba04bc31e81bd03720e441e9c32b0ce50e46000812d08460d5c027800700ba04bc321863d001219043c0878708321cac38c823918aa0d9e26084c708b10d5e0de83de863318f40dd81b906310c6e31e81bb0372160c18cc7510a190c5e26082cb817615643394289800e017431e8c388267000403d863d0c821e6440c85030d5e15543bd412f80f6001c0dd81bd03720c9c34282270c6a1c44319412d800e04b402c80f0825b013c003805d025a04bc09992330d0904ce0dc894f131201cc4e2824d0d4a01d44e7412f809e18f4690412d809e160a02cc1bd03720cac000872b02b9013e00085fb00f6155c227404b93a2309c025403f89361042000ce2b00f60e4405d844b00b20b2c1c88e2b00f602ec09986430d2a0ec4027873b0b920004144850b063204cc02c86950762190c3aa82cb072238ac03d80bb0ac2013c39d85c9063e0004144850b0aba321407d853f0c821e1c2d28437007e02245398a4d147e2a141b3812d025e209441588bb0fe20c5c33280a91412258c25c80430c110c5e5268a670956178c248412d8c7a06f40dc83170636287c4eb80ed0c6a1a1401a866d0c4a04b218fc007037a0d4c1bc837501e10c6600381bd03720c645dc80f0863301ec1c38178851301641d881330c860b2c1c88e2b00f602ec2b0804f0e76172407d853f000e18f40de81b90cc21bdc38c876b051229e453685b114e6176c269831885130c7c40a8288800301641d881330c860b2c1c88e2b00f602ec2b0804f0e76172407d853f000e18f40de81b912fe00042ae866112fa1bdc38c876b1302176c26985b10633147427b926311a500061d885c913061f2c4bf8c8500f602ec29f80070c7a25dc365868500ba000411186b506ae19b4058831912f6184c4b985e307a6261422385c112d11ad64bb8007006a0174054897b095622aa342c63d1841013e1d885670e5a013a2b0c64300b204cc2e383910d0a0682099c1331c5601ec1c88746826738ac03d8391017604cc2b28560826704cc2b0c7731c5601ec1c880bb000e03cc2af86b482671dcc715807b072202ec2b081390ace18f409946b58596190c0dd81bd24de1efc35a477380b20544715807b072202ec3b988ef0ad91dce715807b072202ec209856300b2))) (q (ReplayFast.packedGroup 6 0x93a112ca110452277a0e0c37f022901d6000807b00ea0d840e0415184c23eda069c9e10452289203ac009009e02f402f8055027a06ec1a6807506161d440a880d3022a0c9c08f8225049e272c51486c903ca3e7a127c009017a12042a081bb06960bb43648f9e844b002402780bd023e074c02c89dd135228044fc8225141225c42f587cb047a1a720e9c1bb037a06e47c18f85028a11a47af41518012013c05e8055037606e446780750ea2015402f8009009e02f402c813f13ba26a450089f9044a282428483690bd61f2c196869d12e104fe24082c5027d034e004804f017a01644fb8a171356283c4ef8a1f028a06a41ca85eb04f61f2c762881b047a488203ac05500be04f4004804f017a01640dd841b02960a74150807501a604fc0a282c5143a285c5078821139105160dd81b9049e3e3a09fc1bb02a23f4a069c9dd135228044fc89f7138e281c0d483950bd60c341b484f91036063203ac1bd03723e14240850913ed015602f8009009e02f402c800100f6024414d8055090226a45008411072a0dac2fc806306c20dec112813f01a6106c0a5832b05420c340e9807481a7002402780bd01220f746144055809e0a6c048805f001202f400381bd0372015419982a502c20cac31a837f022a0b8c1938c0101a50156027829b0122017c00480bd00b201544d48a0113f60e541a68145044a04fc03a830b061a106c195413f93ba0da409f82650655089602c89dd04f20a0c143814b138e281c1128cc4828b013c4fd8091000201ec0a2806303830dac2084145809e024400480bd0eda335c2a8413f93ba024400480bd00f6001c31e8641037a06e41b8836914160cac9be8635022a300437f4075809e26a42f581a9000201ec3aa87a7141a17e43b687790e560dac5058a05141227f43e485b50956153c44c4055809e0a6c048805f0fda0164000807b037606e43aa8263072601d402a89b5134e09ec09f89a503c60c3c72a90f1212e123411e87a70822270c2fc836a827f016402789a701221d5414e814b06161d441968327137e25ac19587cb035a154c1b49221264624ec93387b513861db437e89c080ab098c027829b0122017c00480bd00b218f404b89e900aa04fc0a5875108a6089430280d8827f098c04881bb037a06e414e863513a20cac0f181c1212d0156027863d03763314150814b0ea2089433989d100aa078c08f897b01fe401203ac145135d017e004804f017a000403d80070c7a06f40dc807506c2017c09f8091099e33141b580bb0aaa15642ad867305cf08943304145812e28d209fc009009e02f402c81bd037204fc7c28481047e277209fc0750012013c05e8059027e051418f89dd135228044fc85eb072a06a41b181bb03720d0c7b98f711af60634173823726750c7e0dd834304c23dca0a2c9fb0d9228d209fc1bb0709017e03a8009009e02f402c81bb00be0c7c1ab8145027e0e167bf8f9f068627ec189c1ed14490516004804f017a016431e8641037a06e47c28fad09023dd41c289dd135205141208a051f561dac357413f870a04fc4f48229140104fe416813f13de08a4503413f8d8627744d48a0913f20d8c14381a90bd60e5418982a507921a744fb884b12e2063406f813f13190e1651e89fb0d8628d218fc009009e02f400086430c8206f40dc87410e561e042a8878b1efe3eb47c78fd306860c7a02fc07506c2013c000807b0c7a02441b5805f070a1d4439583b30ce20a74058438580f6000403a8361009e02441b5858280bf01ec000807506c2013c048836b0c8618f432083850702017a1c2c07b000201d41b0804f01220dac32180070c7a19042c185590e5602ec3c0878907220e1c26a436b8aae133405d43618002190c32085ef181d0d5e32187388697002405e8a01136a25ec07f8540867f1cac0bb43318ab21ce203ac07508210cae4fb8a17012e26aa18fd1b3058a1c04439407580b2013c19583d706f60de403a831e865700042ab807b037a0d4c1e683cf08360cac198818907fa16bc29785148663013c02c807b02f20c7a195c07b000e05e407c431f801202f4614807e86370bb445f429b935a28a404b89f8827302ec2aa813882af156c0ab424f84c23e0a0cbc1bb0012095413180b502a309847d041439352281c4a98a0d13fa27fc50185ed0f9a152420e410d80322f52066c6430c821dfc0a1878080eb00042ab80cc80c7000432186410bde143a02cc07500b206e412686ab019a043431e8062821b06e412680590d561a9400086430c7a1904259805f80be1e02066c00100f6190c32084c50312143c05d40758372093402c86a500ea000202cc1b9049a016419f829b09be043432086430f0e207c000807b0012033422c813701a3149c05d40cd809e00240b0800100f6169403d85230db202ea02cc1b9049a013c00085170c86001c31e80090c8206f43aa86ad0d0618641c280d1049e02d41e7829700b217dc2f785f90f12154420c8353082e058c0a880cd01c20fbc2058197012302444da895d011e28020cbcfd31f6e3e3c5fe8fc8819b001c02d84530e5e03320a8c94f139e12d40a840cd823e002405a81bb0372165c06681591f1d0336048869b136a03fc5144059800201ec02c80bb00eb15642ab858280b306e40de824d0d06190c320863d0d5a0e141278635052e09e41e7804f0c32) (q (ReplayFast.packedGroup 6 0x131c05b82710dbd03c6037803500b2013c00080090372187c2f785f90f064fbc4ee80bd00e503361d0872480e708fc3b4406f8012013c12a80ab017a01cc000807b0c82033405d85ef00c6090c07980010bf200d42f7878300b2001c31e806f01e103ce242803481b31c3433940cd8012013c12a80ab017a01cc02b803500b218f430f8133019a131c2f440cd8012190422c80070c7a0d7407840ab80ae000403d808f8c7a03f42fb857280e7000429b825f01e6098c01a8059009e01ec0dd80bb026643fc12089a7011e025c26189e880af00d402c804f000200243aa81ff00e60954055861f0bb217dc2f785f906c202f43c1833325d215440668091053a036402b8410819b12040dd81451f9e3e7c6cf824104ba095c11889f510ca057c0e340ab80e6095401a8059009e000428b807b0012190405d813309fa120405580cd0362090c2b485a10272051435e8fcf1f92044c7bf4139801206c424080010a2e06ec13180f304be2de482790ff0227136c4348cb081e7098c0dd81b904510336027807304aa01ec05d84fd006a01640998001000e18f40dc80cd01fa130c25e840701e2023c131823f048a431a078c145047e279c303846b08e23ec2066c0ab009e01cc12a807b017613f401a805902660004066841706d61314048814501e21b0c4f4851b00ee294a078cfcf058e3f02066c03501561b3c38940ab809e01cc03d80bb00b2033405580f10cd24eaa078c9ef14b24dec261807712c102ae12a84fd0155033601a805900f602ec05a84c7019902d6004864108b2130c26089ef12c201dc52c4073806a0164000807b0012190403980b50486165405d80f106ce281a078c07b01760024320824313ba03c4500850509860892078c6cf00f602ec004864109161164066c4c50e2502d60278073135201644ee803500021d5405a861f0bb217dc2f785f914021e0c506839d25d2281c2a88287095a052205ac05900e6013c03d80bb016a13342618410816b13f436f80aba7260286262841080e700d4027807b0c8618f40dd80090c8209c414880d304de0e8441483610f3202ec3b280cf236e02da02fc34323c5016e00380f301f20ca420d404b88e2162201ac00100f618f401a872f00e60c8c050804b00c602ec2ab86728097028403983dd03760f34137803506460004397804f00f618f4004804b0ce603f4089404b80e60f5403d87ad006a0c8c000872f0d42013c03983dd03760f341378009016a00d41918325000e016c05083d500021cd402f872f00f618f40de87550ce603f42ab8091017617bc1b08353027a012c055854b028a04fc0ac86c7144502ae0dd8ee90cb63b7a050c073006a0c8c000872f097501ce00080350e6a017c397805900f6001c0dd81bd00e60f3c1eb81850a76046c29580bb01421eb406680f0814318f432086dd02ee1ac2039c03500b2000403d8643000e18f432081bd037202ac058839f06c21e043c487ad00e6028420884bd09821ac2050c18909961ac2039c0bb014201ca08ac5ed031d02ae01a80010e5e013c03d8643001219041e5810f0a76046c2958535017604541bd83870f1205842d281390155045601a83cb0002043c29d807b0a5602ec29a811b0e5e190c320877f0f020d342d28115027313242628288822b00d4000810f0a7601ec29580bb02361cbc00486410157116407e84c30511017e00086430c8206f40dc863506420824171873507021e0202ac1bb015609c201ac03500f6000402a805f0bee016408a81390257130c03f41158002015408a85f700f603f431e831700f603f420c4115806a001c0dd81b9022a12549198226822b013c004805500be00d402c800700f6000407e863d080e190c32081bd03720f3c1eb83dd053e18d434286b10ab21cac3d6878106a61ff4343403580be01ec000805501fa0164027863d0012190408a80350256034c05a81430d0a49cc3958667079e0f5c06686b10f59050e00085f700f603f431e83d50ea205e4336882309821292069c1bb03720a442838226806b045402f805500b2000403d8643000e18f40dd8641037a06e40c684c10d62088c01a80d304dd00d60008115000e01ec02a80fd037206f431e805900be0634261805d098219b439581c1006a101c027813501c2050c2618009016a18f432084c10d6206ec0dc819703a6023c11f822984be425a047c9a7011e25420e9c1d30a4208fc4f341978986002405a84810982188c131819703a60b144aa8077142908964a9807713fd06362fb80bb0aaa156c1734115800201542fb807b01fa18f408a85590ae5045603d800100aa03f436540d387961eb441440758bee034202fc00100aa17dc03d80fd000e06f40dc84bd017615542ad8661177a03da02ac059009e000403d8643000e18f40dd80090c8206f40dc805504e20a4c05b83cb079a0e841d7882906c21e243d6805f017608e4039c55b0cc1017e26782ce80ab01640278009037a06e405e805f027a015403a80d313ba26a450089f912a606a41ca85eb050a063440d8073131a04540e089f706d20c349108da71b1a0b146c14115823e08fc0e940d380ea015402f8009009e02f402c8145027e034c1a68225022a13d2112c009017a051409f80070376047c1278a29141e106c19386c900b605644e540d3801202f40a2813f02c2034c11281c1023e) (ReplayFast.packedGroup 6 0x11fc1418455037a01ec0dd847306fa03f4249803f0919124e03d843506fb124c03d837c8927121423f828308aa06f432181bb0bee139c23984a3091b12041388a0488ff000403d85f10b510a0e000807b05060efc2d486cc850700040c181bd00d6415c23f82831475121603d8411082a10ae215843488ff11540de834920ad11d61df85a888e715ec2c0905888d30e9c1494455837a00040dd8d3084a7139412987f2851f200c22f84e9087a483c953426fa66a1e1428b848b18c1092e147826f0796092a229c53d024d103637685870b221392158c37b0561031625f80c4880b19ec657429f89320a7a157c61b26ea12740118497081a0abc202444f84c609847cc444d84c2163a14ecb791f91013614e84c9009a036a053c0a727d5112600f8b5082b3007c0ac4447848a08fc85f44358a6e0342218c4270c96015a216cb6f01f110963ea80db27ce0f3c9e1442380024d3a20ec0690816106e33d8069036a116220cc3491a02488c927440b8cf611ec23a85c50485027e000809e847319ec04584790eee08e42dd8455000a103441943fd80ce1d821f7c52901750df6715837d08250f7e00884b687bb10a42db43d388e20e021e4c34916610e3600b847107190f0e23883b597360fda1d9cbc107470d241a29054872f0d1418d4395804e0dda1c8c24517a90e3e122823f21910e366958732870f00540078f10870b00640098f148703005c1fb437f8822105429c85aa85930044164437d885a02ea1b8d40d10c90dae11f88570fd62f821b3c0cd17ca238a1b1c4650d1d0d8600a886d10ca201c45291b5010a362402281c886bb36dc733432f8dca1e7438d4297852e0cba1abd09f207242d40858fee86a743ac2bd90e2869b41c481091190216454a1a5c8c50aba02ea195c2410fc10ca69cd80f0861f006c18743258c621cda190c01b275d0c5e1f28465253904fe16c813e81d300141a88b770b4203a40b34315858a099a187c63d2555075e0eb8c4500f230b461e81f317a10c2e42a886d0c520a8694183bc83e7119c051859303fe21b40fc82550779075e03c8c2d17a230f4233859310da215461e862903ca0ef2051c467171a18a203cc1f3062e18f40518c4503ae01e46b541d7987a08fc0868bd0814707cc18b8315187a2f4400c823f061e075c609830b185e0a8460c83430146304466684e9003604d407b82bd17f646f2185c639005a0c2a0ebc1f3062e01a40eb430f987a08fc0f9831717a2006431e863b00061f7c60b91b523120af431481ff03f209541158333057230641a18c130036333a164c23f0e2d07ce1878c3d17a200648c683211ad60c3c61e8bd1003218ec3ed87df10b246241648c45040a097c44081f3057a0b9443782b7054a3062164c30f059230f2190c639260d0c7e00191b505910c5631c830b10f6215c61e8bd1003218f40448315004e00b40178317185e31141508c19123e0af400d8135199e3ac41eb862903fe300218bc6490c8e3d4a18acc3d17a20bf600c87e885430bf4150430f8c72009c185d3071ad50ba62fd811903410b9e2ad85c48137172c93d83fd0136117216ec4c90b890b3e193858a85930ddc9418628858f123c13191de8543082c31d82e919f60ada14fc4a101750a6e2bd82cd10da21e416b8c5084f30a6c0188278853709ec7b0802b1db109ee017802d04f50a2e018802f1ecd0a262128c9681d71f64075819e850f196c86b4285865a321a141c283224e160488b42838afa15fc88f4265804e099213dc0271de109e601680291dbd099e120870284cb000c3f291b51241097632d90e2849f191c33a423b8cb64502114c02b0fd1089e8f58c1a844b196c8584151844a05447cb422584be098c873421d88ca4e2c1fb84e9082e1a22104c47126b5074e29e8621078204d4028c5ff00a1071e02c821f043a02c20e0c23f1f1506c6010864d01570b543918cf904ce02ac0ef41978c621cfa030c01f00c106361e78704826306b40984185802a1dc20bcc5e5072d057e00b865082b3109435940478c3e011a0a4c649236d050e1b985b8827f144c3544115873a045209cc4c70c1504ce1d4862681e719242e640f180320fe206cc5f11ac90336324919481570c8c1e1409186f61c3a047c6ed0df501be3a586e30c921c641c0919480c71cec2fc873880b30b743d1890c80ab4c0400593fd00b9013e00c824110aa21b48d381cd046208bc18a827d058a0b241c68888806b015402e40018002016402780350c3a04cc2ac863d0aae18b402bd2ed0cd9013e02781bb011e0224055806f00ae133c138809080af00d402c80570a0601bc055808f0112013c03d80bb06c2018c1be809080c706ec066405780de02ac047808900ae00d4027800100f618f40dd80090c82131c2e280bb0486018c1b0847f01b23314066809081b34d0421980d880df02ac047808900de015c02c804f000201ec0dd875501e202ec2fc8271138e26a45008a070aa2283414584ad04760ed2078c0ab0c3e03ca047c057000201ec04780f0822718f429940f180de00d402c804f0002002407880f30bde17e41b08783022602f41d08292822706ec0dc827113ba15447c782411f9d03ce037805700b2013c000807b0c7a02ec2f4863d001203cc3b2867081e701ec0dd827108220dac36f40f180de0164027807b0376002407880bb099e))))) (q (q (q (ReplayFast.packedGroup 6 0x5f44fd414581b200040de806b037611440a289fb02ba3dcc0bec2611efd05762288001037a01ac0a289fb007e057412f84c301ce025c0be41458c8600fc00080d908a205140be84bf097a06741ad851709a206f431e8007080e0ecc0a0847f025200d41a28203067605e47c08019140a26a44ff802f0b66210c1769324833b06f4000863d000e101c1d98141006a0d3c1a2820302f23e0400c89fd13fe00bc3f483ed19990516000803f028200d404b85fd028e05e407d814482f30d1412f8f80828b00d44d484ff1419050601a800103763b2a06cc001037a01ac01a834301b200fc0a0817d098612fc31e8007097a101c519814502ef06ec13889fb02ba0544233834a828b05040cf8133023218ba06cc141006a0d0c01f8001037a01ac03d8643000e18f40dd817709a2055412980bb01b2130425f851f080e28cc51e8a3113f605441f68a3709ba28e42a18145190a05e43608a42828b00d41a18001037a01ac01f807b0282190c0bb8155017612fc518825301b228cc0dd863d000e101c28f89fb02a20fb451b84dd1472150c2608a3d0986255c00491bb02ba179c0a2867103fe0cac237869882ef050403d80a102ed05e60a08035068600040de806b190a067c0998a4301f605e20a0c035068600fc00081bd00d606ec2fb85f10bfe025c51c8a3b0282264413889fb033a134c0708a36833b06ec226829c82fb01ec0bbc0bb0ab6159420940eb8be205da050c00100f60024320861f0b4e379a04bc64318ad00fe04b803f077e10542fd853902f9025e04b803506860284000803f012e00d41a28f8120ee123c19f40a1800200fc04b80350376028407580e7068a06747c040eb80f6000401f85a90142298c04b80350c8606ec27284e701d63e04829819d84be09c450040eb8002001c004875d0eb629ac534873519660ce41528a168143025c1a18034807f1904004845d08b200fc05082e70829028632080090142116204bc001037a01ac01f8a35012e0024320845908ba11444fd80eb082905de000807b0c86169c0aa80ba81d700240dc82e70ab6102c264824d12ae278c0498072812f025c01f819d0385025e0048001037a01ac00380eb237628d401f807b147608042ad831b0bf202ec22889fb012e1cac1a5843902ee28ca1a5c1bb089e3f0218dc001037a01ac004800701d646ec0dd8271063508060dd8271000206f4035864309ce039c081c9fb04c20802075c0eb007e32143218119022e1cfa01fc001037a01ac00381bb001200fc081837d074611441a58a35237627ec1b783b914763804100c001037a01ac12f82008773000403d85f50b510d2e01f834a874732140908735023d0df6081803f02f6048408f819d0e6a114418d834b867e00d400081bb06860d1483b90531f0209842478a00867f00d40008343068a422218dc001037a01ac51a89fb06de025c100cf7f1f8208047ea417982f2289216ec035068600d400083451fcd0676000807b0e11040e081803f000201ec23a86cd020700fc0be87d9033a0ea41d6814701ce00040de806b000e002404c8a39144a27ec081825f0a8105f60738001030600d40de806b000e00240a38a3b23760b740be85810afe407c1cb8fbc82fb0c6c2be8fcd02fa40a218dcfc502fa409a16ec001037a01ac0c18a3b01ce00d416e8fe706363e0216ec2dd1ef60e5c7f042dd8af63f7c18d8f78828f039c01a80010c7a06f41a1834504063f9c7c084b1003200441d983b91e15039e0008183006a06f403581bb1ae628ec1a18eca807f00040048641007e2dfc20a403f8c82002422e84590b2200fc0a38410807f01ec00384fb0c6500d601a848101ce0df403d8001006a09540ab85a7007e0b74225829e85bb039c1be807b000200d412a81570b4e00fc320800908b202e4169c4c9089602ea0abc0090f2d039e01a825506fa00fc000807b000e00242f785a701ce110416980bd01720b7429281a1079649940ab42d3890200d2073c03f06fa01ec00085ef0b4e137401a80e70176190c0aa80070c65039e32083fd090100d601f8001037a01ac0048641037200d4073833f08b20d2c2ac840b05a50d2e1be80e7001200fc320833f08b20d2c0bb85c486970df4073807b000217bc29185a6867f00040de806b006a0df4073807b0bde169c4fd803f0a3e1ada169c24d13c608fc12290a281cf0df40738001037a01ac01a89fb06fa1a042f98af283134a3c1494035831210540c4833f06fa00fc22a800100f6190c31e85f101b2169c2718035141a1d6450582d30abe1c3405d87a509821012169c189067e1a0201ac00106fa00fc2f8864300f6169c271834b0a3e02ec0aa855f006906261be803f08aa000403d8643000e18f40de85ef0b4e137416983a30312036407e84a30a3e02ec0aa8559006b001c31e8673006a034a0c4c37d007e002432084590312104219fc37d007e1154000807b0c86001c31e80090c8206f42f985a7091a137416983a3094e116419f840c894f01ec00085f30b4e137406c8e9f01fa128e4ff8a0307da27f2246c37d00f600042f9848c8697002432084bf069512362d386430c6d0df601f837d0919124e2af874d0ace1982246c64100121174000807b0c861274242c41308e715d4652437d807e00243208de7050701ec21a42538c8600243208252807f121423f86cd090a) (q (ReplayFast.packedGroup 6 0xc341b486968133190431e86b10716318a03fc4bd065a014c00380f9248201fa04bc07b0bee156c05d80350002002407085cf09ba125c2d1405d80ee00fc31e8007056617dc01a800100f606ec00481bd0372025c05d84c109860174136866d0ea2495c1e783d7034a0d540b4809909ba1c8204cc63d0cda1d4400381bd03721d2c3304097807e17dc03d80070c5a15642aa80f701ae0c9c02e868480ef18f42fb807b0e5e19b426080d08087010c1cf810e80eb08fca01405186a6438201fc07b007d010e00081bd079a0f541aa404198d202ea01fc49b086900d601a8103007d00d601f80350686050201fc04300a200fc3218009008201d439f86010f820a4c05e4075807e01dc0cd8096808300040de806b008628d4028803f0112190c003800900ea290c39f873700ee0ea404b81170132028405386770ba2255c02089cc814300040de806b007e010c03a8a4300a228e451a85e3011201ec00489fb01720dbc1cd9209128622f42ce8a31099a158c05d4075800200243e18af31039010e028803f000201ec32180430e7e3a7c2fe8c67076213f406c80ba808700040de806b00a228e400380090142025c08b80990a8e00fc05989fb0752319c521839b0bca02a44ab827f0bfe01d4044807b0c8632942ba8a310972010c0658813026224ec8fc87b70a3a13442b585a71475028603a8001037a01ac0288a39007e022403d8643000e00248dd85e70142319c521839d022a212c4a28ca524121d4408781210ace0a7c1ad865b01cd028600081bd00d6014451c8009000e46ec2f38075007e02241c483cb079a0eac1d3818f13f6206c425894514861f1c51c85e70352000403d8643037a06e465292090d8228f4333912b139a0b8c3d4827d14220db46744075800206f40358051007e00d403d864301f601d41768a25012e03ac03b8ca50ace06ca04bc1bb037a190c2e383a90e6e1d441844077801211a405e407581f6014401f807b0012190403a8077012e028422c82d30fa90286028864300ea025c2718001007e01ec14f855f1949025e01f8051000206f403b80070c8201ec32180090372169c050845d017632943a8849280ef19043218009094211742fa85f30312055a03ac001037a01ac0288a39007e01ec32180070012039c1ad84e70b520ee40ab91bb052604241d38a2480a300d400081bd00d601ec004864100a227ec03a861d0bee17bc2fd824305260e9c512807705da14bc0734077800206f403580750bf2290c01f80890012001c2fd91bb022a212c4a28849117a17dc02889fb05260f3c51a80770d7e28f41ce85ef147617643db8757148204e451984a90872124203bc001037a01ac02889fb00ea17dc2fd8293074e28942fc8a430012001c8dd839d0bde28ec30e864100f6090c2ec803f011200d40dd92091c022514176884b022901d600081bd00d601444fd803f00f618f403a80bb00ee133c26680cf01a619c203bc001037a01ac03b8a3500a227ec5798a43007e022400380090faa02dc4ab81990b3204642e889cd0132010651e80410d7e086a03bc07b00ea02ec00081bd00d601444fd84c3098212f44ab8a330c7a06ec32081b900ee186412589e280eb00040de806b00a227ec57980750c860cc203ac001037a01ac02889fb074e047404b829280a3014401f82550012047405e84fd00f601d204bc55900f603f40dd81bd0a560c2419186ca80a3095401f8001037a01ac03d805112ea156c04b80ff0bf60ba405d83b1028d03fe03d8009017a13f42fb80ba812f00040de806b0625014600081bd00d628941c98255007e01ec32181b9025206b41888051023e048c0cc916114861f1c29580bb028a051c2d481e3147627342ef85350e7239b413082572412251c44d835f047a0a5c4f14051800206f40358a25006a01ec003800900a203fc17691bb0b8e17ec04b86b7028f00040de806b1486095401f807b037605142d48a3b1c020dbc3608a35098228f20a2c0090c820ff424c84c90171025e01f8641260e039a028c393006a06ec0dc81ed1fb63fa4802825b00a206e40dd8fe9062206b401a82c106b9014618881ad0ede08f41ae403f812e014401f807b092e10d204bc03f00a2127404b40eb800e00240bb809881b3190c3a7873a812f00fc000807b0c861212028c1bb04e2036401f807b01d6025c0738145028e014409041478bee0fba04bc03f000201ec32180970d6e0d6a0a2c0eb007e2fa400081bd00d600fc06c80eb028a05540ae864306b6051a0aec007001202640ae85f70bfe05de51c81012375057603d8643086a1fec39b4155807e11fc00081bd00d60b744fd8a3b04be3d9c7ae85811edd051601f80eb026717f425240eb807e11fc36680ea8207196c19f40eb81ce03ac01f84bf0c7a001c25e8407098611fc00081bd00d604cc0ce8102826700d400081bd00d60d0c0bb8a3281d7036401f84c3000e12fc02e84c10c3e18f40dd81b903460f341e7850c81b303646428643007e17fc0cf811902661cfa06cc451028a036401f8035000201ec321815d02fa05040bc89a901d6055404b818b892e02ea075c035067600041018141086e002432080a101d6116c11f8a0513ba17842218a0b11fe237400a87dd0962062a0bec001037a01ac0dd89fb04be098c827415d81b200d400081bd00d606ec7c08f73068a) (ReplayFast.packedGroup 6 0x1b5437c80631fb63c04828801100524bf48c582c52089013e02a9033013e1bac3aa8de51bc201240a3905109de013c0a2409f80aa40cc3aa8de51bc20124825809f02a64134076905082a7027c07e904c828f1bac02480fd028b046482641418caa144c16c939e80ab015432d903f0df23c2407bc23f07bd018e37c842700c5015602a80d881d71d2c371814080ab03dc02a80eb1996051400c865b028e421c7f2833d20b9051e29e883b210e3c2482e82050179051666586e323da1d2c00c81410cb6417492e8fe48283188429e8ca481d703ac665413b89d204e616c80cc81d7012409780eb003247b432d90871fca13bc01888c3254d04de056843d116a472c9a68eac8263091c473927e825f1bbc180853d076e245c1d240f780aa03dc07fc6ed0a620d6c6c240eb913a0b6439e890d05f6056a02ac0d901d603fc665400180020152095c0010fed04a600085bc82470004667412180024c0208fc001193d0476000883c823700047084119800248c208bc0012665044e00092aa821f000456e410980023092005c0010015040e000864481ff03ec024865b0eaa03fc07e908081ff39d427790811c06381c027c3e5114a013a07ec24101cd03ee00086a681f30af493840eb81d603de32d907a81db119402788a523420f946c487c5087a13c427984ab0bba47fa075c6eb0df5039e232801906ce13a418b80e5a5861e2c15e890c81b3196c83440c9800a1d4a05ac00105ed01ee233859280bb177406440598a2e2e2a024c05d00f6084402e807b0092418c02c907500f601742a283c51e0a005c7ef80290169016602e807b04224f641ed80d1060a016206bcb9f02de05b40368215059d01ee35d807a81971d2c371864b266a032c5ce83db0a6e085407081a700dd033e000929881971e1499a85f7084e19540fc8d770ce64e3c2608611034e11f4201407ba072418c03d9075019e07fc06b407ba0c60364065805d0dc641c400c807b0e960f6c068821501c201bc2748b8910aa35ba070c80f01622cfc0fe40df8dc602643a58cb903a2145c15e825919450366065805d03fe03460fc87070e96192414a866e8197032c0ff80d120ea035e02e807b017a083482b40d3857a0332068c0cb00f6017432788b700320f143a582191a3a3f7c5ce8f05086a00a43d088e305fa13a466640cb819641d4067c07b00ba00640fd87f505fe215443c8acd20ad032e02e88b703f207ec83b825505ca0bfc67f9056817b13bc00c82c51712198a031c0010dc61d2c612878f04260f34191832700c61ce4486822d0f85029600e822104a24e741ac80a519ad02d62b7807a80b301640e380b10db61c1a059c4e901530b8406640a789d20332050c0cd0562243204cc00103d5025e0128752812300840db407b811e41ba02ecd332091016e29e862103a602bc1e0405380024b8a021c8391dfe1d2c31f8041207a0f147ec8b9d005210c402b9037082e004c37d81d5207640d4021821500a607f4172880f00de13a45c483f910f2228c15491cb057a135c19785171a39014e31f874b03ea1ce40318af30e922e0481c404383f24fbc38340418dee313a01fc45b1bce3aea01ac00d2429000601a800126f500d60008283082900262f783d8800f3ab43f14001806a00240038001008206f40dc8153000202cc01a804100f600fc200813701761564209403f807e0004059804100f6185a01fc001097a04aa000c07b008617dc0208559017618f401a8007056600fc000805301da029c1b2890d0a6a1452029c0350012001c03d80430bee01042ac80bb09821d440de81b90e261982021c413006b010403d80fd00a615d2004c0410ace00fc01a800100f618f40048641037a104c2fb81190176130425e805d02c2010c09b86b106f6025a021c009007e104c08c803500ba058c0b0807b0082159c2fb80bb097a130408d87510802024404c8399026a02a401a813d000e00240dc80f900b6010c37b83cf031a495c20f405d806a05cc00080bd06ca010401a803f0826046400480a102d201ec2b385f7017612f4260863d000e0acc0dd81b9049a026409a80e106321cac33882910a6a0c7402e84fd0b4602d4072807f0d8243fa05ec04100f6159c20985f7017612f4260863d0c8206e4358812f0491028603d80410ace104c2fb80bb098200fc31e8001037606f40dc837906aa0f3c33881350929014e02980a106f202ce01f8035001202ca054c0410ace00fc01a807b0012038405480bb0167064c2f88162815306e425e84c307e2029e25e84c10082000431e8641026e1c3465740a1807e00d400081bd0326014c093839f06a901fe130825f0a410176003863d081200044fd84a3081d0106020803f0a520172020c07f00f618f402e85f70081025e26f83cf06a901fe03d80fd00b9010e00081bd06ea0d5201fc00100f6190c01f80fd00fe010c029847280ff01ec01f80fd0c861cfc39d85fd0ae901de11f801527b501763218001194900fe01f841280a700d400485f10bfe05a201fc07b0c7a17dc01f82cb022600fe01f863d000e0acc2fb807b00ee01742ad80bb012e029c1969213097a130401a81b900fe037c0b9813b065a014c000863d0c8206f40dc86b106ca088c0588389013202841f483e307ce27bc4ef895105820afc34b40a780f617dc0c540a1944e285430a8a5912b6))) (q (ReplayFast.packedGroup 6 0x2ee213930280b7016c08e407983fe02fa01fc7e9026d00060a080011ce20bbc03c85a10fda208c0c3815b000200fc7d98477097a01a424e80bb02b205f203cc03f00f203640868f7681b301e40178110807f000401f80d90032208c2d087ed030e058c0e08f69172a3f220b1c7ed0b42122c034801902d1036601f8079032500fe00c83eb00f2000433e875503c203643f688230b4201a424584bd030e05dc0bc8447049a00fc24485d302ce058c199817b03163f1c3d98fc904e20b142268c3102862daa0c5c02f04be202a0bcc0d90fda23bc0da41778b421fb4411818701d238d206cc079000205dc7bd859b0de23392000c2ef021a036400087ed0b42208c22f848b00d205740c581791f0e3e4408e84ef1dba00ac996418b801a048a0bcc06902d3097c01791e305d605e2000c00101b2332a0aec67d0845036617780d88223005411f88110fca21b45cb8f7e81d301a407440d9821a03640b4819b00d204440ce815d0315067608e838682bb00bc25887e5203221b40ae41118336208c22f87ed097a01a42d0816901b20064088849d0b9e174c244819d0cb63daa0cec67d005e4a14996869309d2196c40c902e82d3036433e819b0fda1684034819d02d2402c00a823f172a44420cec0190cfa1fb42d0806902d2122c11f819d1ec62e547d641698de60d440b485fd0f1106768ce825f02f221b40bd871f045505a69588351262605a20cdc0d90002066c7bb8fdd002a41a411f8d0e833700040c9c019047e05dc7bf8b951eb905de00c881081b3000406c806903a605da06cc0d9054604740c94199a6b6105c1db41938cfa08fc32d83df1dd200bc60b84230a5905e6017825f101905de11f83df0cb63c2206cc00102ee05e403480d882f30364074828082ef00040bb806902f105de000817901d2056c0bb417999e2064c12f823f02f103a6074800a8327196c7bf400189a20bbc000418f802e3e1a000c001031b192c08f4001800201e41124001802e000403c865b1f1e46741a1902280030bbc03c8001021a0892000c079031a063c0158031005e3d7c76e81350036094421784970001063600b818c831f01e400b87e50fc61fa443691cb1cc619f4211818f01ae13bc866838f172d063e33e842301ae1d0c7c88ea3219106368508f8b0de6097c8ce811910da1ccc85f418989d2134c216417d83820f7c773417982da01b415e8333237a475c11541778cb63eb20b2c02b005e3b8a03cc01500f1043632581650f0901e6177817900f200ac017851880f3043417787e502f219f4211817702fa4cdc32d80791fa61f447d6407980f21f441648f3482fb07840be41778cfa108c3f2886d0fd2231c177874302ed05e6177810d0cfa1be40bc802f084620ec28b81890317196c7db4189805e06243fa8bb710aa196c290823f01ae23c40e64189805e23ea0bcc10d05de1f943f488a7118e07840bc817d82a20dda0bcc67d084621b41778b8702ef01e40ae8fd280f321b412f8e5b00f2047a0b7c8450399057611f8b9682b70054408410d8cb605041778fc9023e192c323914122ce090408641418b361b32087c23f25f903b61a280ec820f215443681c92506396a06fc16f060e188422985ff27e902d6014921480871aec02140558de60504087404f847e4cfa021c0b50086015482a804909a2013c06f81831cee41b403583b3020d051e166886c820f041c7bb82c720d1041e1e28fdd206e4bc470f81a117f2041c00a921481bf013c021805520aa40dc07d80df002219d478140dfa0ce09048ec82e505f24ae496482bd20d6034637580d10e96192410a832f01c10156106804e8087012406f804f016a015402140df809e02d406f80430092134410681471ca6056c845843f068a482a0adc04902b6193c08d8c991a3a1d2c28b8537173a129405d84110f42105c2ea84e91971056e106815b028d041e082810725ed056e9788e1f0f86193c08d86e3193234743a58517173a1ce405d82e501e61e8415e83370ba9051e83081458af60dac09bc8b918b9037e02180b5009e012407d805480df02c43ce82df121901561068019078a051c02a806f028a00b4926405580aa394c72f908280df4bc41ed86490e9603445ce81ff042a015c058841700de13a406f4043816a13440278049078a010c0c18e6d041a410c05681371ee20b1c81f4137a08602b403590351bbe376c04492f11c3e06843e1903f17f233cc2bb8d170f6213bc27584ed103641043fc86e30082118409b4043816a013c02480fb207a11941f984ef20820104021891a82af09a49a94155804e4852076c027002203b20a9c2c5002209920a3ce5f1fc5051672f8f7c81af1bcc08c40b5811e4194027903b028a012406b905920fe397c05a9079057a0b14323907d0dc61d2c0798b9d086a328a06bc01905fe035c5978fe11e0e00a417f86ef03f607f40ff8255231e0ad48f1414580921bac72f811920f103fe1a280eda4024c2c8f140b580320d1405a82e5054e21cc43a91b52312072c9418c50816b07ec0fe81ff04aa22048eb8c50813f08643be40559cbe416a027c04900aa013c05a809f04de414a05ac0552066411c024804f013e414c00c80b5257a414205ad0530af600640758fdb1a3a145c63b92a925f600a42178f00813f015482580ff009f1bac02a9033009e411c05a904d0482) (q (ReplayFast.packedGroup 6 0xac0148fe884ef0a1413b42a5890e42ca094c11303223504094837906aa0e7c8cc41f784aa07da14cc67b0c8e0a6214fc57b058d0a7617282ba839f003c0e74297868a0a5662d800f23c10a1e1838d4e84d30bd41344285a7ce34920becee3005a05f2127c23f26ed0896277921883cb15ec0aa40c3847e077a04fc2630729010604f83b68073023c01c8e710d76023c01c9093011e00e48568467086e0a8c0208f15001e4e1c01483c51fe100e635d80c303ca03dc008808f21c6119c11f80a3270e00f401c893083cb10dc1518041011e3c9479d838503c9030e35d8225049e030a141c6db2701093e00881f3011e08fc10a81df0505030e1128011086e023c1278e5f0482041c06191a109060934235893d091610548a087350d8a314a127c08f03e644fa112c4370546010404781f30d763cea0dcd1c705ca030a0a1c23f002a0dac5f1847111f2201c3478143010d058e112816300f31be40528078813f06e43104079813e08940218285050e01e400b84671076006c089853d049d01e6128848b08ce10ec4588801002e10bc11f80a300f20212143c14121390a1637c80a5013e010c0b78284849f093c7c24285844a33f48698f95211a436c11f84670e15093e9e38fea844b02940f44135826a1ee420884c327f9081628b8bb683d31be402081e9205a05040f4c09f0082012467e8205212208fc00d81131f3243c468781111ffd077e00a92e70d45010637c80a5008106de11a91af261d025617081b68083027c020809503be010c00b846703d220ec128851709162edc21d931b116a46bc8e584d709d205040f882a9057a006c06681131f2107a62338017005e22b498d41df814a077c02041e588ce4b4c1de81e50145077e04781411ce100fe00b803e812b01040a080a5044901060208cfd03d2093c04a81df08ce005c0389387107614f400d8113034d077e37581030cf2119c1f9801709de20ec41c853d200e4404150801b02263e8204ac08f050a43f41a2808f08ce005c9698c5104624e1c11a823f212600740ef800b057a01941558f9b10f202546474285811e119c37590f9020619e487b82450e1605bc7cd424f813e0a120f4ccfd0082027c823801b02263e5c0f486eb21ce040c33c80a50222439484782011a263ff20f4c01b02263e5c047835321d60d1416390e6811b08fc11840718af6119c129939900e1010604f81e9049e0234143846b052a0a7c187804126be414214ac30f208d0a1e046830f05390236143846b011a0fcc27784ed052e00642c992d310aa23dc1208e5b237a08c41b1868d05820d143c986bd0cba24ba046cf97011a0294847408d88d600541508ffd0c42122c236893d263602343cd4287850e119c14a42a1805a329c9598003117221b44008092853f06fc1878042853b1b5c0214297814a3a2a14ac3f309de075a148c7910cae194c88042878c8e4392142c0a5008507a6217841109160294047824f0c92191c142409f8df207a404f816399fa33ba02cc2e500b1027e04f8163014a07a409e808f0a020d5a0b1c09f03d20a4204fc09f050e00641a18163052707c40f79204850f07a405f809f813e0a4c143801907c10a1e14a8019013e08fc5d9876f10da0af41438b88852b027c08581e9027a023c7ff9025251a32b41a688b7204e2e1467a429383d233f48704291814a42aa143c4e90641027e21781e9011e45548e88413165e1cbc04f4285a12643ec87b82c5048e24f400a842083d31be40f4425d8616468449e41e999ba07a4047912319fa0a1a0f4ccdd014a097467e808f002e119c9c382850cb607a405190c0850b023c8498467047e164c604425d811e45045d6825c8507451445b91428503023c11d90e284ff19a43f34257a606005c20b825684fb046433a426d8b020d246e3426985a20ada107c017041d099679f81a5229d027e127809e84b719ec98342598052493212bc467234a3172129cc5d08ce22c48cd838084970a149094243868a494c8f1887905ad08f600b908e845b19ec32381028447125c9bd4219a06a098c10c421b8246413a10cc34923c5085611f91d905ca500a109c343253508461a2929a840b424400c90e083a3005c0e84203a162004c78c4201802a423a0e3c00f038d07d600b800f1e4107ae0f5801900263c3a0f5d09d00223cba0ded32f0379078e7c180191f2d063e00a818e83bb077476e80191dc5077600880131f0d076600a800f1db9075600b8ffc83a7005c0078ef483a3003c79741cb801e005c7a141c7802e3c0a0e1c65b219d06f69c8908e8377005c85841b98916105c64641b7836646e20d5c2bd035506ce0ee917b03bd06b616d87fe835700bc0ec41a79f4600b48044093927a11ac39980932741069601480fe810721e4436834504620aac11a808283470d1416340a5803a029400541078482041a068c8b701a1062e371818a833f005c1e1409b898a026a031c0cb00c5067600b83868337005c3e741938356118a0c5c64d1fa1061e0168d2882fb3d9477a417982f23b840168ef282f3009c0148f6282ef119c05192d3054105be00d811282d313bc961416386861f9402f88791c19056e2748d4282b30b140b74141802a05043f2885506ee0794314414183de07a41b883bc826f00ac7734111823a094421787b9180e4cc206ccdd926e6140a05fc65b2271) (ReplayFast.packedGroup 6 0x3e2c0e081de8163024c058818d031e1d247c38f9109de1fd43688f7119fa0f144118edd1ebe117c014932c816333f4049818d031e1d2405a80b11ca60c7c01483c51ed902d60618fb881633b8c7298eea8127023c35d814f03d2024c01c80b1009a3d1405a8027028622dc97c91528287023c01c81e91e8a051402640938d76053c0f4814302ce22dc0c181b9004e067498f80030fd221b440088b9249a024c85741b98306009c85590b7002e000c40081a588e218320c1cf111e263c5c00b8465270e0f140168eee82cf053c0f48167004e06743f481830342009c3f48183249a42c20d0c263091e0a9a0c1d0ab243e42ea0b3c1e91e223c4c1128f1a82871aec0a781e9028606740a58f3f03e63d220a5c027063d050e0a5819d116e1d540a187d310aa21e448f80d187b60af4068414382ce1bdc0c181f302863d1a0c1cf3d1e72123c12e4167833a3a6c04f8b531e8d052e061819d013e052a0a7c167029e33f404790c104c642b478a8017004e084c81d87ed09160a9a0b9c23f06c24d0a0b3c14f19fa1d240b382630cfa06740b9818303421fb441180690916117c15484ef0d264cb46538027078a3bba0d0ceff206e009c27782d083070d0c1098e41004e21b43fa8f1082e7098c78d8027054e084c24587ed2081059e8588203219a3c640abc4ef004e36720a7ccfd029e054c3a487d310aa009c008867d013e453497c823f0c524b3c8b881d703fe117c0fd81f9050618620a7c19d0e92030c0a5cf57047e343c1e28efa828b054c8ab41019f0e023c7c582251f21037e0078f128173023c7e18fb11ca63ef2037c2af02c501ae0c881608013002407d820d00d60024177806f22a600e4890406f80120bbc35d806b01621bac03781630172397c7a282df203d02c689a8039221901be0a7804c80d702c435d800905de08340b1819d00de01ac05c81f302c63d1c16e902081631aec00482ef041a058c0ce806f017244dc887901701623cf2037c06b001201bc72f82ef041a058c05c80df1e620b7c80640df81720bbc3aa8e5301be3bdc085814281bf1d540dc814280df1aec00482ef041a058c0ce806b0172090408391d905ca01bc797933d201501be35d800905de08340b1819d00d602e496487e500de3d04014901a80d702e435d800905de08340358163216e428c7f9819d1e2e02c674d8029008602c490a40b981be14f4143406b817201ac23286bb00120bbc1068163033a34649c384ef078a01bc78d80291fed01ae05c800905de08340b186bb1e22427474d804302260f140358fed0ad20b6a05cc6bb00120bbc1068163033a42ac23883c500de0d5c85d806b0ad2243a058c56900d74bc4032815707b602c40a5806a80df4bc40ab83db00dd02d600c80111e7101ae0b981668013002403580b9016a0834021816301b60d2406f82e700723ccc13a900e81b7456401c9126816b01ac05c820d009901ae106806b016a002405c816301b6037c038801901ea0b2c0a240f58032085206dc04304ca042c06f80f4816b02e4004806b041a010c1f58163033a0acc06f8259016902e600480b8815b0d14046406b841a002403580b901b6010c0b180ad0d76442c11f8226815b010c1a3857f05c63a6c3688517106e05340bd86bb015a0baa06dc0090172010c06d86bb2229036e74d86bb227902e60908067093e472400d841115ca055c06d85ad017217ec13583c5034102b609382e500e901ae00481a5030639b4035804302c60acc0568e1f25e2037c0d08bf902023a6c787800f016904060b1909f21563fbc17182890202092c59d42b3a1523a6c85e41a5824247240118517213a40dc17190b281eb07cc8134009841a03d4032812b023a0674004804d032a445c0f9910c832b00e410a9158809b0acc850400980ca0474005930704b6127c8e48009009903d6032812b023a067400583c5032a03d40d28265016a05140f982cb85ba3cc205acfeb1e1e02d484f4265a15207cc88f41a5a22a402c797910b005215ec01a40f5832a0f14032812b023a067407a81a504ca0194095811d033a0852132c1f3063e3d340149026834b019408e812b033a03d40d2825980e23fbc1658f12834b019408e812b033a03d485e8ff904b23c7207ac065025609940d282e925e20194095834505d615dc0ab8c9907b613a412580b102e603d415e824e85d7404c13a8f3885d30bac0d2d0b31fda06947884195878a019408e800b260e096c24f91c9009b18e42088527049601342c6842a813742748058f2f00520dda026c065032a04ac22b809b009a326c0ab83db05d203d42c5816685d7407416e8f42828b40440a2900c84cb099480c40478be2011a174c17502e6122405884c5042e19c2173d117203e489c7a24275847e09d2171ccf525ea230417291892569002624f84110012472216fd25317c50b76014831e809b02e402681f8847308e499a42db805200d216bc02725350abe21484110892111415742d3804e1fa446388b9114e0b4c34f909e85a719f42118b87214d0b463f287e9199a1b4481b42cf805600c477742cb8052090a164cf870216037c7af42bb81be3bba15ac02700563e0a159c03921690ac60159214816b15ec05a42a99e220a9e01381ce8253427c7c490bd02c608440138f12811708e42dd85c301150026032819102521d942c68008850b)))) (q (q (ReplayFast.packedGroup 6 0x3c343ad80d4806b008c0089099213615ec84b8263091e0b1c61f91f5066622d4846806d23963fa4016803501924a9c277908e80ab056c0664023816a008c000805502c6018c32d8001005e42e485882031e32097c98f87df0fd2478c5ea88f71166229c199823501b20874863405580020154067889d06660d44021865b217242c4863886f2346320205ac023016a031c031865b01864292063c6e9113a0b6432d90b9045a028205ac023086e037405a816301ae07ac1528345018d035e01787e91172070c2bd8c3f1d26429205ac0d70169031e152829f040502d68ce886d113a0ccc4374023804600048168023016a1aec0008163033a00bc3f488b9233a21b437580c7051a196c78c81190126431a063c6eb0c42122c21d811908ce031a05ac0230d7602d406bc65b037502d6017865b2162433406b84ef276e431a011c0b50cb6008c0e190b1219a13bc95e8c71115a080a011c02301b602d206ec02301b7196c86780c98af60a3c9b840b5816a196c06480db21710356009925323c6244c06a40db8cb600bc85290cd21620a64277917d218d035619980f92775034639991f30dcd032632d90b90cb600443bb823904e2431c12f86f91e32093406a824501822b3a063c011215e054439940b58cb602d4061d0b1219e005c74940b58cb6043485c403389de00643f4803281631fd44364011841a0042045c06901c501be0cd88b0809b11c41b040118022023c02690a100de42a4045909f0af63e140b18f0f02aa09bc0f5408b99fa0044026806f21523e1478780b1214a098c00780270fbe073c8c4848b0e66104420a808b214502c6007802704324292026ccfd0162023c008806f016a030c02680c701a2032485c800f03c9034614d8f888193032406f857b034503268f48128818f0a6c78940c380d2048c095800d01863e3c78c802701fd030e091800d01863e1c06383c51ebd031e76e81870485030e091800d0186009c10840c3824600340348263254233fc77782e503fa4fb41d083ad060603740b040b58022023c05a8f8b1ee21aec16440b5802202c4061808f004e031c860903f001e18ac1a18b31106a46bc8e580b51fe9031e00880b10186009c35d819d0421030e0478f151dba3c6477f857f04c6106415d40b1802201bc7c98f1d219e003c01387e510da084c1319043054e1ccc245848f2196104420a90bd0117155c20e4085906a46bc0614081868a093a039c24708e20212008c011002a33f41e28179063d00ce46388a7065100460398011006607a40ec8214806701cc0088cfd0446076406a834503c208fc03a80ad00ee093c172886d10d60afc16081fd04164fb4403892904e609241c48afd075e0eb471c875f178e310c5698105022a211c40d8033018e4882008c07300de33f47768011011e3f3435d8fbb1ca63f5c11f836b25ba333415e80a680e7023c037808103d201cc04580b1007203b47a240b180de0204039808b01da01bc0408073011607a407a829b0d763ce2045c08b003205dc8b1408b8d76453a039c08103d2023c037808b00e600e47a28011032901ce1a28e4110d624a43af91af10ca46d443691cd04c6078415592050fa60afc16082e503fa07ec9f681ff07121aec0398019234e0404950823705e638ac4428517244231dc6af408b80de02040f4808b013e00640bb8f4c811701bc04081e9011e036c35d809f00e5020603780d119fa022c00c8215011e00648b68ecd1eb2009c3e987df0fd2215443c8805199a247c27682bf058208fc05880c10c520cec1a18081040e064a045ccfd01160d1467e807505ca07f412a823310da1f4c35d8f3e8117453c7ac80c90f0a054c04586f522ed03461118cfd01a200640708101868a390443589290ebe46bc0f082ab055a084415f82c105ca00b40fe81fb27da476490e838915fa0eb411b82f3110a48840d481af157d038604780e11ea20f1481482df02a645ac029916e81c3006472983c5013e3d6c77e80531a263d52068c0d1068a390443591af10da33f415687d323660b940fe81fb041609cc10b86bb1e821d2c37180e081a333f435d809f1e85032e034811c8187472c05ac3470afe33d405a82ac8173145c97a40739e723d0c2bd8073033a485205ac29d0299026e65f818919e901ce1e2817c80df01cc0378f850d76023c850909d214a005c67e82d31e1d024e00782a080df01cc03788b701263eac0658fa51cbe1d247d3409380de1b9445b80730d761d2413e81eb0126026c0f9910e813709f40f581071cbe4c7c7974093a2323cc4885802725f101be039806f01261aec0f98fa4812701bc03986bb086e058c0f5814b086e058c0f98f2e80df023c03980931f52445c037809b011e443489191210cea02e4799406f811e448c7d4806f013e3cca049c07301263e9c04d8faf1f560f140c68fa50cea13bc0bc917c812703ec049409b8dd608b2049c0730136058c88d8f310126446204dc073078a063433a81eb02f208fc05a809a817311c40b940b5816a4be443693432251026e8888263013502d63fa87d31e6d02c611f885510da21e4314822b055a07fc0fb40938fa6098c120932680e7024c05881e900e63e2435d8f8703ba040445b8f8d08ca0f149c381871ebd01ce0f486bb03ba02d445b807301a24b7205ac0b903e602d2058c09301621d240478fcb011e) (q (ReplayFast.packedGroup 6 0x1f5c82e40ab808e008432d81210c9a02ac017802b1dd102ae00b81230fca1fa49d288c7114e2e1c843409b80a6062a037c11d00d20e0a02ac7e30fbe0d1492f40478042011c01b80550cb6448c00586bb2282005c06b916c80ab026c02383ff046a0b8401086bb0cb602ac2bd805522223174233806e80ab15ec1a2823100aa21b2055c65b05c20fd41ff82350cae002c35d81cb226200845ea80ab08ce03bc0cd81ef10ca08ba055c00b0d7602ac7dd409ba3aa011c32d83ff046a0b8432b800b0d760fd406d801722c633b401083450136044c06e409b868a008402493a51d6a20dc04d40dd81ba4f6a06dd10b227a3ce41a2802b001e4f6a06cc0850091026e04d8048808f193403f804680fb0d242c08c94808f002c03e804701b244cc892911d0af6058c00b8c5d1e6e08a445c40d9808e01f406c81631e6600ac04e911681b3089467640c98af6083a023c07d0016011c064916f002e035a064c0c90016008400b846701b603841a2857b01b232540db88b481c3002c010816302263d6c845802b235a4e9206dc0e11fae036c8ce82ed0af2216c0d540e19d26036445c816301da3baa06dcfd7206200bc8c2931a8193002c010916502c6005c7a58e9300563f0c3f28113274a0122023c07d008e475400580170192035e1a28293068a48040f691e28193119c00b8163270e00ac7a84047844a0324018802b01ae011c0b18ef6808f002c0f781f1240a0ccc1a180470091035e0b180dc8193005c2b740bf8056027623393cc80fb002c35d807d222a442c88681630af63cbc0e882b080fb008435d809d00fa058c0898f41017e41aa03ec6bb004201f40b181131e76419405fc02b01b501f60558345017e15ec2c288b510d60364628823100fa07bc3f140bf8016008435d816302263ce473b80d681571aec005802102c6044c7a181cb20da00ac760409d80161aec04e91511f72058c749800f1e81027600586bb03c202ac8a293671f663144017839702c6219c80a8f3b238a1884060848b013902ae35d80ab068a02fc2bd8585116a21ac06c823100fa058c0b287e2817f3ec47498163001e3ce2055c6bb0016196c8a740479a8201940c8806b02ea168c2f783c1008d024e0cd88648017023c04980ab001638d2055c00b0156024c32d80210d7602fc090811302c607440b1905d1e6a00ac3f48db9223502fe326811f0cb6029479a81250cb602fc1ff82f105c2223c48640bf802602fc1229128817f446c894912f1f5a13bc1a0932a815f032c0b140938c9a024a055c00b0d76196c0d89110812700840bf407f804202aa031c02f026d002e00580630cb6049435d9141054601b4010801700fe044c7a7916720f600ac660407f824a0a8c03680e080c7002c32d86eb22aa19f4398400b804202fc04982a300da1aec09280630226002c32d801700fe00c4085938708ca420203fc01708ce3b3c77c400b8042044c00582a300da18841db853d091602bc20b812705ca24cc0e384671919018e09280bf01260a8c036807f0c9a008435d865b0192005c2bc82bd0366018c38e40c983a63dac1c8902a80ff04943758021086e1aec31083b70a7a122c25f84170c9a04cc39b873f0cd60b949da807f002e3232062c2cd2749024e35d80bf0126008408982a300da049432d906901ea451a049c0bf018a0a8c03686bb024a196c80c8f3f1f6e024c8a340c58d7602fc21b81e111de193401086eb0c420edc29e8cbb018a49bc0a881970cd64ee205fc0c90c9a047c01086bb017e038c00580650092042c73e40e3814a005c14587df01c6201432d8fc1034a3d22064c0c90c9a047c071c12522b5032635d802101c61934005865b023e11c400b80a50192019406e8198819301240648f4881c7038c3268125023e44da071c0a50016038c32d906901eb091432d8343248e07c414a8f3e81c7048c0328f3901c63ec2077c0170336000a076c02b1119038e1228ebc81c3037c32d8fc922ce031c7a740df84c24aba06ec02f00563b9202ec05d0879036e0078ec081b315ec21e40d78b0a00ac31540d5868a316a030c22108660182066d1a1239a10f464992a681930d0c0158294818f003c3454073802a01ca061c01103c502d600b820081631b8c13440798012424a036c43700f1018e10f81ac801300240084035848a03ba011c0230022233a011c023011e00449284023806a0044011806300da0574848406d886e01b484780b100f206f4786931f004e21b43f488b9212e123c75c93430f8a117c11a8503212902c621b80cf113a4254199835108ca010c2be812f19be31aa036c4270b6d018e01180112132018c848810d211e08f400880230ade00b415a8fe902223c32031c0230022426435d908f09de486484740358046004484d803500c6424484b806d211a0d14058823d254203ac7f440b199a60f7423c8f0d212a009c14a406d8046004484b8263113a04fc11e833323c600b40978fe880c7426c70984370af6018c036908d00f20d140de8f0d004e4c7c3f193db23c61fa490088791256472c45c82ab0ec64a9c427843c80db227419982c7212d018e2bd86f70caa04fc6698513211a117c1a2843d116a465c75640358046004484d9099006a424484b86bb211e08f4031908d068a02c47204063825e3fa401684ef212e098c1e48ca723c640cc46380cb09b2) (ReplayFast.packedGroup 6 0x21ac0169253022603647ff40b1811e033487640a7858a013a019c08f21da058c79180a7000a009c0198010814f4354162808f21da058c79180650256438427780bd006608fc01e81c48063003427781631e46004c86a8b8910da21e40188727212100c60108cb524d2194c877400d8192424401082d5001a012402c82b70eea0ae2006c6ef0d764384018801702260ae4199800d012704bc7ff400d800e00348f1403185aa424415e81130d76438427780931e46047411f81c5082e04d4018409385aa424415e81131556001202cc0591e4618ec04990f50dca1bcc87990d5001e1c9c84880211d6a4e9445280b081271d5437790d5027a029c7ff808510d60d1c049863b0c7e02e484880211d6a4f8c9d28bb3230632d426d8837046a43bc28b818907fe09fc20940b9815a435202cc13d09a21bac87a8d730dde435405383471ffe01640bd874507820b9405c40599bee01645f740b1970e0042053c6bb21c20a8c0b18f2300263afc2b786e321e5026e75f801901621fa445382d9014e06fc04d80f081ab023c87640cd82c6035437480cc81ab43cc0648162819b02ac8e6883b0a2e135c67a8839019a43d2064c6ef0d76438400c87f5015500c635d90e10032006c7ff808f121643b4003856f0062043a061c649121a1c1c3488102816708c487090ef1cb2017c1b0801b1e4502661998345113a4352040c2bd05b2020486a40958042025201dc157000900c637490f2805b0014848802707fe08d468290f080231aec870400d889e43c2003c02d0062001635d8f97007600147d180cf016500160478f9b001a3e54059867f0d763e5c0028f990eaa15ec086809902c6032472780c30dc60d1472384e9000e03ac13c400d8d763e5c0478f9b001a0044277800524323e62006c6bb001a3e5a059cf9d01aa02cc01186bb1f2e001407e8f9881671aec7cb80051f32023c7cd80b31a31035635d8f970077001404c8f98800b023c7cd81011f461aec7cb8107002213bc06a8f9d0c8e0a647ca803b000a01a47b991830e4e008a06ac6bb1f2e023c7cd8107002213bc0808fa302123dcc2bf878d197e35f48e6834701aa3e52083c6bb020e3e5a084c6bb1f2e023c7cd80690076003400880d509de229423893ce820301740808f95004619f437581171f2e00ec084806900221c9c7b941018de619f408b867d0eaa3e5c0848100821b1bdc04c86bb1f2d026600880991f46023c7cd84ef01f634647ce4107801a0fac0478f9b007601a440b810582ba03aa080cfa30cfa1bac080873100450406008808f1f36006408087f501a904067ca803b058a01a43b3824e81930264008808f1f3615ec00b846718ba22c445a880123960b841ff8235010e05ac3f784d88133023c7cd84ef0191003609d83eb001a1ba40978099020202847cc400d801a00dc0614101811e3e6c0808e471f45040633c8f9d107209e49db40d5811e3e6c008891305323e7406a867d1f462ed415e86ef10da319415c40d58dde1cc4055802280773e54080803b01aa21540848011020a2e0c0114105858a0f1a06ac03b0202023c7cd80d50212004206ad1cd114a13bc38a403b8cf63e747ca867d1f460d14080811d1dbe035440388a508e2091401d829481ab3e547ce886d01a90406009811d1dbd028614c8649113a0b640ed80a080232444048801081ff002c0a0802281f3002c7fa90b10e52430205bc067016e4f9c8c340e7802e43aa000c00b00010386869815921d1033627484ef01c102a615180d68107020c2bd80cc80571aec07380a91ffe03e480380a500560574804402b9de240140ea834505ae00ac7b040f99ffe40147fe81d501f20d1407f900304b63d8416b80a51de103fe1a2808f200213bc80282a30f1a35f4010857f02423f6c7b080af04f6084207ccfff2012017633e805c8153039c7fe808f200210dc05480f9044a401a07cc0f918b2402207cc08f20020d14233857b095d02a67ff80e71ffa400c04790011a3213a427780a9200d039e7fe808f20023fa408080f9201203ec80180ff1ffe119412080e701c6401a080c2a302c6040407f900281f33bc4802808f20023ff40ea834501f20b5c8018f6104b60f447ff410181f640240ea82a302c619ec11f834502b2046c80340ffa00a075412080f9201219f407f93071ec209e468240ff811e40047fe81d508e2057441d8205200d03e67fe834504ce0af407c8ef10036017a07cc2411ffa013404640f5a1e601c488440eda1e647a488440e3858a05a2070c81921e5037e65b8fa281af050406b40dd8dde036e03d80aa81af002c731800b0046196c06b849f04b6104412890c7084e04bc20b8203059e082485840d78cb6002c06b90b9025e3fd4018809c81af002c32d86bb216102ae4368855047e023449191bc812715ec049409b882e1e3c0c0405d8dd61cc2001c24508d6000c3ef931b11e64624459868d00ba1cca049c57f0091018e477841b036a11ec1bf405f98b609142388092808f0af43b7400b811e002a015c0210241002e0d886bb001608ec00580470cb6448c32d80210242029406f80631e9e004c02f812320f5002e023809b014a196c00586bb2222453c79f802b068a003c14a8e93228e096c7db409b814a011c055802100160b8404d40ab8cb6011c055801700160084090912f1f5a44c409184ef005e))) (q (ReplayFast.packedGroup 6 0x1aec140804f0022003400790d30362337409781bd1e420cd47fe400f809e1aec028800f208d014604786bb009e439c008800d054601b47908281034200140328b83211e00c487280fb003a01440a380ac801f1aec0278011001a0a041a1857d001e371c84790e50042194c062404f8d76196c00581412161013685c80bf1e31011e1a18245008e017a01ec0a1000500e606b90da806f0d1403a81e70c1d00b602a801c804b014c001401d811e004e35d90eb21fa0074006801321360084233803d0072000c002803707fe058c11a92cf1e59004e009801d001a119c0df802c803b1aec875803d00b2000c274801d0042426c012885501a6013a00ec121011e43f435d90eb00ba00747968005013e441a00ec08f21fa1aec87580cb20a6007484d823f00ae009600990df009a00340b18467004a3cb2026c08f21fa004c86f803d0006005c3f2804d20a6042c0759008809b02bc796804d267a127c8048d25025a09da009c03d00060b64374816d0025015e42a886d237a0af45d9823121be0ccc1dd889d21fa015c001403980724e8c8294059811e43f402c805da13600e482980691705016601e800300a6440c238824701ca061201ec08f0079004e80483eb01ce043c05581a7005201ec0098f2c8073015c001803921be008401b4039827a007479683eb01ce042c1a190090072003488382d723b6001200ed05300ae0074001405789a200f200ec01d07fe00dc17090df0216402401c806f0019013607f80de8097005c025404980ca01aa01fc089004500f61f590fd01ce0894006803d243e40241f580e7007e3cb4128849f034e1fa201fc3eb01ce00a43f4403d844a0034310853d093e20ec06f856e8077202421e40398afa095a016d0df213600b4323808f21fa08fc071800319321b8c3a5803b173a00e2016c08f21fa437c84d8019220608fc01688a51b1234fc20b84ef08220524001403b81e6144415e88e30f161e840af9102807310d4192402b80563fea008c011025e3ff401d908f0532439412386ef016a439c6878005093e09447908029021d004601d908f21ce434c11f803900220bbc0ae800500064d0c8eb80a6802343948758315015a000c43680eb1072004479040398076423c869823f016a014c07d803901c100ee326803b00fe434a01dc0a503ea193408f90eb1e42439c1a282d7000a096c24f90e50c420a5c0148ffc80730d148754033886e0a8c0b18f0d0066025c7904033886e0a8c0b1846707d607d40198f270072243c9ae80030a2e033c68e40398af603ec79640338cfe346427484ef0006195c04a4031886e0a8c0b1932f08d609040168e4b004a3c82016c85511ee07240e6868d03fe0b143678707000500968d0933d08764614015401f811e00e486b40098122002200ac0c11e3d004604781bf00124cf435d8ffc801f08fc8f582308007441400a800d00223cac0078003213208fc04f8005093e0bbc12d878522124404874804d18350056001909900223cac007808f21f615f400a80bb21d1005612980a3007a00fa008c0110df243a2008c0032132006411f8011000a343c280900680230044009cec90019004604790fb19ba003e007900720a2000c84c8015047e0044687800500ca004c014811d1e55004e0019099002a0b0c35d800d249a43a2008d1090006426411f8015001e401c8288d0f000a004486e834500ee02bc0148f2a8023023c87d823f002a1bbc48592fd00523cac00f825121d2127c07a400fa0a2003c008812f21b900468848013000a0644008926d05ca114a008c003213221d48c480ac801f414400780050022004e1518003213202bc04f8f2a802341445ae90dc801f4144032800f025643a2007d0510006426400c82c3001a010423280fb2201000e007800300ba0032001c6bb21d2004404480251e56004c018802d220201048038029000500c635d846721d1009600e80110d7643a4047806d21f600b4485910120a2119464088b1048a0b540cd401180220092016c125001d00460078011024a4402008c00504c6031a007c011005a0034884800f0cb2020c018400fa1d20084884802d001a15ec0078005037e044c8288c5d04da468414893a5006301fc86e402d8042003c0908004801f003c008c08f21f5003e1319109001e0034247857b23ea0b1c86e83330e45003e00790e922120044012c0a51e55004601380131a0a084486e824505324402007d109004a01847958027001e3414076929b0692414404582452201003606a8011006200b400690f2805b00c4016909100660124058809b012500ce018889d00620d4487a86e9007500c6016909100ae43cc01880330091015e016909102c63c8c00c83eb0c921b8c01d823f21ea43c408c90ef1cb20d843a58733173a1af402b8417076900ee04c802d21220fac040823f0c1e02cc0ff80c2805b00b404b90e0805b0fac01d90f3005a43bc72c824500b2008417080ee80b300ec879802d014a3c8c8778027000a00841708113006e017c9158048807719340108059011e43b40528031001a3c8c02490d50026044c00280270076015408c90f480b3035487784ef004202940188f230092044c002802722f900ee02c80490d76044c01d90e0805b025c8708017011e43b432f809721c206fc79180cf21ea0ffc04c8021046a00dc11890d510da) (q (ReplayFast.packedGroup 5 0x196c00586bb0002008c8ed80f88003001400080d7006e03dc7ac8ec91fa90016005802f04be0ddc01f4003801e1aec0088015000e02bc00b8005001a000c22f84711046007400990db013e3c7a009c0ad068a21b403b87d304f6018c7934003800e003435d800f002200540578017000a023c11f8019259e3c7c7928f2901c63414001810504f5003635d800f0022005400380af0032003423380410025005e11f8019002e003423392d3011a0ccc00980491a8205ac2b4803a8027023c0df800d003e00ac04e80710052004c78f80fb00623c9a00bc49f262a096c1778417003a1884015801710da02b486d90d908e200d200bc8a524a60f4c7934007811e0054008800f002e001c0028121093e019c98a91c905de006c57280b70bf618842124017837e0034021801f08ce2242003c08f0112005411f800f0032004400b802d189600840138007004a3c92016c0890022005411f800f0032413c04f8d0f1e020096088802a8043023c00b8015047e003c0088bb302161c9c435802b000602140ae8012802f004400a823f001e006486d809f1a1e3c7c02d802a802b00f4008800f002e0054006846700424e1c0148041005500860478011007a00540b1800d1e3e00cc7924015811e003c00b8021002204840028015005a009486b80a51e3e014c0138044804b023c0088021001e005c00a802d0ca604840028039004e048c0528f251e024e943fa80248073194c00b8039011e048400290f90426048c8254039811e005c02a856f00260574001402d8242001486c80a50c9a3c9c08f8027005900560108121000a004400780470072098c05280150095011e122800f08e2048400280170022011c027805104c64d0c02580d110da12e40608807114a021c1fd85c106e6152466d817080a3413c05792cf1e51013e0908005071a098c10d403d8022003c35d80b50046423401e800d262a096c84b8417212a0e3412286bd033d00f6047807900660274233804105090046008803d001a003c90c822509d204e4001403d8d76003c0d880b5007a008c84b931504b6105c84a838d08e2091435e83b4807b1bbc01e40458ade000a01ec6bb001e06c405a801101561fd401e4011811e1aec00781b1016a01e4008904b009e003406580e91e4a00743778299014202ac87b8003100e2294238878d00e60fdc0228130809f023c0d8807901ba003a008c08f036201e435d800f016a08fc008800d08ce01f400986f301b50046047823f21f204bc3778299200202ac87b8d0f114a11c400283f7082e4c52007c04f0d760044823800f21a604bc3778ffd0362423c05a810f000e00a40b78f208023) (ReplayFast.packedGroup 0 0x4780090006000400780a902c6050432d800b00990006047800301ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41370 : (runProg 6 (evenMask 217) (s41370,get4 s41370 0) p41370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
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
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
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
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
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
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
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
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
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
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [63] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h99 h116 h119 h123
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u6 (R u1 Z200 1) 6) 21)
  have u10 := (R u74 Z459 74)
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
  have u59 := (R u123 Z2999 123)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s41370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,Z7325,(R u1 Z3 1)⟩,⟨Z990,Z4390,Z990,Z990⟩,⟨Z1755,Z5267,Z1755,Z1755⟩,⟨(R u112 Z2437 112),Z6332,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u6 (R Z268 u5 5) 6),Z3568,(R Z7479 u119 119),(R u6 (R Z268 u5 5) 6)⟩,⟨(R u32 Z1210 32),Z4714,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1972 u70 70),Z5540,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2748,Z6538,Z2748,Z2748⟩⟩,⟨⟨Z519,Z3826,Z7624,Z519⟩,⟨(R u123 Z1402 123),Z4903,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2170,Z5792,Z2170,Z2170⟩,⟨(R (R Z2968 u50 50) u57 57),Z6780,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z737,Z4102,Z737,Z737⟩,⟨(R u96 Z1558 96),Z5111,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2315,Z6114,Z2315,Z2315⟩,⟨Z3153,Z7081,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3427,Z7372,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u116 Z1031 116),Z4462,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1844 u52 52),Z5368,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2475 112),Z6369,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z328,Z3635,Z7515,Z328⟩,⟨(R u96 Z1247 96),Z4754,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2018,Z5577,Z2018,Z2018⟩,⟨Z2774,(R Z6614 u119 119),Z2774,Z2774⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3864,Z7713,(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1440 96),Z4927,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u99 Z2217 99),Z5830,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2997,Z6808,Z2997,Z2997⟩⟩,⟨⟨Z773,Z4182,Z773,Z773⟩,⟨(R u96 Z1600 96),Z5157,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2341,(R Z6154 u119 119),Z2341,Z2341⟩,⟨Z3201,Z7104,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z158,Z3456,Z7408,Z158⟩,⟨(R u21 Z1102 21),Z4546,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1899,Z5462,Z1899,Z1899⟩,⟨(R u113 Z2517 113),Z6408,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u6 Z354 6),Z3701,(R Z7548 u119 119),(R u6 Z354 6)⟩,⟨Z1312,Z4774,Z1312,Z1312⟩,⟨(R u112 Z2064 112),Z5652,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2796,Z6686,Z2796,Z2796⟩⟩,⟨⟨Z622,Z3883,(R Z7750 u119 119),Z622⟩,⟨(R u21 Z1481 21),Z5049,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2243 48),Z5871,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3052,Z6845,Z3052,Z3052⟩⟩,⟨⟨Z894,Z4246,Z894,Z894⟩,⟨(R u32 Z1637 32),Z5203,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2364 48),Z6261,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u123 Z3256 123),(R Z7148 u119 119),(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3514,Z7443,(R Z191 u67 67)⟩,⟨(R u21 Z1161 21),Z4626,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1925,Z5493,Z1925,Z1925⟩,⟨(R u116 Z2669 116),Z6446,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨(R u74 Z498 74),Z3758,Z7589,(R u74 Z498 74)⟩,⟨(R u74 Z1353 74),Z4817,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5728,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z2890 u119 119),Z6737,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R Z665 u73 73),Z4034,(R Z7812 u119 119),(R Z665 u73 73)⟩,⟨(R u32 Z1520 32),Z5070,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2281 112),Z5998,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3128 u57 57),Z7055,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z936,Z4322,Z936,Z936⟩,⟨(R u96 Z1654 96),Z5230,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),Z6297,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3322,Z7300,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3380,Z7331,(R u65 Z29 65)⟩,⟨Z1010,Z4410,Z1010,Z1010⟩,⟨(R Z1762 u97 97),Z5281,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2460 48),(R Z6336 u119 119),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z300,Z3589,(R Z7485 u119 119),Z300⟩,⟨(R u32 Z1218 32),Z4733,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1976 u70 70),Z5557,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6550,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z531,Z3830,Z7631,Z531⟩,⟨Z1407,Z4907,Z1407,Z1407⟩,⟨(R u74 Z2177 74),Z5805,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2979,(R Z6789 u119 119),Z2979,Z2979⟩⟩,⟨⟨Z742,Z4126,Z742,Z742⟩,⟨Z1572,Z5133,Z1572,Z1572⟩,⟨Z2327,Z6120,Z2327,Z2327⟩,⟨Z3157,Z7087,Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3434,Z7382,(R u1 Z90 1)⟩,⟨(R u21 Z1044 21),Z4482,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u99 Z1848 99),Z5417,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u112 Z2479 112),Z6374,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z335,Z3654,Z7521,Z335⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4760,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2032 48),Z5581,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2778,Z6625,Z2778,Z2778⟩⟩,⟨⟨Z565,Z3870,(R Z7723 u119 119),Z565⟩,⟨(R u96 Z1451 96),Z4935,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u99 Z2224 99),Z5834,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u123 Z3029 123),(R Z6814 u119 119),(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4198,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1604 96),Z5167,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2345,Z6160,Z2345,Z2345⟩,⟨Z3207,Z7121,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z165,Z3464,Z7415,Z165⟩,⟨(R (R Z1142 u70 70) u85 85),Z4562,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1906,Z5474,Z1906,Z1906⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6418,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R u6 Z366 6),Z3708,Z7558,(R u6 Z366 6)⟩,⟨Z1325,Z4780,Z1325,Z1325⟩,⟨(R u112 Z2071 112),Z5679,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u51 Z2806 51),(R Z6692 u119 119),(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3974,Z7760,(R (R Z640 u5 5) u9 9)⟩,⟨(R u21 Z1486 21),Z5058,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2253 48),Z5915,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3078 u52 52),(R Z6859 u119 119),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4262,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u32 Z1642 32),Z5212,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2378 112),Z6273,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7154 u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3521,(R Z7449 u119 119),(R u65 Z238 65)⟩,⟨Z1180,Z4642,Z1180,Z1180⟩,⟨(R u6 Z1933 6),Z5503,(R u6 Z1933 6),(R u6 Z1933 6)⟩,⟨(R u116 Z2673 116),Z6502,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R u74 Z502 74),Z3762,Z7594,(R u74 Z502 74)⟩,⟨Z1363,Z4848,Z1363,Z1363⟩,⟨Z2136,Z5736,Z2136,Z2136⟩,⟨(R u113 Z2928 113),(R Z6744 u119 119),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z670 u73 73),Z4050,Z7824,(R Z670 u73 73)⟩,⟨(R u32 Z1530 32),Z5083,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2295,Z6012,Z2295,Z2295⟩,⟨Z3133,Z7061,Z3133,Z3133⟩⟩,⟨⟨(R u51 Z946 51),Z4338,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u96 Z1658 96),Z5242,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),Z6306,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3327,Z7307,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3388,Z7352,(R u1 Z38 1)⟩,⟨(R u116 Z1019 116),Z4426,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5303,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u48 Z2466 48),Z6348,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z309,Z3615,Z7493,Z309⟩,⟨(R u96 Z1232 96),Z4737,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1999 u35 35),Z5562,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2762,Z6558,Z2762,Z2762⟩⟩,⟨⟨(R Z536 u9 9),Z3847,(R Z7693 u119 119),(R Z536 u9 9)⟩,⟨(R u32 Z1419 32),Z4912,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2181 74),Z5811,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2988,Z6796,Z2988,Z2988⟩⟩,⟨⟨Z761,Z4146,Z761,Z761⟩,⟨(R u32 Z1576 32),Z5141,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2332,Z6130,Z2332,Z2332⟩,⟨Z3176,Z7092,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3443,Z7396,(R u1 Z102 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4514,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u116 Z1856 116),Z5429,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2483 112),Z6384,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z342,Z3661,(R Z7527 u119 119),Z342⟩,⟨Z1284,Z4765,Z1284,Z1284⟩,⟨(R u48 Z2041 48),Z5586,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2783,Z6636,Z2783,Z2783⟩⟩,⟨⟨Z590,Z3874,(R Z7729 u119 119),Z590⟩,⟨(R u96 Z1458 96),Z4971,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u123 (R u99 Z2229 99) 123),Z5852,(R u123 (R u99 Z2229 99) 123),(R u123 (R u99 Z2229 99) 123)⟩,⟨(R u123 Z3037 123),Z6831,(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4214,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1608 96),Z5184,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2349 48),Z6237,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3225,Z7129,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z181,Z3491,Z7420,Z181⟩,⟨(R (R Z1146 u70 70) u85 85),Z4586,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z1913,Z5479,Z1913,Z1913⟩,⟨(R u113 Z2554 113),Z6430,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z389,Z3716,Z7565,Z389⟩,⟨Z1337,Z4801,Z1337,Z1337⟩,⟨Z2083,Z5704,Z2083,Z2083⟩,⟨Z2843,Z6705,Z2843,Z2843⟩⟩,⟨⟨Z647,Z3990,Z7767,Z647⟩,⟨Z1511,Z5062,Z1511,Z1511⟩,⟨(R u48 Z2260 48),Z5966,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u123 (R u116 Z3087 116) 123),Z6868,(R u123 (R u116 Z3087 116) 123),(R u123 (R u116 Z3087 116) 123)⟩⟩,⟨⟨Z921,Z4282,Z921,Z921⟩,⟨(R u96 Z1646 96),Z5217,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2388 112),Z6281,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7164,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3540,Z7463,(R u6 Z260 6)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4670,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u6 Z1943 6),Z5508,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z6516,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3787,(R Z7608 u119 119),(R u74 (R Z506 u73 73) 74)⟩,⟨(R Z1383 u59 59),Z4854,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2150,Z5745,Z2150,Z2150⟩,⟨(R u113 Z2936 113),Z6766,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z694 u10 10),Z4066,(R Z7843 u119 119),(R Z694 u10 10)⟩,⟨(R u32 Z1534 32),Z5097,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2305,Z6020,Z2305,Z2305⟩,⟨Z3140,Z7068,Z3140,Z3140⟩⟩,⟨⟨(R u51 Z956 51),Z4358,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1730,Z5258,Z1730,Z1730⟩,⟨(R u112 Z2429 112),Z6310,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3335,Z7313,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3397,(R Z7358 u119 119),(R u1 Z45 1)⟩,⟨(R u116 Z1025 116),Z4442,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1831,Z5308,Z1831,Z1831⟩,⟨(R u48 Z2471 48),Z6358,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z321 u5 5),Z3619,Z7498,(R Z321 u5 5)⟩,⟨(R u96 Z1241 96),Z4743,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2007,Z5568,Z2007,Z2007⟩,⟨Z2769,Z6602,Z2769,Z2769⟩⟩,⟨⟨Z545,Z3860,Z7707,Z545⟩,⟨(R u32 Z1426 32),Z4920,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2202,Z5815,Z2202,Z2202⟩,⟨Z2993,(R Z6802 u119 119),Z2993,Z2993⟩⟩,⟨⟨Z767,Z4166,Z767,Z767⟩,⟨(R u32 Z1580 32),Z5145,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2337,Z6144,Z2337,Z2337⟩,⟨Z3189,Z7099,Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z147,Z3449,Z7403,Z147⟩,⟨(R u21 (R u6 Z1098 6) 21),Z4530,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨Z1873,Z5454,Z1873,Z1873⟩,⟨(R u113 Z2507 113),Z6392,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3670,(R Z7542 u119 119),(R Z349 u67 67)⟩,⟨(R Z1305 u73 73),Z4770,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨(R u48 Z2048 48),Z5607,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u51 Z2792 51),Z6650,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R u74 Z606 74),Z3879,(R Z7744 u119 119),(R u74 Z606 74)⟩,⟨Z1476,Z5006,Z1476,Z1476⟩,⟨(R u99 Z2233 99),Z5865,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u123 (R Z3047 u115 115) 123),Z6840,(R u123 (R Z3047 u115 115) 123),(R u123 (R Z3047 u115 115) 123)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4230,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1630 32),Z5192,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2359 48),Z6244,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3235,Z7134,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z187,Z3500,Z7437,Z187⟩,⟨(R u21 Z1151 21),Z4606,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z1920 u97 97),Z5487,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2558 113),(R Z6435 u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z404,Z3735,Z7583,Z404⟩,⟨(R u74 Z1343 74),Z4808,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5720,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z2878 116),Z6732,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z654,Z4010,Z7802,Z654⟩,⟨(R Z1516 u85 85),Z5066,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2274 112),Z5978,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3109,(R Z6880 u119 119),Z3109,Z3109⟩⟩,⟨⟨Z931,Z4306,Z931,Z931⟩,⟨(R u96 Z1650 96),Z5223,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2401,Z6292,Z2401,Z2401⟩,⟨Z3318,Z7293,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u6 Z264 6),Z3560,Z7469,(R u6 Z264 6)⟩,⟨Z1201,Z4698,Z1201,Z1201⟩,⟨Z1956,Z5534,Z1956,Z1956⟩,⟨(R u113 Z2712 113),Z6529,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3817,(R Z7614 u119 119),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u123 Z1395 123),Z4875,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R Z2162 u10 10),Z5750,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2958,(R Z6775 u119 119),Z2958,Z2958⟩⟩,⟨⟨(R Z721 u70 70),Z4086,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1548 96),Z5104,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2311,Z6110,Z2311,Z2311⟩,⟨Z3147,Z7074,Z3147,Z3147⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4374,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5263,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z6322,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3343,Z7319,Z3343,Z3343⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3373,Z7327,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z991,Z4394,Z991,Z991⟩,⟨(R Z1759 u97 97),Z5272,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2456 48),(R Z6333 u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u6 (R Z269 u5 5) 6),Z3569,Z7480,(R u6 (R Z269 u5 5) 6)⟩,⟨(R u32 Z1212 32),Z4718,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1973 u70 70),Z5541,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2749,Z6540,Z2749,Z2749⟩⟩,⟨⟨Z522,Z3827,Z7626,Z522⟩,⟨Z1403,Z4904,Z1403,Z1403⟩,⟨(R u74 Z2171 74),Z5794,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6783,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z738,Z4110,Z738,Z738⟩,⟨(R u96 Z1559 96),Z5114,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2318,Z6115,Z2318,Z2318⟩,⟨Z3154,Z7082,Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3430,(R Z7373 u119 119),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u116 Z1034 116),Z4466,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u99 Z1845 99),Z5372,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u112 Z2476 112),Z6370,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z329,Z3637,Z7517,Z329⟩,⟨Z1254,Z4756,Z1254,Z1254⟩,⟨(R u99 Z2021 99),Z5578,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2775,(R Z6616 u119 119),Z2775,Z2775⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3866,(R Z7714 u119 119),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1444 96),Z4928,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u123 Z2218 123),Z5831,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨Z2998,Z6810,Z2998,Z2998⟩⟩,⟨⟨Z774,Z4186,Z774,Z774⟩,⟨(R u96 Z1601 96),Z5160,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2342,(R Z6156 u119 119),Z2342,Z2342⟩,⟨Z3202,Z7106,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z159,Z3460,Z7410,Z159⟩,⟨(R u21 (R u6 Z1103 6) 21),Z4550,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨Z1900,Z5463,Z1900,Z1900⟩,⟨(R u113 Z2519 113),Z6409,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u6 Z356 6),Z3703,Z7549,(R u6 Z356 6)⟩,⟨Z1314,Z4775,Z1314,Z1314⟩,⟨(R u112 Z2065 112),Z5658,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2797,Z6688,Z2797,Z2797⟩⟩,⟨⟨Z628,Z3884,Z7751,Z628⟩,⟨(R u21 Z1483 21),Z5053,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2247 48),Z5872,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3073 u52 52) u59 59),Z6847,(R (R Z3073 u52 52) u59 59),(R (R Z3073 u52 52) u59 59)⟩⟩,⟨⟨Z897,Z4250,Z897,Z897⟩,⟨(R u32 Z1638 32),Z5208,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2375 112),Z6262,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3261 u119 119),Z7149,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3515,Z7445,(R Z192 u67 67)⟩,⟨(R u21 Z1164 21),Z4630,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u6 Z1928 6),Z5499,(R u6 Z1928 6),(R u6 Z1928 6)⟩,⟨(R u116 Z2670 116),Z6448,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨(R u74 Z499 74),Z3759,Z7590,(R u74 Z499 74)⟩,⟨Z1355,Z4825,Z1355,Z1355⟩,⟨(R (R Z2133 u73 73) u97 97),Z5730,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u123 (R u113 Z2921 113) 123),Z6738,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨(R Z666 u73 73),Z4038,(R Z7814 u119 119),(R Z666 u73 73)⟩,⟨(R u32 Z1521 32),Z5071,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2285 112),Z6002,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7057,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z941,Z4326,Z941,Z941⟩,⟨(R u96 Z1655 96),Z5231,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2406 48),Z6298,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3323,Z7302,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z3384,Z7343,(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨(R Z1014 u52 52),Z4414,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1763 u97 97),Z5283,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2461 48),Z6338,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z305,Z3591,Z7487,Z305⟩,⟨(R u32 Z1219 32),Z4734,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1977,Z5558,Z1977,Z1977⟩,⟨(R (R Z2756 u50 50) u53 53),Z6552,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z532,Z3831,Z7689,Z532⟩,⟨Z1413,Z4908,Z1413,Z1413⟩,⟨(R u74 Z2178 74),Z5807,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2983,Z6792,Z2983,Z2983⟩⟩,⟨⟨Z747,Z4130,Z747,Z747⟩,⟨(R u32 Z1573 32),Z5137,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2329,Z6126,Z2329,Z2329⟩,⟨Z3158,Z7088,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3436,(R Z7388 u119 119),(R u1 Z91 1)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4494,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u116 (R u99 Z1850 99) 116),Z5422,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u112 Z2480 112),Z6376,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z336,Z3656,Z7523,Z336⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4761,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),Z5582,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2780,Z6626,Z2780,Z2780⟩⟩,⟨⟨(R Z586 u10 10),Z3871,Z7724,(R Z586 u10 10)⟩,⟨(R u96 Z1452 96),Z4955,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u123 Z2225 123),Z5836,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u123 Z3031 123),Z6815,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4202,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1605 96),Z5173,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2346,Z6166,Z2346,Z2346⟩,⟨Z3208,Z7123,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z178,Z3465,Z7416,Z178⟩,⟨(R Z1143 u85 85),Z4566,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1907,Z5476,Z1907,Z1907⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6420,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z378,Z3710,Z7560,Z378⟩,⟨(R Z1330 u10 10),Z4782,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2073 112),Z5692,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2807,(R Z6698 u119 119),Z2807,Z2807⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3978,Z7762,(R (R Z643 u5 5) u9 9)⟩,⟨Z1489,Z5059,Z1489,Z1489⟩,⟨(R u48 Z2254 48),Z5951,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u123 (R u116 Z3080 116) 123),Z6860,(R u123 (R u116 Z3080 116) 123),(R u123 (R u116 Z3080 116) 123)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4266,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z5213,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2385 112),Z6274,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7155,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3522,Z7450,(R (R Z244 u70 70) u85 85)⟩,⟨Z1191,Z4646,Z1191,Z1191⟩,⟨(R u6 Z1934 6),Z5504,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R u116 Z2674 116),Z6504,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u74 Z503 74),Z3763,Z7596,(R u74 Z503 74)⟩,⟨Z1372,Z4850,Z1372,Z1372⟩,⟨Z2138,Z5737,Z2138,Z2138⟩,⟨(R u123 (R u113 Z2930 113) 123),Z6745,(R u123 (R u113 Z2930 113) 123),(R u123 (R u113 Z2930 113) 123)⟩⟩,⟨⟨Z671,Z4054,Z7826,Z671⟩,⟨(R u32 Z1531 32),Z5088,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2301,(R Z6014 u119 119),Z2301,Z2301⟩,⟨Z3134,(R Z7064 u119 119),Z3134,Z3134⟩⟩,⟨⟨Z953,Z4342,Z953,Z953⟩,⟨Z1712,Z5247,Z1712,Z1712⟩,⟨(R u48 Z2410 48),Z6307,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3328,Z7309,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3392,Z7354,(R u1 Z39 1)⟩,⟨Z1021,Z4430,Z1021,Z1021⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5304,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u48 Z2467 48),Z6349,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z310,Z3616,Z7494,Z310⟩,⟨(R u96 Z1235 96),Z4738,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2001,Z5563,Z2001,Z2001⟩,⟨Z2763,Z6560,Z2763,Z2763⟩⟩,⟨⟨Z537,Z3848,Z7694,Z537⟩,⟨(R u32 Z1420 32),Z4913,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2182 74),Z5812,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2989,Z6798,Z2989,Z2989⟩⟩,⟨⟨Z763,Z4150,Z763,Z763⟩,⟨(R u32 Z1577 32),Z5142,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2333,Z6132,Z2333,Z2333⟩,⟨Z3181,Z7094,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3445,Z7398,(R Z113 u35 35)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4518,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u116 Z1860 116),Z5430,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2484 112),(R Z6385 u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z346,Z3665,Z7530,Z346⟩,⟨Z1287,Z4767,Z1287,Z1287⟩,⟨(R u48 Z2044 48),Z5597,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2784,(R Z6638 u119 119),Z2784,Z2784⟩⟩,⟨⟨(R Z591 u10 10),Z3875,Z7731,(R Z591 u10 10)⟩,⟨Z1466,Z5001,Z1466,Z1466⟩,⟨(R u99 Z2230 99),Z5859,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u123 Z3041 123),Z6832,(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4218,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1624,Z5185,Z1624,Z1624⟩,⟨(R u48 Z2350 48),Z6238,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3226,Z7130,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z184,Z3493,Z7422,Z184⟩,⟨(R Z1147 u70 70),Z4590,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1917,Z5480,Z1917,Z1917⟩,⟨(R u113 Z2555 113),Z6432,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z400 u70 70),Z3718,Z7578,(R Z400 u70 70)⟩,⟨Z1340,Z4802,Z1340,Z1340⟩,⟨Z2084,Z5706,Z2084,Z2084⟩,⟨Z2864,Z6706,Z2864,Z2864⟩⟩,⟨⟨Z648,Z3994,Z7798,Z648⟩,⟨(R Z1513 u85 85),Z5063,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2261 48),Z5970,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u116 Z3092 116),Z6875,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z926,Z4294,Z926,Z926⟩,⟨(R u96 Z1647 96),Z5218,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2389 112),Z6282,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7167 u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3553,(R Z7464 u119 119),(R u6 Z261 6)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4682,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1951,Z5520,Z1951,Z1951⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z6518 u119 119),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3810,Z7609,(R u74 (R Z507 u73 73) 74)⟩,⟨(R Z1385 u59 59),Z4857,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨Z2153,Z5746,Z2153,Z2153⟩,⟨(R u113 Z2937 113),Z6768,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u74 Z703 74),Z4070,(R Z7845 u119 119),(R u74 Z703 74)⟩,⟨(R u32 Z1535 32),Z5098,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2306,Z6026,Z2306,Z2306⟩,⟨Z3141,Z7069,Z3141,Z3141⟩⟩,⟨⟨(R Z957 u17 17),Z4362,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5259,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z6317,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3337,Z7315,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3399,Z7359,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1027,Z4450,Z1027,Z1027⟩,⟨Z1833,Z5309,Z1833,Z1833⟩,⟨(R u112 Z2472 112),Z6361,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z322 u5 5),Z3620,Z7500,(R Z322 u5 5)⟩,⟨(R u96 Z1242 96),Z4746,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u99 Z2010 99),Z5570,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2770,Z6604,Z2770,Z2770⟩⟩,⟨⟨Z548,Z3861,(R Z7708 u119 119),Z548⟩,⟨(R u32 Z1430 32),Z4922,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2211 u35 35),Z5816,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2994,Z6803,Z2994,Z2994⟩⟩,⟨⟨Z768,Z4170,Z768,Z768⟩,⟨(R u32 Z1581 32),Z5146,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2338,Z6150,Z2338,Z2338⟩,⟨Z3190,Z7100,Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z148,Z3451,Z7404,Z148⟩,⟨(R u21 Z1099 21),Z4534,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5455,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2508 113),Z6398,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3680,Z7543,(R Z351 u67 67)⟩,⟨(R Z1306 u73 73),Z4771,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨(R u48 Z2050 48),Z5624,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u51 Z2793 51),Z6652,(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨Z616,Z3880,Z7745,Z616⟩,⟨(R u21 Z1477 21),Z5007,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u123 Z2234 123),Z5868,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨(R u123 (R Z3049 u115 115) 123),Z6841,(R u123 (R Z3049 u115 115) 123),(R u123 (R Z3049 u115 115) 123)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4234,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1633 32),Z5193,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2360 48),Z6250,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3236 u59 59),Z7136,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3505,Z7439,(R Z188 u67 67)⟩,⟨(R u21 Z1152 21),Z4610,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z1922 u97 97),Z5490,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z6436 u119 119),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨(R Z405 u70 70),Z3737,(R Z7584 u119 119),(R Z405 u70 70)⟩,⟨(R u74 Z1347 74),Z4811,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5721,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z2879 116),Z6733,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z658,Z4014,(R Z7808 u119 119),Z658⟩,⟨(R Z1517 u85 85),Z5067,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2275 112),Z5990,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3115,Z6882,Z3115,Z3115⟩⟩,⟨⟨Z932,Z4310,Z932,Z932⟩,⟨(R u96 Z1651 96),Z5225,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),Z6293,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3319,Z7294,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u6 Z265 6),Z3561,(R Z7470 u119 119),(R u6 Z265 6)⟩,⟨(R u32 Z1203 32),Z4702,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1958,Z5536,Z1958,Z1958⟩,⟨(R u113 Z2713 113),Z6530,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z512,Z3823,Z7615,Z512⟩,⟨(R u123 Z1399 123),Z4896,(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨(R u74 Z2166 74),Z5751,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2959,Z6776,Z2959,Z2959⟩⟩,⟨⟨Z724,Z4090,Z724,Z724⟩,⟨(R u96 Z1549 96),Z5106,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2312,Z6111,Z2312,Z2312⟩,⟨Z3150,Z7075,Z3150,Z3150⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4378,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5264,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z6324,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3351,Z7321,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R Z7328 u119 119),(R u65 Z20 65)⟩,⟨Z992,Z4402,Z992,Z992⟩,⟨(R Z1760 u97 97),Z5277,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2457 48),(R Z6334 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R u6 (R Z270 u5 5) 6),Z3572,Z7482,(R u6 (R Z270 u5 5) 6)⟩,⟨(R u32 Z1215 32),Z4722,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1974 u70 70),Z5554,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2750,Z6542,Z2750,Z2750⟩⟩,⟨⟨Z529,Z3828,(R Z7627 u119 119),Z529⟩,⟨(R u123 Z1404 123),Z4905,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u74 Z2172 74),Z5798,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6785,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z739,Z4114,Z739,Z739⟩,⟨(R u96 Z1560 96),Z5122,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2319,Z6116,Z2319,Z2319⟩,⟨Z3155,Z7084,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3432,Z7374,(R u65 Z71 65)⟩,⟨(R u116 Z1035 116),Z4470,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u99 Z1846 99),Z5414,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u112 Z2477 112),Z6372,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z330,Z3639,(R Z7518 u119 119),Z330⟩,⟨Z1255,Z4757,Z1255,Z1255⟩,⟨(R Z2027 u119 119),Z5579,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2776,Z6618,Z2776,Z2776⟩⟩,⟨⟨(R Z563 u67 67),Z3868,Z7715,(R Z563 u67 67)⟩,⟨(R u96 Z1445 96),Z4929,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2219,Z5832,Z2219,Z2219⟩,⟨(R u123 Z3026 123),Z6811,(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨Z775,Z4190,Z775,Z775⟩,⟨(R u96 Z1602 96),Z5161,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2343,Z6158,Z2343,Z2343⟩,⟨Z3205,Z7118,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z160,Z3462,Z7412,Z160⟩,⟨(R u21 (R u6 Z1105 6) 21),Z4554,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨Z1901,Z5468,Z1901,Z1901⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u115 115),Z6410,(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R u113 (R Z2521 u97 97) 113) u115 115)⟩⟩,⟨⟨(R u6 Z357 6),Z3704,Z7551,(R u6 Z357 6)⟩,⟨Z1316,Z4777,Z1316,Z1316⟩,⟨(R u112 Z2067 112),Z5662,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u51 Z2804 51),(R Z6689 u119 119),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z634,Z3885,Z7753,Z634⟩,⟨(R u21 Z1484 21),Z5056,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2248 48),Z5883,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3075 u59 59),Z6856,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨(R Z904 u17 17),Z4254,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u32 Z1639 32),Z5209,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2376 112),Z6266,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3264,Z7151,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3517,Z7446,(R u65 Z231 65)⟩,⟨Z1167,Z4634,Z1167,Z1167⟩,⟨Z1930,Z5501,Z1930,Z1930⟩,⟨(R u116 Z2671 116),Z6494,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R u74 Z500 74),Z3760,Z7592,(R u74 Z500 74)⟩,⟨Z1360,Z4827,Z1360,Z1360⟩,⟨(R (R Z2134 u73 73) u97 97),Z5731,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2924 113),Z6740,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z667 u73 73),Z4042,Z7816,(R Z667 u73 73)⟩,⟨(R u32 Z1522 32),Z5072,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2286 112),Z6004,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7058,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u51 Z943 51),Z4330,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u96 Z1656 96),Z5236,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),Z6299,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3325,(R Z7303 u119 119),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3385,Z7345,Z35⟩,⟨(R Z1015 u52 52),Z4418,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u99 Z1796 99),Z5293,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u48 Z2462 48),Z6340,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z306,Z3613,Z7490,Z306⟩,⟨(R u32 Z1221 32),Z4735,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1992,Z5559,Z1992,Z1992⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6554 u119 119),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z533 u9 9),Z3832,Z7690,(R Z533 u9 9)⟩,⟨(R u32 Z1414 32),Z4910,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2179,Z5809,Z2179,Z2179⟩,⟨Z2984,Z6793,Z2984,Z2984⟩⟩,⟨⟨Z748,Z4134,Z748,Z748⟩,⟨(R u32 Z1574 32),Z5138,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2330,Z6127,Z2330,Z2330⟩,⟨Z3163,Z7090,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3437,Z7389,(R u1 Z99 1)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4506,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z5423,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u112 Z2481 112),Z6381,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z340,Z3658,Z7524,Z340⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4762,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z5583,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2781,Z6628,Z2781,Z2781⟩⟩,⟨⟨(R Z587 u10 10),Z3872,Z7726,(R Z587 u10 10)⟩,⟨(R u96 Z1456 96),Z4957,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u99 Z2226 99),Z5837,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u123 Z3032 123),Z6817,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4206,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1606 96),Z5178,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2347,Z6168,Z2347,Z2347⟩,⟨Z3210,(R Z7124 u119 119),Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z179,Z3467,Z7418,Z179⟩,⟨(R (R Z1144 u70 70) u85 85),Z4578,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1911,Z5477,Z1911,Z1911⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6422,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z385,Z3713,(R Z7561 u119 119),Z385⟩,⟨(R Z1333 u10 10),Z4783,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2074 112),Z5700,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2811 u53 53),(R Z6699 u119 119),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3982,(R Z7763 u119 119),(R (R Z644 u5 5) u9 9)⟩,⟨Z1502,Z5060,Z1502,Z1502⟩,⟨(R u48 Z2255 48),Z5958,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u123 Z3081 123),Z6862,(R u123 Z3081 123),(R u123 Z3081 123)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4270,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z5214,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2386 112),(R Z6278 u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7157,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3524,Z7452,(R u6 Z258 6)⟩,⟨(R Z1195 u85 85),Z4662,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u6 Z1937 6),Z5505,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6508,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R u74 Z504 74),Z3764,Z7605,(R u74 Z504 74)⟩,⟨Z1374,Z4851,Z1374,Z1374⟩,⟨Z2141,Z5743,Z2141,Z2141⟩,⟨(R u123 (R u113 Z2933 113) 123),Z6747,(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨(R u6 Z679 6),Z4058,(R Z7829 u119 119),(R u6 Z679 6)⟩,⟨(R u32 Z1532 32),Z5091,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2302,(R Z6015 u119 119),Z2302,Z2302⟩,⟨Z3135,Z7065,Z3135,Z3135⟩⟩,⟨⟨(R u51 Z954 51),Z4350,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1723,Z5249,Z1723,Z1723⟩,⟨(R u48 Z2411 48),Z6308,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3331,Z7310,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3394,Z7355,(R u6 (R u1 Z41 1) 6)⟩,⟨(R u116 Z1022 116),Z4434,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z5305,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u48 Z2468 48),Z6350,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z319,Z3617,Z7496,Z319⟩,⟨(R u96 Z1236 96),Z4740,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2002 u35 35),Z5564,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2764,Z6566,Z2764,Z2764⟩⟩,⟨⟨(R Z538 u9 9),Z3854,Z7696,(R Z538 u9 9)⟩,⟨(R u32 Z1424 32),Z4916,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2183,Z5813,Z2183,Z2183⟩,⟨Z2990,Z6799,Z2990,Z2990⟩⟩,⟨⟨Z764,Z4154,Z764,Z764⟩,⟨(R u32 Z1578 32),Z5143,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2335,Z6138,Z2335,Z2335⟩,⟨Z3182,Z7096,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z141,Z3446,Z7400,Z141⟩,⟨Z1095,Z4522,Z1095,Z1095⟩,⟨(R u116 Z1863 116),Z5434,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2485 112),(R Z6388 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3666,Z7539,(R Z347 u67 67)⟩,⟨Z1302,Z4768,Z1302,Z1302⟩,⟨(R u48 Z2045 48),Z5603,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2785,(R Z6640 u119 119),Z2785,Z2785⟩⟩,⟨⟨(R u74 Z593 74),Z3876,Z7741,(R u74 Z593 74)⟩,⟨Z1472,Z5003,Z1472,Z1472⟩,⟨(R u123 Z2231 123),Z5862,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u123 Z3044 123),(R Z6835 u119 119),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4222,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1628 32),Z5186,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2351 48),Z6242,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3233 u59 59),Z7132,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨Z185,Z3495,Z7434,Z185⟩,⟨Z1148,Z4594,Z1148,Z1148⟩,⟨(R Z1918 u97 97),Z5484,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2556 113),(R Z6433 u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z401 u70 70),Z3719,Z7580,(R Z401 u70 70)⟩,⟨(R u74 Z1341 74),Z4804,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5707,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2865 u52 52),Z6707,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z652,Z3998,(R Z7799 u119 119),Z652⟩,⟨(R Z1514 u85 85),Z5064,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2269 112),Z5974,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3105,Z6877,Z3105,Z3105⟩⟩,⟨⟨Z927,Z4298,Z927,Z927⟩,⟨(R u96 Z1648 96),Z5220,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2390 112),Z6284,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7169 u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3557,Z7465,(R u6 Z262 6)⟩,⟨(R Z1199 u119 119),Z4686,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1953,Z5524,Z1953,Z1953⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z6520 u119 119),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3813,Z7611,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u123 Z1390 123),Z4858,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R Z2158 u10 10),Z5748,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u113 Z2939 113),Z6769,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u74 Z704 74),Z4078,Z7847,(R u74 Z704 74)⟩,⟨(R u96 Z1546 96),Z5100,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2308,Z6106,Z2308,Z2308⟩,⟨Z3145,Z7071,Z3145,Z3145⟩⟩,⟨⟨Z967,Z4366,Z967,Z967⟩,⟨(R Z1734 u33 33),Z5261,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2431 112),Z6318,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3339,(R Z7316 u119 119),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3424,Z7361,(R u65 Z64 65)⟩,⟨(R u116 Z1028 116),Z4454,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1840 u35 35),Z5312,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u112 Z2473 112),Z6362,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z323 u5 5),Z3632,Z7512,(R Z323 u5 5)⟩,⟨(R u96 Z1244 96),Z4751,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u99 Z2014 99),Z5571,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2771,Z6610,Z2771,Z2771⟩⟩,⟨⟨Z557,Z3862,Z7709,Z557⟩,⟨(R u32 Z1431 32),Z4923,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2212 u59 59),Z5819,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z2995,Z6805,Z2995,Z2995⟩⟩,⟨⟨Z771,Z4174,Z771,Z771⟩,⟨(R u32 Z1582 32),Z5147,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2339,Z6152,Z2339,Z2339⟩,⟨Z3191,Z7102,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z151,Z3452,Z7406,Z151⟩,⟨(R u21 Z1100 21),Z4538,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5459,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2510 113),Z6400,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3684,Z7545,(R Z352 u67 67)⟩,⟨Z1307,Z4772,Z1307,Z1307⟩,⟨(R u112 Z2058 112),Z5636,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z2794 51),(R Z6676 u119 119),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z618,Z3881,Z7747,Z618⟩,⟨Z1478,Z5010,Z1478,Z1478⟩,⟨(R u123 (R u99 Z2235 99) 123),Z5869,(R u123 (R u99 Z2235 99) 123),(R u123 (R u99 Z2235 99) 123)⟩,⟨(R u123 (R Z3050 u115 115) 123),Z6843,(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4238,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1634 32),Z5197,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2361 48),Z6253,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u123 Z3249 123),Z7145,(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3510,(R Z7440 u119 119),(R Z189 u67 67)⟩,⟨(R u21 Z1159 21),Z4614,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R Z1923 u97 97),Z5491,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R (R u51 (R Z2600 u35 35) 51) u52 52) u59 59),Z6438,(R (R (R u51 (R Z2600 u35 35) 51) u52 52) u59 59),(R (R (R u51 (R Z2600 u35 35) 51) u52 52) u59 59)⟩⟩,⟨⟨(R u74 Z496 74),Z3741,Z7585,(R u74 Z496 74)⟩,⟨Z1351,Z4812,Z1351,Z1351⟩,⟨Z2110,Z5723,Z2110,Z2110⟩,⟨Z2882,Z6734,Z2882,Z2882⟩⟩,⟨⟨Z660,Z4018,Z7809,Z660⟩,⟨(R Z1518 u85 85),Z5068,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2279 112),Z5992,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3121,Z7053,Z3121,Z3121⟩⟩,⟨⟨Z933,Z4314,Z933,Z933⟩,⟨(R u96 Z1652 96),Z5226,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2403 48),Z6294,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3320,Z7297,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u6 Z266 6),Z3564,Z7471,(R u6 Z266 6)⟩,⟨(R u32 Z1206 32),Z4706,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1967,Z5537,Z1967,Z1967⟩,⟨(R u113 Z2724 113),Z6532,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z517,Z3824,Z7617,Z517⟩,⟨Z1400,Z4897,Z1400,Z1400⟩,⟨Z2168,Z5785,Z2168,Z2168⟩,⟨Z2962,Z6778,Z2962,Z2962⟩⟩,⟨⟨Z735,Z4094,Z735,Z735⟩,⟨(R u96 Z1556 96),Z5107,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2313,Z6112,Z2313,Z2313⟩,⟨Z3151,Z7077,Z3151,Z3151⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4382,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1749,Z5265,Z1749,Z1749⟩,⟨(R u112 Z2435 112),Z6329,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3352,Z7322,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3378,Z7329,(R u65 Z22 65)⟩,⟨Z1001,Z4406,Z1001,Z1001⟩,⟨(R Z1761 u97 97),Z5280,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2458 48),(R Z6335 u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u6 (R Z272 u5 5) 6),Z3575,(R Z7483 u119 119),(R u6 (R Z272 u5 5) 6)⟩,⟨(R u32 Z1216 32),Z4730,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1975 u70 70),Z5555,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2754,Z6544,Z2754,Z2754⟩⟩,⟨⟨Z530,Z3829,(R Z7629 u119 119),Z530⟩,⟨(R u123 Z1406 123),Z4906,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2176,Z5801,Z2176,Z2176⟩,⟨Z2978,Z6786,Z2978,Z2978⟩⟩,⟨⟨Z740,Z4122,Z740,Z740⟩,⟨(R u96 Z1561 96),Z5127,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2326,Z6118,Z2326,Z2326⟩,⟨Z3156,Z7085,Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3433,Z7376,(R u1 Z89 1)⟩,⟨Z1036,Z4478,Z1036,Z1036⟩,⟨(R u116 (R u99 Z1847 99) 116),Z5416,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u112 Z2478 112),Z6373,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z334,Z3641,Z7519,Z334⟩,⟨(R (R Z1275 u9 9) u17 17),Z4759,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2030,Z5580,Z2030,Z2030⟩,⟨Z2777,Z6620,Z2777,Z2777⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3869,Z7717,(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1450 96),Z4932,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u123 (R u99 Z2223 99) 123),Z5833,(R u123 (R u99 Z2223 99) 123),(R u123 (R u99 Z2223 99) 123)⟩,⟨(R u123 Z3028 123),Z6813,(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨Z777,Z4194,Z777,Z777⟩,⟨(R u96 Z1603 96),Z5164,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2344,Z6159,Z2344,Z2344⟩,⟨Z3206,Z7120,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z164,Z3463,Z7413,Z164⟩,⟨(R u6 Z1114 6),Z4558,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z1905,Z5473,Z1905,Z1905⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6412,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R u6 Z365 6),Z3706,(R Z7557 u119 119),(R u6 Z365 6)⟩,⟨Z1322,Z4779,Z1322,Z1322⟩,⟨(R u112 Z2070 112),Z5671,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u51 Z2805 51),(R Z6691 u119 119),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3886,(R Z7759 u119 119),(R (R Z639 u5 5) u9 9)⟩,⟨Z1485,Z5057,Z1485,Z1485⟩,⟨(R u48 Z2249 48),Z5895,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3077 u52 52) u59 59),Z6858,(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4258,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1640 32),Z5211,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2377 112),Z6268,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7153,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3519,Z7448,(R u65 Z233 65)⟩,⟨Z1173,Z4638,Z1173,Z1173⟩,⟨(R u6 Z1931 6),Z5502,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R u116 Z2672 116),Z6496,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R u74 Z501 74),Z3761,(R Z7593 u119 119),(R u74 Z501 74)⟩,⟨Z1362,Z4829,Z1362,Z1362⟩,⟨(R (R Z2135 u73 73) u97 97),Z5733,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2927 113),Z6741,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z669 u73 73),Z4046,(R Z7823 u119 119),(R Z669 u73 73)⟩,⟨(R u32 Z1523 32),Z5077,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2287 112),Z6010,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3132,Z7060,Z3132,Z3132⟩⟩,⟨⟨(R u51 Z945 51),Z4334,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u96 Z1657 96),Z5237,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),Z6300,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3326,Z7306,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3386,Z7346,(R u6 (R u1 Z36 1) 6)⟩,⟨Z1018,Z4422,Z1018,Z1018⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5298,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u48 Z2464 48),Z6346,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z308,Z3614,Z7491,Z308⟩,⟨(R u96 Z1229 96),Z4736,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1993,Z5561,Z1993,Z1993⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6556 u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z535 u9 9),Z3842,Z7692,(R Z535 u9 9)⟩,⟨(R u32 Z1418 32),Z4911,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2180 74),Z5810,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2985,Z6795,Z2985,Z2985⟩⟩,⟨⟨Z749,Z4138,Z749,Z749⟩,⟨(R u32 Z1575 32),Z5139,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2331,Z6129,Z2331,Z2331⟩,⟨Z3165,(R Z7091 u119 119),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3439,(R Z7392 u119 119),(R u1 Z100 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4510,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5427,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u112 Z2482 112),Z6382,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z341,Z3660,Z7526,Z341⟩,⟨Z1281,Z4763,Z1281,Z1281⟩,⟨(R u48 Z2039 48),Z5585,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2782,Z6634,Z2782,Z2782⟩⟩,⟨⟨(R Z588 u10 10),Z3873,(R Z7727 u119 119),(R Z588 u10 10)⟩,⟨(R u96 Z1457 96),Z4961,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u123 Z2227 123),Z5849,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R u123 Z3035 123),Z6829,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4210,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1607 96),Z5183,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2348,Z6234,Z2348,Z2348⟩,⟨Z3211,Z7125,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z180,Z3488,(R Z7419 u119 119),Z180⟩,⟨(R (R Z1145 u70 70) u85 85),Z4582,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1912,Z5478,Z1912,Z1912⟩,⟨(R u113 Z2553 113),Z6424,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z386,Z3715,(R Z7563 u119 119),Z386⟩,⟨(R u74 Z1336 74),Z4799,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2076 112),Z5701,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2840,(R Z6700 u119 119),Z2840,Z2840⟩⟩,⟨⟨Z646,Z3986,(R Z7765 u119 119),Z646⟩,⟨Z1508,Z5061,Z1508,Z1508⟩,⟨(R u48 Z2259 48),Z5960,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u123 (R u116 Z3086 116) 123),(R Z6865 u119 119),(R u123 (R u116 Z3086 116) 123),(R u123 (R u116 Z3086 116) 123)⟩⟩,⟨⟨Z920,Z4278,Z920,Z920⟩,⟨(R u96 Z1645 96),Z5215,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2387 112),(R Z6280 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7163 u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3525,Z7461,(R u6 Z259 6)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4666,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u6 Z1942 6),Z5506,(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z6514,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R u74 Z505 74),Z3784,Z7607,(R u74 Z505 74)⟩,⟨(R Z1382 u59 59),Z4853,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨Z2144,Z5744,Z2144,Z2144⟩,⟨(R u123 (R u113 Z2934 113) 123),Z6765,(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨(R u6 Z680 6),Z4062,Z7831,(R u6 Z680 6)⟩,⟨(R u32 Z1533 32),Z5093,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2303,(R Z6016 u119 119),Z2303,Z2303⟩,⟨Z3139,Z7067,Z3139,Z3139⟩⟩,⟨⟨(R u51 Z955 51),Z4354,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1725,Z5253,Z1725,Z1725⟩,⟨(R u112 Z2428 112),Z6309,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3333,Z7312,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3395,Z7357,(R u6 (R u1 Z42 1) 6)⟩,⟨(R u116 Z1024 116),Z4438,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1818,Z5306,Z1818,Z1818⟩,⟨(R u48 Z2469 48),Z6352,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z320,Z3618,(R Z7497 u119 119),Z320⟩,⟨(R u96 Z1238 96),Z4742,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u99 Z2004 99),Z5565,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2768,Z6568,Z2768,Z2768⟩⟩,⟨⟨Z544,Z3859,Z7705,Z544⟩,⟨(R u32 Z1425 32),Z4917,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2189,Z5814,Z2189,Z2189⟩,⟨Z2991,Z6801,Z2991,Z2991⟩⟩,⟨⟨Z765,Z4162,Z765,Z765⟩,⟨(R u32 Z1579 32),Z5144,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2336,Z6142,Z2336,Z2336⟩,⟨Z3184,Z7097,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z146,Z3447,Z7401,Z146⟩,⟨(R u21 Z1096 21),Z4526,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1871,Z5453,Z1871,Z1871⟩,⟨(R u112 Z2487 112),Z6390,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3668,Z7541,(R Z348 u67 67)⟩,⟨(R Z1304 u73 73),Z4769,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨(R u48 Z2047 48),Z5606,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2786,Z6644,Z2786,Z2786⟩⟩,⟨⟨Z600,Z3878,Z7743,Z600⟩,⟨(R u21 Z1474 21),Z5005,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u123 (R u99 Z2232 99) 123),Z5864,(R u123 (R u99 Z2232 99) 123),(R u123 (R u99 Z2232 99) 123)⟩,⟨(R u123 (R Z3046 u115 115) 123),Z6836,(R u123 (R Z3046 u115 115) 123),(R u123 (R Z3046 u115 115) 123)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4226,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1629 32),Z5189,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2352 48),Z6243,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3234 u59 59),(R Z7133 u119 119),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨Z186,Z3496,Z7436,Z186⟩,⟨(R u21 Z1149 21),Z4602,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z1919 u97 97),Z5486,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2557 113),(R Z6434 u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z403 u70 70),Z3733,Z7581,(R Z403 u70 70)⟩,⟨Z1342,Z4805,Z1342,Z1342⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5712,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2866 u52 52),Z6708,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z653,Z4006,Z7800,Z653⟩,⟨Z1515,Z5065,Z1515,Z1515⟩,⟨(R u112 Z2273 112),Z5976,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3108,(R Z6878 u119 119),Z3108,Z3108⟩⟩,⟨⟨Z930,Z4302,Z930,Z930⟩,⟨(R u96 Z1649 96),Z5221,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2399,Z6290,Z2399,Z2399⟩,⟨Z3317,Z7171,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3559,Z7467,(R u6 Z263 6)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4690,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1955,Z5528,Z1955,Z1955⟩,⟨(R u116 Z2680 116),Z6524,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3816,Z7613,(R u74 (R Z509 u73 73) 74)⟩,⟨Z1394,Z4868,Z1394,Z1394⟩,⟨(R Z2159 u10 10),Z5749,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2946,Z6771,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z716 74),Z4082,(R Z7850 u119 119),(R u74 Z716 74)⟩,⟨(R u96 Z1547 96),Z5101,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2310,Z6108,Z2310,Z2310⟩,⟨Z3146,Z7072,Z3146,Z3146⟩⟩,⟨⟨(R Z984 u115 115),Z4370,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5262,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z6320,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3341,Z7317,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3425,Z7370,(R u65 Z65 65)⟩,⟨(R u116 Z1030 116),Z4458,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1843 u35 35) u52 52),Z5362,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u112 Z2474 112),Z6364,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z326 u5 5),Z3633,Z7514,(R Z326 u5 5)⟩,⟨(R u96 Z1245 96),Z4753,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u99 Z2016 99),Z5575,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2773,Z6612,Z2773,Z2773⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3863,Z7711,(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1432 32),Z4926,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2214 u35 35) u59 59),Z5828,(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,⟨Z2996,Z6807,Z2996,Z2996⟩⟩,⟨⟨Z772,Z4178,Z772,Z772⟩,⟨(R u96 Z1599 96),Z5152,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2340,(R Z6153 u119 119),Z2340,Z2340⟩,⟨Z3193,(R Z7103 u119 119),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z152,Z3454,(R Z7407 u119 119),Z152⟩,⟨(R u21 (R u6 Z1101 6) 21),Z4542,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5460,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2515 113),Z6406,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z353,Z3697,Z7547,Z353⟩,⟨Z1309,Z4773,Z1309,Z1309⟩,⟨(R u112 Z2061 112),Z5649,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2795,Z6680,Z2795,Z2795⟩⟩,⟨⟨Z621,Z3882,Z7749,Z621⟩,⟨(R u21 Z1480 21),Z5011,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2242,Z5870,Z2242,Z2242⟩,⟨(R u123 (R Z3051 u115 115) 123),(R Z6844 u119 119),(R u123 (R Z3051 u115 115) 123),(R u123 (R Z3051 u115 115) 123)⟩⟩,⟨⟨Z883,Z4242,Z883,Z883⟩,⟨(R u32 Z1636 32),Z5198,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),Z6254,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u123 Z3250 123),Z7147,(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3512,Z7441,(R Z190 u67 67)⟩,⟨(R u21 Z1160 21),Z4618,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1924,Z5492,Z1924,Z1924⟩,⟨(R u116 Z2668 116),Z6440,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R u74 Z497 74),Z3756,Z7587,(R u74 Z497 74)⟩,⟨(R u74 Z1352 74),Z4814,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2121,Z5727,Z2121,Z2121⟩,⟨(R u116 Z2885 116),Z6735,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z664,Z4030,Z7811,Z664⟩,⟨Z1519,Z5069,Z1519,Z1519⟩,⟨(R u112 Z2280 112),Z5997,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7054,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z934,Z4318,Z934,Z934⟩,⟨(R u96 Z1653 96),Z5228,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),Z6295,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3321,Z7299,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u6 Z267 6),Z3566,Z7473,(R u6 Z267 6)⟩,⟨(R u32 Z1209 32),Z4710,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1971,Z5538,Z1971,Z1971⟩,⟨Z2734,Z6537,Z2734,Z2734⟩⟩,⟨⟨Z518,Z3825,(R Z7623 u119 119),Z518⟩,⟨(R u123 Z1401 123),Z4900,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R u74 Z2169 74),Z5788,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2965,Z6779,Z2965,Z2965⟩⟩,⟨⟨Z736,Z4098,Z736,Z736⟩,⟨(R u96 Z1557 96),Z5110,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2314,Z6113,Z2314,Z2314⟩,⟨Z3152,(R Z7078 u119 119),Z3152,Z3152⟩⟩,⟨⟨Z989,Z4386,Z989,Z989⟩,⟨Z1751,Z5266,Z1751,Z1751⟩,⟨(R u112 Z2436 112),Z6330,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3359,Z7324,Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41370 ok41370)
