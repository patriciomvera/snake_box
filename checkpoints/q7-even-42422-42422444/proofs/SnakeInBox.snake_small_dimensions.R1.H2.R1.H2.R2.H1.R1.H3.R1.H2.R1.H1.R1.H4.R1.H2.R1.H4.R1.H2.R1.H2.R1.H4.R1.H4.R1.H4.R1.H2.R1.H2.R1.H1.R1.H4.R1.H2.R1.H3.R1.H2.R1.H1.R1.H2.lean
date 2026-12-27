import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s32217 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1144021519950659638) (lf 1106053) (lf 1106053)) (node (lf 19998818348) (lf 9298276023513268551766) (lf 19998818348) (lf 19998818348)) (node (lf 114912724033677) (lf 945832893064855564) (lf 114912724033677) (lf 114912724033677)) (lf 66528306159669)) (node (node (lf 1207006484530069517) (lf 6862900447727854010392) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12685058213) (lf 891790800202547214) (lf 12685058213) (lf 12685058213)) (node (lf 1744981) (lf 747675611254013966) (lf 1744981) (lf 1744981)) (lf 114852675792889672658288700)) (node (node (lf 14295474329) (lf 9298059825442386935848) (lf 14295474329) (lf 14295474329)) (node (lf 4228243487) (lf 1157562554328760358) (lf 4228243487) (lf 4228243487)) (node (lf 16846135515) (lf 115456506216470) (lf 16846135515) (lf 16846135515)) (lf 3195173)) (node (node (lf 1351717) (lf 9150485880549023481910) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 9076437670186895654920) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1712289) (lf 945847188998209574) (lf 1712289) (lf 1712289)) (lf 3539285))) (node (node (node (lf 13221798021) (lf 6346382602065745772560) (lf 13221798021) (lf 13221798021)) (node (lf 96768634421388) (lf 1157502079175065608) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027448519) (lf 9076545758776975998988) (lf 14027448519) (lf 14027448519)) (lf 69826975031351)) (node (node (lf 6346382602072256233604) (lf 6346391615862070296604) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8120639543) (lf 107762944606230) (lf 8120639543) (lf 8120639543)) (node (lf 65426915254295) (lf 7748542316153569624078) (lf 65426915254295) (lf 65426915254295)) (lf 1056893)) (node (node (lf 1253401) (lf 7527055302971760164908) (lf 1253401) (lf 1253401)) (node (lf 1564849) (lf 945864784204152902) (lf 1564849) (lf 1564849)) (node (lf 6241820701) (lf 9224119724561060380708) (lf 6241820701) (lf 6241820701)) (lf 3260715)) (node (node (lf 1026919682631049348) (lf 9298077849736501100602) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99135754527527676485861384) (lf 8560027915313891016712) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621361844068098120) (lf 9224281871739832057924) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3260771))) (node (node (node (lf 84122371432583) (lf 6715389541134645952528) (lf 84122371432583) (lf 84122371432583)) (node (lf 855780697969049742) (lf 1157552656710696968) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965263) (lf 8560235083095773691916) (lf 7583965263) (lf 7583965263)) (lf 66528440393785)) (node (node (lf 87420906365063) (lf 9371864809538799108124) (lf 87420906365063) (lf 87420906365063)) (node (lf 1531963) (lf 1157516374705487908) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 882795691481792534) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3547567)) (node (node (lf 14698373259) (lf 9298086849239174463532) (lf 14698373259) (lf 14698373259)) (node (lf 1663171) (lf 115459526393938) (lf 1663171) (lf 1663171)) (node (lf 6376054815) (lf 909817292467552292) (lf 6376054815) (lf 6376054815)) (lf 3506497)) (node (node (lf 26940786663461) (lf 9150548940839411433544) (lf 26940786663461) (lf 26940786663461)) (node (lf 7969930299079227113608) (lf 8560181037701221892104) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250187) (lf 8560235114981610897478) (lf 16846250187) (lf 16846250187)) (lf 3539313))) (node (node (node (lf 7379454317793297612932) (lf 9298077826646756917264) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16174686381) (lf 1157540562351046668) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 1107963581577740302) (lf 16174948497) (lf 16174948497)) (lf 69827243696219)) (node (node (lf 82209907429036952849072140) (lf 9372026940224896368670) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094009373) (lf 1125990074983677985) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 945863679390810134) (lf 14564368585) (lf 14564368585)) (lf 3375385)) (node (node (lf 34636696838159) (lf 9150548926545760272430) (lf 34636696838159) (lf 34636696838159)) (node (lf 7822338331541218279556) (lf 6124949611188743929864) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 761937) (lf 8560172046994641551398) (lf 761937) (lf 761937)) (lf 3457353)) (node (node (lf 128104984289447) (lf 9298276018015710412876) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634004080183119200394) (lf 1125974681821544456) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957100495022) (lf 1107996566927343690) (lf 131957100495022) (lf 131957100495022)) (lf 3277179)))) (node (node (node (node (lf 1597575) (lf 981902379597906006) (lf 1597575) (lf 1597575)) (node (lf 401453) (lf 9372026973210245202010) (lf 401453) (lf 401453)) (node (lf 936861435992506508) (lf 6125057699778824273932) (lf 936861435992506508) (lf 936861435992506508)) (lf 68727597867061)) (node (node (lf 112709673787531) (lf 6346436649659320827928) (lf 112709673787531) (lf 112709673787531)) (node (lf 1499191) (lf 1044913185855119374) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230532) (lf 7453367389375915655182) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 140754468700348)) (node (node (lf 98966516727940) (lf 9371864816135868874792) (lf 98966516727940) (lf 98966516727940)) (node (lf 12819325103) (lf 1157536168062566468) (lf 12819325103) (lf 12819325103)) (node (lf 14967070923) (lf 1108013059601661974) (lf 14967070923) (lf 14967070923)) (lf 3162407)) (node (node (lf 160532187643941) (lf 9371864823832450269238) (lf 160532187643941) (lf 160532187643941)) (node (lf 1646665) (lf 891787497707847688) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 9224416963235979001894) (lf 1876163) (lf 1876163)) (lf 3539291))) (node (node (node (lf 11208351879) (lf 7526974222785304559632) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 141296371154952) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 8560172032700990390284) (lf 13893198023) (lf 13893198023)) (lf 13798732086116386258998)) (node (node (lf 7527046286980775231620) (lf 6420241642551826022428) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8120639529) (lf 141300800765974) (lf 8120639529) (lf 8120639529)) (node (lf 47834326425623) (lf 9224281842053018107918) (lf 47834326425623) (lf 47834326425623)) (lf 2105597)) (node (node (lf 10330573028833030774792) (lf 9371765739143089799212) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548465) (lf 141300532674630) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 8560172045895129923620) (lf 14832853197) (lf 14832853197)) (lf 3457327)) (node (node (lf 161631296618535) (lf 9298276008120105762874) (lf 161631296618535) (lf 161631296618535)) (node (lf 110514274869385) (lf 7231871349203642138632) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 9224317900536851087428) (lf 132506789388489) (lf 132506789388489)) (lf 3211625))) (node (node (node (lf 110511187370119) (lf 7895981161854204739600) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288703017) (lf 725157614727577612) (lf 3288703017) (lf 3288703017)) (node (lf 7583965257) (lf 9076842996352382992396) (lf 7583965257) (lf 7583965257)) (lf 113643749955257345633878072)) (node (node (lf 96217938911367) (lf 9298239962830412316700) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548475) (lf 891802896977936420) (lf 1548475) (lf 1548475)) (node (lf 1108007568621101254) (lf 1044925280483049494) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3178765)) (node (node (lf 119859250954378) (lf 9371909854331165917228) (lf 119859250954378) (lf 119859250954378)) (node (lf 1459212463857270853) (lf 1157562557281550418) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070935) (lf 945846089486581796) (lf 14967070935) (lf 14967070935)) (lf 3195205)) (node (node (lf 31338833174537) (lf 9372026963314640552008) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443753096) (lf 8560199052099731406856) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8389238829) (lf 1044943972986585158) (lf 8389238829) (lf 8389238829)) (lf 3211639))) (node (node (node (lf 1155211) (lf 9298275985030361579536) (lf 1155211) (lf 1155211)) (node (lf 12550856885) (lf 1157560353560641548) (lf 12550856885) (lf 12550856885)) (node (lf 6107603027) (lf 7305649321597894688782) (lf 6107603027) (lf 6107603027)) (lf 13946306041455445950554)) (node (node (lf 97316511015053) (lf 6420241649148895789096) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685107357) (lf 882796790993436705) (lf 12685107357) (lf 12685107357)) (node (lf 16711884953) (lf 1126007667169984534) (lf 16711884953) (lf 16711884953)) (lf 3490073)) (node (node (lf 12819095695) (lf 9372026949020989390894) (lf 12819095695) (lf 12819095695)) (node (lf 1630279) (lf 8559919828922833928200) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 7453376409769309945894) (lf 1827033) (lf 1827033)) (lf 3195211)) (node (node (lf 97318121808009) (lf 9372026966613175435342) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436448843) (lf 7231763265011608305676) (lf 5436448843) (lf 5436448843)) (node (lf 13577380161131920359472) (lf 9076843034835289964626) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3416479)))) (node (node (node (node (lf 1122437) (lf 1144052856904466556) (lf 1122437) (lf 1122437)) (node (lf 368653) (lf 9372063014101892137072) (lf 368653) (lf 368653)) (node (lf 1695823) (lf 7748371178268217606156) (lf 1695823) (lf 1695823)) (lf 13724936103172250681396)) (node (node (lf 86321394720901) (lf 8855211858086892765208) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416639143) (lf 1157560353694859278) (lf 12416639143) (lf 12416639143)) (node (lf 14832804051) (lf 9076680867865308987406) (lf 14832804051) (lf 14832804051)) (lf 14093889002893308837950)) (node (node (lf 116560313417860) (lf 9150548923247225389096) (lf 116560313417860) (lf 116560313417860)) (node (lf 12819292319) (lf 1157552660737228868) (lf 12819292319) (lf 12819292319)) (node (lf 16846119123) (lf 1126035154961088534) (lf 16846119123) (lf 16846119123)) (lf 3309863)) (node (node (lf 125905692598437) (lf 8043744286519220420662) (lf 125905692598437) (lf 125905692598437)) (node (lf 40136939708425) (lf 74774575497224) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 7453376426261984362564) (lf 15638241445) (lf 15638241445)) (lf 3440993))) (node (node (node (lf 1122313) (lf 6198817656675055681552) (lf 1122313) (lf 1122313)) (node (lf 3154436111) (lf 1157516372826439688) (lf 3154436111) (lf 3154436111)) (node (lf 13893197967) (lf 7453376395475658784780) (lf 13893197967) (lf 13893197967)) (lf 140204310192311)) (node (node (lf 43432789811215) (lf 9371720694350722990108) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639129) (lf 141302814277654) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215052822) (lf 9224317870850037137422) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3219847)) (node (node (lf 972878685320454280) (lf 7822338316140471222316) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1515681) (lf 1157540566511796298) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 7453376408669798318116) (lf 16980353237) (lf 16980353237)) (lf 3359035)) (node (node (lf 96218610196615) (lf 8855355999663247949896) (lf 96218610196615) (lf 96218610196615)) (node (lf 119310502125705) (lf 9224119709167897591816) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789159081) (lf 1107993268392460356) (lf 132506789159081) (lf 132506789159081)) (lf 3309933))) (node (node (node (lf 110512261111941) (lf 7527055287578597376016) (lf 110512261111941) (lf 110512261111941)) (node (lf 7583703081) (lf 1157515273583230988) (lf 7583703081) (lf 7583703081)) (node (lf 14027448521) (lf 738668406630432782) (lf 14027448521) (lf 14027448521)) (lf 1153058409375531192)) (node (node (lf 7600770206283894702214) (lf 7895963155152276619294) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16845889723) (lf 1157536165915082788) (lf 16845889723) (lf 16845889723)) (node (lf 5973385289) (lf 882796790993436694) (lf 5973385289) (lf 5973385289)) (lf 3211535)) (node (node (lf 10478164998020239958028) (lf 9298239971626505338924) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 117111747322053) (lf 141303753916532) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038159) (lf 9076843009546522525732) (lf 14967038159) (lf 14967038159)) (lf 3342661)) (node (node (lf 89462576903014139050622984) (lf 8855392030659290234956) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 181424653697099) (lf 8560235080896750436360) (lf 181424653697099) (lf 181424653697099)) (node (lf 200119438377004) (lf 9224480031222948347974) (lf 200119438377004) (lf 200119438377004)) (lf 3424633))) (node (node (node (lf 1663115) (lf 6198808653873847435288) (lf 1663115) (lf 1663115)) (node (lf 1523894) (lf 141296773808142) (lf 1523894) (lf 1523894)) (node (lf 7718232147) (lf 738668411999256590) (lf 7718232147) (lf 7718232147)) (lf 1144052860663447770)) (node (node (lf 97316510998665) (lf 9297933724652820332584) (lf 97316510998665) (lf 97316510998665)) (node (lf 16980091061) (lf 909818394999078950) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905995) (lf 108859436351510) (lf 52232909905995) (lf 52232909905995)) (lf 3473693)) (node (node (lf 270367) (lf 7527172400960118521908) (lf 270367) (lf 270367)) (node (lf 179225630408775) (lf 639585915353808904) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810649) (lf 9076689888258703278118) (lf 1810649) (lf 1810649)) (lf 3342667)) (node (node (lf 6789194545579406164104) (lf 9298140914424935563348) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5167996941) (lf 8559928838321111941132) (lf 5167996941) (lf 5167996941)) (node (lf 1153054011328954544) (lf 9224480037820018114642) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3383707)))) (node (node (node (node (lf 11074117765) (lf 6346364587667236257808) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 141300398063649) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104534031) (lf 7231871351402665394188) (lf 52232104534031) (lf 52232104534031)) (lf 69827109511283)) (node (node (lf 112711552868493) (lf 9371864807339775852568) (lf 112711552868493) (lf 112711552868493)) (node (lf 16577454263) (lf 141298250317846) (lf 16577454263) (lf 16577454263)) (node (lf 990910679573217476) (lf 8560181040999756775438) (lf 990910679573217476) (lf 990910679573217476)) (lf 17114783935)) (node (node (lf 47830836387863) (lf 9372026945722454507560) (lf 47830836387863) (lf 47830836387863)) (node (lf 466993) (lf 1157562556342026308) (lf 466993) (lf 466993)) (node (lf 6241869901) (lf 7748380198661611896868) (lf 6241869901) (lf 6241869901)) (lf 3522857)) (node (node (lf 125906229502117) (lf 9372026953419035902006) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 7231862342004387381256) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642313) (lf 9076689904751377694788) (lf 66528037642313) (lf 66528037642313)) (lf 3539297))) (node (node (node (lf 40134926082057) (lf 6346436645261274316816) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702695) (lf 1157536164036034568) (lf 11879702695) (lf 11879702695)) (node (lf 14966972559) (lf 9224263826554996965388) (lf 14966972559) (lf 14966972559)) (lf 136356019486902)) (node (node (lf 1216014783430656015) (lf 7600896313666168111132) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622837) (lf 141303753916438) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 1107963581578510350) (lf 122609976631495) (lf 122609976631495)) (lf 3416479)) (node (node (lf 14698127499) (lf 9150503889449974857772) (lf 14698127499) (lf 14698127499)) (node (lf 2105505) (lf 1157560357721391178) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 9076689887159191650340) (lf 6376087639) (lf 6376087639)) (lf 3350935)) (node (node (lf 95668787273862) (lf 7896161336625625464904) (lf 95668787273862) (lf 95668787273862)) (node (lf 128107668906181) (lf 9076680864566774104072) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117020815994978472) (lf 8560199086184591867974) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3408241))) (node (node (node (lf 110512261243017) (lf 7527172381168909221904) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702673) (lf 1157533965281181708) (lf 11879702673) (lf 11879702673)) (node (lf 16174948557) (lf 909805195020648462) (lf 16174948557) (lf 16174948557)) (lf 69827377979451)) (node (node (lf 7600842271574514024582) (lf 9298077834343338311710) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4094124077) (lf 1157552658589745188) (lf 4094124077) (lf 4094124077)) (node (lf 14564384981) (lf 91267250044950) (lf 14564384981) (lf 14564384981)) (lf 3440913)) (node (node (lf 1810589) (lf 9372080991117006307372) (lf 1810589) (lf 1810589)) (node (lf 125907571875973) (lf 1157562559697469558) (lf 125907571875973) (lf 125907571875973)) (node (lf 14966972575) (lf 9224480012531250675748) (lf 14966972575) (lf 14966972575)) (lf 3260743)) (node (node (lf 101716168335525) (lf 9298140910026889052236) (lf 101716168335525) (lf 101716168335525)) (node (lf 113813212455051) (lf 1044909888126124040) (lf 113813212455051) (lf 113813212455051)) (node (lf 15772278959) (lf 9224317903835385970762) (lf 15772278959) (lf 15772278959)) (lf 3162491))) (node (node (node (lf 42334217707533) (lf 7895909108658213191704) (lf 42334217707533) (lf 42334217707533)) (node (lf 1387172460931514421) (lf 882794047180668942) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 981902380739748034) (lf 7305658328797149446158) (lf 981902380739748034) (lf 981902380739748034)) (lf 1144052309766652090)) (node (node (lf 7674638256168252850312) (lf 9371765736944066543656) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341807) (lf 1157540564095877158) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439179) (lf 1044946171204288534) (lf 121510733439179) (lf 121510733439179)) (lf 3473695)) (node (node (lf 1319071) (lf 9298140896832749518900) (lf 1319071) (lf 1319071)) (node (lf 113812943986823) (lf 7453124191697502322696) (lf 113812943986823) (lf 113812943986823)) (node (lf 1777873) (lf 909818391979180070) (lf 1777873) (lf 1777873)) (lf 3293523)) (node (node (lf 8560118009301034123400) (lf 9372081013107238862932) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912724082829) (lf 747674506507763724) (lf 114912724082829) (lf 114912724082829)) (lf 8255365235) (lf 954870333050617872))))) (node (node (node (node (node (lf 1138821) (lf 963877535123947578) (lf 1138821) (lf 1138821)) (node (lf 19998916652) (lf 9372081014206750490710) (lf 19998916652) (lf 19998916652)) (node (lf 121509793800333) (lf 1044912086343401484) (lf 121509793800333) (lf 121509793800333)) (lf 68727329415253)) (node (node (lf 1207006484530167821) (lf 7526983234382605828120) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1548469) (lf 909815644944941070) (lf 1548469) (lf 1548469)) (node (lf 64327135158341) (lf 9076545759876487626766) (lf 64327135158341) (lf 64327135158341)) (lf 140754468946140)) (node (node (lf 14295670937) (lf 9371846801737359360040) (lf 14295670937) (lf 14295670937)) (node (lf 8523341871) (lf 891820489163980868) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066955) (lf 1108000964973576214) (lf 122610245066955) (lf 122610245066955)) (lf 3227941)) (node (node (lf 29140078370853) (lf 9298059833138968330294) (lf 29140078370853) (lf 29140078370853)) (node (lf 927851487757353094) (lf 9224011622776840503304) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9445732885817342951584) (lf 9076743931454231822374) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359063))) (node (node (node (lf 9597689991) (lf 6420169578360718196752) (lf 9597689991) (lf 9597689991)) (node (lf 103365905588364) (lf 639585916092006408) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912858267791) (lf 9224119711366920847372) (lf 114912858267791) (lf 114912858267791)) (lf 13798732086666477846614)) (node (node (lf 7526974222789667537028) (lf 7526983236581629083676) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3825639465) (lf 108862456250390) (lf 3825639465) (lf 3825639465)) (node (lf 52232641470535) (lf 8560199055398266290190) (lf 52232641470535) (lf 52232641470535)) (lf 1056889)) (node (node (lf 10330573015638421454856) (lf 8855220876281263800364) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1564833) (lf 945864782056669254) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 7305793448880598712356) (lf 6241755165) (lf 6241755165)) (lf 3309867)) (node (node (lf 1368103) (lf 8855419042361449857082) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 738665113464373256) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621361844068098088) (lf 8560235113882099269700) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3309923))) (node (node (node (lf 92918464454791) (lf 7379472327789397770256) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288719401) (lf 141296371925000) (lf 3288719401) (lf 3288719401)) (node (lf 5436448841) (lf 945832895347048460) (lf 5436448841) (lf 5436448841)) (lf 66528440295481)) (node (node (lf 113809185431687) (lf 7896134290838605381660) (lf 113809185431687) (lf 113809185431687)) (node (lf 8254890043) (lf 882795697723179044) (lf 8254890043) (lf 8254890043)) (node (lf 999917878962176198) (lf 891802890870751254) (lf 999917878962176198) (lf 999917878962176198)) (lf 3383707)) (node (node (lf 102265185861770) (lf 8043744281021662281772) (lf 102265185861770) (lf 102265185861770)) (node (lf 1728707) (lf 141301337981010) (lf 1728707) (lf 1728707)) (node (lf 8523604047) (lf 9076707901557701165092) (lf 8523604047) (lf 8523604047)) (lf 3522881)) (node (node (lf 31338833174565) (lf 8855419050058031251528) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560226109437932765320) (lf 891787500795248648) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8389533773) (lf 945864781184254022) (lf 8389533773) (lf 8389533773)) (lf 3178869))) (node (node (node (lf 7379454317793767399558) (lf 9371864802941729341456) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879653521) (lf 1044923633632083980) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 1125977980355657742) (lf 1728595) (lf 1728595)) (lf 69827243696187)) (node (node (lf 82209907429036952849072136) (lf 9298275992726942973982) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107741) (lf 1125990077601628196) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 1044942872669356054) (lf 16711885013) (lf 16711885013)) (lf 3408153)) (node (node (lf 52228882882575) (lf 9371909855430677545006) (lf 52228882882575) (lf 52228882882575)) (node (lf 8412634141899923931268) (lf 7231754255613330292744) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 729169) (lf 882796794214907942) (lf 729169) (lf 729169)) (lf 3490121)) (node (node (lf 101716168335497) (lf 9372062994310682837068) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634058123378647646346) (lf 639588114377064460) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139654084542638) (lf 1126010965705261130) (lf 139654084542638) (lf 139654084542638)) (lf 3309947)))) (node (node (node (node (lf 1597579) (lf 1135039060579942512) (lf 1597579) (lf 1597579)) (node (lf 3020201997) (lf 9298276025712291807322) (lf 3020201997) (lf 3020201997)) (node (lf 990906280989769868) (lf 7231862344203410636812) (lf 990906280989769868) (lf 990906280989769868)) (lf 66528305913909)) (node (node (lf 95118293049483) (lf 6420223625954293252120) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424767508519) (lf 1157552657113350158) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311307530437) (lf 7748515294555805351950) (lf 119311307530437) (lf 119311307530437)) (lf 2089087)) (node (node (lf 116558702772356) (lf 7896134297435675148328) (lf 116558702772356) (lf 116558702772356)) (node (lf 12819325087) (lf 945863684692525124) (lf 12819325087) (lf 12819325087)) (node (lf 16846151899) (lf 1126027458379579414) (lf 16846151899) (lf 16846151899)) (lf 3211559)) (node (node (lf 160532187676709) (lf 8043708257722201391158) (lf 160532187676709) (lf 160532187676709)) (node (lf 44535120453701) (lf 909801896485765128) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925315) (lf 1107976775718043686) (lf 1925315) (lf 1925315)) (lf 3318163))) (node (node (node (lf 13355835527) (lf 7600761199080276983824) (lf 13355835527) (lf 13355835527)) (node (lf 3288719399) (lf 738678858701897736) (lf 3288719399) (lf 3288719399)) (node (lf 113813078204559) (lf 882782500563746828) (lf 113813078204559) (lf 113813078204559)) (lf 140204444672215)) (node (node (lf 7527046286980976582788) (lf 7379472334386467536924) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8120639513) (lf 115459526115350) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003799) (lf 8560235084195285319694) (lf 65426781003799) (lf 65426781003799)) (lf 2105593)) (node (node (lf 12416393353) (lf 8043618180232095678508) (lf 12416393353) (lf 12416393353)) (node (lf 1548449) (lf 1157560357452955718) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 882795694703280164) (lf 16980353243) (lf 16980353243)) (lf 3391797)) (node (node (lf 161631833489447) (lf 9372062984415078187066) (lf 161631833489447) (lf 161631833489447)) (node (lf 128107132035271) (lf 7453232278088559411208) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388457) (lf 1044942873474957380) (lf 132506789388457) (lf 132506789388457)) (lf 3309929))) (node (node (node (lf 110512261111943) (lf 8043555114444149587984) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288702993) (lf 88520081457164) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 1107962482066882572) (lf 5436416017) (lf 5436416017)) (lf 136905775456473)) (node (node (lf 113810124955783) (lf 9372026939125384740892) (lf 113810124955783) (lf 113810124955783)) (node (lf 16845873339) (lf 891802894830452772) (lf 16845873339) (lf 16845873339)) (node (lf 1108007568553951430) (lf 90167738400790) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244301)) (node (node (lf 119859250970762) (lf 9298140892434703007788) (lf 119859250970762) (lf 119859250970762)) (node (lf 178125984563269) (lf 141302814376040) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070927) (lf 9076743930354720194596) (lf 14967070927) (lf 14967070927)) (lf 3227973)) (node (node (lf 57727112241161) (lf 9298276015816687157320) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 909801899304763400) (lf 1663051) (lf 1663051)) (node (lf 200119438671948) (lf 9224416980828165046342) (lf 200119438671948) (lf 200119438671948)) (lf 3252619))) (node (node (node (lf 13624254603) (lf 9372062961325334003728) (lf 13624254603) (lf 13624254603)) (node (lf 12483739828) (lf 1125988426924900364) (lf 12483739828) (lf 12483739828)) (node (lf 7718215763) (lf 7453223274187839537166) (lf 7718215763) (lf 7718215763)) (lf 13946306041455445950522)) (node (node (lf 114908697059469) (lf 8043555127638289121320) (lf 114908697059469) (lf 114908697059469)) (node (lf 16980091067) (lf 1157532867514368038) (lf 16980091067) (lf 16980091067)) (node (lf 9150562459341049888920) (lf 909835981346619414) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3375389)) (node (node (lf 14966579343) (lf 9372062977818008420398) (lf 14966579343) (lf 14966579343)) (node (lf 47834058006599) (lf 630578722407284744) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827025) (lf 7748524314949199642662) (lf 1827025) (lf 1827025)) (lf 3244363)) (node (node (lf 128105521160357) (lf 9298276019115222040654) (lf 128105521160357) (lf 128105521160357)) (node (lf 5167996997) (lf 7305550241306580729868) (lf 5167996997) (lf 5167996997)) (node (lf 16175145169) (lf 9224416987425234813010) (lf 16175145169) (lf 16175145169)) (lf 3441021)))) (node (node (node (node (lf 11074084997) (lf 5756068777307456864272) (lf 11074084997) (lf 11074084997)) (node (lf 4094009381) (lf 9372081028500401651824) (lf 4094009381) (lf 4094009381)) (node (lf 44535523139655) (lf 8560027917512914272268) (lf 44535523139655) (lf 44535523139655)) (lf 13724918087124272185396)) (node (node (lf 112709673787525) (lf 7600842268271616311320) (lf 112709673787525) (lf 112709673787525)) (node (lf 16577405111) (lf 1157562552718147598) (lf 16577405111) (lf 16577405111)) (node (lf 14295916741) (lf 9224254820455253835790) (lf 14295916741) (lf 14295916741)) (lf 17114816759)) (node (node (lf 2080579607) (lf 8855419032465845207080) (lf 2080579607) (lf 2080579607)) (node (lf 17114325175) (lf 107762944999492) (lf 17114325175) (lf 17114325175)) (node (lf 16846119115) (lf 7231871364596804927524) (lf 16846119115) (lf 16846119115)) (lf 3326247)) (node (node (lf 125906229469349) (lf 9371909859828724056118) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453641) (lf 1107960283042856968) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 7748524331441874059332) (lf 15369543845) (lf 15369543845)) (lf 3473761))) (node (node (node (lf 22541666230281) (lf 6346391609265000529936) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228243471) (lf 1157532865501102088) (lf 4228243471) (lf 4228243471)) (node (lf 14966972615) (lf 7748524300655548481548) (lf 14966972615) (lf 14966972615)) (lf 139654621749462)) (node (node (lf 43433863553039) (lf 7527055294175667142684) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622839) (lf 10805477398) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748167) (lf 1044913186661007374) (lf 119311441748167) (lf 119311441748167)) (lf 3252619)) (node (node (lf 12550660253) (lf 7896125292435443646508) (lf 12550660253) (lf 12550660253)) (node (lf 2105529) (lf 1044946175029739594) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 7748524313849688014884) (lf 14832803997) (lf 14832803997)) (lf 3391803)) (node (node (lf 100616656707719) (lf 9150503904843137646664) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147913) (lf 7748515291257270468616) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621449416) (lf 1126007667170377796) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3342701))) (node (node (node (lf 92919001391241) (lf 7527082309176361648144) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703057) (lf 1157516373094875148) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 747675606019391502) (lf 16174948559) (lf 16174948559)) (lf 2056315)) (node (node (lf 7600842263877932630150) (lf 7527046288075924013086) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16845889723) (lf 945846092506480676) (lf 16845889723) (lf 16845889723)) (node (lf 8120901717) (lf 891803990382395414) (lf 8120901717) (lf 8120901717)) (lf 3244303)) (node (node (lf 10478164998020239958028) (lf 9372026947921477763116) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 112713432342661) (lf 137447141703713) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587351) (lf 9224416962136467374116) (lf 17114587351) (lf 17114587351)) (lf 3162439)) (node (node (lf 89464347826477860678582280) (lf 9298113888429124780108) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 181425459003467) (lf 945830696323792904) (lf 181425459003467) (lf 181425459003467)) (node (lf 16175161551) (lf 8560235117180634153034) (lf 16175161551) (lf 16175161551)) (lf 3449251))) (node (node (node (lf 1155085) (lf 6346382606463792283672) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 738678859104550926) (lf 1482805) (lf 1482805)) (node (lf 7718264915) (lf 9076536752677232869390) (lf 7718264915) (lf 7718264915)) (lf 1144052860663447738)) (node (node (lf 114910844559501) (lf 7379517376979811090472) (lf 114910844559501) (lf 114910844559501)) (node (lf 12684992669) (lf 909818392851595302) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694859) (lf 1107994367903711254) (lf 67626072694859) (lf 67626072694859)) (lf 3490077)) (node (node (lf 270365) (lf 8855355988668131672116) (lf 270365) (lf 270365)) (node (lf 179226167279687) (lf 6051171642093026263048) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810641) (lf 9224263840848648126502) (lf 1810641) (lf 1810641)) (lf 3162451)) (node (node (lf 8560118009301034123428) (lf 9298239993616737894484) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6241755205) (lf 639588120685297676) (lf 6241755205) (lf 6241755205)) (node (lf 7986913395) (lf 1108013059601760360) (lf 7986913395) (lf 7986913395)) (lf 3408255)))) (node (node (node (node (lf 13221601413) (lf 7526956208386795044880) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 141300800765985) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300615) (lf 7305658327697637818380) (lf 114912858300615) (lf 114912858300615)) (lf 69827109511255)) (node (node (lf 112710479093893) (lf 8043744270026546003992) (lf 112710479093893) (lf 112710479093893)) (node (lf 16577388711) (lf 91262015512598) (lf 16577388711) (lf 16577388711)) (node (lf 1761367) (lf 891790799330131982) (lf 1761367) (lf 1761367)) (lf 9445881521099733975230)) (node (node (lf 47832447000599) (lf 9298275998224501112872) (lf 47832447000599) (lf 47832447000599)) (node (lf 96718788214909369626001440) (lf 909835987185123398) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 8560036937906308562980) (lf 8389369947) (lf 8389369947)) (lf 3162411)) (node (node (lf 810742502202318980) (lf 9372062982216054931510) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729259970569) (lf 7305649318299359805448) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 9224263857341322543172) (lf 66528037642281) (lf 66528037642281)) (lf 3162467))) (node (node (node (lf 1188989885655154697) (lf 7527028265980833103888) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879702671) (lf 945844441561317384) (lf 11879702671) (lf 11879702671)) (node (lf 8191291231262545068174) (lf 7748542315054057996300) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139654554370230)) (node (node (lf 1216014783430770703) (lf 7527172387765978988572) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416524441) (lf 137449758998550) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068499) (lf 1125977980356427790) (lf 135804653068499) (lf 135804653068499)) (lf 3449251)) (node (node (lf 14698373277) (lf 9298077842039919706156) (lf 14698373277) (lf 14698373277)) (node (lf 9445588753034933305504) (lf 1157562556744679498) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 9224263839749136498724) (lf 6376087631) (lf 6376087631)) (lf 3375425)) (node (node (lf 100066833784966) (lf 8855392028460266979400) (lf 100066833784966) (lf 100066833784966)) (node (lf 119310502109321) (lf 9224254817156718952456) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621220008) (lf 909835984165224518) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3457393))) (node (node (node (lf 6198790635083801870468) (lf 7600977371862391160848) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16174686383) (lf 909815644810723340) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 945833992576483342) (lf 14027432081) (lf 14027432081)) (lf 68727732068443)) (node (node (lf 1187857) (lf 9371864810638310735902) (lf 1187857) (lf 1187857)) (node (lf 4094124061) (lf 90170758955044) (lf 4094124061) (lf 4094124061)) (node (lf 14564384969) (lf 1125991174495322134) (lf 14564384969) (lf 14564384969)) (lf 3457297)) (node (node (lf 12684861581) (lf 7896026214343152943150) (lf 12684861581) (lf 12684861581)) (node (lf 125908377247941) (lf 5239505895649074839560) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587295) (lf 7305793449980110340134) (lf 17114587295) (lf 17114587295)) (lf 3293511)) (node (node (lf 92919941079177) (lf 9150666036628746534988) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314784459) (lf 9076842994153359736840) (lf 129207314784459) (lf 129207314784459)) (node (lf 17114456239) (lf 1044946172009840714) (lf 17114456239) (lf 17114456239)) (lf 3187075))) (node (node (node (lf 42334217805837) (lf 6198817661073102192664) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716799950966136868) (lf 1157532865903755278) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 117661972979906) (lf 7453232281387094294542) (lf 117661972979906) (lf 117661972979906)) (lf 2072701)) (node (node (lf 7674638256168252833928) (lf 7527172394363048755240) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341791) (lf 1044926383820439590) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139091) (lf 1107996566926999574) (lf 138003542139091) (lf 138003542139091)) (lf 3490079)) (node (node (lf 1319069) (lf 9372026952319524274228) (lf 1319069) (lf 1319069)) (node (lf 118210990497927) (lf 7748272096877392019464) (lf 118210990497927) (lf 118210990497927)) (node (lf 2105561) (lf 9076707902657212792870) (lf 2105561) (lf 2105561)) (lf 3391829)) (node (node (lf 8560118009301034107016) (lf 9150666042126304673878) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 121509793849541) (lf 882782497342144524) (lf 121509793849541) (lf 121509793849541)) (lf 7986896979) (lf 918841537910636588))))) (node (node (node (node (node (lf 1597573) (lf 1144026468625399884) (lf 1597573) (lf 1597573)) (node (lf 19998916654) (lf 9150666044325327929434) (lf 19998916654) (lf 19998916654)) (node (lf 990906280989769924) (lf 1107962482066112524) (lf 990906280989769924) (lf 990906280989769924)) (lf 64329148440629)) (node (node (lf 86321394720907) (lf 7600770210677578252312) (lf 86321394720907) (lf 86321394720907)) (node (lf 1482917) (lf 1157536164438687758) (lf 1482917) (lf 1482917)) (node (lf 64327672045637) (lf 9224119712466432475150) (lf 64327672045637) (lf 64327672045637)) (lf 140754468946108)) (node (node (lf 14295670941) (lf 8855355982071061905448) (lf 14295670941) (lf 14295670941)) (node (lf 8523341855) (lf 1157533969039278148) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356819) (lf 1126015363751493654) (lf 138003676356819) (lf 138003676356819)) (lf 3309861)) (node (node (lf 1315079681447624741) (lf 9371846809433940754486) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 963880284776317062) (lf 738665108095549448) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2900082) (lf 9224317884044176670758) (lf 2900082) (lf 2900082)) (lf 3359067))) (node (node (node (lf 11208302727) (lf 6715317483540607893520) (lf 11208302727) (lf 11208302727)) (node (lf 103365704188044) (lf 1157503178686709768) (lf 103365704188044) (lf 103365704188044)) (node (lf 14027448463) (lf 7305793435686459179020) (lf 14027448463) (lf 14027448463)) (lf 13798732086666477846582)) (node (node (lf 7527046280383705464964) (lf 7600770212876601507868) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8120639541) (lf 141300532297750) (lf 8120639541) (lf 8120639541)) (node (lf 65427317907539) (lf 909805197839646734) (lf 65427317907539) (lf 65427317907539)) (lf 1056881)) (node (node (lf 10330573028833030774806) (lf 7527082324569524437036) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 2105535) (lf 1157540566243360838) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 7453367401470543560740) (lf 8389369885) (lf 8389369885)) (lf 3326251)) (node (node (lf 30239724216359) (lf 9298239979323086733370) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 9076536749378697986056) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621357445551554600) (lf 945863681672626244) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3342691))) (node (node (node (lf 110510650499207) (lf 7527046280379342618640) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288719377) (lf 1157560353292206088) (lf 3288719377) (lf 3288719377)) (node (lf 7583965261) (lf 9076743917160580661260) (lf 7583965261) (lf 7583965261)) (lf 113643749955258445950812216)) (node (node (lf 113811198713999) (lf 8043708243428550230044) (lf 113811198713999) (lf 113811198713999)) (node (lf 8254906427) (lf 1157532867380150308) (lf 8254906427) (lf 8254906427)) (node (lf 1108007568621101266) (lf 909817289648668694) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3211529)) (node (node (lf 119857371906186) (lf 8855401020266358947884) (lf 119857371906186) (lf 119857371906186)) (node (lf 1613893) (lf 1157560358258262098) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 9224281854147646013476) (lf 6375989279) (lf 6375989279)) (lf 3547567)) (node (node (lf 22542605918217) (lf 9150566955237920948296) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262138234951729288) (lf 9224263824355973709832) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8389533741) (lf 9076743949046417866822) (lf 8389533741) (lf 8389533741)) (lf 3277173))) (node (node (node (lf 7379454317793767399556) (lf 9298239956233342550032) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16174686377) (lf 1157552656979132428) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 6125057700878335901710) (lf 50033618231379) (lf 50033618231379)) (lf 69827243499579)) (node (node (lf 82209907429036952849055752) (lf 9372062969021915398174) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107381) (lf 1125990075454144548) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 107759924707350) (lf 14564368537) (lf 14564368537)) (lf 3424537)) (node (node (lf 10551960982613844549654) (lf 8855419035764380090414) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 8412670170696942895236) (lf 7305541231908302716936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106390194915959185433296928) (lf 9076680881059448520742) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3539273)) (node (node (lf 128105521160359) (lf 9372081008709192351820) (lf 128105521160359) (lf 128105521160359)) (node (lf 8634058124478159274122) (lf 6051171644292049518604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139653681889454) (lf 9224480033421971603530) (lf 139653681889454) (lf 139653681889454)) (lf 3375485)))) (node (node (node (node (lf 106661890015364) (lf 1144046259834699888) (lf 106661890015364) (lf 106661890015364)) (node (lf 368677) (lf 9372063002007264231514) (lf 368677) (lf 368677)) (node (lf 990904631520952460) (lf 7305649320498383061004) (lf 990904631520952460) (lf 990904631520952460)) (lf 68727329169461)) (node (node (lf 112710479093899) (lf 6420241640352802766872) (lf 112710479093899) (lf 112710479093899)) (node (lf 65425170161703) (lf 141296774578190) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368595) (lf 8560172033800502018062) (lf 14564368595) (lf 14564368595)) (lf 115457138711704186634616894)) (node (node (lf 116560313417880) (lf 9298113868637915480104) (lf 116560313417880) (lf 116560313417880)) (node (lf 17114325179) (lf 1157540566109143108) (lf 17114325179) (lf 17114325179)) (node (lf 138003407855819) (lf 135247850012694) (lf 138003407855819) (lf 138003407855819)) (lf 3227943)) (node (node (lf 1315079681447624741) (lf 9298086854736732602422) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 48933166964805) (lf 945830694041600008) (lf 48933166964805) (lf 48933166964805)) (node (lf 15705342146) (lf 1125991174495961126) (lf 15705342146) (lf 15705342146)) (lf 3375457))) (node (node (node (lf 13356032135) (lf 7895909104260166680592) (lf 13356032135) (lf 13356032135)) (node (lf 3288719375) (lf 1157515273314795528) (lf 3288719375) (lf 3288719375)) (node (lf 14966972619) (lf 9076680866765797359628) (lf 14966972619) (lf 14966972619)) (lf 140204444672183)) (node (node (lf 1171471) (lf 7527046286976412385308) (lf 1171471) (lf 1171471)) (node (lf 12416639157) (lf 141301337702422) (lf 12416639157) (lf 12416639157)) (node (lf 65427317907479) (lf 945833994858676238) (lf 65427317907479) (lf 65427317907479)) (lf 2105585)) (node (node (lf 14563877001) (lf 7527172396562072010796) (lf 14563877001) (lf 14563877001)) (node (lf 2105533) (lf 1157562556476244038) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 9076680879959936892964) (lf 14832853149) (lf 14832853149)) (lf 3424565)) (node (node (lf 161631833538599) (lf 7600977402648716738632) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912455614601) (lf 7748380183268449107976) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899561) (lf 9076843027138708570180) (lf 136904835899561) (lf 136904835899561)) (lf 3178861))) (node (node (node (lf 92918464454789) (lf 9150359758868735950864) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583703085) (lf 141296639590412) (lf 7583703085) (lf 7583703085)) (node (lf 7583965201) (lf 1125976880844800012) (lf 7583965201) (lf 7583965201)) (lf 136905775456441)) (node (node (lf 113811198697607) (lf 9372080982320913285148) (lf 113811198697607) (lf 113811198697607)) (node (lf 16845873339) (lf 1157533966891794468) (lf 16845873339) (lf 16845873339)) (node (lf 8120901719) (lf 1107975676205760534) (lf 8120901719) (lf 8120901719)) (lf 3293453)) (node (node (lf 1286173) (lf 9371927868729675431980) (lf 1286173) (lf 1286173)) (node (lf 178126521434181) (lf 1157560359734657128) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587355) (lf 9224317882944665042980) (lf 17114587355) (lf 17114587355)) (lf 3260741)) (node (node (lf 31338833158153) (lf 9372062992111659581512) (lf 31338833158153) (lf 31338833158153)) (node (lf 50033081294923) (lf 9076707886164538376200) (lf 50033081294923) (lf 50033081294923)) (node (lf 200119438671916) (lf 1107994367904088134) (lf 200119438671916) (lf 200119438671916)) (lf 3277175))) (node (node (node (lf 1171595) (lf 9372080975723843518480) (lf 1171595) (lf 1171595)) (node (lf 1491124) (lf 1157562552583929868) (lf 1491124) (lf 1491124)) (node (lf 63228026216531) (lf 7748371179367729233934) (lf 63228026216531) (lf 63228026216531)) (lf 13946297033705831219258)) (node (node (lf 97316511015049) (lf 8855211866882985787432) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685058221) (lf 891803996489564198) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 945864778902454294) (lf 1794139) (lf 1794139)) (lf 3391773)) (node (node (lf 999903581619609742) (lf 9372080992216517935150) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1468220762757857351) (lf 9076428662987640897544) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105567) (lf 8560181054193896308774) (lf 2105567) (lf 2105567)) (lf 3260747)) (node (node (lf 128104447385737) (lf 9372081009808703979598) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336231399437) (lf 7453124193896525578252) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145137) (lf 1108000964973854802) (lf 16175145137) (lf 16175145137)) (lf 3506557)))) (node (node (node (node (lf 13221568645) (lf 5829855753602429288464) (lf 13221568645) (lf 13221568645)) (node (lf 3020201997) (lf 9372081032898448162936) (lf 3020201997) (lf 3020201997)) (node (lf 52232104534087) (lf 738667312487628812) (lf 52232104534087) (lf 52232104534087)) (lf 13724936101522781667380)) (node (node (lf 95118293082253) (lf 9371765728147973521432) (lf 95118293082253) (lf 95118293082253)) (node (lf 135802102669479) (lf 90162369667094) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368581) (lf 7453376396575170412558) (lf 14564368581) (lf 14564368581)) (lf 17114816735)) (node (node (lf 5838675991) (lf 9150566937645734903848) (lf 5838675991) (lf 5838675991)) (node (lf 17114325167) (lf 141300398456900) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675210) (lf 7305658340891777351716) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3408169)) (node (node (lf 125905424130181) (lf 9150666024534118629430) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259986953) (lf 1125974681820774408) (lf 57729259986953) (lf 57729259986953)) (node (lf 127558718357668) (lf 8560181070686570725444) (lf 127558718357668) (lf 127558718357668)) (lf 3490145))) (node (node (node (lf 40133852274697) (lf 7526983229984559317008) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142112670088899641358) (lf 1157533965012746248) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 122609439662223) (lf 8560181039900245147660) (lf 122609439662223) (lf 122609439662223)) (lf 139654621749430)) (node (node (lf 43433863667727) (lf 7600842270470639566876) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622761) (lf 17247928342) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415315) (lf 9076842997451894620174) (lf 135804250415315) (lf 135804250415315)) (lf 3318163)) (node (node (lf 14698143901) (lf 8043699245025388494892) (lf 14698143901) (lf 14698143901)) (node (lf 1450145) (lf 1157552661139882058) (lf 1450145) (lf 1450145)) (node (lf 14832738461) (lf 8560181053094384680996) (lf 14832738461) (lf 14832738461)) (lf 3473723)) (node (node (lf 100617059360903) (lf 9298077857433082495048) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035269) (lf 8560172030501967134728) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621449384) (lf 9224480030123436720196) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 7527091316375616405520) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702701) (lf 882794047046451212) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 882783596853772302) (lf 14027448465) (lf 14027448465)) (lf 69827377979507)) (node (node (lf 7600842271574581174410) (lf 7600977379558972555294) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 2056379) (lf 1157540563961659428) (lf 2056379) (lf 2056379)) (node (lf 8120901705) (lf 909818389160312854) (lf 8120901705) (lf 8120901705)) (lf 3293455)) (node (node (lf 1286285) (lf 9298276000423524368428) (lf 1286285) (lf 1286285)) (node (lf 125908377215173) (lf 137447611514996) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967038111) (lf 1107975676206415908) (lf 14967038111) (lf 14967038111)) (lf 3211591)) (node (node (lf 89464347826477860678565896) (lf 8855401037858544992332) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 181425459019851) (lf 9076743914961557405704) (lf 181425459019851) (lf 181425459019851)) (node (lf 16175161519) (lf 945866980207509578) (lf 16175161519) (lf 16175161519)) (lf 3473785))) (node (node (node (lf 24740957921293) (lf 7526974227183351070744) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325255864357) (lf 1157515273717448718) (lf 64325255864357) (lf 64325255864357)) (node (lf 12470512453668972429395) (lf 9224110705267177717774) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 1144052860663316666)) (node (node (lf 7674566190327676371080) (lf 8855256902879259574312) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16980091037) (lf 1157536166049300518) (lf 16980091037) (lf 16980091037)) (node (lf 12765570287955625001034) (lf 1126008766681628694) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3522845)) (node (node (lf 270361) (lf 9371864822732938641460) (lf 270361) (lf 270361)) (node (lf 179226167328839) (lf 6124958618387998687240) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105565) (lf 7748542329347709157414) (lf 2105565) (lf 2105565)) (lf 3195219)) (node (node (lf 8560081976655523119240) (lf 9372026969911710318676) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5167947789) (lf 9224011624975863758860) (lf 5167947789) (lf 5167947789)) (node (lf 8255348851) (lf 1126027458379677800) (lf 8255348851) (lf 8255348851)) (lf 3506559)))) (node (node (node (node (lf 1351813) (lf 7895891089861657165840) (lf 1351813) (lf 1351813)) (node (lf 846773498580074636) (lf 141302814277665) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448523) (lf 7748380185467472363532) (lf 14027448523) (lf 14027448523)) (lf 69827109511223)) (node (node (lf 112711552835717) (lf 9372026936926361485336) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107989974287311014) (lf 91270269943830) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 48934106587207) (lf 9076689875064563744782) (lf 48934106587207) (lf 48934106587207)) (lf 2105473)) (node (node (lf 3691241495) (lf 9372062974519473537064) (lf 3691241495) (lf 3691241495)) (node (lf 1564861) (lf 1157536168196784198) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 747687705881919524) (lf 6241820749) (lf 6241820749)) (lf 3195179)) (node (node (lf 1026915284316102788) (lf 9372080996614564446262) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57729796874249) (lf 7453223270889304653832) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 7748542345840383574084) (lf 62129453998121) (lf 62129453998121)) (lf 3195235))) (node (node (node (lf 1188989886728896521) (lf 7895963147455695224848) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12819226791) (lf 1157540562082611208) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 909804098328018956) (lf 1712209) (lf 1712209)) (lf 2039929)) (node (node (lf 96216999387275) (lf 7600977378459460927516) (lf 96216999387275) (lf 96216999387275)) (node (lf 16711622825) (lf 141304022384662) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164807) (lf 9224480000436622770190) (lf 135804116164807) (lf 135804116164807)) (lf 3482023)) (node (node (lf 12550660235) (lf 9371864818334892130348) (lf 12550660235) (lf 12550660235)) (node (lf 1614019) (lf 1044950573076250706) (lf 1614019) (lf 1614019)) (node (lf 8523604059) (lf 7748542328248197529636) (lf 8523604059) (lf 8523604059)) (lf 3408193)) (node (node (lf 100067236438150) (lf 9298113886230101524552) (lf 100067236438150) (lf 100067236438150)) (node (lf 128106595131529) (lf 7453376393276635529224) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056427) (lf 9076707920249398837318) (lf 2056427) (lf 2056427)) (lf 3482023))) (node (node (node (lf 7379382255801213173892) (lf 7896125277042280857616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686313) (lf 1157536164304470028) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 1044913185855029262) (lf 16174948553) (lf 16174948553)) (lf 68727732068411)) (node (node (lf 9346855575561) (lf 8043744273325080887326) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107771) (lf 141298250973220) (lf 8389107771) (lf 8389107771)) (node (lf 16711885015) (lf 891820483057057814) (lf 16711885015) (lf 16711885015)) (lf 3490065)) (node (node (lf 14832345229) (lf 9150404811357684154414) (lf 14832345229) (lf 14832345229)) (node (lf 125908377182341) (lf 630578716099051528) (lf 125908377182341) (lf 125908377182341)) (node (lf 778329) (lf 7453367402570055188518) (lf 778329) (lf 778329)) (lf 3342663)) (node (node (lf 128104447402149) (lf 9298239989218691383372) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634058124478226456770) (lf 9224416946743304585224) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139654084772046) (lf 9076843030437243453514) (lf 139654084772046) (lf 139654084772046)) (lf 3219847))) (node (node (node (lf 1206988891270283277) (lf 6346391613663047041048) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 12416622757) (lf 891790796242821134) (lf 12416622757) (lf 12416622757)) (node (lf 119860996235458) (lf 7748380186566983991310) (lf 119860996235458) (lf 119860996235458)) (lf 8389615733)) (node (node (lf 679959) (lf 7896107275837910876200) (lf 679959) (lf 679959)) (node (lf 8523341883) (lf 1157552658723962918) (lf 8523341883) (lf 8523341883)) (node (lf 14832853203) (lf 1126010965704917014) (lf 14832853203) (lf 14832853203)) (lf 3522847)) (node (node (lf 1319065) (lf 9372080995515052818484) (lf 1319065) (lf 1319065)) (node (lf 118211393151111) (lf 8559928836122088685576) (lf 118211393151111) (lf 118211393151111)) (node (lf 1777825) (lf 9224281855247157641254) (lf 1777825) (lf 1777825)) (lf 3424597)) (node (node (lf 3959808045) (lf 9298239994716249522262) (lf 3959808045) (lf 3959808045)) (node (lf 112713566560397) (lf 891789696731103244) (lf 112713566560397) (lf 112713566560397)) (lf 8255332435) (lf 963877534184423468))))) (node (node (node (node (node (lf 1138823) (lf 1080980471888609364) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 9298239996915272777818) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 1125976880844029964) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727597867093)) (node (node (lf 95117487743115) (lf 8043492068447412797464) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416622757) (lf 945844441963970574) (lf 12416622757) (lf 12416622757)) (node (lf 12544308438262711230546) (lf 7305793436785970806798) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1153060609606779068)) (node (node (lf 14295670917) (lf 9298077839840896450600) (lf 14295670917) (lf 14295670917)) (node (lf 12819325111) (lf 909834887673495620) (lf 12819325111) (lf 12819325111)) (node (lf 14967070931) (lf 127551134302230) (lf 14967070931) (lf 14967070931)) (lf 3326245)) (node (node (lf 160531650773029) (lf 9298077847537477845046) (lf 160531650773029) (lf 160531650773029)) (node (lf 963883583311200390) (lf 882780298318888968) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925349) (lf 1044926380800540710) (lf 1925349) (lf 1925349)) (lf 3391835))) (node (node (node (lf 13355786375) (lf 7379400270195359711248) (lf 13355786375) (lf 13355786375)) (node (lf 846773498580074636) (lf 88519813021704) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439695047) (lf 7748515293456293724172) (lf 122609439695047) (lf 122609439695047)) (lf 13798705064518622036022)) (node (node (lf 7527046286980976582794) (lf 7895918118056491204636) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3825541145) (lf 111061479538710) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003847) (lf 9076707889463073259534) (lf 65426781003847) (lf 65426781003847)) (lf 2105599)) (node (node (lf 84628054252200188107210760) (lf 8855247897879028072492) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548473) (lf 1157552660871446598) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 7748515306650433257508) (lf 14832853205) (lf 14832853205)) (lf 3359023)) (node (node (lf 1324087980348211239) (lf 9372026955618059157562) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128106595147973) (lf 9224110701968642834440) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361843598065704) (lf 9076743947946906239044) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3178857))) (node (node (node (lf 92919001325703) (lf 7600833256674315042832) (lf 92919001325703) (lf 92919001325703)) (node (lf 7583703087) (lf 1157562552315494408) (lf 7583703087) (lf 7583703087)) (node (lf 5436448785) (lf 9224317869750525509644) (lf 5436448785) (lf 5436448785)) (lf 113643749955258445145505848)) (node (node (lf 113811198697611) (lf 9371873816738053865500) (lf 113811198697611) (lf 113811198697611)) (node (lf 1414197357364871227) (lf 891802890870751265) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1108004270019068102) (lf 945846087204503574) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3293449)) (node (node (lf 119859250970780) (lf 9298122878036193493036) (lf 119859250970780) (lf 119859250970780)) (node (lf 46734412161093) (lf 1126015366369067090) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 8560235096289913225252) (lf 8523603999) (lf 8523603999)) (lf 3178821)) (node (node (lf 57727112241189) (lf 9298239987019668127816) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769480) (lf 7748542312855034740744) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7583932461) (lf 9224317901636362715206) (lf 7583932461) (lf 7583932461)) (lf 3342709))) (node (node (node (lf 9597722763) (lf 9372026932528314974224) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 141296640360460) (lf 16174686353) (lf 16174686353)) (node (lf 5839167571) (lf 7231862345302922264590) (lf 5839167571) (lf 5839167571)) (lf 67627683373115)) (node (node (lf 79724190736521) (lf 9372080983420424912926) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107373) (lf 1157562554194542628) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 1107993268392067094) (lf 14564270233) (lf 14564270233)) (lf 3473689)) (node (node (lf 10551960982613844549646) (lf 9298239972726016966702) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8412670172895966150788) (lf 7748263089678137262088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827037) (lf 9224254833649393369126) (lf 1827037) (lf 1827037)) (lf 3162443)) (node (node (lf 128104447402121) (lf 9150666037728258162766) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 6124958620587021942796) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 1044950570056351826) (lf 1974385) (lf 1974385)) (lf 3391869)))) (node (node (node (node (lf 9463472261) (lf 1144050657881211000) (lf 9463472261) (lf 9463472261)) (node (lf 499757) (lf 9298276037806919712880) (lf 499757) (lf 499757)) (node (lf 990906280989720716) (lf 7453223273088327909388) (lf 990906280989720716) (lf 990906280989720716)) (lf 13724936103172250681428)) (node (node (lf 112711552835723) (lf 7527046284777389129752) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424633159703) (lf 1107974028549603342) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330785989) (lf 882783600075374606) (lf 121510330785989) (lf 121510330785989)) (lf 14093889002893577273406)) (node (node (lf 116560313385092) (lf 8855401018067335692328) (lf 116560313385092) (lf 116560313385092)) (node (lf 12819292335) (lf 1044942876494856260) (lf 12819292335) (lf 12819292335)) (node (lf 14698569931) (lf 137447141703702) (lf 14698569931) (lf 14698569931)) (lf 3260711)) (node (node (lf 99517413531813) (lf 9371900852629469298742) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 1044909887320145928) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 9224480013630762303526) (lf 15638241477) (lf 15638241477)) (lf 3408225))) (node (node (node (lf 891803995215036551) (lf 9371648630159615164432) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 4228243495) (lf 747686057956655112) (lf 4228243495) (lf 4228243495)) (node (lf 122609439694991) (lf 9224254819355742208012) (lf 122609439694991) (lf 122609439694991)) (lf 136905775308983)) (node (node (lf 25840603766799) (lf 7600833263271384809500) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639145) (lf 127554154201110) (lf 12416639145) (lf 12416639145)) (node (lf 65426780905495) (lf 9076743918260092289038) (lf 65426780905495) (lf 65426780905495)) (lf 3187075)) (node (node (lf 119309428007049) (lf 7600977387255553949740) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515697) (lf 945866977925742625) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 9224254832549881741348) (lf 14832804045) (lf 14832804045)) (lf 3522869)) (node (node (lf 100617059377319) (lf 7896125307828606435400) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906183) (lf 747672312719130632) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803241) (lf 9224416979728653418564) (lf 136905372803241) (lf 136905372803241)) (lf 3244397))) (node (node (node (lf 110510650499205) (lf 9371720687753653223440) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288670225) (lf 738678858970333196) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 9224479999337111142412) (lf 14027448525) (lf 14027448525)) (lf 1153058410315055288)) (node (node (lf 6420178585566483398790) (lf 6346436652957855711262) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1564859) (lf 909817295487451172) (lf 1564859) (lf 1564859)) (node (lf 5973401625) (lf 1125990074983677974) (lf 5973401625) (lf 5973401625)) (lf 3326221)) (node (node (lf 1279072875734892573) (lf 9150666019036560490540) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 178126521466949) (lf 1157562558757945448) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070879) (lf 1044925281288912932) (lf 14967070879) (lf 14967070879)) (lf 3293509)) (node (node (lf 57727112224777) (lf 9372081006510169096264) (lf 57727112224777) (lf 57727112224777)) (node (lf 1486237360290627659) (lf 9224281838754483224584) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 200118633070636) (lf 1126008766682005574) (lf 200118633070636) (lf 200118633070636)) (lf 3408249))) (node (node (node (lf 13624270987) (lf 5829873772398985314328) (lf 13624270987) (lf 13624270987)) (node (lf 1523892) (lf 88520215674894) (lf 1523892) (lf 1523892)) (node (lf 6107619411) (lf 8560027918612425900046) (lf 6107619411) (lf 6107619411)) (lf 140204578660539)) (node (node (lf 114908697059465) (lf 9150359772062875484200) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685058205) (lf 909818389160312865) (lf 12685058205) (lf 12685058205)) (node (lf 51133398278219) (lf 1044943972181000214) (lf 51133398278219) (lf 51133398278219)) (lf 3440925)) (node (node (lf 1318945) (lf 9371765743541136310324) (lf 1318945) (lf 1318945)) (node (lf 1468220762757857351) (lf 9224002615577585745928) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1826977) (lf 891803993469665318) (lf 1826977) (lf 1826977)) (lf 3293515)) (node (node (lf 128104984289417) (lf 9298122900026426048596) (lf 128104984289417) (lf 128104984289417)) (node (lf 6241755211) (lf 7748272099076415275020) (lf 6241755211) (lf 6241755211)) (node (lf 16174948529) (lf 1126015363751772242) (lf 16174948529) (lf 16174948529)) (lf 3359103)))) (node (node (node (node (lf 1155205) (lf 6198790635077291409424) (lf 1155205) (lf 1155205)) (node (lf 4094009357) (lf 10805583894) (lf 4094009357) (lf 4094009357)) (node (lf 43435743043599) (lf 9076536751577721241612) (lf 43435743043599) (lf 43435743043599)) (lf 2023543)) (node (node (lf 112710479126669) (lf 7896125281440327368728) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819292327) (lf 90170758299670) (lf 12819292327) (lf 12819292327)) (node (lf 14832804037) (lf 7748524301755060109326) (lf 14832804037) (lf 14832804037)) (lf 17114816703)) (node (node (lf 30238650343447) (lf 9298239969427482083368) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325151) (lf 1157560357318737988) (lf 17114325151) (lf 17114325151)) (node (lf 6241869909) (lf 7453232293481722200100) (lf 6241869909) (lf 6241869909)) (lf 3457321)) (node (node (lf 99517413499013) (lf 9298239977124063477814) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 6125057697579801018376) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 891820486144081988) (lf 1908841) (lf 1908841)) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 7895918111459421437968) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318524477583) (lf 909815644542287880) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893165199) (lf 891789699818504204) (lf 13893165199) (lf 13893165199)) (lf 1144050661371592886)) (node (node (lf 1215997190170869775) (lf 9371765730346996776988) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12416622745) (lf 135247849332758) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 9224416950041839468558) (lf 135804250415303) (lf 135804250415303)) (lf 3350935)) (node (node (lf 12550643851) (lf 8855355984270085161004) (lf 12550643851) (lf 12550643851)) (node (lf 2105521) (lf 141300801110090) (lf 2105521) (lf 2105521)) (node (lf 16980353181) (lf 891802893958037540) (lf 16980353181) (lf 16980353181)) (lf 3506491)) (node (node (lf 100067236446375) (lf 9371864833728054919240) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912455598217) (lf 882780301540491272) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992018976014504) (lf 7748542346939895201862) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3375473))) (node (node (node (lf 110512261177481) (lf 9371765723749927010320) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702697) (lf 1157532865769537548) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 891790796242731022) (lf 14027432137) (lf 14027432137)) (lf 69827377979483)) (node (node (lf 7600842271574581174406) (lf 7896125284738862252062) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4094124085) (lf 1044925284308811812) (lf 4094124085) (lf 4094124085)) (node (lf 8120901657) (lf 945847186716147734) (lf 8120901657) (lf 8120901657)) (lf 3408145)) (node (node (lf 1548445) (lf 9372062976718496792620) (lf 1548445) (lf 1548445)) (node (lf 117111478853765) (lf 141304022384756) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587343) (lf 1125990074984333348) (lf 17114587343) (lf 17114587343)) (lf 3227975)) (node (node (lf 97318121824421) (lf 8855419052257054507084) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410416455883) (lf 9224317867551502254088) (lf 120410416455883) (lf 120410416455883)) (node (lf 16174932143) (lf 9076743951245441122378) (lf 16174932143) (lf 16174932143)) (lf 3506553))) (node (node (node (lf 42333143965709) (lf 7600761203478323494936) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325524299813) (lf 747686058359308302) (lf 64325524299813) (lf 64325524299813)) (node (lf 120410953392339) (lf 7231871352502177021966) (lf 120410953392339) (lf 120410953392339)) (lf 1135045110511911098)) (node (node (lf 7674638256168252850316) (lf 9150404808059149271080) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228341815) (lf 945847192018108454) (lf 4228341815) (lf 4228341815)) (node (lf 12765696389844770185298) (lf 945866977925742614) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3359007)) (node (node (lf 270353) (lf 8855419039062914973748) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 7231763262812585050120) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810593) (lf 8560199068592405823526) (lf 1810593) (lf 1810593)) (lf 3277139)) (node (node (lf 8560118005452542083208) (lf 9298276022413756923988) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912724082885) (lf 738667307118805004) (lf 114912724082885) (lf 114912724082885)) (node (lf 7852679251) (lf 1126035154961088628) (lf 7852679251) (lf 7852679251)) (lf 3539327)))) (node (node (node (node (lf 1613957) (lf 5829873768000938803216) (lf 1613957) (lf 1613957)) (node (lf 103365905588388) (lf 141304022384673) (lf 103365905588388) (lf 103365905588388)) (node (lf 114912858300559) (lf 8560036924712169029644) (lf 114912858300559) (lf 114912858300559)) (lf 66528440148023)) (node (node (lf 112711552966797) (lf 9372080980121890029592) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825655849) (lf 91268122460182) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254355) (lf 9224263827654508593166) (lf 65426915254355) (lf 65426915254355)) (lf 1056895)) (node (node (lf 5838725143) (lf 9372080988917983051816) (lf 5838725143) (lf 5838725143)) (node (lf 1564857) (lf 945864778902454305) (lf 1564857) (lf 1564857)) (node (lf 8389369941) (lf 9076545771971115532324) (lf 8389369941) (lf 8389369941)) (lf 3244331)) (node (node (lf 1026919682362613892) (lf 8043699252721969889338) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 99135754527527676485877768) (lf 7748371176069194350600) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 8560199085085080240196) (lf 66527500509225) (lf 66527500509225)) (lf 3228003))) (node (node (node (lf 1188989886728962057) (lf 6420241635954756255760) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11745419407) (lf 1044923633363648520) (lf 11745419407) (lf 11745419407)) (node (lf 5436465229) (lf 9224281840953506480140) (lf 5436465229) (lf 5436465229)) (lf 66528440393833)) (node (node (lf 113809185431691) (lf 8855355975473992138780) (lf 113809185431691) (lf 113809185431691)) (node (lf 16711622809) (lf 747687708901818404) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068487) (lf 747687700647411734) (lf 135804653068487) (lf 135804653068487)) (lf 3514795)) (node (node (lf 14698373279) (lf 8855364991469339918380) (lf 14698373279) (lf 14698373279)) (node (lf 1630403) (lf 1157552661676752978) (lf 1630403) (lf 1630403)) (node (lf 6376087583) (lf 8560199067492894195748) (lf 6376087583) (lf 6376087583)) (lf 3473729)) (node (node (lf 1384489) (lf 8855401035659521736776) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769540) (lf 7748524298456525225992) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925323) (lf 9224281872839343685702) (lf 1925323) (lf 1925323)) (lf 3506545))) (node (node (node (lf 7379454313395251101828) (lf 9150503874056812068880) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879686289) (lf 945844441829752844) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 78073110380558) (lf 14027399313) (lf 14027399313)) (lf 68727731871803)) (node (node (lf 44531361898509) (lf 9298239963929923944478) (lf 44531361898509) (lf 44531361898509)) (node (lf 8389107765) (lf 1157560355171254308) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 909834881834975254) (lf 14564384921) (lf 14564384921)) (lf 3522833)) (node (node (lf 14832345229) (lf 9150485876150976970798) (lf 14832345229) (lf 14832345229)) (node (lf 8412670172896167502018) (lf 6051162634893771505672) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778273) (lf 7748515307749944885286) (lf 778273) (lf 778273)) (lf 3424585)) (node (node (lf 97318121824393) (lf 9372026965513663807564) (lf 97318121824393) (lf 97318121824393)) (node (lf 8043708269824413548682) (lf 1107960283043627016) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139654084772014) (lf 9224416983027188301898) (lf 139654084772014) (lf 139654084772014)) (lf 3244411))) (node (node (node (lf 1207006483456327693) (lf 6420178589958019465240) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 1515701) (lf 891801246435426318) (lf 1515701) (lf 1515701)) (node (lf 119861130453186) (lf 8560036925811680657422) (lf 119861130453186) (lf 119861130453186)) (lf 8389566525)) (node (node (lf 12147990681) (lf 8043681228427855724584) (lf 12147990681) (lf 12147990681)) (node (lf 4228309023) (lf 141298385190950) (lf 4228309023) (lf 4228309023)) (node (lf 14832853195) (lf 1044950569250865174) (lf 14832853195) (lf 14832853195)) (lf 3178789)) (node (node (lf 1319057) (lf 8855337975369133785142) (lf 1319057) (lf 1319057)) (node (lf 963883583378350274) (lf 639585921662042120) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 2105553) (lf 8560235097389424853030) (lf 2105553) (lf 2105553)) (lf 3490133)) (node (node (lf 163831125229612) (lf 9372026971011221946454) (lf 163831125229612) (lf 163831125229612)) (node (lf 121509793849485) (lf 909804095509020684) (lf 121509793849485) (lf 121509793849485)) (lf 68727597867123) (lf 963877534318641198))))))
set_option maxRecDepth 524288 in
private def p32217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x181c2698f3d8c923d343e743538d4e1aa44ce8f3f0d56266c34e834506a2263c30384d30a3e0d4c2cb86490f9e1ae43bd848886a71aa4353899d06a61ab44cc8f390062171449488010afe15ec19b8333065a0f1c0fc802d1e92088a79cc6a70d56266c35689990d52267419b83331e72165c2cd88f91e7a07ec2e28929031e25bc3048a429e7b1a9c35689990d52267479b86a70d5a2664355899b1e72166c47c805710ae016444a805100963cf4400857f0aea3d3c2058f5180e200327a7c6a70d5a26642268175100201cc07286d70d721bb47a388b7011a00327a3c6a90d4e2674292815185c6054279cc6a70d5a2664354899d0afe15d42e285c31252262479f8f471e72103c0398099013e215c45b817704a614941718f350dae3d3635c86ed02a53cfe35386ab133615ec19982ab1e7e3d2e75a88949e93023c0064f478d4e1aac4cd898f0d5226743038a430d4e1aac4cd898f09a61aa44ce86070d3a19243e886bb0db21ab44cc85c313121714494857f0aea3cf479a840f077a2d2a79ac0730132215c0bb8f349e8b0dcc7a1c34d1e8338c43a94f3f85520aac47c805911293cf6128825311f2015c42b4f3b8af60ccc75a4f398d4e1ab44cc86a9133a0d4479bc5c313113cd622680e48fcf1fa43f34f339c0e080a798c57f06720cdc04c80fa9e5f3cb41a746af8d5e1bfc0c54f2d8ea21c1c0c54f2b9d1e06aa794c7050e9f1e2c3a74f27809601440064f258a4a054a791c34b0e8f16143a38f218fb61e6a78fc2d504e13c7616a81429e371aac35386329e3301a40064e4b87da392a78bc57f0af6006c00783c89d031aa435385110ce11c4e3898e8106e53c5619b8325005a00ac1204f1380da0032788c6ad0d4e161c2ee4f0f8d4e155c2c145af8b5e1942786c25d031e07c2785c33f070d3bf622b8efc9db73b6c0a94ee18ada1a9c7704f0984623062783c451001a3b8c19e83c0826f04dc0064ed780d202923f7c5651dae12223c6c5651d561fbc3c64ef782f614b477b4f058e5609ea768ced10d213c0e0bd82e9060e0cea780c591033d21fe05980b110fd3bfe12a82229dfb0d441e04efb84ae01a400681431df30c2476c4ef78a96160a772c33d08a2152c4498ee50b060f5c27083668be31ab422e85f09deb06c40f84a5794aa295c19d4ef38ada15bc19d4ef18d5a17c2449c5270a520d9a442c885015e224a777c73d063538162c28e0504013b962288ee50b053bb61eb840a9dd7001c0058071070a10ea774c33d06c93b46768831a9dcf1bcc16386bf0e6d3b961d2843a9dc70cfc1bc800c9dc310ec2df85de9dbf01a40504edd8d821e6276dc5650dda1fa43c74ed98362090276bc78f0fd21dea3cac6bf0f2a159276ac56908753b4e1bc802e9da31cec3f7c7f10fdd3b3e5628ac306753b362b883c89d97163c1b24ec985a20a5c1384ec794a2293c19d4ae7831e0872571cae315ce0cea762c17d1d6a15ec19d4ec382a609ec37787d30e593b06270845706a20f2243dc17902fa21ea75fc6970bbd3af6016800c9d4b0cf47524ebb89ca3ad275cc2850211391e1e88e4704053ade0be84e702613ad60be81308da31b443ee87688fc71e2c3f1470b8b0a1c2c0d44ea985c63aa2369c7cb0da53ace2c9858c9d631a4c31d47318fe21cc2757c5bd0b193ab619f837e8d231a7c2a186909d571a7c3484ea98d42149418d81530e7a1fa4376473f8d4a17a418d87bb0f7a1cfa753c6a10d4a1732752c49308f93a8e3e587de9d430cf41d3837e9d3f1c6c3d6c7db0f593a7672383d29d371abc3d685ca9d3317d42c2479f866e0cb4010801b044d1d6e3c5875a8e3f1e7c359c6b30e3d3a5e11482049d2b08c41024e93850a067a748c1a903123a3e72e870893f7019c73147258d5a1aac4fd46b78d6e1c92746c72506961adc3a84e8b87aa3a2672382049d0f38e41b84e858d6e1c4a741c71306ea3a0635b875c9cff1f743684e7d882e394273dc6ad0d5616cc2da8389037e0dc40d4875b0f161c4273cc01d0019265635686ab0b3a167c4ca47558eaa0dd24fdc59d0b3e27ea3bac0151c411d563aa87dd0ee9394672885848ed71f2c3b547078d6e1c1a73bc34100360ff41b34e75841a39ce0c58e719cba1c6a3b9ce310ee5041e083800c9cdf06fc2d147798f161de2736c5850f421dde3da87769cd70e9c2d94e698b0a1c2e38587dd0f39399e24d86329ccb2d442418b169cc7006c0064e61803a044272fc3f11cb539763ed86fe8d931f6c3644e5b8d6a0f4a701ce030ed5396602280f89caf039c0118e5580ce034a729c62112d539463d18e4f9c8a0f52726c3eb1c970f4c724ce330695391e3918e458f161dba721cad1038e2cd2720c3eb07a51ad63b785850d6a1e8a71fc0670056003271ec3d51c770dd471cce150ed138de1f58e3587a60d3c719c7671c631f6c3a34e2f8d561a9c25e86329c5b019c715c0e701a538a6385828903591ac638e86b10e1606a2713c28f03553896007858b1c47019c710c0230019387e033800c9c3b0fac1a74e1b841a062a70cc58506ea385e3ce8e158fba1d5238fc71f0405384e2c28e05040938463e5871e9c1f1acc706c79f0b09382e358870b0359382626186329c0f1614702c71f1c071f2c3cf4e018e3a37fe3ee870a9bfb0a6c31a4dfb889209442ce85e89bf30cdc19981af03e5) (ReplayFast.packedGroup 6 0x278c0cc418382e2019c01880730d521a9c3568a130d56284434e8337064a149417181510dda1ae438a873d088e254c12589190552092418d830105fe0bec4b48101134e09040d1826903a2060c4bd424b8d4e1ab402c80531392219c1258f5a888f1aa435386ad142614940b8807302a21bb435c86d700ce00c419b832d064a021c04788670332111c0728245049e25a448c824103b6087a7adc6ad0d4e112c0b986d70af60ccc0728031006a3d6675a889c9eaf15fc2ba86ed02a201cc2074f5596522ad435686a70af615b45a184c31ea712a44ff4645855619147a7c1290fae1e5c3744f4d871e2c5c2538b0c933301bc4cc40378b3a00da7a5c6ad0d4e08fc2ef4f058d5a1a9c222843f13d122567828895160a0e545884f398b66012c2da4903850a043a46dc6ad0d4e236c2cc8f3891b71ab4353890313911b6e2cd88da8d7b1af436d47898af615b419c8333064a3ad4011816c8d831b043c446f78fe21bda05fc0bf00193d2600f836682a704a44b781528f931f743e44f25851218a2782c89507363c1275ec6ad0d521a9c75e8f2514253d1e035800c9e73167c48c4f37962e0fac59c49038b36240a01bc03714813cd62648f318d561aa43538a150c3e280a794c6a90d4e1ab45098337065a089c792c5c712b13af635686a71d793c161c88b269d871ab435585bb0d4e284444e89191392167c01c8a409d7b170c4f1c5c912a5277e35686ab0afe15ec1e085b2936f0ef41b14975869e24f6794818892131ab435581e70b691b7e36086de91b700cc5204199833223e479c48c1801e00320ccc6a70d52279435689df03323af244cc36d100b385c2c241999182066435586a713c61ab44ef88991212166c40286a913ca236c49e867d1d5e2d3a38fc6730b0a0b0438f493d8d5623040cc86ad113216d246dc8c103321aac35389e30d5a277c44c89090b3616d45a548c18d561a9c4f186ad13be2264484859b1466006435489e512ea067c3048591169522660c086a70d56278c35489e50d5a277c34e8899136e13542cc85c5127a063c4ba860905be0a943248f050f9d226635386a913ca1ab44ef8f350d4e230402c889900ae218c35589e30d52279430488da91831a9c35589e30d52279435689df1e6e28cc00c807303021aac35389e30d5227942bf8339066e3c9443180f900ce3cc446080a90a4a0b8c0c78975054a05cc7614f3194661a9c35489e50d5a277c04a8ebc9e4b1a9c35489e50d5a277c79886a702ee28cc03981810d56278c35489e512ea0b7c152827b0e5a1aec37781551e4a2302782c6b91e09236e35586a713c6135c15286a913ca0b7c35689df089a094c0bb8a3300e6060434e856d06720c9413d872b0d721b5c371873d01c2049418d80ad02c205b446d4f3f89ae04a279ec02d03f13ce635386ad13be1aa475e89e49e6f182479ac9751e63063c75ec5c51279380e2c886ad0d5607742da4a33865a0cdc35386ad13be1aa44f285c5044624f24cdc5851c060f424ccc0290019263e1a589859e52061a4b7c6ed0fd21b8a494c6bd0f75065e19b832d1252065c007822692530cdc196800d11f2063c02f8087044523e619b832d043d22de35586a70c69225651a8a33071e290242bc7bd0ec1200600c800c8fa30cf435686a7066e0ccc2cb88010b32167c3e889189003165c19e86ad0d561a9c19b83331422167448e87d186a600a4006876580420e8600a81fa86a70cdc19981f303f2004c71041018d5a1aa4353899d133224a435386ad13321aa44ce8f370d4e040444a81750d5a2664400835300e6027c04c88b710ae094c79a86d70d721bb47a3435390021a9c355899b0d5226743e8860912de040444a82ab0d5a26641a989850b321354224857f0aea0cdc196840f044e0d140c0818f074223e43b2825103aa262636087188fa31a9c355899b0202225415586ad13320d4c4c2859909aa1124354899d0d3a15fc2ba86490b861f544c486bd0ec220041d087d1068a103a400c6a7020222541a98985006200d479888568203200435386ad13321aac4cd8353130a166426a86a9133a1a7419b832d1d7a3ce4081810112de22dc16f82a50c92263c3e782270d7206047824f3990021a9c355899b0d522674304810312dd3af635386ad13321aa4494899c932707b40ce47d180e61a9c35689990d56266c1a989850b321354224869d055619243e886bb131e05d436c88b7012a215c12980e4931f01cc35386ad13321aac4cd8353130a166426a86a9133a3cf42e1885701322622400c6a70d5a2664355899b06a626142cc86a9133a20044c7860713263af43cf89298b8a24a275ececb1695264e35486a7133a1aac4cd898f0d5a26641a989850b3220042bf857b0aea0ccc2e18989080a103c03580730b8a24a404c809d013e215c45b8f4905520aac47c8895001a011c75a43538d4e1ab44cc86a9133a3cdc35386ad13320d4c47c8f3900621aa44ce857b066617144948f3110ae00cc7a544cd802e00321a9cf3900621a9c355899b0d5a2664354899d100215fc2bd85750666171479f89291e62215c1a98405081e0f241e0806b00e6027404f8597116e133479e860912de3af478644cd8d4e1aac4cd8801099a264c1bd800c9e7b1aa4353899d05c614940bb86ab13361a7479e4f498d521a9c4ce82e30a4a05dc355899b0d3a)) (q (ReplayFast.packedGroup 6 0x1aa435386ad14261aac508857f06720cdc199832d064a060c07d8ec510ce22740a8819900ee2884019891914ce18244bd8ebd03a30cdc1968ae682a315d40a8808b0afe102a0c1c6a70d5a00c40e889f504f622743548a130a4a0b8c3558a1109ae060a13dc1510d521a9c3568a1305c614940b9808b0d5628442bf8575066e0cb4081897b029e1bbc35d872d04f606041138f56849f1fac35d877d090d074635386ab0d5a284426986a91426181c0a882e30a4a05cc045857f0aea053c37786bb0efa12241a2840703320fd4533418382e60aac094896f029d054635386ab0d5a28440c189f509a61aa4509860702a201c4171852502e60534406869d0022053c006810b0dda011c02486b91232236c3e782a90c91060e0a886ad0d4e0c04504850f00e2254c2bd857509321ab4353880d0af615b419c8325002a0034011802702da130c47089ff023222740e88f5482a31ab43538151030627d20a8c6a70d561ab45088337064a0cb41998ec5113a0aac26b857f0672022c07d88670d52284c171852502e61a742bd860702a2053c35c86ef0dc61f3c35d81290c921df401a8597091227241a283c883071a9c3568337064a0cb419989531d8a22742bf8339011603ec43383011412143c038880d0af615b429c800d0aba060c019891906f6130c12789ff023223820c1c6a70d5a15fc19b8339011603ec433857b1442060c03b8efd1465157635386ad066e0c9419683331d8a22742bf8339011603ec433857b0ada2724761803506f628f42618f53146914e635386ad066e0c94196833312a63b1444e857f0672022c07d8867060228242878539139200d407e8a3c8a7315ec2ba835709310c0603886a90d4e1ab450982e3029a20343558a110d3a15ec2b68339066e0ccc196832509da1b0c2ae853b0a7e14e44f488e113fe05b4065842b0992185c0a4800d1dea0044762889d06020aac2cb86470c6a1f3c13486b912f61cac30482788d8713b4038814d028a0f2c4a986a90d4e1ab450982e30a4a05cc045880d0afe15d40a786eb0d861e1427a8463049e003400e801f081e2932127c56d064a0ce40b686ad0d561a9c2bd8789005600a444e84c30c66093a782c01f001929361968337043a269a4a9c08b149a1a9c356808b065a0cdc782822712a6085454c43658b260d927aec57f0aea0cdc19680711eb7088c7abc40b134d3c160c08f050d721cac35486a70d5a284c17186ab142209ec142897a8ef701bc006427b8c120a9413d41518d4e1ab42bf83370672022c07d88670ef61bb43548a130a4a05cc3558a110aea181c2698151091201dc1a2840f14653c1635386ad02e61aac50886e31e0a227426b82ab02493c160e88ab49deb1aac3538dfc9d53087c05547178dce1ef438b415382ea054a372c7d30dc903162bf8339066e031407c408b81161ab4353880d13c7005c78c49a79d7a06623bfc58f0b651cf621b85e28e2b1ab4353857f1dc2178a36cc6ad0d561a9c19b83330b66161c2c88ef50bbd1b5e19b83251db10dee00380010d5a1a9c355856d06720cdc1998325005600b40b681f903e223842c8837b0b6627fc771811913d202c45384183800e000435686a70ada0ce41928ee3005627a4512816d01622382045c6a70d5a1aa4509808b05c6060a045c6a70d5a1aa4509808b0a4a060a2a2c1750252039437287d30db1025635486a70d5a284c3558a11020a25ec304889d0af600ac0118efd139200d4521408b8d4e1aac3568a110116227415584d70d3a0254015802300520c042cb86d70c8e185c12785448daf1a9c356808b113a05d403986a914261f3c35c86ed02a2060a35fc9f5020a25ea180c57f0af60cdc19981f9078e3b0a127c6ad0d4e15ec2b68333064a132414e89ff0236040204ac6a70d561ab4508808b113a135c0ba80730d3a15fc2bd85750ada0ce4192816d11c2093c1808545023227fc1bd843b098627a435f8477092628242028199079a3c145428edb1d7a02c4465809510cd1afe000808b0c8b055408543018d4e1ab42b68325067205b447086ab1422022c44e82ab09ae05d43548a130dae0ff418089ff0232049437186b91eae060a223c6bf0efd0c062b6857b0d4e1ab4045889d064a0ce40b688e106f6132430b84c3000e1aac50882ab09ae05d403986a91426203434e857f0a8a045c080830108fa1c5477081b5005e00c409486450dc6182422347158d4e1ab440685bf07c90dee35686a70afe0ce419b837d004e0dec4f480f91392219c01a80b114491b5e35386ad0ada0c9419c816d11c2001c045889d101a1aac19b83330a8a04644ff86d707be0f841808587004e00b41bd8ec30b6607e236bc0070d4e1ab4406837d060216fc1f145458d4e1aac3568a110116227415584d702ea01cc3548a13156a049430386090dc627d4223c97b0d720414376815111950c062b6857b0a1e130a127c6a70d5a15b4192833902da23842bf857b0a7e15142a08a0913d227fc1be84c30a1e10ea125c5910b65074635486a70d5a284c3558a110c0e18244fa810312f5022e19b8333065a0c94762800f00e61ab435386a9142620343558a110116003402380490f12010401189190b76236c4708867055228745588a8b049e0584754818382aa232a045c3390d521a9c3568a130ada0c94033816d11c2060c465808d0116) (ReplayFast.packedGroup 6 0x13a022c1810d521a9c3558a15011600c40228127008e015c02a891f113e166c15481d502ea135c38b8128808f011404b81270062007402186a90d4e1aac50a808b10da092c2cd891f00b2227c15584d7008e1512125c6a70d5221b40bb8045012e049c01881810d562854045869d0bd21eec3e087bd0e8a1b9c38c81d5123e016444f82ab1e7d075615481d4808b00c401b83690d521a9c3558a1501161a744e784490b3213541cf87630f2e1efc022886d04a617a2022c3390afe0cdc07b86a90d4e007402188111e3100de12586a70d5215fc19b8339008a03e443686ad0d56158401b858f0b661ab435386a90afe0cdc19c804501f221b42b080370496163c35586db0b6a165c29c808b089a094c50a869d0af615b438a85e9035e1eec4ce87bd054229343ea8efd13f2134c32386171e691b6e12586a70d5215fc19b8339008a03e443680370b1e1ab435583330d8707c42da45618afe0cdc022857b064a15841e38e030ac7090438a45618a721a9c354857f066e0ce402280f910da1aac50a808b139e16642b08a8b1482037453245618496164c36d424b8a721a9c354857f008a1ab4355857b078215844e7824b112915862bf86a90d4e15d42078f2913c914e602181538d521a9c40889e282a30ff403580a2808b1aa435386ab142a022c01880450b32166c4e7891f024e016402b889f10da0aac26b844d0a8a1a9c354808b0d5628540228599139e166c48f8051009f010c023c0730d521a9c4088150808b1aa435386ab142a011c3618047024e01141de80970d4e1aa4027886d02ee00c40a987970dba03942b087c10e8a1c6437486ab142a14e448f80591e7e227a2b0c08b0d3a17a229cc0730d521a9c2bf8575066e0cb40ea8181081e089c4f2807912b1054e0238097024e022c34e8538810f0aa40e9404f808e010c35486a710220ce42bf8337009e021c07b409780621aa435386ab142a022c19c857f066e158c2b0844d088a21b44f280f700ae015404c809700e6247c44f8959119a0aa41708152808b15fc2bd8047077e0054022412781161aa4353825104a6247c02b886c808f1aa435389cf00620ce42b6832502da239c023889f0dc6049c55846e38d4e1aa4023804310221ab435585bb03ce004402e800d0afe0cdc19c80f70d5a1a9c2b6832500d6014e21d82410bc5011e35486a70ada0c9419c816d11ce1ab43558011008a16ec0f381ed00a621b402386d994ea1aa435388f9041a2562023c6a90d4e0cdc19280af048225b2022c6a90d4e15b402188110afe2a2c593800d00e21b62021c6a90d4e1aac50a808b0d3a0ce42bd856d064a01144e784490b3213543758031004e05b44738043164e2ac4093889f0082011c436891f04a60aa42f487bb0f7a1f543718646824f05c435486a70d56285426a808b0b321a742bd856d0556046450184c90c2e3d3c32340438d521a9c2b6832506721bac0b688e702e2009c018808b0d56285402289cf0b321124356869d008616ec436804704a6227c2f486a90d4e1aac50a82ab09aa022c2cc84490d3a15ec2b687bb0f7e1ef43cb87d50dce1d8c3238127073e1b8e30b84af0dc51bae04586a90d4e1aac50a8045139e166419c857f0af60cdc19980f910da04c444f80350882290236ccb350876105c4f644418d5a1aac36c85ba808b1ab42bf844106f201143968ee0808b11041bc808b0d4e1aa4022886d089a094c0bb86ab142a1a7419c857b0ada0c94018804b009205b448f889f11ce166c15484d70bd21eec3de87d50dce191c09386170dd51cb635686ab0afe15ec19b8325078e0f042c78ed90b691cae35386ad0bc5110635486a713da1104022886d0d5a0ce42bd856d06660c94098816d113e239c0588a250066178c36b891e8883022c22086a70d520114436825302ee1aac50a869d067215b41928031009605b448f88e70b3602c42f480e30de71efc377c7970db9011619c857f066e3962021c6ad0d560ce42bf833701f2011402185ba8ddb094c22680e08dd70464371c4c914051b6e35586ad0b651afe43686db123d021e006808701121afc4ac46c385520aac48f8059113d1afe35486a70116171c4f246bb933a18de31b811a8d73004400646498d5a1aac2bf856d08760de42d9455d8f2e14e63df85e8806f022c35486a70afe15ec19b833303f60f1c48f8037139d12261068ad886f70cfc00a83a906c50c062ba840e82371aa43538f310236280a13dc7970de5046e08d8ab883a308a42f141838752017a04ac095105e01ec427409580ee01e4458408b812a074404583390d4e1ab42bf856d066e0c940c18023004a03dc546816d10ce2384057824112d1060e04586a70d5a0254008880d02a33d74006409583a2022c53381830d4e1ab42bf83370672022c07d886703a215d452180dd151a025400f840e812b1a9c356857f066e0ce404580fb10ce07445218151119601b479d889d006624640c1880d066600340148095120607c20c1c6a70d5a15fc19b8339011603ec43381d10af60ccc5218183123200cc7ac41d18d4e1ab40a888cb0d52284c3558a110c0e182435f41838d4e1ab42bf83370672022c07d8867134e1aa450986ab142207444bd86091486299c06e8a8d01160cb435386ad00da299c0cc880d066e089c1fa801d03222c540068367092600ac7aa41518116))) (q (q (ReplayFast.packedGroup 6 0xd32332c6ab0d4e18d431982890936199236ac78b0da91fae25783748db71b6c35f47e1850a09b23efc6ab0d52272c32b89c48faf0ce42bf833701f2003c07b47d38b3624023e7c63f0c4d1b6e36d86628f9b072c0d547bb8a1e0f923d2c7b50f991e863da87e08db7188436d479d8f4a3a623c4c02700191e16012800c8f0706fc385477f964e2d342538b3e8e2f1aac38b877d922a166447f46638d56198c3be4725841a080a373c3eb1cb5198e35586e70e4a198a3bec6e71382166c47e476383161bfe2c28f210dfd1d8635686a90116281c32c89a28ebf1f6c37f81868e8337fc3a4472d8e8e0d3a395ce0f0fbd1c660e58a468e2f1ab435589c3140a167c489418d838e0632375c6eb0e322caa375c7170dd51c6659284ab15491c5e25384af15591b9e35686e68dfb10440e845618d5a1aac35485608dd72d142548ab88dd31d6c1ba46e7921e1c944df46bf8d561a9c04588db0d7e16744e646e38b3616744af46dd8f42161236dc6ad0d561b6c4ca897f0b36260236dc6ad0d5623d447b859911e51b6673481aa8d83196432b8e8a8d7f1aac35388db1239093635586a7049a1afc30e861b12b51afe35386ab049a040430f89628d7710441ea46659d0606b2331c5991221190673481ac8c6f1e942c245e98f3a16122a0c2c10a81158650789170b3e271a2aec6650cbe00ca2a2c6630cba00ca04bc09706c5150614e82708a731aa40cc89a10cae267a27bc5f91c19134e1088a5289630fc410882a8889317144d044418fba38a413843c5871e0d2a1e1ce9d04090c66495865912950c061f88a6c85533a7410142a590a2216c05a8834854327644eb85c5126901962c28e1706e1018e032800100c509364ae8e5312c1092e1a1814b08fe15540b6421788c2099c07c4213878615e41e241d588ae14a42c141538d4a17a209ec0150b1e26da098c5670ad6102a094c4db0aa211442c14127802215dc2b3830b02da04f4710412582ca13dc36086fc823700747804045850a0682019c04500661aa4353857f0af6046c011802b0782273c22088948237054c19b832d0236088c4d3411b8afe0c04022c033003e0114033806f0afe15d419b832d1eb503fe117873e808b1aa43538811008a0032046c7130355011619c8333006615ec011813100520114021858f0d5a1aac2b68337064a023414e85b51e3607c426182850926043a046c6a70d520ce419980330af6008c098889f008a010c355899d0c6e1aac353857b0ada18d426440458d521a9c3558a151022022c2bf857b008a023407f85990b36273c48f8f27078d03fe04680450d521a9c408801f001a00cc35486a7067215fc2bd83370666008c0148a41078e07e409889cf123e00e444f4097801a008c1e3408d80da00ca02cc40b06c1011601986a90d4e20440158f13002a008401986a90d4e1aac50a881101160cdc199832d03f6247c2cd8ad913f6299410e820b12b1010e35686ab006f0e9c3bf4035930a0d32019c033008a1b62019c037067215ec199803500860ecc09886a90d4e227c35386a90afe0cdc19c8037006a010c1d980f910da15b4199832502da239c05780b112da27b41bb8a031e36046408d8a29133a00cc14e81af123d013e00b810e808700d402280370d521a9c3558a1501160ce42b6833706660c94021859b123e07ec02b805910da227c0b688e7015e02c44b689ed1bf20ddc35d4043806a1aa435383390af60ccc021889f009e04c2021c6a90d4e1aac50a84d70085013e01a80370d521a9c19c856d064a004402a886d02da239c05889ed1dc601a47ae4043809e00c404b8042809f011435486a70d56285404583390afe0cdc19980f903f61afa021c6a90d4e1aac50a82ab143a022c34e8a410252049c2ae86e8806b00dc1b486a90d4e1aac50a808b139e11242cc84d5006a0e7c3b087bd0dce013c50e8043113e0aac09440438d4e1aa4021897d01161aac50a89cf0b3200d40278a1d0892135401b8369073e1d7c3e987910d3a0ce42b68325020603fc0b68ab113f2233447381630a421592021c03501161aa435386ab142a273c2cc804f148201140088a1d16962b6422484d5006e0da41cf87630f2e1d0402188110d3a0ce42bf856d066e0c941528277001a05b4558806911ce058407b831b04a621b2027c6ab0d5a00dc02186a90d4e20441c285bb0116273c2248a1509aa0da42cc839f0ec21ef437387630f2e1efc3a087d7067215ec2b68333064a05b44738171009e12f40468a430262291444f86410251023635486a70ada0c9419c816d11ce05c402280430d562854408808b0d3a0ccc00881e7001a23e414e8959133a093415082ff06363af410b82e104262794466808d14a1013e35486a70d562854045869d0af615b426286170c8e0c642f440358d521a9c4e783390afe15ec19b8333006203e443680350262227a023ca8d151618fc5484045808e1a9c354857f066e0ce402280f910da05dc01b83690af615b41998325026205b444f88e7006a00cc4e7891f009e0ddc4f6872b016229c408b899d035e0902027c6a90d4e1aac50a84d705560ccc1928a030232150455a81250dc21fc43c184b10c2e18fc7988ab1133a380c14e4047808a1aa435386ab142a0ce42bd83330262227c26b82ab01161a9c354857f066e0ce402280f910da11341298545003a) (ReplayFast.packedGroup 6 0x116c07c42d385a60cea771c3f107d630d44ce8d949dbb13a40874ed988223b62731c33f01fa3b72531ca6514c6398a76ecaaf1562398a76cc5bd1e160e0c26d85f1098a3b2e34a85dc9d871adc75ec2c104053a7611c81d703713a6620183669d07076c139819a9cc716f478f895f05220a5c2c6828103260cec11c81b89cb30c440b64e5388de0f5255ac3eb09060d22519c3f11427037404049f5841a37e24b7c4170fd50bf655a82fd005a28cc2af85e90f922ab4313863f01fa332a2afc4a70956330a17ecab51c1a38442f487c90b7a27d42af8a130412083c71e822905fa08122d1c6230b461a2c2f385c712de177271ec1bd03720a24314868b0bca177c710c4531c41284e4fa8a331c1a38442f487c90f4e38542de8201142608a40de8375051238a6208862912231a2c2f2455f956a16144fa8e0d1c2239142f487c90b7a37ec71482290abe0812321c627051206ec0df85a70b460e242e3896f0705157e107820905fb194c55686290c4e1a7c17e8643058e1cc439989110fe6157c0ba4e398b4617143084e29837a06e414486290d1617942ef84211c4309947784dfb8406080416082291bf527d651984a7095627d46614adb933a29346914a138b7a080411481bd03720a240df88f70c7e34da4fac4ab093628cc7068e110b0a39142f487c90f4e0e1478583890822108421983d507a211941f883eb1c42081c2e385c90b42169431f861b037e3af40dc85db0bae27d450984e10a622b6c2c14e21867e080c10082c1045206f435d82890d16189431f8cc11c2f281460a4a338f3639747068e110b0a39142f487c91c2a08341018201058208a46fc8a331bf628a401480251c12383e2de83750822105c2f2868b0c4618fc5bf4e0981fa2e22514ce0d1c22083410082290f3639745144dfb805a1aec0de868b1e4928ce3cd8e5d041a38347088201045228ca47bc6250b461a2c47b4a338956129c6fc8a33145200945c44df9839e061a5b5c9e3186d2b9e1d48b6a95730a240de4ab5942208343cd8e5d14112ab61448f1e954b129c2558cee949b0fac51ac97d069d28ce0168a29837228960df8186943b384472e89a0942b13b433b4a1181fa3322504c18b04e6257a502c0691cc5280e11f81b893ff0e0c4fdc389069527e6708876b0f5227b610083d10b9e08a43a149e5837a06ec11481bf13c927a6114820093cb08044efce71030d275e10085cf139f08a42f385e0939b12041b049c98e0a1c8c4d049c187d626fe72483d0936f1d2c3d485d093471adc4d0c187133f08040df822903712676034801b067a00324cac63f131b17a43e486269233258448c498b8f2a1fd24c2c0fd19b126062c9836692ff188c2d0868b0bce17724bec46507a525ee10883f10ba1258e31f860f0b86168248cc9630bd21f243e28f1f05122464313863f1a3925be20883d092c71f144b1496d882e0dcc71c83d092d30f441c483e706c5258e68d8961850a257e16a826e92bb1dcc1a748fd80d205540a448858752009c02e487f87e20f423f4c0191e311f7634586228fb70b0413847bb84060b043dd46bb8b7a23f42f284ed0d751f2e13782730ec51f161068e0d1c22080c3b187bd85821ef23e1c2ad05391ef6139826e8f7709bc139818a8f6b105c1ba479782aa005c088478b89da2472092c1710249016619e80588e8b01b4775473990fe2212350c0710f75060e00a81828b5f1aac2d7468f84ba3be2323c6a30c8d053e0b9814e8d1b1a7c34641758d3e1a3a072c17701c903860bb80e0824705d409146818d421a02397c7450e5d1bd63a286f48df71e5c37d46cf8e721b3a366c78b0d991b1e3c586c68e531ef439447878fd21e1a399c7e90e651ebe3da87c48f531f2c3d746cb8f961b2a3d3c7dd0f511b163ee86c48f471f6c3e147998fb61e9a2c2c7a30b0915963cc85648f271e4c2b247918f2215923c7c78f0ac9256e35686a70bb9256619e89fa82cb05c40b2416782e2059a071c17701c5054600d815086cb00841b2495385ce3bfa376c1770dd924d619e8f4891270cf4449492b856a3c3248fc33d1d9503ee0bf80fa81eb05fc07a40f982fe03e21b1c33d06c503de0bf80f687c30d041f0416d82f205b21b0c33d06c10d9e19e836688f70d0c23d4479868611e2352c6a51bf50d7e19e835e870b0cfc1c24381867e0e021c1c33f070511f61a1847c87bb0d041ee43e586820f921efc34107bd0f8e1a083e28d131aa434446518d561942327c6ab0c9d1a6e353869a8d0f1aa434346858d521a12341c6a90d05085e0bf8216827b0cf409e437f867e17841bf85e70712168248ec67b0ced1d0e2f384110bc10c6e18d85651dba1d0a48cc4ab197d245e0e38915841a232a489c1a5030d1cee18d82c70e621cea488c73b0635243e18d87450e85240e21b802b1e1523fe03380e7014923f62de867891ef179c2ef438799860cfc21b838691eb071c0d548f3894e13cc71e48e787d60d2a470c4810699236e48489de82031aa4080898d0cae262a3f8c26902111c9e3f88726919b385438048cb8dfe061a3cdc79b0b0922c635a83d509da22c423fc34308fd1f8e1df8015078d1dbe3f1876e9163126c70c489f9e820dca44ece3907a921b62bd856d0985219e0e38ae290a33d041a5484f872a0232417c00f1e31204635586a70af615b4704480d8906)) (q (ReplayFast.packedGroup 6 0xe8c1c14733874e0e0a278c1c5030d119607e8cd28393005448f41778ca6072427884650e6616144898209041e27e407e85e91c2a05dc7158cc318a233041b9802307222e12715c02b18a105de7068e11046205dc74a49f98956391466083eb0635244e39985bd0b0a38347228e110f5227b43f9c3eb0e6f03f466047338b7a08342f485851c1a1e6c7228e110f52397410089ed045208c41f5873701fa1ccc66e891309491cde25384ab19ba1cce0158c5488cb13c452685bd1ec612ac1068cd107d627e420cc74b08ce0d3a17fc23105af0a3c0d641c988ca0b5c27881c885170a3c32041778bd21f246ff8e7f05fe06b420c828d05160b1c39b87330df61fcc0b28175016e188c0bb86a31ddd07260e48acb9c1a38447a78204888311042f441c981fa1f147b98211039208a456585bd0bd22ab42524acb8f8a08c41148cc30b7a0cfc56383830bc216a42c641c9846208a424d84a7159630346918c6900ce3dac0e484111c562e6a7b9c0fd1ee53dd62f284db0d2a13127b9c7c50b7a16147068e451c221ea44f68e2987d63302565cf0b158f104421b8f6b18cd13c62de8f5d08c9129670a87c91c520dd224fc41112210bfe2f485851cfe37fc72280bb035a0f5417f828f09e20b1c0b286fb0e6d0e1e11881ac8393129c56384ab1596129424f849b0bd216147068dff1c8a38441c38209041e072418dc46f07a507261f783e91ede06b40d5822f03920c6a7b7c28d05160c6a1c3c20104620e1c6344f67874e0e1216bcf6708ca0b5c7b78a4c9ee320141b94f6f8b7a08347b485e91c1a38543e48e11040208a47b78f6188223d842f24f6f9ed60dd46ad4f6d89020d9a7b3c2d708ca3d8c7b3838308223dac7b48d129ed70fac4cd4f698b7a3d727b3c389074e344c7b2c74711cd3d8e10685e90b0a38343e48e451c22080c10082c104521aec7b0c68b155a18a27afc58f0036247c1b184d90a5e160a753c5b70b660af4719c4dd0c9d293607e8cbe8f731a9434087e70f710b5e23285bd094e127c25282d70b0a1d3c7228a4d15d33d746ad42d789360e147858389074e10442c28e0d0f3638cc3a78e451c221ea472e820d07aa0f44526820304023a9c0c5818709de0fa457482d705f2090c151831a9d873b0c1374f5d867a163c2c64ef980220182719c9c11a25284671983d088cb24642328a110bd238343cd8dff1c22397477c80fd155a3d6c7ae85e90f9237fc70a81ab0c4e167c1b98cc29ebb12ac2af8f5b8056009c6288b8504623d660e5870a942338343cd8e111cba28447abc20d0f753d4e706823115b738441004a098056009c6648c5d171e08c40e2870a88cb16f450485e90b0a38343cd8e151bfe1f243a78e451c221ea472e8f251df2119456d8f531e3e0b5414486290c4e1a2c33c81ab09da167c1e9837307d6348a7a9ca090b7a11947a94adb894e3d5456d8c0c9eab16f47a9c33f1c2f16542c644658bd237fc7068e110f36397477c85bd0b0a39143d48f250f92119419e8f1f05121f3c70b44658bd237fc7068e110f36397477c85bd0b0a39143d48f250f461e9c2538465181a256463482311d2a3d3e3208f4985820a241384ef9838e083447a818504060a241398ae7858209aa232c49b070a3c2c1c4841107aa0f442328963067a267470b89f515cd28262de8a091df228d479fc5e90f923ca279dc3eb1e6b0d3c798c46907a53ca678f895f05aa0a24314868b0a0319e433985011e4f0bc43444a098b0a38343cd874f1c8a384472e8ef91e4e0e0c1c488e71a5208345044f27882210dc1e883eb1a523b8c6464ef98b7a16147228e0d1c221ea4792879b1cba3be2792c21107e22474790c4ed07a53be64af8273133a386c6094ee3841a3b6611882009ca7039c02f4b6b872a0dca48ec2030ba20b0448e4b6587a22c0e2088a6387060e2447349d78042164c1038b03037e0672177ca631c1a38442c28e450bd21f243d38e1505fa16f44eb8e3d04520804102821105822d942de8ed90c7e081c71e823f1c76394c1f583d309da2dac0058589029219dc29b800503420bbc3444b6b96d62a944f18bf29db3189c2d18e83851206fc0dd4e539b2e1ed46474e3b8b7a0cf47594b659c1a38442de85e90f9238f411482010b0a39143d386170c8618fc74e84631c76394c1f58b649ca73a745898b151df138ee10384630b2600840ce81bf16062d9676c83d096070f9c2e38363071216924c0c0210b260f9c4c0836309020e244b149d79d3a38ec25385bd0f361e8c70687a91c221614722874f1ca62c0c1e983d108ca10444eb820704222d9400c834f18492d967718c25186e0d2431f839b0c263a0c5b24f0d83b6066a771cee30c7e184c13981a11e03162478c4ee39b2e3c641a48589073606740ed8bc29ca7129c2de879b0f4638343d48e110b0a39142f487a7067a164c0108e5307a60f4423284111e32275c1038211034230dc1398e638c7e184a729c0210b260cf41f383f113020d8c240838912c63c6461b4b0387d62c145818ef89c77126c2c28e451e1610447294aa5882e38ec1e84a6385fa398c2de8aa50bd238343e48e111c7a08a410082070422298c2c48005033a06bc78f4a638fd2298a6cac33b05a70b2c13742cd859a0b4a51ac4a71b2a3b8c2c2874f1c8a28d277ec41113353be678f895f05220a5c140833a9dd7) (ReplayFast.packedGroup 6 0x38343b581a507d60f4c27685850e9e14fa092c1a50d7604943e281771a6616f42c28f6b0e9e17a418d828f198d0c6e252836b11cd069635d85e9024a1f1418d81a51a4616f4660828f095e1292563c0670999069635d81250f8a06942de85e90f4e37fc2c2875b1c1a1dac7ae8ac71f4a304c1478c51004633246658b850c7e0e540e585a6982716f43e48dff035a1294114849b095e11fc27683d5082217943458625199218fc6654ac79a6a2b1c1478cc2958f06ac0d681cb04622e6c0118c68834b1aec3e281a5158d2b26276896387ce0f4a0d2c5bd1d023834708876b0f523c943cd87a30bd21e9c2c2875b1f4a2b245f28963034a3d7460941a58f4e38e4144827104da0b0413981a5182938e652785bd1d0237fc0d584a5037e072c24d8b5f08f611fc00a805f091603bc7cc4963949e0e241b9849b08f611fc240848b09da3e6460a83d3076a258c6094ac98b0a1d6c7d2879b0f4617a43d38e0d1c223da47298ac9051209c41368959058209cc63881a58406081431f81a51c712b262de85850eb63e94706876b159217a47b48e5300363a043cd87a30f4e37fc0d681ab094a08a40e5849b08f611fc240848b09da0f4c1ea83e708220dac75485e112c63e647cb8ba2894b37fc25281ac9ca725646374ac98b7a0d0c1c48373093611ec1aa858c958f1aec09287c51c1a38443b587a91e4a30342f48dff158e3da469a801b19860a3c0d581ad037e072c1188b9b1ca631a2563c5bd0bd237fc7ae8d35159216f4740861719860a3c0d581ad039608a41188b9b18d20eec1db8e2d1f3210e4264847e86371aec2f48dff0b0a1d6c70687a90ed6384409287c502ee349c6998f2518222674563831b173e0e547b48d468637008c18d4f258b7a3c92252c22909492b1e1b984af198d1aee09287c502ee346468a86bb1a2628261f589ff9c1a16143b5874f139b0f4c4bfc4ed0a7d1aee0bb8d190b0a1aec3ad80011f4a31940118cbf172e12bc1b98389072a124c48f8d1a8d7716f40bb8d191c1a1614708876b0f521d6c7928c0912b23e94632460d89360dca092c7c502ee3eac09283eb1c1a16142f4876b0e9e37fc1e984ed030600ac18d853f88fa12041a7431b98da0bfc663418387d627fa092cfab0f8a0494015818318ce3ecc66041838f8a3eac092831b0bd237fc2de8182863717a46ff802700563d6c14781ab035a072c1188b7283073d740158a0905fe31ba092c9cd0bd21f246ff81770ca616f40c181251e16330424d828f035a18a4146c229122104962f48dff1c1a1dac3698411158e0f441ea823107de06b405d828d051e14fc09241839c1a1dac70887a90b7a3c9474085e91bfe3d740c183d107a6104427683831e160e941d183a909720c6c35d860d06a211f235dcbf716be0a3c3e6460d80363aa4306431b8b7a3a0456b8c131f6a100c2c141839c1a1dac2de8f5d1c221ea47928e810bd237fc36983e71f6a0c6c1c184110d7608c438581ad017206fc0e5828f01b6060c5c246bb870610dc5398be500361ee218dce0d0ed638443d485bd1e4a3d741f38fb50bd21f243d3838907520c6c785849b12fe18fc35d85c70b4a072c5d146bb8b7a17a43e487a71c1a1dac708820304020b0411486bb0d1617842f38629034a169218dc41106ee0c6a7dac5bd1d022b5c609801b0c1927360bb8d27139a00ac6368cc71f6708c414549cd82ee16f470685e90ed61e9c3e489cd07a210441c18f0b07120e9c24d8d4712fe18fc6a449cd82ee0f9c1f88c11003627347d8c58f074e0d8a4e6c17707e2304400d83e70f361e8c2f487a71c1a38446a38d490c7e3ec42e385c90b42183c1c489cc9f630804118895918d93eae3e281771a3216f47d58fb11a2527fe7b5858508221d3c4ff4fb187d63ec41e984ed08fa12041a7874b1c221ea47928f8918113ec63b38e311f5f0d3c2408fad8a2211f27d5c5bd02ee346455f8ac11c1a38443b587a91e4a302400d849308f6183423e84b308023e623dcc38308660d841c1848f091610842c1460d892611ec23e836109660e8c7cc4447890e111c3df451787d638342c2879b0ed61ea43a78e5d07a617442e7834b069e062c0c3851705be18343dc4fa984060b041374fa7895e12927d2c4171cfa0bf41ba4fa387aa0bf624d82fc9f430af43274f9f86863aba7cec4db09913e6e00f83629f3313ec28285829f2f11842f7805f00ba0aec0f94ea9866a0cac0bd817f1d513e5626d847a9f27124423e4f9184e609aa7c7c01b06c53e36298847c9f17123c23e47f39abe08c4645431b87aa0bf6276847e82ef1f1418d87f302ee0bf4014802d01fa330c5528c509e6b38342c2876b0e9e3cd27b1c469069d2a6607480a085fb05dc3e282fd01fa2a5c54c8f7b1e3e257c764829105060cea714c38907052ae640287ea8dd3161420b86e88fe71f147b187f288332ae4252431b9c52129c7b187c51f160c6c691876b08313e2e0bb8e291ec61f1424d802d1e1610441e887671c620e141c484ab11ce3302714c4ab1ec61f147144f8985aa23f2321c02d0c7e190a7c3c75b06e53e1607e8c509f0703f46614f818d1618a27bfc0fd18ad3df607e8cdc9ef708e47bcc1e103713dde16088fc9ee705140bd815d0b051b5636a8722943b383450e879a9ec705dc7b482fc9e9f0204715c6cf0ea127e635b82009227)))) (q (q (q (ReplayFast.packedGroup 6 0x741e9841109da17842f681ea8637060c11480ab123a1f7470685851c221dac3d4875b0e9e3c942de8e3b1e7e39bc118831b082236547ba84110b7a239c6138fa79caa03ac0748f999de2178218dcf6b063539be79f8e6f1e7717a43e487a70b0a1d6c71e81b9037e076c79d8f779ed62ecc1ca83709e7f368c79f8f6b082e32aa71dc5e90f4e16143a782291b8230cc6c98f6b082238ec0dc85e1037e076c2f38bbf073616927bac38f072a309c7168bb29e7f16143a78da318823ca47b584111c593cee208836b0bc2179c2d24f299b4637ec5e84d95995636546454e6f8b0a1d3c6af8d951afd38ee6b58231192e38b475e8bbe990f081c101497d882e0f4248ec91d0452321c7068e110ed61ea4792897d0b7a3cfa51ac4ed1eed25f625384ab146a33742c2874f1c1a1dac7b5897d08220e6c5c48e2d17f925f61f5897d0691321e706876b0bd21f242c2874f123a0bbc48c85bd1e5208c42538beb9e76321a48ec2ef123202ac11889811c1a38443b587a91e4a02ac2c2875b0042164c2de8beb06c60f9c1e984ed123a081c0224beb80420cf41c48bf11e322faa5f8c4a706e5260619e80211e251f7671d80aa86ab16f419e858c83070d540c1437f88a60e0a1aace6f01550b360ee81b88307060c11480ab0c2e16f42f487a70f920d540d18231059a3dd43f98cab195a3dac31f841106fe179424d87dc859b1e6c3d185e90f4e164c0108bf107ce0d8c16685e1086e32ac4c08cac86ab17a43e487a70b0a1d3c70687a90b7a3e641aa83eb1ed610441c18f0b0bc217941c4849b0bce1a2c1a486231c7a172c3038d809f3302ac2de833f1d650d566af8da306aa369275ec39b11cd1fa61038ebc83070bbc0c18918859b00842c985f104ca09840ce418384620b340c18229067e02ac30b8f750b0a38347228e110f523c943f44f758b7a10dc1c18f751e151fa63f48be8859b08c411480ab0b7a0b345f8c0210b263834708876b0f520f444f68411040e0e0c2f0819d15d309942f842cd87e20cfc2f4879b0f4e1e8c73c89e300da2fcc4c08bf0850f0fac57441eb8b2223f416681eb050e067a7cbc7671c623872754c0191c3d39be2c88ab8960708440404ab9867e3aba531cc4113f30844509450593f21dc220ccb031ed50d76016802b18f90c6e3f58ce08393105c55c4177877a0722092c5310d1102ae5318177024a185c0558001005200b401285850eb61d3c18d835d1f4a319c6fd8b7286bb348c1f58fae863738343b5849308fa2b2428240ab815604940bb85bd14c60c6c2c285e90eb61d3c1ae8ea909da11f423f8481093639bc7d28e1d18ce08fc20c4ea9868616f42c685850eb638343b583d307aa0fac2088d231f4a319c11f81b90b5617821aec5bd0bd21f242c2874f0eb60d742408e6f1f4a3874633823f1c7a12bc6604e6f9c3a348a1aec5bd0bd21f242c2875b1c1a1dac23e847b09da126c1e98e3d07d608fc6918fa518cd0c6e0bb849306350d5631f88f686373eb40bb40ab82ee298c70685850ed61d3c18d83551c1e0d742408e1d01550d7623e8fa709da39021aac177068616f42c68595063705dc1a185bd0b1a3834708876b0f523c945318f97091e122c1ad835d06aa39bc1c18ea906353e5e7ce85bd08fa13b41e983d507ce10444ad83831f320d64754cea9149d02ae70785bd1eba2b0c5628491091a3e5a053c0ab0006029a7d3cac3158a3e6623e847b09663e627cec42112253e5e7cc8583097211fa531c177024a185c531802d1f5a3e5c288847e9f2f16f423b84d90992159c34a8f5b8cf219c417586889e1f06bc2dd4e818bae16ea737c4ed08ee0f542088f0a9ca70ecc0f38383070a06e40dd84b30bae16ec71cc2b30c9d383e21083ab0705141623e847b06c214147ce4a63945204923dcc4ed08f91aee249847a8b431044210837707aa0f2427684e108f10c6e21085bd0f723c3c354867082ef04940bb831b0d76349c70685851ed638443b587a90eb61d3c2088f250b4230445318d33082e31b411f8e2d173e37ee1c888e69b2b0e3c47346bb82ee0cf47068e110ed61ea47928c11003616143ad8f190b4300a40168c6d1a6625bc66345179e160e14208838907a2171c2d041a5882e069218dc20d0ca616f418d86bb1b2a145c70685e91c22080c10082c1045209c46fd8ce09b2b083432985171c1a364c3b5833f005a08344f28f7b16162c34707871b1cba062c139829705223652707c20d040208a40dc81bf030e1c0c3d48f25143b278c61346bb8636083432985170f36368c72e89f50d762eca18dc5bd041a0c6c70685850bd21e6c708875b0f4e1f2472e820304020b041148a1d1c1e3d7471c4e0f8b7a18fc4fa88f7005200945c684af1c1d23de0dc81bd037e0a2447b4e398b7a09c467f8dfb85123e9a50ec5bd1eba08343cd8e5d1bce27d45e986bb804a287218dc5bd041a3d7418d86bb09da25a46e0863f1c1a17a43cd8e110ed61e9c72e820107aa27d41148411177e178401285e71cde06e235dc5bd1eba0c6c10689691b821aec609c79b004a39744fa8bbe92d300b451446b38d661c0a35dc5bd0c7e38342f48e110f92080c10082c1045219e40de868b0512189229fc01507ce0d8218dc20d1b86379c0168e0d0bd21e6c708876b0f9239746fd89f509362f4c1d48384834b25a41b84125824a) (ReplayFast.packedGroup 6 0x2c8e59f848316952c7e01681f096270b747234b0f9e56061a576c5e90f4e169a3afc20b0ebd2ba674383d0959700a44ac4aaf89da0b0433a4aad83b6285253dcb35163a0e3c5844a799c2217fc7064a61965a2c641c78b4e8cc31954706465b8cb619840194a41866e0ccc196832515b23b3c1c78acc94630cdc199832d064a299452c838f14ad285601281b89197082c465435380520d4a428c38f10a127b67a0837090a321441b849cd939a29040e38a30939b07140e78afc923b066432b83d2923300841b142f385e6088a47bc33b052207940dd47e7805a06f23eec4e109b23ab23dcc01b1dd11e0e3d48e0c8c8729e453d85828c47129c1ba45a195622abc19d453b8d9e1dc228bc7e71ddd0e5e24087b886930844799420f850a09ba0f5c49b024b120423d4005800a0d0c05585bd024a06562c8858c824b065400281251c1a38441028acb058217a43e485850e9e38343d4876b0b7a07ac1f583d309da19e433b868b0cf6172c23f847d093612043118599069107ae05585bd058217a43e4839703d609c413782ad0a021a9c34b85170c7e358c5898e9d067504960928195159504960ca80050b7a02ac10783eb1c1a38443b5820507a60b04276867703d60492229c405014d08f634b829c841f00141cb80ab0b7a06546b08e9d1c1a3844102820f047a1a5c29d85e508a63bc2107cb11161e0b040f5820f04dd065600280ab0b4200740ca4125824a11f2312c41106e90656706876b0b0a1d3c3878195046238343b58e110f523c941cb87828a2f1a2c311862509360a2423f866f04e10656706876b1c221ea479285850e9e08a41cb85bd068602ac28b80190026190c0dc81950b19190e60c8ebd16c1145e2f487c90b0a1d3c706876b045216f428b83eb1ed60f4c20884ed0bca11fc23e868b0936120471e8623069218fc1c4838f070635ba28bc0ab068600340f583971c1a1dac70887a91e4a17a43e487a7045216f428b86431d3a06e447b81d91d9218fc52b8067191d190e60c806718ed145e706876b1c221ea479285e90f9216143ad8229072e16f405584a50c86145c7844783883212945f44643894a3e9461245a1800a1684055801d072e08c47068e110ed61ea479285850e9e190c387c3eb1399190e1a18c291c3e32322d0c005015616f41cb82290b423834708876b0f523c942f487c90686163432181b91c7a064c24d826f08fe13b433783d508221792321cd611ada307c7b5841708223e9c63f45a18bd21f242c2874f1c1a1ea43b585171ac2361c1f58f6b082217942f08f0b07061a2c2f3849b0712172c31186070691145e0dc8e3d03b6145c24d85a10709176e2bb84048a2f17845748382894b0d0c78c441986863c4a1cbc0ab068616f4759420f84fa0cea0c1c2ed04aa0cea002c4a50b7a060c00280ab07961f741cb859108323dec0ee820e883316446af8f6b1c1a16142088e110ed61ea43a782011e4a081c60e8019033a07b45d688e707120e441c18d6a841f380c10782cc872f1f742de8183000a02ac2ed81bf1c1a1614708874f04020e5c0ed84190a2e190c7b58ebd177e3cec20b823f1b29190e2c2874f0a2e1d6c6c98f3b1eee105c11f8c8a8a2f3ca46e044198bd21f243d385850e9e38343b584190a2e369475e8bd2883316143a784191b450e5e2f487c90f4e16143a78e0d0ed635fc6af83eb1ed610441cb83c51ad50e5e2de8f0b1b02126c1cb45db8fba060c00280ab1c1a1614708876b0f521d3c10082051e4a081c16085db0032004c6208b671d7a309a2edc79b0f4617a43e485bd033609cc3218e9d037206ec11f823d05120ab438785010d16176c312863f1b4a32b46e184171ed5176e34585db0c52126c785470f9b462cf459f83eb0676396c1788a148c8735fc6c08d5f0c7e0fac308878b1cb5145e321863f0936145a2d1ca6114be0cea29dc5bd047a3afa0c1c183094b00145654183800a060c0558e0d1c220804103801d0b2201121ccc63f0c210bbe3c182ee872f18fc2d1431b88b23bc2177c19d040e3812107c23d003a067c0ce827d041d08ae1f883eb1831083e1768eff067615dc2c0817b02fe1014051800b0b1907ae14082d283070bbc48c400583060c6c0f58229041e08ac7b485bd0156164470685e91c221dac3d48dff000a0e64252828f072d0e662c885bd000a12bc1cbc399072d0016002858c873306fc55681aa872f16f40ce820713da0fac670422b81560b342c8822b18fa0e5c6af8f6b1c1a16142088e110ed61ea43a78f25183a38b46fd8bac872f02ac1668591045631f47068e110ed61ea47928959183908ae20b8f6b1abe008470685850ed61d6c0d2420f8b7a02ac11482cd0b222c8c58f8d6b046208ac64b8f691b260fac7b58e0d0b0a17a42088e110ed61ea43a78dff0bc20f4c4f68f250bce081c1078c330b960064716851b033a2efc0df88e707320e5c0d5853b1edd0a1e3d2870e83d707ac2c2875b094e17a43e485bd04523d841ba41eb83060c6c7b48229050e3834708876b0f523c942c2874f01560b342de8beb00da2474208895b0bc203642f6817901fa33745fe83eb00320f4c27681ea923b38343b585850e9e2fac03680ab0c2e0f54276895f05aa3c7c0a5827d02d20a72143cf691c1a38443b587a91e4a02ac11482cd0b7a02b4118871515da356c1438c1b1ed6)) (q (ReplayFast.packedGroup 6 0x59c04784ed008e065c19f858d11f21ab4354833706660cb419285bd15c62d5c10689510c12249a0cbc57b0ada040c23e8ef50989059e0ed8013033a065c0cf409d8d4e059c354808f09da02720b3c1670b2e011c1c486ab0d4e15fc2ba8b3b14c22cb419e8395148e00541b183e708161634319849b154a38b20b3c04702ce2d6431f8b5682cf1aa404784ed013f1a9c04ec5bd0ce1023e2cc808b008e023c30c809f013a2d64595838f06aa2c5a04ec09f0b2e16642cf804707121aac353857f0aea18cc24d809d02ce29845968171072a3dbc52387171f720f9c2058aa51526112e011895882cf3e7c0b3417380263e9a0b3c6a70d5618cc04f886c813b1a9c35586330c6a0e2459d8a7b02e2204435686a908ee027459b8609140d039623b84c4813f023c19f80470b1a16f470f409987063c542f1408f8b32022c26a83890b2e1ab4354869d0afe15ec2ba856d066e0ccc19683250132158436e879b0b0a1ddc3d68e450b9617341f384431f72059c1048211011e0fac1f78a5707aa10442a185650dbe027c44a8b05006239f4072864301ce219204fc337066605ca047c597071215841f38fb90d5a1aa45038a7b16120e6c1a38a3913e6009c1c2849b08ee023c5984099808e167c2cc83890b2e02641f385c9013e0d942258eae8a3318dc2c286b71c8a1bf2225c6a90d4e162c38f436596760fac58c40999cb602620b9c383004e3cf204cc047167616641c4857f0aea02642028171166e120435586a70c7e182459c86350c66126c04e8b311cda11d204ec6ad0d521a9c23b867504d225da04cc59f0b320e242cb86ad120a1b747dc877714f62c241cd8a39004e0e1424d808f166238bc79d8b38811f39bc59b4047811e022c02386570caa19f404c809c82e315fc2ba8ee906be006c205409d9cb62cda04cc0470cfa023c1c486ad0d560f9c2e4809d129e02643cf8362813b165c1c4808f07ce011c2e4859f013e02720b3ca1907d6286a04fc6ad06c61e7c7dc88ec813b011c33e8098808f023c04586530712165c35686ab0d521a742ba856d0ac2283c26a80470a2a281c32d855d0a7a1e6c4d287ad0b9617341f384430a323ee404e861702ce2324099809f11bd059e0b982e100f63b6a04fc69d02e20c143c6409d8d5a1aa42b6808b0d56283c2bd8f370c3613144fe4099966e0fac58a40478d521ab4047880b0b1a165c1c48561013215fc2ba8337065a011c0b3809d0446102c4a8809f13b9059e1c48337066622540fd89191e520f9c74d879a808f1aa435586ad141e0e242b6833706660c940b381f9005a0e0c21b85d902da1e24023836512cd059e35686a901160e242b683250062009c1c184370bb205b43c4896711be21941818547089602bc122816686cb237c0578864813f027404f80230832005453d83f11461027e35486ab0d5a283c045857f066e0c9438a80f7048221940d78079132e1874534409d801e389425286d70e29026635486ad1016194c1c486ab0d4e15fc2bd85750ada38bc319858d013226942a2855d0f36281c3d68f6f0b960d944f9834714f6225458283f11cfa28c4712864281331aac35386351c5e0cdc199832d1dea09a40f981f90026068411184a51c4a1a3c38a408f8f7226a42cc85c50cfa170c1d083890d561a9c2bf8575066e0cb42a2865b0caa26ac35f880f12ae06645068223080a027404f8099011e04fc3e8886b1df6239454680af12d526a63dc85990712165c35586a90afe15d448d8fb7040e171c4f0840506ca15fc2ba86a90d562784202876513523ca47ddc6371c1a1adc3b58e978d5a1a9c1e883d30822157474b85e29353194c35586a90d4e0cdc19986330c6a3dbc505855d135209a477a81a103e53ede35586a90ca6165c353857f0aea3edc4f085d1080a1ea41b28e0d0cb63ca45058f6f0c653ede1f383eb1f6e3ee63b283629f6f0e842fa8b14874318dc70686b70ed60e8437ec6ad0d4e080437e83d49f6b10442f14e8b8f461e6a0c7c18f043d1ee62cc86530712165c35586a90afe15d47da8a7b161210141cd8a39004e0e1474589e1068e27dc7b78a0b0cb61b743d787b89f6b3a2c7d785990712165c48d86dd0f5e0d9424087b98c1e2cda3b2c33706661d921b2c33d0f720d927d7c5f5166d3a2e33e8b369bfb1aa43538e8a8df317d46fe416782ce038c35e86f89f57071c0d44e8b8ce219cc27682c11d15246e1c486ab0d5215842ce859912353e9e0ed819c9f4b00840064f779c5e2cfa7bac1af0c691f8e2bf857b0fc53dbe2ba856d08ee14527b0c2891e8309cc1364f3f85aa19ca282c50507a13cee31f8b369e5b18fc59c48c1804e2302794c5f50bf22d42792c6ad0d4e0cdc192824108621772306c6ab0d4e18343194b458be617dc4088b449e13076c44a4eef9e5a0d2a75fc6ad0d4e10a42ee4eb38eb60dc2743c7a10e4137f635586a70bf237f45a847cf8be61f3a737c5f7090611d271ec027070938ee01386b89c5b38945494e1f9c3e2d647178b490bee2d5a70fc5f316ad277e4ef820297d3061c3828be90e051f5e72283d28f130cfc2bf833701ee03e43eb80690f1137ee49486f0812301b40a18091019d36562408d6d8e8e0d325f5cbeb0c512ac607e8ab097d71e9436e4be99c8a38441ea83a18aba080a1b2c57f0aea0cdc19983650742016259ec3d70a29) (ReplayFast.packedGroup 6 0x1ac2e583fd003602943c280c48b97165c2bf857b077e172c1068a408b9700cc35586a90d4e272c2cd8901035e18d43088982817f161c79285970a8e026c2bf857b0aea164c24c83bf017e165c784891a817f00cc35586a90d4e272c4de80bf0b3639947ba89008ac3161c35686a70bbe165c2c485871e4a172c2a1806b0c3206d40d785610fc6003230cc6a90d561ab450780330d4e18d44cb86118c3a18361068ade8b97165c35686a90afe15ec2c983bf138e3c242b045478136161c75f8b250d4e1ab42ee85df045210445a18b451c0a083456a85930b222c3459f8449871e01921e1c2c11c250db6139879686b71ea42e743538116170c019433984522852125c0230831026e2c3809b032f01c428783e281373c44218857f0aea3c441eb847d06b6103c23f83d90b12161c35686ab0d4e0ce42bd856d064a05b41258145013604dc1be84c91dc218d40da8f24831f081436a80ba813301ac1fe83e0812f171c224408d808e165c35686a70afe15ec04c835306da063c00d81970786178c2ee82290b7a02341f38363012e0f1c2a38a93082e0dc43a987570f32384410089d702cd151e35686a70bc60cdc19282410bea151c20b80648a8f0e84103820d1f4e29d2046c6a70d5a17742de85e304520234177856515250bbe20b8ae8811b1a9c35685dd0b7a178c11486ab047e159458082ef0be62d6478d863509360a24712871901190bbe19b8333065a0c9417788670e150f0e0cb818f06a6026402385970afe15b4208843b012e0f9c574409780ce006c19e857f0af6025a0cbc353031e006c1b680990b2e15fc2bd856d07860f9c1b183c70a8e104421d8067032e039c59680a50bea081c1d045478d5a1a9c2ee85bd165a17d42f483a10f4e08344eb8acc87870db404c86ad0d4e0f0c2ee85bd165a17d47dd43c386da026420883d10ed6065c59685f51c19065e35686a7032d063e1b683530132011c35686a70afe15d420585470822172c52c83c307e208442de818f0a09172e574859f8d5a1a9c1f8859f032e29b22a3c6ad0d4e178c2ee82290b7a151c180859f8bea17a41d087a713ae150a2a3c54714da15962fa8e0d1cb638442ae82048a8f0cdc19682230d56151c108893914f208022a3c337065a088c35484d5842224ea1e1c337065a088c3548a59165a08441f8839d8cfa24ea1b6c099008e0db42cb857f0af60e741e387e301320d4c1f383f114ce2ca435486a7078638342f48e110ed638540d28a8d00ce039c05282070742080c37e8aaf16ad0f0e2bf856d0786112c21d43c38d5a1a9c19b83250bc617742de8b570df2112c120439d86a60264023836d07ce0fc41b1801b14cd0db61b68b29073a1044574439d8d5a1a9c2f185dd045216f45ab85450cb60f0a1b6c6ad0d4e38344cd8e110ed6104474b85dd0b7a2d5a1a9c099008e165c355857f0af615d420283bf06a6126c1b68b1507d606644d9861b1e362d421b6c57f0aea10142bd8597077e1aac353817509aa0db42f986331e6d0db635486a71c1a146470884ed04060b042ae867506c90d4e023857f0aea10142bd8597077e02642a3834306a605d41f58b0509aa0e741b644d58d5a1aa426a439d8bea16342de836486db17a428c8e15079a0db20bac6ad0d561aa419b832d136226d44d9839d0c12166c496817512e10d4e1a1857b0afe165c1df86ad0d560cdc1968b29162a0fac4d889b3073a25b42cd892d151a23ec10f822300ce0d4c40045478af615fc2cb83bf0ada151c58a83eb098626ba2a3cb450bd2161470a874f06e62c9455a8b048a370fac1ce44d58b8e17244e3439d8d5a1aa44d885c513690c0e2e38760832f16f46fe818f8452177a0bac18f11f502660ba8b39013217cc59b4099808e026420881751672165c35586a9066e0cb42f486dd0f4e1ebc4ad85bd16762cdc33e863f139618442d387e304e606fc0cf821f15a208344aa41758132104458e80470c1a1ab435586a70eba3a1431a82891dea2bd40e881ac8133011c04c40bf8c32186c44c4099963a023c59d83711c2a3ebc2f44047808e023e2de86a90d4e3cfa023c099011e011c1c485970afe15d45308b2d017e0cf41ca8a47002a0d8c2058b2d16761ab435586a90afe15b42c68e2508761c545498229082e14144f385c513d502661c48047157202fc59d80990822387c4cd40998d5a1a9c04c40bf96760f9c1b28f8f0601027e0168384813b1ab435385bd02ea1772047c0bf013a1664045808f0a7a011c1c485970d3a0cdc199809f143e387c580830303f2291c48d851b032d0c0e59d802706063bf41c1409f89da1aa404f430387ce0dec1b241978c6e3a1426a859f073a1e5438581ab0fea0c0c2e541758d5a1a9c19b8325086e16f412085de82cf0cdc199832d064a083457140bf813a0e240168383067e151c04e802d037202fc1c483830822011c2cb86ad0d4e177c2de8b3b1c3e291c1cd899b16320f9c7dc40bf832e0e242cc809d067e00b40b383830822022c047853d09aa011c35686a90d4e1a7419b8333065a0c9410f85650022017405f80e70bbe16f459d8a1f15c62a4c10689511246224428d8303045a0aac0ba87f50fee1e5448783e9162502fe19b857f017e03da2e5c61d0d1915961c4809d067e00b41c185478bb216322a1c20d042229420cbc3890b32027419f802d070a))) (q (q (ReplayFast.packedGroup 6 0x38604e80870116023459a89091472380c56886ad0d5616cc1c485b5037e08340c387010d8a00f438187a91c2215fc2ba83e70816173c039844d04a6054c3df86ef01c202b44f48714813b022c01686ad0d4e02740dc85df037e16f459d820905162cd4701891515a10a2e35686a7013a177c2de8b3b010e011c104808b005a06e40df879b0f32169c79d828a813b022c19f8087047e163455c85d908822ce42b6832502da2cec542809d166a1aac3548789166e18fc33e886913d602c447144419dea022a145cef51671031e0438ab8813b022c01680870d5a1aac2da8e03035e2b4410689e48117031c045809d167608241148af508822ce41458aa88883031c045809d167608241148af50d561a9c3478634841317f42fc8208818f022c1148af5010e1ab43558b1d011a031a045caf5010e1ab435586a701162c740468b350b6a16cc0df83890bbe178c2de841116760dc43ae875b1d0a06ac1448635167209362fc85848117022c35686a70e79031e59a85b50b6606fc1c481a90e221d6c1b98aa9093612bc78d8b388117023c5428af504620cdc19282410d5a1a9c19987150bc6022c5988e2f018e06b43868e110a823a52063ce2f16720a3c554408b9676021c35686ab0aea15b423185fd0a2a022c3208289116e2ce412683770b662cd4371870a81171ab4354808b12ce195c4b24087818e021c2208b390c8638bc59880fd1551190e04380c708822ce42c386ad0d4e177c11485dd082215fc2b6843b163a3d2c3328af48883021c06386a70d52161c3308673167617e47038087018e1a9c2c386ad0d1a110401685df04520804108820d14ba190c5684441810e031c57a86a70b0e1ab42ef86a90cc219cc59d85f904521102347c2890c811a3606380870d4e1aa42c386610ce62cec2fc86ad0bbe08a42ee857f0ada10ec7a5844115e9198616a8087018e1aac3548337065a2cec33085930b1e3ebc5688b35166e19f4346821f041a3bd479689548d1b021c06385870d5a1a9c2ef822915ea390c3854661810e031c59d85870d5a1a9c2ef82290bba10443558661150a10dc7a58b1d15ea199459c85f90e1616140df875b06e20e242dd8a7a8cc302b4063808716760b042c386ad0d4e177c1148337064a090477a82051672384427b44d5866e0ccc0078f1703f61afa063c4d5018e16244f146558bea0e8218cc2c10aba0c62321c0191e01167e2e289d089ab161c35686a70bbe1774043857f0ada3c54066843a86331aa40cc89d90cb214e2150c5c70631031e2c386a70d5a177420885df045237f406341918d5a1aa415040c7818e06441f88a66832316642c786a70b0e1ab42ee841107e2167c53241758ed61982063c0c7010e15fc2ba840b09aa05d40c844d5865a0cdc11386a90327150c49d4175810e15fc2ba840b0332161c35686a70bbe08a42ee84110d81031e043857f0aea102c2c386ad0d4e177420885930b2216640cc80c702ea2d2c5ab80c50caa266a0bac175018e021c2bf85750816164c2cc80c50cfa06462c386ad0d4e177c11485dd082229b4108850482eb164c2cc85910d4e161c35685dd08222d3c2fa899a818f164c2cc8591010e15fc2ba840b0d5206440638b4b14ca2d3c33e84d4818f064c0c885930b321644043857f0aea102c2bd8643018e076c1e481748b330cdc199832d064a0fc41f58a5682eb15840ba85990b95031e2c386ad0d4e177c2ee85890d1a03340638e788d1b0cdc2c386ad0d4e177c19282408c8706fc2c985870d5a1a9c2ef82290bba104458a83eb07a21da43b38dff1c623af452181db03522bfa312c3eb131d186600788fe8bff17fc30486118f3639740c445cb8d561aa44f085c51271158635686ab0d5227744ed860912e5151e52881cf144111b64ac8a6484132cc47178b38818b1ab435586a913ba241c2cd89e0817f01a40aa80a881370cdc1998027163d021e2c38547010e0cb419b821f0b2616440c8857b013615fc2b68ebf077e204426086eb0cc62ac2043c5871d7e026c40886eb0a8e021c04d85870d5a1a9c2ef8811165617ec11486a91c1a1b7470887770402081410682c1159a19cc2c98b2d160a2ca42ae8e6e810f161c35686a70bbe021c2a3809b0d5a15fc2bd8575102202fc06284a7041a171456f85930b220efc24c8e650efe3d344dd40c5817e15b42bd809b1022130404385470d5a15fc2ba8211041a17142e489d5018a29a456f83fd0b220efc58b84991cca2d341c789b8818b1ab42c385470d4e17ec2f48e150c4a177205fc56d0af6026c2c38811098208a404385470d5a1a9c2ee8431082202fc25384a909462a44100871d1c2239fc05d8209018a022a104c5470d4e170c062819907ae25342368e0c818b0c1475587f50df6059205fc6a70b0e1ab42ee82290a8e1aa44a289490b8624cc1eb86711286195c5ac85fb1c09021e3548087013615ec2b6881109821bac4a340878136161c35686ab0d521a9c2bf857b0aea02fc06285930b222c441df8499164626f42ef820913ee27cc1c58391112a3c940a981db03461f044868989010d03162c386ad0d4e12242c785df0b0e08a42ba857b013612642a386ad0d521a9c19b8333065a0c941068add1d9e17742fb848313e6171c4e983d70ce227c40b3855d1c2502fe2c485870d5a1a9c2b085dd0bbe104479280bf0a86) (ReplayFast.packedGroup 6 0x3341e840578136021c0468051011e2d3c06d8087011a01440478b4f040a015c2a286b481b71aac353871d0d6e37fc0d682890c6a2d3404ec5f90c6d015e0458087011a01440478b4f00a6033474b405180a6027402840538136068c35686a70afe15b419b832500a501461968337043e026c0d18087011a022c35686ab0afe15d419980ad00a2036c2da85b300ae07c401883bd080a18642cc85431242211449b8247089a054c37980e281b70144043808d0d5a1a9c2448fb5010e02340478b4f01160e842a280cd1c8d0146047809b010e0234045822900a2036c5938489169e0e843328f2881b7021c35686ab0b6a39ec0df8acd165a08345f440518136068c19b808f010e0234022808b0d5a1aac35385750ada0ccc20885dd0b16036c28a881100da00340b385b50b6601440f841678ada15ec260832d066e087c2448b3f169e1dfc279894281b708a40478087011a022c06d8489169e033410083a10e46196c3eb40db8136068c02280870d5a1aac19b83330b6a16cc0f880510831015e04386ad0d560cdc19985b50b66015c0f8409d80da011404386ad0d5615fc2bd85b50b6607b41e0833d1f49026e04380db0afe15b404d843b008a027446d80e1867a01b4782409d810e1ab435580db0b6616d42bf856d013610ec022808b0af602740f689810781036e04d8087011a2bf4043808d0afe15b421d808b164e104419b8333065a0c9406683d10ed2385477a8b4d0fd61682066c04501160fac1f8846d1621026e043808d01362bf406680e101b6021c046808b0afe15ec2ba8337065a10141df8b1107d624bc28289ad044608a444a8e570e29036e07080cd008a022c35686a90afe15d419b832d01b6087c4a0893f0b8624bc282840b0452256438a40e1810e0234593808b0d5a1a9c20b85e3047e2a2a06dc33d019a021c0228337065a008406d8fa7140a088a06dc021010e02345938045011615fc2bd8575078e0d8c1f3840b12b22a2c38a841704521412066c087011a011410384890422299400c8fa7133a15fc2bd83c7010e02340458575080a2c4444a851a8137011404580870d5a1aac2bf857b0b6a16cc04d809d03da0f0406684d312b21102066c09b064a0cdc2b1809b011603341f88a530d561ab404385b5013a07b42bf85b30af60f040228958819b026c35586ad010e16d4045809d03da15fc2d9857b07820084353844103a2022c02282010e4639141e9895b0b7a2c04279841915f1027604386ad0d5616cc1c485b5037e0cdc1998ac103e208341de862515d5026e04386ad0d5616d43538e0311b6178c4ad85bd045208fc0d78635013a150c0b3860d00360834022808b159a026c47984a515a902761968337043e022c04e86ad0d52141449f85c312810276045804513ca026e566841714e9012e468890b016220f2022c0450136009c025832d066e087c0008087066602740fc8e92813b026c0158f15010e1ab435380da8137012c022808b010e023404d809d045203344ad85bd040e080438e8dff0d561a9c19b8333065a0c940708afd0b4206b4144828f0c6a2d32070c20704021c746ff80870d5a1aac2da81bf0352038458041b189260d9a04ec09b010e0234022820701161ab4353809d0bbe178c2de80c303621d5c0f98b2d0caa2ca20f9c0870d5a1aac0f985b307120dc20f9c6ab0d4e0cdc199832d064a16843f583751cce2d320d8c337065a011411182070116000400380871c221dac10186fd07a20b042ae83e706ca0d9c051810504dd038632a8afe813b1ab43538fb481371104025c32d066e011410f82070116021c2bf857b005a00940148e03011a2c9c1e38a8b082e1c54114850507ce0fac48c8b10808b00040438045009600b404e809b03390276043804b005a0234022809d0d5a1aac24485b5013706c438a404b808a027404386ad0d561a9c19b8333064a090404d849b01c2012c2da8489011a3c6c14e860d0db60de42f1404b810e1ab43558337066607c402581f281370384022809d010e1ab4355809b011a0a2c79c84888097012c2d9409b866e0c9412086ad0d4e009c04d828b0bc60df4769866281c3011419b83250482000404386ad0d4e0ccc0ce80e1008a110619b83250ac5011604e8001010e00a40158023011a0114145c0870d5a1aac19b83330d861222104c21114d102760438001008a0272070c02703f2036e32485e2813b021c35686ab01b6038404e8a75005a3c54013809b158228b42da823115b2072c47440e1810e1ab43558337066600a40158023011a07c42da8ad881b7021c35686ab0d520cdc19980db005200ac011808d03e216d44e688f111de17fc5a540db810e1ab4355857f0af615b419b8333064a02740168f15004e026c75a816d01f216d44e68889119e20e447480af022629c204ec08b010e1ab435586a7066e0ccc1968325011a1c541148241036206d410085b50b4218d438e8a8b164e2d3470a896e8117021c35686ab011602740468b350b6a038406d81b100521c52070c087013a023459a808b003e236a06dc09d010e022c0468b35121228e47018ad10d5a1aac2d983890b6a06fc10681870e021b1401e88db067a038406d8a5d01ba3c4c54240db810e0274045808d166a242451c8e0315a21ab435585b3071216d40df820d030e1c04362803d01b60cb419b821f1dad)) (q (ReplayFast.packedGroup 6 0x11404589e30601010e02186ad0d5615fc2ba8337065a023c20589db0446172a021c043003e036c0288e2f018e031206dc01900a2021c35686ab008e2d645ab8e1f16320d9431f8b4f0b0a16cc3a789fa812f084472340438086011e06380508087010c0238019011615fc2ba8337065a01a40368223081603dc1808a6d152608444698845011b02c405785048087010c2b6832502da01b4028833f008a3c12021c56d064a05b403680470afe15d420280430ada0c940b6806d00a20cfc022808b0d52005c73c808d0b32064a021c09705c6010a04bc09700850236028833f008a0cdc19680171cf2089a021c6a90d4e010c0468133026a19d2046c56d064a05b40368047011a022c3568337065a007400b801f0b32089c45f85c511590236022857f0aea023420540438032014404386ad0d562d5c70f8607018a38bc5ac863f169e16cc02183891ada2c62062c01901fa2d2204bc56d064a05b40368051067e011419b8333065a025c35c8ec481371fb413d814e812f15b4192816d015a01b4047857f0aea102c292814d0032014419f804501160cdc1968e79029e089c378827b0d7a1fb434086070c12025c04d81090022007c07d859910a6158449280750dd9026e028833f008a041a04bc57f0aea102c04580870d5a24d42cc859f1261023e028833f008a278a046c959080900ce3d387c90b4e3a0c31340198116026c1f58097006615fc2ba80510032010c20286530d5215b419b832d043e023449d820d0c1a38bc28a808f15a9026e04b86ab0d5a021c00c85b5066e16cc02883b3066600cc0f8804301b5025e35586ad010e00642da83370b6601441d98333006607c402180450bf2025c5148ac4811b0064019808b07d619f404386ad0d5616cc1c485b5037e2b74106898e80670064701808d0066025e00c808b0bf2021c35686ab0b66014e1c48f64806717e435586ad010e00642da81bf0b66014402186a90d4e2c54575867d006617a43858dff045206ac2f186210c3a014a046c0191c0615fc2ba80510086101404386ad0d5616cc1d985b50ca6022c354857b0ada023458b8b151c5e19f428a8499161a13cc4ec8a07141627c42e3860b129624ac4bc408d811600642cb80510086021c35686ab0b6616d40df83890afe15d420283eb011a15fc2ba80510032010c20280870d5a1aac2d983b30ca6022c354856d148a290c717867d0a2a28f4047c4f313b102361f588e70e921d2c362876b007e00f448e86ad0d561aa44ee89e10556135c22682530c8e054c49487d480af072c0d4405386ee2802023c051067e0114006401980ae196c2ae80191c1a3844101808f00a6015c2bf857508160144043837b008e0cdc19682230666150c010819d03f2269c19b832d0446021c2a181a101160f342bf8575081615742768051067e011435586a90cae025c134808d037a16342ec89ea812f1ab435480971349023619b832d0446021c2a181a100a20cfc02282691dea06f42c682090bb218740804047866e0cb4111855d09da021c35586a90666066429c8657018a278449d876503f607e40d08ef504d2082430e89868033015c32d808b003216647dd4019808e00640464047866e0ccc02381fb001e0236028833f008a3c62023c05300ae13b4043804700a20cfc02286ad0d5201a40068f1709aa1f7c32b87d3138d015e045865300a201142ba856d00ae1454717808d013617e4706876b07aa10441c181670b323c5c252416780ae194c0288045011615d42b685151c5e023404d85f91c1a1dac1ea84111e163dbc1c183e7010e0d9c0108f170a860e8204dc08b00a20cfc02283f11e6e2814534408d80a238bc0458f291cb5015e04586a90afe15d402b8405011a0f4c0cc817513b1023602b808b01360fac58685fd011a1464160830281b73bd458b409b80a6011404580570b32021c02384a50d5a1aac19b83331e2e003c00c89c5138607ec2cd877c80af014402b809b1c5e3ca406d82c10119036e19b805707ce036c19682230d521d8415089a681b7021c02b83e70136006c0d84057808a0cdc196805703222674111405780a20cfc022857f0aea015a04dc051010e0f9c1bd805301160fc404d848102e20d9c0108f170eca1e7c2a3854311d5026e0458045066e0ccc196832507e2026c4ce85a2811b0234706409b8116014402285fd1cda11d424d8f0b08223942046cea31c22080c2e4866c80a7022c029808d07e2023c532408d80a602340458653008a15d42b683d30ece1eb404d8515169619f400f897b094a299204dc08b011a0f4c3b687a100a2014c06d857f0aea026c18c808f0815036e2fe8f771e51014e046804500a2014c20883830712022c7268b10811b014c208808b079a0232066c00f0949023635686a71696178c114856480a7022c022805307a20f541f583f109e62c445328b3f00361292029c08b0ca615d42b687670eda1eb43d080530a2a2cfc2fe84f301360234045857f0aea101458883eb06310236045808d0cb2023c4bd8a64813719b433e8b4a811f014419f804514090236028833f008a15fc2ba83530332015e502840a80a71dac0288e2f0135014604386ad0d561a9c046808f00a22c9c5a780570452178c20880530ed21dac70a8375093618cc04dc4f71699014e356805704521a9c043808d00a2178c208808b00a6) (q (ReplayFast.packedGroup 6 0x237e25e88d1824a234246dc02707660e12468c3eb1c3a1d2c3b58f2108fd233e24180fd18bd232625e847a8c17062430585a69123122444888c9041a3b0c31b45c98dba18dc39687af0e0e18542e4818a90cf083463d83eb1c3a219c3a586930f52321433e85d0919331ac5048c6c917f03f462c48919122329445bc3eb1e692246241889090cf161c63d820d1c3a1d2c708876b0402219c19b48ad913231aa455c0fd18b922661f5872c912b0e3c6b648918b0a1d3c1a686dd0eee1cb4448836b08ea03f41e68c5891231614396875b06ea12a41f58c5890db1c1c70d486b841a022a434c17d02f60432433c41104521792350c3ff02cd1226244826d04de0b0435087258c6e1adc392486587ce1cb2350c6a118d912261a28463091203f462b8155002e10a408881d110a71f7424c48439d6a3adc41ec4df1d591226035858906d209b4149829901fa317c537876113c6055400b8483020200bc07884890e5920e60848ebb0221209e3d4874a8d4301ac2c3850f0d421bf423f842d0a7212d40cc481181fa314a407c375018a0d3a405c29304d9200607e8c62806717cc0194657860e195a048c00101211fde0168e52833301a40cc4541874615020f9c01703e50e662f983988ccb17cc7314647855e191a150c01f054107de292866483eb07dc19781f48d7f16f435f40bf802e02fa072c54901c90cee2e0833a8acb16442b247f584220802350c3430d411bb627187188d5b01bc3564317862e1bb2321c3170c85182626a8608865b137419645cb861a172a199c3330b4d1fb62c287790e9e1d6c25383751cde03147b147e387360d323efc5310d0d1f5e19f858c8fab196413647d3895e0dca3e8c25504811efe12381528f731e6c3d186148f3f01ac1f140338c7e00ca3cac6930cf11e2611480d48f0712f423f477f88621b5a3bec17902f6051a3b6c32b066a1db23b9c731058d1db6269821e8d6b08a435a466189e6396a2d7cdfb029d16b60d1829c88830a6c136829b0b7a1a4c33086351d620ae42d7876d0ce20b442d68549057213740dd81b7000200b411c84c3020211dc22045af8b7a1a4c14d876d05a219842d681b7047204042bb8f268b5b0a6c34986351d62137432885bd0eda0b44330857b0b5a16bc0f0858d0bba04047798341067e160421d476d853609c2330c2cb0cc20bc413547658daa31423b0c2c904dd1cf60118f128e3f0e3c7b847198572194238bc4e509311c56785854307051c361c284511e150dbe7a1836e8dfb0f8c22783e48df70a0413746f9802a0d82378c52908151bbe1d48e3c8ddb156c34d46eb8a1e11fa371c01b1d311b7e13782ad04e11b6e2e08f5a8743113c113847f074211f236bc5bf07c91b560078e228da300ac06846c3874e163c2db46c1842a061a35fc6930bb9187e241861f1cdd1af62878b208d6b10c406a46ad82fe05e4015842b01a11aae74781868d530e440e2898e8d4f005c051469d944e071454b468f80121632346c67d0bea19d63c185d08ccb0b8c3404663815e2922330c2cb0ce5196e15881ba8cb30ad415681ba8c3b0e6c31f834d0c3a169a06bc2850235035606a800701ad195e16481008cab0ecc01383828c9309b4112c2e504e1088611083290449191e1978327055a088c0cd457380c2016c26d845f02cd132e129844d02a5131e2658569098d0efe19e833f0ae215cc1df46438ab605b2320c5f317d518a63e486288c4b138426c83848c4312e4785421b8432086c080461f8ee60d3230ec74f0f5517c678585e10bc616f418c437f8be20dfc77846198052280a306c5bf08620f8207cc45f01f118260ed8013004a1644166819f02e606ec18782ad0305181e2bf8f0b09b613122ffc4571d9a103a2e5c54d0cde1a6a2e2c3130d35170e2ee85a38bca096e12d8ef08a8715242a145a187da0d2a2cfc3ed14220d3a2cdc6cf0f6516661cd834a8b0711fc23e84d9099115fe01683828adb004c0ed856c8af700a411f81bc8aeb14bc0b3456d833a0bb40cf456583ba067400081ba881b00b47854409881a15cc204456380263c322b0c3910695106620c85a68abb152c2a8847e8a8f143423f454583ce28522a1c4db032515061fd83a502cd14e6188855502d9146e188855902d902ee36880ba86170c2c0b6451984ba0b9c08044f786ee10ea26ac17f02fa009400981db00b5134e00e817b02fa3ae2260c017021512261f380a288db007c085444182f605f408544198eb61eaa1d0c4d906f315440b343658d2618ca1a9c5df0bca38840dc433b8a1a0f8a19bc3eb07a10cce6ff8e1506e6187c0d5432d8c5e38e2072c4d901c90c96173826e8633154c18986310d350c0e181807700f6210a181c8ab00f2209a180c01702110aae2c485b4854304b41dd805c8517143423e427b8a6611f2113c5290a5e11f2104c0a90146097c07c41f38ae2057c0f6c49103ab044408582b71d6907462df806b07fe0f8200cc01911ed060e00c8182836300647af419980323dca0c9c01903a904a600c812883230064772417580323bda0b8c0191e05059e00c85828203006419d40db89da10441f240c78e0e0622062c3e7010f10441f0401980320d04043808f8b7e1632045c6b3031501462408273008f24f41a6404388220dc200cc0430032011c55e40458816006c2024043808e010c00c8051067e) (ReplayFast.packedGroup 6 0x5d41a282830b2a00b42c48017001a01ac2298019052e12b2229c3350aee16040bd817f1122114a256c02d0cb212b200cc02d037609c40f085cb00310cb6016865503ce28540dd832d10cd13061c4849b013d05d6027817500690cee0e381c516f905d60ba833b090211f427684c10d42238a260c47b096612e423e858700d613e4460886d079e05ec26043cf80d60fe40b3841b07c10cee13983cf02ea09cc035833b118222b4214858707c20f9c4ba81c50b922dfa456c5c919010f3e47285c9115905d61398175079d23062c488c091d7113c20248e9884e0fe2473c0a11dd602a2448c2ed043d0216003801709be136c085808500b921b615b881189be3ad2023c39b039e011a3e3c17b02fe02823dcc74d0cfa1ebc30a47558cfa1ee2336c1e5036d128614d81b6809f00d402784a10cda1a843aa476588b610123aac48108fa13b447146fd8316174433dc7a90e0519b6240850f08f9186e33e866c894300d4027861b18d2326c2508a7f04e6161c03583a1193e19f430a886d0f8d186e02780350dfa186c13985c911c9186e01a827318e2161c30d8c730f361e8c471861509da19ec33e867118e91bf6027803504e605d419dcc7100d61e6c71887a3069e18541f3867d067631d2027c035009e1d54350c27302eb08343b1404f806a09cc02781750b9232b20bac0fd04e6172462f404f8b1231b463480fd0eca2dcc1c88d6c806b00d4027817482bf057c054404f868a165424080170222013c136826f052205c40f08f7b004a3ad475b84e9112118862bc84c887f30fe4350449f884e18821e1c39106e505d601a849f02ea0f0a2e5c30706121f9a2aec4b30c4a11ea1e1c49f006a1bf423f8811068a165413787930b960f0c2ae48e38dce31aa45fc3911ec9204623d848d08fe005c3fb81f30b0e140c40846fd917e12342c387930992154c2a885e5078708a41e1826e86f30f9437e8378917f013c23e84df0a921e4c26446718d2619c2066c025019922462f685ba83e7005c248815f022105d600b87f702ea12cc25c84bd068a165401681f28fef05f40bd810883e7383c3fb81f302cd05d6016847b081a1c3423f84910c4a152c0ba816702fa0422434c52f0a5211e2433c3771d01219625983af013d215e11481b6902310740b3455d8b0e17942ef85eb0ab9203e2f584570b751fb629586828abb157421d44ad9ef6040224fc035095a0d142ca80170f2609b4148849f07660ebc75b804f0212057c24c449f805a027c1c18551098a136424f44ad806a20442568c9700d6005c62d85850e9e203c1a684af07221fb2408c035117e3dfc03580fd0f26219463047ed8b121e4c006802517011f3e21483e50e2a0f823c9c29b04d91d56638848318d91a761c8834c89573dfc64b43cf9f0a31b20cbc63d0c2504ae4088c7c81b7149c29783e2806b219c01a406187d60f3a01ac0350fda065c06d84a10eaa1a742558899051e161431b874f1d0a0d340d58389037e0714137826d002e2de41838027053a04ac030469d913231ea256c899194112ae44c8c588943226464a4287851e06ac14387ce832f219c0cb439f8b0e22420e8c48110d106a6259847a832f036c3f68035068a12ac0cb849b03a206a462b828f095a128453e8a810b0a18dc396874f1d0a0d340d58443038a071c1cf885707e61e4a0d4c06b068a161c21483e507c23ab42ca83e7075e16a41d9834f0bc217743a482290a9a37fc0d4819305ae1a720e8c587083a01ac5478c9d085207441f28ead0b2a22461d785a902ce15342ee4197895622442c3872d07ce065a448c06b068a161c44888e3192e10a41f0859507ce19541a78b7b0e92316c0e28dff1c4d238e2c386dd0e5a1ddc1f3847509da1e7a448cc9d195e10a41f283e109da0f9c4ae84748957161c20e806b068a320c53b8c79085207441f283e10b2a0f9c1a7874d18a61ddc448849b09563ab463e83af0a06059a448c4ed190229dc23a8c7d0a0614340b38c850d0612cc3ee867d13dd036e01a886701b519063a78e450e1d127e26f804e883b01ac20e83f907c1036e06d8cb9113232942c2806b101e12bc62f40db9122036c47187550b0a18dc742875b113209b414481ad0452127c2578c58893f161c1ba849f0c81238e473806b0b0e1614396880f07ce126c25783e1083a161c3cf806b07c2152c62d8a6f08f613e447148e7995e2a3c03585870b0a1cb440783e709361e7c1f0847b09f2140c20e88e3891a059a06dc0db117d1d5644c8ca681b7161c03588cf094e1d541f3834f0e921d3470a877706ea036c23a475580d61e7c1f084ed08221d5423a48cf81fa3182448cc83113231ec03585870b0a1cb43ad83e707c210443f58c5290cb129c44847ed806a31c43f68867115a31a42c3806b085221941f047ed86d231cc3f68c6d0c3612040928017021e11f426f85490991186e456806b0c3622421d0c50d06760e841f2461b8936151c23f8c7509da19f436e87af0f42183c30d866891231614407c5870eb61d3c40747ed8b0e120c456806b0fd912262938166806b224424483450b2a238c01a886789021e5a01ac8cf11ca219c44c8c951942083425e88db16f2071427880350e0a0e243a783851d5a0d3c003800108420f9c104847b08fe12340ba48cf919e22fa472c899194922fe44c88be91c731ac6348f8518da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ec03a807700e20514289868d157500d60e880dd144e037c05682730ade0cc40bf832b0b020cd4191817d154e101c4428493154610ec01a8417024601d403b83d10ece3974269818b152d048e5558aa7142e15bc0bc816f02f615dc0be88a510ee230c25184cf02461b8437286f70f220594277830505f6231446388b90cde1452203caa703a2120406e8a27002202b403982730ade05fc0bc817b0b0215dc0be8aa1080e0fb44fd89ed12ea01d40df88a300b602c4013843b117927ee2698a9691c705e40bd8a0e83a3283455081d113f60fd452541d191c629bc0e88a0d154227ec52587f7069e004400e874b144e2a5c365820b1425238e5068a1b154205fc0bc87f70006000400880d1144e104447183ed08622a9a471c8e30da22a8a50dc9fb149528460bc817b142128663b68ede942301b40a14a0f8a1e01c40a24a0d803e1fda4fdc0170fed1e26208878893d727ac51349f189a62b4a4f3c1c5031125de0008ee880870e2402147138e2606b2490c17902f627ea42ec85d13ce2bea46ac20b12ed22ce106867490bb07140e58ad6905b27c474a48238416022a152c82d109201ec42e40af82fe05e40bd8823054a02bc4908075116502be05780b311a91da63b487711bfe24b635b88bb870e3d2474a48598eda1f1a181c17f02f60c0c45d885900ea24b2505c76d014d11b60bd817d092611b2503c4ed028928161d3891e940701c40a148b58be63832423c3f1107f0844346482382fe05e442388b5104601ec41980b5107d208e0bf817902f6208c05a881e916b05e40bd8079016201dc4504847905601dc45a482b82fe05ec423807b105528062b7817902f615dc005834313fb14540a249fb80da05120dbc1dd036d0aa61f382a893ef0b54288877c93e73b644f8ce01070d22d60bc817b116a02bc45246d182fe05e421b86d093df15bc2bb82d50a29276e38287031c8a38444ed83d48d5708c435549ed82f605f43fb810b04e6120479749eb81fa28ea2edc5810bb527a613986fc93cf073c0e58abe93c303f452f49dd81fa2a1a3bdc3410ef5276e10184ed05821df24ecc495092e059a3bdc0230ef509f613e826c93af154426249d589c63b724e9c38f1e89089614d82250f252746342868909f63e320d9c0010366066a0ddc1bb04ae06f24e6c02d047206e413285f0935f0adc136471989be139423d44dd8c6a26bc26e87188237077408d49cb84c603ea4c9c591132527261a08f508d73008c03686b8938f157c66647738ee61f924e2c307053914de01186b8833b164c0ce44618a6e1a22133c46104cd0bce12e82f29387097c131819a937b09a423f847d020a051c0a4806d0a71204623b813b021a0ac440849bb85623ad20afc06b0f8e059c1fc815e93730a4c13f826c936b09b413782af02e125064a0820093671b1c3a7803f069a0484240810e936307147484379847207840db40db81b60de2405c27d101526be14d863a8f8709c43e1826e8623050c188827084cf099c07b436588663b2a061c0a308aa030c10442b386ca3abc75882b30b1e19421bcc4d906f119c62de8670935b149c26c854902cd26864d08ee893570fb41e949a982aa028a4d3c4f30cd126960aa814493430d9c2a1847c8aeb3ba41b184d90ae9267e0aa88e6879f01a41e7408589b202120b9c02502e50e862e083a0929700a44a54885802a221247cc07111f110762df841c9333003c073802300bd23a61a0802b0ef50f3e1e7850911d120f6273883c932f0e24756498f875e064a4c4c15502850f3e47484ff079d261e19f8e3e930700b44a5861906ff09941bf49818e821f8a4bcc40f07bd25de0e38b0e92e710a4785497188220f724b7c33f1c7525b627686d692d70d044cc48f98b8223e24b3c6270712259631e85b892bb07740dd495b88be0f224abc9490bf634424aac3f5069519ee33d818692a316fc6bc494f8f5a17320b9c4d502e515b61f383de83b737642fc8dd682e715b455681db02e606ec0cf8255061e1964080494d886e19524a5c437047e17c42bd47cf8b7e1f3a4a4cd030bf234124a3cd370b2237224a2c7690452382a470c38911c1250e2b5840492833a7c2e746f58dea23da49fc20d04011e067cb83368deb0fac49c44358dea1e02211c4350846059a49ec70512731d3c7228b64926f10cc7854935841a2682499c35b069d00162fd80049263039c051432d865a236a474c3e511d20f8a495c3e507ae0f822bfc63d0d1618ca1ebc3d70afe150c20649278566194244ec417113a1ed2492c56902d9248e66585911a0d24760218e569237084410149199a92164c6d2490f9c56020a486c3f5042a020a485cbf70b262fea484c1c70d811aae0e386ab1f5523ee47d879a8e571cac30d490784c23bc2477c8ef1a9d2416105899f0d81074e35281d313121f02480c3f5078923fe0fc819a91f738c41e248f98a260f92471c39111c523de10689c8810f0f9c043837091e30e3c3ae875106e203141e248ef8b2636aa476c0e7014123962c385c291c727b42b048ad871e2e820fdc1b9037a0abc0fd460b839e182a433c39106e119ee33d85ce88a737e4229834a86b70d6c3a546a18452395a2d1c5870d26168c35f45c989520dd22e3c1bf0c3112b614d89e488a7171c2d24175852206f2027c0f3080900d60808ef30afa130a00cc035009e) (ReplayFast.packedGroup 6 0x9040fc819d0cde101c195c1150069027e01a811502fa00e40bf888509360cf42be86d106561db41c084cf06ae00b404f84d30bb23c1c1ac858c89a700b40be803902fe221419e83351f4a07ea1abc76d066a0c8c1208356899f00e40bf817b0b0215dc2c783a71ece000476f840b06c50d5e0be803902fe2214198817b066a07e41ab8edf033a19bc203c871102e2224445887b00ea198a1abc03902f205ec0008385028a050c1ab847b13dd0e063b6817d007205fc442849b066a0c8c2068241080e11ec3578ea1099e00041ab8380899f00e4198817f02f205ec19a817d03f206743378871102e222439c85da880f05e40bd814313de0512195c6d1093600e42c08335064610a42df8ead081a0e9c1208f98843b047c01a41d187aa296a0ccc0350332074407e86f683a3066403888e3007205ec0bf815102fa221435686a7080e27ac26780dd007200d40bf817902f60cac19a817d1e3a074418289f1003e0424269820b04d2087442081171065101e01c817b02fe054420344cf91c61ab435380dd02f605f40bf803902a2133c1088818833306640bc817b0d6a01b478e46b5833227dc35a830516411ad601c817f02fa22143b68039006a05fc0bc817b02fa007c76f8305150e297c51d80dd13e2082c40c81131065066601c846d03311abe01c801b00d21f1a2edc075149106660be803902fe15bc2be85db098622142bb851502f2160449081990eda1a9c1828a5f147627c406e820b10951a9e4ee80348bb715bc2bb851502fa226c01a817911ba045c4c8877d04d2176a34ec0150ef519be42e8a3f1456071c51745c9900a172230dc5f50c35176e506803882bf11b401cc5db00721db42be856f0b0215dc0af840e8c1b004c4c9415f802e057a2edc5db00710f0603d8818824705fc0bd817d07a221cc03c8812807300e41e0803513ee048a1e0c3c100721db44fb817f02f6029c26ac9e100690f0601a876d01be0fd408983d081bf0f0406f43d182f605f443a817f02fa223c03a881a878305fc0bc817b0782228c03a8834878305fc0bc817b00f601e440f430581fa00d2181c06f0c190b36441881500ee21ba01cc17f02f600e41668a0b14a90b3601c876d006a05fc0be84d31586082c06f81130d6a2062091c0fd1615037e0bf817902f6234c45080771065023601a817f02f605f405886a7022619bc40c403981be05fc0bc8123060a1db45008039011a2a0c03682cd1e26033c11482050e3639740088a3709a62b3c10584f1047e2bc2166c57d0b0200ac0118b1b07821a7451b408d8eda0fb41668303011a063a181c17f02f21044181892101aa13b41148e8913550c0e10586e0859b00d40bc817d111e044c469418f82fe05ec42d892f00ea22f2046c411012d00e6182876d0246037c2b78581015a00e41148231015e10ec046876d0afa1604578802d037206fc0c78acf09aa0b3451b8b3307920e6c181418f84161acc36040398eda01cc0bf817b02fa081405c87230e3610443a78e5d011a134c567820b07a21b0413987f7021a00442408a37069a037401c8818811b05e40bd83ed011902e601a817b02fa08140c7871d022639fc05c86b500f21aba35ac17b02fa21cc03b888e860b048c03980df006a0cd4191817d06820c1435a82050e3a39fc37284110d7a063c05c84cf0226037407e88e300e227c451d820b02ca090444646e58b7e01c41f046b584520c1409186e500e600d407e84cf015e1ad2372c341024601cc01a857d0b0210a435e8231099e1b9407e86f711c601c40b283c10d3a28ea37bc8e316411b9601a80fd11c62bda35ec305006a03f435ac8e3150d1a761c88302899f0cac19a84ce8cdf01ec40943058246037c0bf81790d6a0c12267c4d304390c1618286ad006a03f435e8920860b081438d8e5d0e461d3c01a817b02fa03f447189f10416062c13987f7021a0044240869d1475048e06f833102fe05ec19583350646048c35b876d014e134c101820d1d8d048e1828123080f00d407e88e314bd0c163b8817f02f61db40538a6b14b6390452d87510ee213cc3878a5e81bf0c14034840701be134c52740df858207444718a11080e133c3b6866f07da037c370c4d314e5037e0bc817b011b1a9c06f86a7006a05ec0be8113011a1abe03a88748d4f00d40bf817902fa20d4089881a8cdf134c56744cf89a62b0a203c2c10efa13b40e8830500d2238c508826f080e2954583820b099e0fc41e944cf84e6128e3578766880f238c034800304e613b40bd817d080e296c08584811c6d101e47184ed0416062c3828e4513562a0c105818b0e0a1d3c001856f00d205ec2c0817d0216120423b834d07121d141e8c32b066a0604105821d031602bc381822915b50c16160817902f6050a17dce731db107463be856f02f205ec2bb8a030a2905960088784824705fc0bd806b0d4d00d655980351496005c0348858816b0b04045403593f600d453781d104e602d206fc8a300ea234a05ac06d01bd00d603981d104e605fc0bc832b066a00d409184d3152e0874105818b10661c0c05a8ada8247134c0e88273152e037c038820b154e276c0c540df82f205ec0a182c1104500d60bd817d01ba289c008810b01be00d41a080dd144e0044056807302f60cac19a832300e21e1454e84d3152e0874120820b046222a206fc03502f2)) (q (ReplayFast.packedGroup 6 0x1c2ae83d909f20e8c05c479188a2117c068419d8b1e0e141c181f90b1e06723bfc38513ae0e0a3bec3430d711db606183e085c310cc1704121804e1bbc09083828e73105c21146fb850a083c006826d0b12048a174c26f04da0b04144882c84331ce413e828504de09b441c830705d205c437d819b0372086477f47458bea161239cc2850f251cae14d86388e2b019c54c46fb853a075c05746eb8dee37bc2fc8dec8dc309f418a86e1047202bc17282e70dd606bc00e819a8def17f42fd8df68de71bcc6d985fd1b491bce2fa85f71b511bae13e86e104720b9413646e1862a09f411c86d18df602ba13ec29104f9079e2bc8ed4817b079c05e43d9800e000c1b083d907051afe00086bd897a0252127c24f0d011ad62a5844f017106762a8819c86f7163c00a88db02ee0dec32a84d90a5e15440fc80b88d5f01ac0bd4123860e06840cf82af024514162c98172817b2854012833d077a005409e805f08b61e1405e80890a091ab62f980aa8d4f17cc2c246a387ea08442e846918bea1caa090c551024119be23e847b09f212d405c46638aaa1baa330c3f50ac10c7e12b81f1063e090232bc5f30c7e2bb2317c20b0401184e34985bd0d7e170c2f7831a818f073c0634121803e0d8c774844f033100ee090803a8c1f0fd439645e59e5606222edc3f5042a1bf2185c145061605222ecc069002e055447e8987061605122e5c01702aa1e5c06684068b03178427485dc824b04942c2457f882e22c2092c75b0e9e0dcc24d812506990f1624d83c485df0fac177457d87ea085477740c58eb61d3c1b880c50695021e2f488fb1c2a021a061c001018500f63628e15072a00f41b840db8a1e036c23f40eb81d6028a2bbc4fd1f2515d674586128ae7124c4644095812a11fa1e2c38f113e0f122b7c585072a3e1a06dc5870a1e01c406d454389be042a01ec0b30079030e0aa80c28a8311fc06dc0db08f9148e1f8868c84b309bc36f811681f3096407c431384ca0abc05742d185a219e418982708a33009c1d483828a0b096407b44e9862a1a6a24fc3dd07be161c001836680f710a42df8079091e122c03d80b9000e127a15ec58f140a39ac3618001057a38cc7b344d78422062c38287031c8a38443d483d107a51356183812281c7132c37980e289a713441a387ee87730ee448f42bf857e13a475a404980923ada267c52f08ae02e2244c62b1c65038e22680e288db08341088c0c88ab113c776443f897611fa172c2e5061202ba21dc5fd0cc1108e2fe84f31ca1101e436810a87f300b47078865017212e449b43e5891602e21ebc5871d4d0f46108897b079f197c10143c18002001c1f080bb07c50e862fd880517e10e7e0d68e0104010e0622a89ca86b3154c2ee4357973622b45cc433599ba33bc1cd8b88866315442a985e4865708342824323875602e2182c4e11f290b8621080b884a709842f040e384a6038a166c01f092600d2153c5111e3e26f44af42a5881a1c342a580b8843b153c2aa847e83c7077c0f180ae843716f43ca41f9889e07461da83628227163c1b18401022500d601a847a836309c413685cb05ca02ba01ac0351341067601a8574833300d44ec40db806a036a0c9c0351359064601a898e831f00d41e74183806a0f5a0bfc035125505f601a842282f700d41d04179806a0fe20b7c035073d059e01a87ce82c700d438a4161806a086a0afc0350cad050601a8572825300d42a14123806a146208cc0350a81045e01a8182822700d40d84101806a064a06fc035025102ee01a8190817300d40b340af806a040204fc50104dd025601a8f0b0a961c3423d855d0911023633e85f50dba1ebc3d0860f0afe19a203dc03500f20f841f28351135a3ab203bc03500f21ccc750800700ed01e61d183f707c2001c1c14077935a0f9203acf1f05aa0a247c08678807301bc3bf403582f605fc01c80350036286201ac03500e215dc03a8581081500d603b807507ce00e401a817902f605f407e8f1d00f227c45a3801f0212085413986fd0cfa2d0203cc0750b0215dc471840a80ef01dc01a40758072027c03a846d0d4d01de0af89e080eb00e423684d500ea027c2be856f02fe05e40bd807911c6130c03d808d0656235c4538077106d02360bf817902f605f4166407b82fe05f403d821d103a05ec0be887900ee225a03dc113006901e601a857d0ade05fc0b7817b0b020cd4191876d0876037c03c80af02c605840588241011a045c05c84c90c2e01ec4228821108210fc291862f0c62213404a86a309ae262c348407b8c2e02e406f8035011a045c0bf816f02f601ec414885505c206bc31786311076217c43182a704921a8c768407b82fe05ec03d829b104902e601a80df011a04640bf817b054901d601a80fd007201d42368a5e80eb02ec01c846d00e902360bf817d07a20f04091407586d201d4276876d01be05e40bd8147058205f404680b9045208c457b87e7028a000c3f840bb813e0c140af8a86813f05e40bd806d028a0c0c508815f13dd01e60bd818f105601e403b88ae80eb066401c803500ea03f42368b2080eb00d408a849b033a1034208809f00e21db4036806902fe05e40bd817d043a21bc443881510fa050403a8881149207440fe80ba833b027c3b680390936001c7b3806d00d2000c0be817f110a0cc40bd83350646) (ReplayFast.packedGroup 6 0x1ec00386d707c2140c27c8119017212cc756407b80f60f640b344db875e10a42df866f07c20f74003806b0a0613e41c1897309b612f44dd845d0b0119be1d784290b7e1a6c4b98ead000e115c36b85030322133c33781838306170a34dc3af085216fc25e84b909661a6c1c180070dae21ec372c4590b011a6e25c8129099e11f20b1c42902c60c6e03886d682c71b941d784290b7e14a4284816300f201dc08c80b90b863ab425b818389d21a6c2f083210635058e21486e502c6009c0c184ed075e216c6458da91abe1c8416087f304de09cc14289ae8e433a5439087a10c363692372c4290dc926f60e789de937702e4207854907b9243e487834a936f3a343fa49b38be63eca421c1c50a3916960e585a4856f0adc42149af9abe2ecc4d88d2692ef08441068c0a8e67000c0008166875f10a447c4359875e02e2129c4290b7e0d642a68973000e1b5a03bc429074e163c03b89770e65088e2df8f5c83b33bfc129822280ef16fc21480768103020407185ce83af075c0ec80ae9347082c38389a2935b0e9c34044c18cae13043ca49a7841a0fac37e89a104e63b0c3d949a187d617424cfccf1090633b24cac34f1e5e1d2c1398e111f51264e0c58f2f0e0a12047228f2108f9196600386589323083460a498f894e1ed24c5c5f30bf636924c4c5f30dd501861f58e4900c125e60e386d8830b08340c249758bea17e46254953955a0a142b1895304dd086600e82188c3b03f460842a5805a0a920f1c8d703c5182e3cc8e5d0736073c305861c92db1e6c358c6371cba3a14358493d839e187249bc50309f20f9423d492f84621c2a466c8cd16d510660e7839508322daa08ac02510e100fe08a803e925730cc07e8bfc924317d43cd473d80221cf2479c289161d238e2fa871e863b0c7419482cb0b7a0bc246ec21b0ce20b2c4e848d785061d82469c0db011d23262fc889a918f105c479417b80e205ea462c49b09da227239ec5890e79230e13889bd04dd22f61c8880c8c5f08a431748b984161eea458c3ed127a1b02457c00f055122b60a688389153005c4cf48a78ea21c3a452c01b08020d82172c4df10f50ad615a82e4822f0adc08b464d808226ea06cc06d01b1145e15782b504d907962c381e50c9a18e428b85b90987136c26148a3882225b2450c1e31429227e15889ae8187030c4f1489b9cd20e1a44bc06913110aa61a08f468143028405182070551223e036806917cd22364dc80ae8fab395406a80010266028a2d1c5871eb506ee2c785a30af20aca0d8c02d03761f540d842d385a609b414880ae85e309c433b826f05e20ab4057442f885e02e232dc3fd06050aee15d865a88c3100c1b042f585ea1182203c4070221222e27c80b89113072c1cd89b28c633ab431885dc910f12dc7564883805a21c2199c39503961e9c1994845838a179227bc55109ed0a96293862505491f1e3e3826e89ab00742c88285041e035c13684d5034120d60e7818885670cf415947958be626523c6c4290f2904b62bc812c818701a406144dd8536137204dc2e301351bee00e86fa82430ea409042a5805a0a92188c2cf06211bde2fe89a68c6b1e3431a4427802e109a35ac5f70ded141600a850488ab14a422a41f98b1e07e2047c341011d0d962de836482e7004c0b944d5855e1352340c437108918d629486b4899f1384267416f875605ba28bc6390aa618d2277c33d1e09090e1f5820d1c6a3874277874b0ea238443d48707040608042e8818703160be412182dd0d020a8c28b4193906a064a42ec21509e1150e106885c81eb13642a1405d81ea017243ec4db08be02e21acc55106b10506068843910f903de25b80b881eb02e426f80f701ea098c0a04881886223e204dc1f70a4a026a43ec42501710c26184811690f714a42a480b889a333cc67d841718c1093e28f84d1049d21e628e8bb5038e2ea243bc4bd1d5921d67c3824c90e71dc435b87671cba3d5a438c7930cb30a6c32c486f89fa124423c486382ae0b240a14407880e11ea42fc00f130d21761088be490b701bc0158166810f0e3c043459d815e05840f4819a8887110c1a18cd70bee3362221c34319ae0cf4668833f19a60d0466a8a9b153e16143ad874f0b3a11a424184671ca2396c1b984150885167619e8cd10682387466a41d38b3a074a42cc87f07e2215606e87670d922c0a426c3951d660932422c02b070520ee2b585bf10751ac60d58f610311192e11886b11db116ce01681b8884f055476f42bd8a1e01c41ef8427083611f423f830b09b214cc05c42a1874e163c2d9864b09c60af20cec3a7033904b601283bb054204b407b81df1df1210610a8a328f1b15a42b88b3c8d3f1a7c3c6483b885a170a28ecb991a52072c68944d38fa61d6c1264443888614742694837841a303a41ac56b0af2130a419c5c107b9044e00d811290570fdc05c47cf8f9e083a414c1c70bc907c62dc826503e120962fe879a904709b432cc65904e1208606d82cc903f01c4281856b0ace25e203cc41b00f120761c787d28cb306ec0de865905c9206e2c782cc90330a0c16948178b220074091430182aa0c0240ac3f5042a26dc1a7481380de05ea3fbc47f08fa1fc625c87ef891e02e2332c5f31d1619923f3c01f0b261f3e14287c7824609b23cac5bf12e6001c75684cf07c10f6623d84b908fa))) (q (q (ReplayFast.packedGroup 6 0x269e10586aa8b4f0e241f38f9a807f00fc2d349818f3639744fa46c784160fb44ca42b98c9e38e415c826c807f1b1c3ad8395039e00fc5b5497389da3a924b8c229144a28524b2c5d30fad255e24d88cd919a37e24a5c58f1d5d24b601482371ef1094e01686811296094c30c4927903202ba41ac6b7056d169e0e787050f56169c41a491388221e02479c09d0e0e1adc7ab48a789022262445c39109a51bd601686f4863b0c74057488781720eac0be487984062176743861a8a9b153420d46b1924217d435846c58bea1b1242dc5f50d31214e17e87b486d716143a78779101a39441b58e6e90871654757483d890617dc44c483b841a08c4415c93f1ce213c2407c4110d16178a1fdc3a9004e1f721acc4c509261bbc01383fb0aba12e443d83588fef06fc4b243cf8b0a39141e783d285431b0c01b82a11f4102d614480b48fe708343f7c8f301691f9e1ca8656879f08341e786748fc7129c1268779074211d41a3843a8fbb1f741c147df87da24e23eec41108451f6e1f5897c8fa308344d386e70cbe3cca3e7c5f914111e361f689fe8f0b0fac1068873132a0e5c1e9417d805605f41c240b584da09c413980b48e8309b413882730e670b0443547218bf602aa386c1c50db11bfe25383c28dcb005c4c346158d1a19f41f38f6d0c291b8e3f3820e8d8b071431b86d90e0e0a247a088348d371bfc42e4699838a17a43cd8dff1cba06ac7b089e68cdf00743e7456584da271413741b7836e0c242b2463b89023d12319c593059918c670a8b6a8c0326043e6405784621f8c3a080568b4f18042d3417d82fa0e0a315c4a70f2913a61ca84e90bd1169623f847d093616921d6c02701720b841d6838285df0e3c17743bb882205321d7c3bb075d17be7b087948b4b12044e941e1815e078414e45759cba2482068c16b01a105f6259817c885f120c2ba441b8c66249c31d43dd927e39c44fa43a387ba3ec203cc3a3083601e41ef842e8a3b2eb45e881c7173d136e18785e285d70bac3ef40a9803602a2217c58706c5107e20f842e898b007c24986bb06c20ea400f84c5092612e41b083a306ee1fdc05c852d02210f7e0008382857b01c428782bd07bd0e961d280270c4a1be2262c48b074a0d84000855c87cb14bc1f240fb802a092a049c26308b6024c02680fa893f00543c243dd80023d9a1ecc4d90fdd0dfe25984b906fe127c1ee858707b1127e259841b0fe2136a1ecc4b909660dfc1ec83a3098a244a1ecc4b909660dfc3f883d9093d0f7603c83d907b913e6108820d18210af621582bc897f124c25f44c580020d8a25fc01507520fec1b0822700b1123e05c84bf091e163c1e3448f8036123c23044bf891e1b8a12dcef104b609942d944b7841a192a21ac5ef0bc110a610689bc87f70e8c01386f9089e244a07bc4bf01ed0ebe1db80b886ff0fec415435b89da25c21accf8b01710c6e21a814e856f1dc445342a588f60a9423f41918e1a0d641c2418f8f0612f4152847a82ff3a14496416790f2147442181cf1ac100ee399803b085216fc0c787dd107a191208cc4630bfa255a01dc42900760c6a080c5fd00ff03f4674403b8076118c21485bf10b601c428484ff02ce05fc1f0807f020206442078ead0af2116426285e10bba1a64315824104ae203a080c03b00fe216c0138101075e118c37980fd18aa33441188cd10e1633445c381cb19c501fe21485bf00f201dc08c80b91d5a12dc03f41018076118c214834500e21b5c27f88530b7e10a403883e102ce009c36b850909fe1ccc1a28111027604042bc840e820300ec23184290b7e040405c8ead08b2131431882708223044415b810a807710a401d831a84a716c41bf419587ea26da01dc071007501ee608807b04220c520b1c3f5062901ee1fa8c10807701ec0b1803b08521f742df83e10a520d1424c416f8276042201dc4290b7e0f84294807b068a0d0401d819506b6094c22c840f09f205bc2c644f98b7e094c21483e108b21ccc75682e50c890d6e21485bf07c214a40b3802702fe0d1442d850906b606442078ead08b217842ee831f0c56203a0cac03b0b7e0d040ca435b885216fc284818f0322221a18ac35b069500ee21485bf02fe058c42d803b1afe32ac18a872309f1140e2a6883a89f308c449f8e951a8e0d76160820e862b01ec0b18167004e2f4442d8cab0b7e10a41f083e70d9a1d3c1a583891d5a152403f84b702f2298a03fc3af085216fc1298459030500ee2df842902c605fc0b3802709da0ebc42d803b17ae2dec5d6823100fe37fc2f480f98bea2f4a03fc1ad05122f4c3ed8690807701ec2df842902c605fc0b3802707c20f9c29483450e66216c1cd85990e921b146ff87a7029a0d7427c85e10bba094c18a80f9183a01fc06e803a81f3216c28485bf085205fc0b3802707c205e425b8ead01f21f4421344f9842e11644838427081d13a66ff87a7029b015c4e785a480ff16643a586cb01ba01fc0a6810a84a70ebc21485bf0bc2177412984e889b70f6423e41a98cfa1a8a0b1c1a908521f740b180070dae140c23b878c83530ebc21485bf035215ac26d838310ee001c37283e089b715ac1d784290b7e11742f085dd08f612f427441a9835211f21ecc503111506a628184f9035202e20b1c4290b7e0e0c4b984b908ee133c1ee407b885216fc0b184db00f2) (ReplayFast.packedGroup 6 0xd6646f811086470c8c23d42b98222064625e85d6822304440258191057231cc6388c7518a231bc04e828f1d0a1e543e6849b070a2dca15cc1110096064415c8cb9197a190465a42b98222012c0c882b906fa17a434c8dff07560d645b843ab8096389c1ac833a86fb17cc21042b98222012c0c88785191e315464685f3051e25e20c8c11106fa06446388c750756319a0c8c19106fa04443c28c908323044419f837d00961e146478c550be619cc14786d916ee06fc01383b3002206444f182b904cd0446088804b0bb2174c32a85d30bd6177a2e9c5d3135e3b8c106871b1cba13c41ac8bda8bb3012c2f785d90cab35546ac85f18bea17022ecc04b0bde17622efc5df1aad17662ec828f0be217cc44d45f19192355a2f7c04b022217bc2f84641838e1ac22f8c9af0f0a36b22f7c1110096174e2e985eb8be617022e9c5d30bbf05fc04e45d3935e37d2088c04b06fa04442e985d9999633041d58cce8ba70df42e98d2b136634b22e9c17f056d0eae320874486fb0a840d78f5d074e00042e9838284f70b8405c83ab04f5044602581110f0a339467385f313750dde2f983768223012c2eb878511f20f2c6d88db50cfa235c0728685185a0884204820d07e224ea072c4b9002e12942ec8155004e0df407281108baf11fc23d852706471234170832289ef18f44c641918ae215a42598190835f0a8450281af0bd613da28ec8690a3906be15085eb035d16d633e89a08a3b101422b844f1d5911e612e81b8884317e465d441b815e08e4450404b8006012a1bbc5f91a1d07d614882971d3a057c3684003805a208c1488297054a12e425988d7015e273411c84211142000a025c2a7009505be23d85b5091a0b82025c51d06ee175c3c18507097a11ec29386bd004e001c35f89b90ae6123475a8cd118ee2ea420d82e108f2190c43b845712b60f5c60c80dd0096083c142816e809707d40b3804b023e20c22ebc8df06ed175635e80270d7e0cfc06183d710ed0dde2d885d506ee175c276847d08fe3a94240849b1aca358c2f786648baf17541bb85d70cde083c2c982c11ace1a446b145d78a3a175c25984b90bbe11f427e83ad1cb61e6c1f38e5d098a344c4fa8ba88bbf12e425980e50922124c2ec83ad1a2630640b388ca8baf11ec4378385092612340b38d651ac60b844cb86568bab16c450445b588f6238475645b18b56362c2fc8d8c8b5717d42f98d8e8b5334842fc8d1e8b0309cc3e344c19ace17e46b243778a3a0ddc3718d60876300b40de81b9051206fc2604385804e21bc785838507620b82299c87f07e21fd40598b028a3b13542cb82a706ed10be2fd87e285e3019c3ea42af830214720f0c2af03c10b462fb842e852b0b4417841e5852a0792128c0691151074e12881d289af0fc426b44f789161fc2169cec905a5114608c894887cb185c4c4419388ee064a15ac45109ed01e61fb807884af095c15a43a38966221a0d7cf671d420e8c000843307ca28120c7c02d104621940c781af05490dde29983771a36160443984c515923a922c0c53306ee346c3c28d6087af01a4182895b13510dde29983771036344c1eb847b0646120448943d79a2612cc1eb827b08220b843c084fd0f3d0f5e25c84b307560ecc001437786ee10441eb847f09da138643983d487af16041bbc65506460ddc13dc4bd097212cc1c1800704f50dde25c84b30756000a191c47b08fe3ab4270850709fa0c8a0d7c2b9035e0ddc1eb85d71e1d0f5e1bb85b307ae16ac4b243d787ae177a0d7c02d070606bc2d485b10fae17540dc41af805a17c42ee81af0b0e16d2299c2a5096614cc0168823052e0a444e688d7015d286e2f98d568b0312cc299c57705c107b64f18c04800702e427e81ed000614ca0f6c15903d914ce0ac830a88f302e427e84790a660c2a13dc5810bd602e427e827b061516061eb85809433268c31b415d80d2159c0ae84fd0615285e2fb8d54909f072c427421b85aa086a1aac3550d5a246250ac5bd0d260b5404f444b9882368c2258bd08eeb01b43ba4a118bee17ec6864a0f9c1a1e6c7088e5d117128363908cf2910f12e44434a0b912e03042134a0381fa2e1a500c0fd1715142e036850b02d605121b6c48106d927fe2f48e511c2a11bc1ba49fb88d611cc71a49f781fa337a4f9c0fd19d527c60e287ee93df1c8c38288b893cf07143f943978d8e0e5c4f34775867a1dd24f6c529080927ae25384a919cd279e4d587670ee239744f0c6b71171277619d88cb16b5263e1398f2e8d2f142c72c45ad931e17ec40242ad8b7a0b544af85010d2e1a4c4af8f1f055a16b24edce75127d23e617f8e011dc5106631f84188d133174630879518bd19ce2f986988abb009c2ae809509720eb2159c37b1b8506ee19e8eaf0566079c0dd452b9c9e22ea10dc6930b7a086c339852b0d110d7e2c7835e8a3b068c0e2851c8bcb0a2413985e49103220428945c182fe18da2abc2c10691144e47c80710a26170416a814b0aae19e20a5cf1f05aa39640a549d9804e330a4ebc3910189274e1088f5291771c4439188ba93a32ecc4e2c1c5137b082c3f746db841a02d22a9c3f70a5e14342a383d90aa61b6a4ddc20d1ea526de655890917dd02d605a89f28f3f120423e426780be099c2dd42a9802e0aa205dc01b07fa02643cf858f01760d8a4d7c1c7096d)) (q (ReplayFast.packedGroup 6 0x3514452868d01f6303c4e9854285ff345c69f8d41092611ec24d8795051e33120a6cd410bea0a9c6a240c5872a053203dc0c5149a01ea062c07b070a0d8c2df83410b0a0dc40628c6f1a5201bc29b89d7174103161b185850b7e03142df834118ce01bc218853705fd03161c7807101890e161b883451102023c7c283030cb603f41f3890b199e20fc665437f81fa33321b8c5c106c722041acc5f70bfa355a03dc07b11a6351a03dc07b11a6346218ec38f05710bfe2748b9885730ae438f4195974e17d45d1414d87760dc203dc5bf01ca0bfc693838f0b7e03940388341029a0c7463686d50862304403d89cf03290c7606288ba829b0e3c2df8b9f018a1c443d588bb029a10c463642ff910216fc0728d4d05fe0c745cf869d0b8231b2191c3c106c50c762df80e51102353417f83451eb208c463683030cb60f9c27c868d1232023a17fc5f51a9101961ca806485e703142c242bd87ce1a3215dc5f51a6d0ae60f58d6c854b278c617417d82fa23da143c3ed1e69059e1f6816680bb00541d4802700061bbc1c185510efe15e402e427b87da16144cd874f082238a42d041a78416080a02bc63711961adc0df805680bb137c2b8805c82fb391443f4167916224e40df872300af18bc2d94003800600ac35e8056812b300c5ae89f517ed015e001802b01c2025402b800300560cfc1434057834e000c37280570aee0af42ff817c80af059c0d3827b054e015c5e68d431bba37843628de480af059c02b80030dca069c15382a51aa2305c5d28d591aaa0fb42cc8e3112410a960b3805704f6000c37281a7054e0a9410583ed0d8e264c240827308f611f4136881104dd0a965b68c4f12ea1a6202bc1671a5a36c402b8bb9054a0ab442d8db4854b059c00189831ac9015e0b38db11a5a36b4001885f00ae30b46b282ad121215d46da408d871202320b3c00300560cfc0b382879d520f5a0b3c167012b000c015809484cf17e46d941678572068c0d3800300561b9421b868112060e2418283c908ba126c7aa842102ce099c0d7806d054a1e42133c0030d02117421b81a3120610841c4803b005601b43c8813f08fa12046b6878502dd059e0d18167050e099c2fc88cb0d322d8a143cd2919820a1c69542b9800600ac13d8095812a15dc1d1427b834e000c01580ad067e09ec1538057172e344c68d85a90b0a1d3c2cc83e705720af468b42b98f1a302444784cc84f7069c001802b054e09ec02b85b100da10dc340890307120c141e4845d0f221084152c13f1b2a11f213dc2a7034e000c015833f00ae13040b388cb158e3062133cce91b5e30bc14788d4835f17e450d41a78aee15720c8c87310fd023631b8e85051e389c3fb898c80af260c001404b85763ad2001c03b0096000c153808d00ae329a046c04b000632a425e878308f613b4240808d1949015e15380570c2e069c15c800380ae18cc02b84d5054e0644001805706b2012c6f2817f0f3a37820c8c0030346015c30b81a682df17e426240798bf233f2001c057009601e40018d7b097a1afc28e85d505e501e602b86170006069a02bc05702de01e41bf893708fd05be1538057003e0e140d740578076015a072c50f00e2150202bc04b01ca31ac02b82670322350a02bc2a702de345c6928d3f04ce350c25e86bd08f6009c24080571739099e153816f1a2e063e6a282ff198905be0168871054a208c6a1849b09720a242e2818f1a7e1e546a040e5809603946448c5904f632a415c8c7b063a099c65384bd0f0611ec46d852716f2083427887050e9e05ba133c28f0bf21b6438685e9037e2de43e480270766236c24d86270c7a16e400c801104cd0c7602582b918f632a462c8ca307f2329c25e86bd08f6009c2408b790966180215cc04b005a21c41528823194e126c1448319031e328c3ca8ca484f7012c072831d08a9039602582a70006039413d8323057226bc6ee86bd004e20ec5e444b39ec2011a15ccd771af612f435f86bd0f0611ec01384811756011c139826f13720ae2191cd5d135e367a072c2a701ca09ee2bb8323096612e413d40e58006012c15384fb01ca377c6bb8cf905ff17e47d940e5809603942fc89170bf216143cd874f0aee35e40b7860b096612e41d68baa81cb185c0258cfd1afa0bfc4d38711187e1d3c0ae80e502dd13ee1538cdf1aba367c6d083f9851e071c2fc86d8863b00b44118ec905223d541fc8f7b09f60c7226dc5f5179513162f98de2897f0ab466a4455855a31ea210c2710f860c6426d41af8ae606bc16684bf09261314752858708f6101c22a81310306116409d85dd063209c2179c2f307ad0eae1d5827087af069c016895304310eae29c8146870b124c2628ea508f6191420082e486fb02fc3b2842682230df465e85f51971012e088804b06b31afc179c80b0d7a1e0c0138285041e0ae609d8838853b36c42fa8db48097044402581a3034f0a14107801d04da0c1c14e889f0602191a0d0ce61033f067c17981a082230a9c08881a705720d642b98c6685730ae408881a700960d6435e80270ae6323c6468c930d8a2dda0d3c2b90222069c35e80270096068c2b983591a5634bc0b385f5125d069e08882b90ae6012c46f86bd004e068c0b384bd08f61e0c29386bd004e1afc4dc848d0ca20b8431c887705123b041eb8231135e069c614875f0e11) (q (ReplayFast.packedGroup 6 0x1fe08c8045028e01fc0ba80fd005a0cb419f8b8713c6339425c8bfa82eb00ec4fb407f80fe011601683a70efe06741d38e0f007615c4312804506bd046608c817501fa0a942fe802d067e015c4f18bfa854b0a9407e85fd005a34244ce8c0500ba15045c942a581fa06c62fe802d013a015c383899d07f602520bac119007627dc07e802d133a00ec4128e5d19f22ffc02e820b1bf22e2a08cc02d067e051c08c8db50bf6015c152411981fa00b408c8057133a301a0a3c5d3028e11040ba83cd1b6d051e764802d03620a440a38f7b124d051e55c85950b7a06c401684411f3a096c1b28e590baa10442eb82d3005a23dc72283d509da0b5433b82f5028d0b4e1698dd68baf03f450887c483231c840c8899d1809175601686068ba700ec22085d31b860b2c6e245d383be1f122e8cf7d1b2507461b481d08b9333142d68ccc8a631a4c298847c8b8f021c6a3409787e2025a2e2ccc5170a2fdc20b88588b6701946a344b3868212ca19cc637122a1adc0df83390fe905f620b817c8b53082c41b45a38bea15fa1e0c59b07ce0f022cdc20d0842166c50941ff841a24540ff81bf10ad14c633885310b45044e2c781128b33198441386a287830f047cd43dd882e0e444e0403d839e27d41ee803d0e0116362c382cc8aeb1c6475a453b97ba0e446d745018686059225ec4ed061512e642083f10cfa1b343d88420891716fc05d447990fe14ec420445380d61db2224c1450cc60c2a1cdc1cf0736161431b879b0e9e1c1c3cc845286470f9c191436792e20802132c48108d2258c1b3425387ea27e20f0c52f0931057e23f84bd08f902460af8090821b1e8433540e18e8e1662025c253009500fe01f8980809712e40868449009612e430c81bf047e00a42de847901c2122c11f86190052012c25c81bf03c2083422085bd030e1c0470a850104ca369c4c580aa8a03375c6e9881d1b39122e67b826519c107f60fe8d0288f3110469e8d4b0d5a3522224c10d009636dc0148871079b37141a9c6ad1b850b4e6ea82cb8be61f120fecd010d5a33da086c04b021a07f2070c02901c107f60148871097205d20efc5fb0bee37320bac0fd141a33aa086c04b079a00a443884c7097216f430c857b047e0b2c0f08175089204320bac5950b1a05d425489eb1a1a20f467d41758ffe05d412e820d0ff905d6169889104d21ff40fe8802821b00a44388acb047e05d430c835303be04321a9cec9124d078602586190af600a44388ec910320782165c57b051216f411f80290bf6129c16583530d162faa165c619037e15ec14485bd005221c4764892d03c20b4c16582730a02062434586290e0104362c28a0f0eb604346248b6b16d911262fb80fd1a19061610686b30309108610685d0879b012c25c84410052122a1b5c5fb142d0996106821507d61d0c33d42378d4e0dac3a789ff079a3d8a10ac3371c8a23da0fdc99f19b9078e2fd8db4821b129c2548c04812703f467d404b84a6055c0148871021a085402580931b8e37140fd8c32812700a4438815703c6024c11b8265141e0e062fa86ea84cb2d9c4458c44846f21c46008451141d024e6828bd7188e37c41c8820b095e0dcc3a98e5d0125012e10a810d03c6055c01488711a6635346638d4b047e17e4257871f0702351c0b5804a842b04340ab802900da13bc4388d271b52309c6d381fb8bf2283a086c02910e2055c0f1810d04ca07ec29c80fd141e2ff20fdc1570052078c43881fb047e18641c081bf02d6012c07e88251cba061c10a809483f718640df81fb16de08dc6274265821a00a403684ef02ae01fc11f85fd070205ac02580fd170e2604671423787220e820fdc6c10e02385407e8b950dfe3442086c157021a078e2bd8619052e078a0abc06d0052005c0aa83111046235c14880af046e11e438a410d805221c4210806d09de08fc30c838102d60c5c39b804b03f609942f184111f0617242248cc8809715ec14b823f005205d430c887100da24b40f0815f0506055c02581488127171c0c3404b805208fc0ba8839012614542b88527009604322b9c16b0a290e06036802901b2033c1c081b88abb03f467a45559bb22f1c6ce888b1bad1546073800f00b515060e788ca8a7317ec2fe8dd08a5712bc4b387d28a3b0f9437585f51be112e64b5809380de10c411f83030052034c04981b8891f12e45cf448b81fa0016662800519990ed601288ae86af084460741d187220d5a089c01b006a122c089847f0a0e123c20081d0822712ec1da811285e70e4417944fb82fe14ac3ae885289d30e4409244d9981e08a43fa44c58582081c50544c18a1e11f423f84d90992154440f44bd893618ea217c4f3085d12e636a8c10896701c40b244218bfa17ec6ac43f9982202fc3f488fc87b3081c38a43d7900a219a1dac3b507b10f2678f8f890d2e3c720c9c193099215540a243bb903601ea1d9c0291e250e8e2fb8d40870b01c42774151924219f44a740c380e2007c1a083fd02aa030c0a882090132117c2c38f9a86e335341b1c0fd199d01ee03d8d3111a60ae67c18d3280f701ec15c82ff9a7a03f466242b99a7e0bfc692838f05720d0c6a085f51086351217fcd17029a34fc2c2879b0c6e1d6c3cc8e8505fe350c1668493003e3a942c3847b018a350424d84b5173a0dcc1ba838908220d841f3861310f6) (ReplayFast.packedGroup 6 0x185c28e87c480eb00ec0238075017706c46e24075896600ec023803d1102371c2fc80751b8202ec023803b177e00f46e1867d018e094461940bb80762efc2df83411102371c6e18291041a19f405d8001018e30cc0aa845310720f9c4f440c787ea166a05dc8f713c61b341298c3280eb0e6c5df4057818e23c2023c03d1102011c02b80fd00ea317c2fb8c6105360454136808f16e209cc00c83910afa2f8a03ac5fb094e318c126875b07862dc41da8a0f17c5015e0238881007a015c03880fd0176120c2fb817d112a0d040b28075072222f43a587510e9a38443d48ea30e0e1ebc0c8846f033a126c14d826d0e5609cc0cb419d890617dc44a8ab7041a186c49f867d030e062c16182c5045a173421082a3088a1cfa0c8c4830c3e228c1b74075972601d45c7417d81fa06c468840bb81fa343c2fe80710b7e0d040b282f3172101d614d89b904e219240ce40578b7e129c2fd805709061a9c396875b0ef20f9c311835b1cdd015e07e83a1072201c41a081651721011e01d8f7f110200f407e8057090601d401d8cf313721e4c259829b04e60a0c5c48271008e0b3c0c88cee80eb03f402b848300ea00ec2598b89127a33bc05d817d039a09445fe41cd841603741fa8f4f069d05f600084b30b7e00ec148820d0cfa20545fe815508a620e41f3898e817701c42df803b05523dec5fe820b134627943a8829705220d3c05783e710c6146c1f04075807633d202bc03b19e100f602b803d02fa02ec64581b119c2369c6ce8417095e1fac3ab87590eb61dac3d283d509da01d41268da880eb16f44c58074817700f405d81b100ae05f401e89eb01fa337c67385fb0dd105f601e817d0362369c44088f31b5105f60d8817c833b0b3c0c8c379015d05f601e88810f8a17f40f141199bae17cc6ea40f9876a2fba05ec2c10e4900f605e803d022a01fc012820d13ca0a5c148841b059214743e5403d836200f204cc0f917ad00f602b80bd023200f45bd8cb1195e17e41068637122a16142f487070d6e06fc0e7875b0f92062c65582730b1e316c295828915ce07fa01ec057017a046401e84510f8900f602b80bd023202640be8bd51be2375c6f6803d097237a4622801b065905f625783e50c6e161437486b70eb637645978bc71baa24fc3e9803d041a1c9448a8151046608b41c982c3039a1cfa04cc05706d2131c05e81190b7e02645ea8df11bda00f433e8de90b1e122c6228071033902662df84af07ca18dc2c286b70eb61fac2088099041a088410082290166178410b8848823311042de8f5d02fa2dec6578c5b195a0464655417d82fa144c16a809f05a6190c0c881e597aa00f46f44191882e0b5425787eb0dd21d6c2f989ef112e310a0becb8d007a33fa08cc4af083102f602b8119022a02f4012817d10460a2407e8c61094e1a220bec19100fe00944ce81e50bfa17ec6f2817d189d0796012899d01fa07941b48cfb09a227fa0f2c5ad0c6e1c1c35b85a906cd06460128015139101fe012807e823306c408c41218536079208cc057024204644674185841a260423888cc8233064408c412180ae061409041918bf60642090c1210d6a09ac0c8809301fa105c6888b931a1a083423c84f3180a21e41608251112e23f42a78e588323129c2c783a107120642135c6b504d6051c191cbcd007a3772135c5ad01fa2e2c01e8cf8824316f47ae825b024217dc3e2425b8bf61f120c2c18503630a6c3a0411981fa04620cec3c109dd064631b8707041a1c9448a818b058206fc139826b0b720a2427b418591021ad43e241838b7e1b5c1f0850307ee060a0a3c41713fd04866f9803d17bd04661d08b71072a317203fcec91032208c148841a80af01fc255807f023200ec4418121195e32840c28cb10bf2015c0168146830b1ab46564121830a220c02280fd0076220c6318c6103623162044c02d00ba0ea409086ef11821dfc1d284df011222120c2c02d1f3a220c022803b04b60d942ea841101fa064462c4147933a2fba08ccc8b017703f462a407f828e01fc08c8dc71b26067414d820d095a009405d826d04e22efc6e082730582073c0c2419d9b8e067419180bb9b86000405e8bbf0cfa02ec6db84b918660cb60aa8251052e0a4441c8269112e23f4152c54f02d909461bc8251043e0b9c176826a817700042c785bf01760a9461943239b8e02f45df899d1866370c25c83851b6d06766e38dc50bf237046098dc51b8e17e43cd8e0d1cba38444ce89051865046603f81191efa0a6c0ce81e59eba0de40f2864905eb09c416780ae833b0a6c438802504e20b0407e8cef08522e220bac5bf07fa10741f1813b0411046603f81471efa04642c7819d0446157407e8ceb02ea33ac2798001041a33c443c82c111fa225c449854f0a2905d605e8b890aba05d45fe42a58646166a0cec119017a0e142ae899d01fa2e245fe8ceb02eb12e467841198232009429c80fd19de26045c441198a72267407e8a1917f901fe0168871028e01fc08c8045065a2ecc01d8d9d005a0cfc50e8da5097236a208cc07f028e00b419f81191b52369c2fc8057143904660ba8119070200b40ce8de9133a0174622854117a90676016899d00ba06746208bd10972379a0cec09d00ae1c1c4fa8b6682eb00ec0ed8dd3005a267402e8c3b0a822f1a08ccdf107ca00b402b899d188d))))) (q (q (q (ReplayFast.packedGroup 6 0xcc01e80031a46000c4698d31054e34ec46888d70d0a34dc33e8073181a11b40234073800601ca022c033000e00f40228d271a5a0a9c4698d2f00ea3492022c03d0066001c0228cc7199a0a9c4698ccf00ea3312022c03d0066011405d82a700c2021c25780c6810f0f745d2406191a6350c6a284d30bf213a41c78637173a34fc35b80cd09b21512022c03d0066001c6a584af008a34f43da889d154a1d5c27683e707da38441fc4045807a00cc0038d4b095e144c6a685f90e3e351c269863707221adc5cf8545076a08a427c82008067001c01e803318da319c01e800318d2234c635844118ea0a6c3c9806118de03e4638849b11c500ce003803d0066011469380031a4501fe663800319850116019829b000e00f43c98871022a09c432c8001005a34cc4698d3100c203e425d810508ee04ec2034033807a001c0198d27053609c416788d31a4a105c08a8b99088234bc112829b137202bc69583790bea01946944033807a001c0198417022a011403081d11381018614d827106f220d40494045853609c41678649022a00cc20b84411a9a2e7c4dc80af1a920de42fa85b28067110414d879304e2192432c82cf006616fc4698d4d137202bc6a483790bea171a019c115088234f46a28b9d1a8217d42744007807a00cc7c280fd008a110414d8cc1199e17f4438811504da001c5c282730722018466285bf011e021c49184830f722032030c41709e60182022c0fd1106330a019c0fd007a314401e837f08c600cc01e804501fa1722022c463006600f402280fd198201fc6618b85198a333c19f802d09e6278c5fb83ed10aa26aa03fc5fb13b2330c662833f105e09ec5fb4045806600f42fd80fd01563312019c005007a00cc07e84b30b7e17ec0388cc105e62e12019c03d00763e0a002c03d025a00f400280331a960114663803d1a6634f403f8d4d0bf2072203fc34506a9011601e80331a960014663803d1a6601146a68d490b7e0cf4038849f173e1d143ad86cd0fd6104406183e118220f9c4fc40459a9217cc2df807f1eba331c5cf8d470bd212bc3184033807a0dfc002803d0112011407e8032811300f400280450112163c24580fd016e17ec6678ccb17ee19f410883a10b4e19d205bc03d1985024e16082c9059e081405782290cd9022601e8045067a01c424f8183082203f46648cc3199e21345c240458bf63c7c16a85bd0abe0a2404940339986333c4638cc4800b00f40168045011200146a58b9f1a8e267460880dd198e352445a83b10da608a405b811d023e1e52002c03d06fe00f401d8045005a03f40028cc90bf6052c01685e9199e108c3ee84110712103424d80331995052e01d8cc4825b31b47c2803d836200f202bc5f5193500f602b803d054e04443e240578362015a03cc4db179d015e01e805711a604b40b282a7029601e42bf85f90f0a33a203cc2a700f21f120b2c12d007a015c46982a70f8a05940b3817d0bea1e146d8417d8f0a36d20b3cde10bea37920b2c4af02de17e42f98aa507d636ca096c03d054e015c469881b00061f142498ea508f6172c27685070936132444e812d02de0c8a0a5ccfb0f0a339a08cc5f50f89041623e8105061503e623d86ed0c7103d62fa867d021a1b7205dc02510460a5c14888d7083502764b9889c80f301e467d40758bf215fa02bc03d00ae02740d8878500e902760d8803d00ae02741e580031b320a9c00187410b1a124c40d8ea508f6141c26483190af2079c2e1409d836201d600188d31b7901ce034801702aa172c07a819280af00f415388f300060b2c6e74047868a01cc1fa8221081224ea01ec0570176316c02b80bb007a011c6588075013a06c4657409d895e134c2fc809d0e3e0e4435b8cab16f61514114893e808f015c02380bb194200f42208caf12be09cc329820d07d61ab443586fd1e5e3bbc16e824e817706c40238057017600f403a80f90362375a07cc41707ba08540128bd4817701d402b8047007a02ec07c8cf7082e185c2288f6a81f302ec30b8057008e07f205dc075007a12bc05d80c78f6a1d5c3b587da817702ec03a861700ae011c01e834503b615547068637004a38443838934817701d425785bd01761ed43a98e5d12be0b541398189037e227427682950cf208e434a81b9000e052a05dc04700ae01d430b8f1f05aa0a2408c85bd095e024e5f5868b013d01d602b80750176015c03a8047007a1bd401688711bad01d602b8093007a01d40638dc70bf21f42049c093018f01d430b8057008e36dc0ed896880eb011c02b807506a6024e37a803c80eb185c6db811912d1015e0d88057018e024c07e803d00ea31842178c62818f03f403a8057012600f4063844118c1031e2fd823718bd024e0d8805700ea00f407e825b012611440a340939d923c7c148881908360f745c940758362096c023809280af06c412d80fd19e600f412d805701fa0cfc016816703d9015e12d804701fa33ac016887119f5011e01e8047007616fc03a8c97018e32bc14d8115104609c4324826d16f6001c139805719560b3c1bc888c818f00ec64b80c716f632b42f9833901f1031e1c88c5b0a26134c6584075896606c401e804700ea031c44081651be22f546f68391041a19f42cc8c4500e2055420e801704a2082414883e7107209cc777416583620792063c0471102) (ReplayFast.packedGroup 6 0x35646a98d570c560a3c6674097822604540d1807b022a0dc408e81131c1a1ea42f487a71bfe3854003833d012e161c0908d491a8e34cc33e80c5025b25ec24741218b0e17a4003873d024203f42c387a71bfe385466480c5170904862798e0d1d461dac69a8d3717360f5433e8f5908220a3437b409786e2185c08989b9023a025a08ac113003e045405b837105fe163c0908d4b1a66019466341218b1e13cc08fc6dd0eee38343b5826501fa271c23a411586e2047408a82fe823b17d42fe8d48822b044c1b889b90c2e163c04bc00700da235c3ba801f012e3524490867d0f5a1e8c4bd8c1102aa20e41888273015e0f6403f40978dba1ddc7068ea30ed613cc1e983e904ca03f423a8ccb19862a5424e80968227001c19e801f021b00ac7894105833e20e207cc6d90d220a2457340f582de059a066c0030b05031e03389308187001418f40b78d6a147204ec0230aa1024e00b8644811b012c68c4045815a011201ec1810079012e025800480ff17d430a4075800e26e4118820d1dc6276c391871b04e6391472e87ad04de09b42788187058206fc03a807f013a0fc40468dc101263102046c4f301fa0234683409f81fa2e3a04ec42107a619f42798de680ff007c03f83e71f6204f47048bbe80ff10841e9867d09e60acc5e9407580ea37ac07e8d0a80eb007c03a85e70bda25040b883e7027a20e203ac58f0d8616dc1de8bc480330f144684007800e01d4636801918e2001444084550d5a31cc016c3431d5e14442984019800e31d40038c710bea19f449087ad00fe31ac0168c670d462f9400c85bf0d1e0aa2016c00700ea31b463585bf005901fe003807518da31c449087ad0cfa0f2c4bd8be500fe319c4d0820702ba0df203fc00718e217d42f48e151bfe1e9c03f40978e8a391433e85f50c36396c1ea8669058a0fbc20a869e80ff001c03a8c6d000a31940018c690926163440d847b1d4a31bc24d84ed018a0dcc72d8b73071214fa03acf85000f001c03f80051a320ab403a40958dce28d4709407f800a01fc5264093802e01a40aa830112de0ac441c407f80fe2064002809305aa1b7c78f85bd047a027a049c21b00fd023e03481550791023642e8e94810f0b8407b8ea080ff021c03f836306b213cc07e86e7198101fe1ac807f04622b8457286371ea6384c3858e8505b209241c382f7053e1cea03fc087011a0d64047843b07ce01fa047c42308760f9c1ac86370d6e161472288251cba1b2407e801f1f62104428c8533012902360228f8281131fd474f86a280ff02fc1038f52808b001c002807500fe022468c88810ed20112044c07f00ea021c50a836b082e16b47b58d2c810f01d4440800501fa12fa03fc075000e001403f82ad1a3101fe0028075011201fc1b5814680ff001403a888101120da40dd8087093617dc3da807f0eb9022619e8369129601ea043c88106d206ec24d86e880eb001c002807506b218dc0bf8a4c80ff05fc68e40759a3235242f88d4c808b349c3ed8d3c806706641dc80b8800f0a9c00380031a7634dc0018007000a17c468a4007800e16fc1e58045005b000c0028074800f00b400280450006001c1dd402d800a01140168005008a345c0018d1d0afe17d469081bb118a2372016c003006600b47b4800700f500b60198007005901d67ae807a806700cc68b4073887e0c2a032c4af011a134a022c0450006001468a806511a634c2032c003079615dc0328ed9040e0df42364065800620d46914045854e0014022806502fe18dc03988d31a8901ce2fa88d31a81019602288d31a2d011620b80071a42344c7b585f51a3900ce003857f1a3e17cc68e402d831e350a003c41709f500160168007007a00cc0028c6d1106314463484a9024211046378c750bfa16143ad811516d62dca019c02d000e00f4019829b0f2611041388c75058231c440d85f50cfa137436e868b021900ce01e802d000631a46288c73095e001c15388d318ea00cc6358c710cfa21d43cd87ad12f62f940668b73072a206c637402d807a001c016800511060ae4003802d000a0a6c13882c110e200043c98659022a00f42208345008a023c0ba8065198e242c1ac834880cb001c00281150f2619644388001053609c40ba82c1007a110407e8d4d18223524030c5f5069101162208045198e333c39c8cc4808b0a6c13882cf058219244dc80af04721284131825d084e011420b80970c39011607e8d3c806706bc6ac85f51aa900b6003800308c600f415388d3005a01fc6678cc5082e00cc08a8b850b8a332c08985f500ca3322019ccc508c601fc1538ccd06ee15fa016c007007a0a9c4698003005a34ec698803305361e4c438811504e200041608d37103617d433e84dd01f21a2c436866b0fb21eb44bd84930c8a3032019c8d3000634c41538d39035e124c752847b09da172c72f8c0c805b001c01e82a711a600b414d879304e20b0440d84dd0d1600cc6a280f51a8100ce01e8007005a1e4c14d881b01f2126c04e402d854e234c0168d451a86350425788750712007c24986bb06c201cc1f383570d1900b60168d590b463552016c4af035e1ba2003c03d005a001c636800318d200cc6398c5118ce0a9c63a87cf00c100b603a8007007a0114699802d10460a4414b803b1a7a0cfc46b89e3083602bc6088b9f139a104442c4075808a)) (q (ReplayFast.packedGroup 6 0x11f4240847f0936044c2d28f45072214ec2fa8bd8822718dc274871f0d6e246c5b4411186520b9c47f410b87d615843a4874b1c2a1dac1e182fd07a503fe2b485490a9903164b08097018a025c4b0801d050a09b4137812305120b0441680330de6205c043810d01be1cf404c40f98302251c33740f7850a09b41378307003a055446b8301113e167441c40eb87d6186c3b783d281bf1f344448710814f1d3c72280a681870d2461840a787da25fc4d54097841e0b04142826d0512007431b86d90d6e06fc643819a80b318dc35b891b058216f470687a907e2396c3c5897a80ab019c20080ea80670ab401986330066124c00f833d00aa016436a8155080d016602a8033059a03dc2c7849308f611f42c6801f012e101c09d813504e209bc144831904e611f427e847b0a9213b400181a3014e01ec02c830501be0f1c22e85dc814f126c0018845014e01641c480df10fa0354114871308da0e7a02cc36100b20f9c22d844f07a6251406a40a790522f2204bc0330efa0152042c2bb1a75015601982cd0b1e124c23d847d0006007c0428097060a04a402a83c708be01a44d440558066124c23e847b010a015404bc493003e0d8445282e5012501560428033059a03dc249847b0b1e11f42a4858d003e0edc15a8129075e14b40f9810b05060154053821f120e09542f0408580660b342c781a3012e030c00380850db60442061c49308f612d4061409781ee00cc249847b059a163c23e854909da007c27e83af06c20f9c00380f9012e0f4c3b387710ed239743d686b70a8622e41018bf50cba108204bc007012e16a40e3864b194a1a3465440f99c1a1e6c31b8e110ed639740bf83d311722fb207bc8210065030e2498003003e00bc0ea84ef027211f204fcc390bea30da04bcddb0bea377a03fc331099101766e385f51b8500de07b85fd0bee378a019c6e300ba00cc01b809700fe1a7404f80c3021a26bc04340c3937625b40e38caa813f1a7404f85fd0bee37d44d78cba813f1a744dd896d038e22aa03fc07f041a027c2fe85f71b9e37d45f088cd0952343a04fc20d0c6e1c1c278896d038e027a02ec223006701740198037012e030c07c810d038e12dc3ba808681f308340188345137625b40e38deb1bce32ac07f85230895030e06185fd0bee37d40e384b70eea32ea061c20d067a18dc4dd86b712da071c0e081c3018603fc49f8725045e03e207fc775194503e610680f908460b0c209877519662a2439f815081f31dd465b40c39b9236e46e58c990a461b5461a405d806600dc04b805d00ff0abc3f9405d80ba01fc2fe85f717c206146fa407f841a1e6c31b8e5d1d0a13c40618bc9017a01fa061c20d0f36397427886dd0f4218dc35b8e85127e1c9411482c100fe2f645ee81510cfa108c2f3880f0ded01fe47a818d05123e4202ec05d00ef17f42fb8dce80bb08343cd8e5d09e22f045e28bbd1786071c02e818c806701fc3ba803280eb310c2fa8c46806701fc09e8177092e01dc098803308b610f428a809700ea088409e83e70062165c10689bb0c6e1c94459879b0d6e0b743d682010b9e08bc3df80e30f6e212c398865f058d01fe03b809700fe08344f38b6717a62f5c2918bc680ff031410686370e0e13c450086370d6e03f45ca83cf07e22d7203bc097067a01dc36a807f00eb04f41f3858f0b2e00dc00f80b70186021c07b817f0eba1dc40d28074818717f42fb8d0f1b9e378c65d84a9154901fe09e83e70f361eb44dd842100fe329433e8ca880ff396c51a872480ef007c03f80770186279c04c40f79bb217d46ea40c38f3618dc2c28e5d0d6e3914106858f09e2030c5e3407780ee021c41d809880ff01fc06280f681872564033815501860b041018207017e109c1f380c1140e0f4a07bc20d0c6e1adc2c782030582030e00f88fd112e224c2b9407f80fe17f42fb8cbb10762f8203fc01f00ef18dc35b879b0f4639742c78597041a26ec2788b7f1706288c0a8868d00fe24fc222824704ee09d407f4037807600da02ec4f304e603e201bc077012e00dc02e820d01860ea434080f7021a071c3258086821b379c2fa8dea81ef1e6c7a98e5d136d030e15787ee80bb01dc01b80970186009c1d4805d0bee17f46268df5134e0e0c21b8cba80bb0ea4340872505820ea4013801f1f3a0e0c02e86ef086603dc0cc815906c21bc41d540c380ee025c01b80c3018b17dc2fe80fd1a1d030e00f833d021a02163cd8e5d041a26ec27889dc80ef01dc00f8987012e00dc04282af096e2454043ccad0bea32c203bc077010b25bc1d48027003e3e741c186ef086602140cc8461075901de00f8987006e025c10680770bee17f46fa86ab197501de04b803700ee083431b89bb0e0e3a1419d84f103562dc41478b8080ef025c03b89bb0d322de203bc097122e00dc1b48075115500de03b81a3003e281424b84951f620dec4d68037065e0c9c4dc821f0542116410b8427081500de7d8837b018a021c0fc84591d4200dc36184890186178a062c37b074e163c150864f03e100ce00f8032812f1b8c04b80c5000e35246a6865b060630441f3883e818b025c00383630cb60c0c1f380fd199620fc5fb40978226001c19e8115012e02dc2f48e0d0f52031408f8d4b1a92351c69e8d33066619f4096411f834601ec00f84f30242047a062cd4d1a76) (ReplayFast.packedGroup 6 0x13c00180ec809f01841f580070d020e241a5874b0ed611cc1e940478086018401987368087004403080070d020e240018d3d0066349c372806118221684725874b1c221ea41e882ad1a99004602787c5002201840218d3300c23e0a021c2a70022013c02180611a7615dc46b868711a60184003806d1a6e0d0c29b8d31008e303400b815500bb229c203404780c2084433e8046809f004402782ad00af01dc02e404f8022010c03982ad068a018403780df010a015c11882e904e60bec4d88207023e01a408988d702ba00dc02889b9084e013c0574085855a037c06482ad0f0a0212037c2ad013e082c03780b500ad01be156809f072e0214105806f068a143c2bb84c108fe11f425a8481083e15b44ca40859b7e17d46dd407380220184153808480d70c6c243404580d605542878448806f01ac287815500e5004601b87c5006e0044021807111a6220436d804500f3021c2fe8122808b22041a0853701020c0c1f3820d0d5100de030801111020d04021800700de16fc01c830309da0f9c01b85370b0a01144eb82a917462e9c34684c50d21011603085bf000e01bc4408e0d05e61ea45d18ba703522d7a01bc0611102234c07c401180860114008803680a3055400b80bf014603c405e40378f8a026400b82ad006e03d41a189b900a21b5404a82e904e60a0c17d82070226055408a4051855a00dc00b8079038a0e440aa883900a2101a04cc2ad006e026410589bd038a01e43be80b50129026661f85f51879025665285f51951004602180110089019615689bb0fa232c2008c0110f89008e1f689fa80230ab400885fd0bee11ac5aa8b530485004615680110f0a021c1f5809480230ab4032834500c21e1410683eb0fe61aa40df81c70102043400880230daa266471283891dde0c544df82730bce104413682ab0c5a1772011c0810046102411087fb1e25025611884170655020604c85fd0bee2f82032c785016d011603280610086011417f8061116e22fc5cf8081142a02ac6a540818b0a391419b841107d6001c08886a101290116032804300c238343d485851c8a1d3c3668045000e068c1a184e90e1e01ec5ce85970daa303c1ab83f50101019603280da81db0e8c69e40db80c20ab407c4065808601840a682a700c2001c085877d0329010e021803300c2001c36d8061000e0ab406d87c480870194019811d0086174205ec21f11220c92021c043017a0d0409686d501da034a05ec06f068202f418183e7086216fc1a086d5176608340e2882b139e19ea05ec537026d010e021812d020202f41388289027a034a080c2ad020104b6156810101fa283c5fd40d38d32280a021c04301a609c414480ed025a04f62f486d91c2a37fc0df81ad133208a41c4891c825b2ecc0e2812c81db0ab437940d385820ab437987248087010c6138da7041601842638ce1095e01b40698bb30a6e08843fe40d3855a36a42fc869a8087309c1568da91b3a04dc021826f04e6135a021c02300da0b0416782c9034e1c7438d8e151cba26e439e8909015e368c076823b0bda07bc06980430b6d04de4e88c26825b09bc2f28270823b018401980651a4e018439b41119a92353427c868c81f304741ac8d4c81df008c05c80ef0281019646981110066019415687c501870a7407c826680cb01846968d251a561ab41a180650daa04b2032c0611a5e34b469585f31a462e640618d290b0a18dc3ad8e8519820a3c25787eb05ae01945f584110452161c48840df81be373c2fc8dcc819326e41a18ac700de143c08988d702aa11fc47e843f015e051425a80e90192032c0bc82f08223234c15381110066005c0088136825b01846928d2b1a5e302c4bb8522822304f401983430daa04b43e289e7022104b60308d2b1a5e26e40aa8839080e09cc096403f872a00fa09ec033049604da09cc6830fda3e4a09bc061026e04e409e87c51a5d04f650780611a4a211c695413980c21f14605413780c2044409c81370bea2714697413780c234ac09b89f0827330ac2fa8c2e826f08444c84135882e1d743b88fa30f69034603480e7004610e4068413183d6167a096c4810241019e03388ec8253374c6f385231bd5048e2fb8cba81ff03fc21f41218bea1d5208ac0af01e23b7a089c299018904465db85f5177503e62f9829c81bf17cc2fa8dd0818b0b3c13840c383961f9a04bc7470cc1018607b803312c203140618061050a025c174877d01b7324c2fa8c8e81870184062828512c2000c06f80c305d21df402bc057193d030e06f80c5050a09b400e864700c2083c183866f0b0e0b0400180db0592030c05783eb03d2266c0cd841103b1037e062828504da00743238061041e0c1c3378591058225843be82c9015e07a40cd82071e660ba410187230e9e037c2fa8bf5120232da06fccb312022fca030c0f7018a083c1608961000600cc06f80f91b36365c0308c2481f3037c4b080c50cde083c142826d060e068c00e85910c8e044405789c305120b0400183430066060441c8137027604cc017847f093603e408985f51776213c6d7411391de30ac5db891b1c021f3207cc6370bd23a1470a81ad0f120dd206fc961018a19bc107828504da00742c8864701b60a241608003006620e409d847d0902044c08a80f901be047e5e185f5178903e607c85f51b95045644c80c28227))) (q (q (ReplayFast.packedGroup 6 0x1a425e8e34810f040c0aa801704d223f444b85290a9e101472c8579010b003c0ea408182aa01a400b80a304be02fa03cc9430a2901c6136830105621e5c272826f01ee01a475a8009001e049c02889431cb1019e0aa8069002e23f444b854f0a2a15c429385290126028c02081d480bf003400383e7040e128c1e9405b81ee055c0024045891a055403480030a1e011423f80c90325011e24185f70e59003603484270082003200fc01f0b260a140d0401980b6000c6b7805f1ac6011c68e806700e216441f580191b0d01c6023866f1a39019e011895101c901960238d1d0b260cf42fe8eaf1b19017e02386e31a39011e3e280471b02017c6b7820d054e234c6c680230f0a358c0328baf01f6006c20b81350d6e080c33384e080cb083440d84931b0e255c23d40478bfa011c50a8d8c80bf000c02dc9851b01008e6bc8cd501fa35d41538d7d0bea016c0118d5d0bea1b743d085850e9e19f40018d6908c62bcc577838f07160e346bb805f024209cc1a783f304de0b04348866b0a7a1e3c3c384f480bf008c6ae85f51c1a1ea433e80031ad2017c1c8834717561a34103860d0842345a02fc5f500b7008c6ae8003024a35a2011c2cd004635f42c98d17023235e2011c65308c6124c038400f80121b52006c00f00120032005c149054a050a004c00b0046002437d403180162692011c01106820d0c03c8023010e35d2011c34300f2004419e802b068601e42c580310022001c040833f004635ac1f5820d00b610442f085e70b9e24cc3d88e451e61016e3c0836d00b5008e1a180790062004400d8417000e008c139805b866e0834251402380620d0c03c8011000e002419e800b001e09b4137895f0ec20c1c0328067052602bc078802303de017c02d84e70f2e0784028402386820d0c03c833d067e008a033cd8511e6360a032c34300f2021a018c081068601e4004833d067e002c1a0800f006202b40738e57019e10442ac8067010a0b04099813f018e1c541f3844f040e0974130805f080a130c26783bf0b2e019404a846908ce202204ac0111c8e35d2042c0811cae0554042408781fa110a042c33d00160d040078149018e14a447540678012020400580e7019e05a4007808504de1b7c057815b05da019a042c0090102002c07380cf001e0b24099821f00cd0206042832f064e087c040834300f20cbc12080d101ce1b7c005800f014a3b7c29a813301de04bc04e825713690216040834300f2003c0428241015e0b240ad825900cd02160788255084d020618780c480f316240b9804a80e335d47d68d7c805f0a0403884dd005e09c203bc95d09ba1b840de407584fa09b42b18953052e0582039c1550f2e0c0427284990ace13fc185401b803604aa038c1dd00e100de3f08004806b077406b402f8dc20c340eb84a08037234c1538c85005e320c2fc801b000e1c943de8034803700dc63b80730036164c2c08035854e32140178c830bf2320436e87af0cfa00dc63b8073003604841cc848118fe163c01a407397ce00dc63b802f19060a9c64285f90dc6283c003403798f600bc64182a7190a17e401b84ed114e11f201bcc7b005e320c1538c850bf21b9a017cc81006e2dd40398c77000600bc63c82a7190a0d0c33e859913c62f9a039c2a7190a000c63c881b0926320463f847b0bea01ca01bc03718fe01d463b807900ed00de03a8c77054e321401b8be70422234c63d80a70f6216d46404037806e1354003403780ea31dc01b878518f501e61538c850bea320203bc003063a31e203ac015190201d40038593006a12042c98015054e32143e38273024101d61538c85190217d40018c79041a124c23d85e90d1a126c70a83e706e60e2437c4073893615ba038c27d05361e4c25082710dc206dc26e406f99a603f46b5402b8056357a029c0531b0900ee01d8d8480cb201c07187f880a703f466d403b81fa00ea023c5fb0bee362a021c42d00e2142436b403b9102336a015c0fd19a1008e6ba8d6b1abe35fc1778c7c8023010c0238011004600ac01d80650b820cfc037805300ca03f434c8b7080df019403780fd050e3162037c2ad17ea1f445f640658db617f415688008057004401d802b0046010c02380111376000c0328ca0805700ac011804300220cfc02980030db6279c5bd402b802200ec011804700860ab400880030056009c03a8003041627bc3ef80b5194100ae00189e7055a0202011c0110dca004402180470046004419f86b8804700ec156802b004603f434c8b5d050e2e2a011c0fd08d617f460389ef00461d3c67e834d085623a41c483de805700ac00189e716ce01bc4f7842b0e9e0e0c1c4895480df000c5b38bc7009f0fb449c89ee808f010c008833f008e013c02980330202034a027c043008e00cc09640478022010c0278047067e014e013882e809f000c0278033176620ec645404f8dca011e023804f055a000c029806f041601cc64586f31ea501ce01d800306f604a2037c003184e0dec6204053855a000c02989a700f2283a029c033184d013e001803b055a1a04023894d075236a46ce8c271b46082c0e38a0f1212277c381865d0f5225ea023c003055a00cc6138bb3038a1bcc4654043802200ec0218061000e004402386e5009e018400386810712014c60783f51e45014e0278061000e014c340404f80c2) (ReplayFast.packedGroup 6 0x2d842b088d10e92126c70a84d516d601aa01bc0010006306c1ae891a801f0004001800f1ae2306c2f9878c801f00040348c210be6013a002c50f007100060178037052200140fa8001004a06d42ba8003041e0a143378109021e161c09d848d00fe11fa002c2a7006e0a4414b802f068600140078619047e0ecc026831700ca178c46b831280cb00140368501005e00dc1488005001e186411f83430766013410e80cd00ca09bc03688d3082213b413981bf054e000c277810708f6126c03880df0c223944698407180e20dd43a987571cba1dac0c483d501ea0f5c5ce407181863862026c06d01b2033c212804d04c602444e540378af600da035c011005e307a01ec03d003501a6008821100d20fd4346807100d60d3c499874b0d9638443d48b0301061fd448d86a3048a0b8c17c82c70e6a1ca44948235089a02cc42887be80d708441fa8603090a022435187b10f661b3435b808312360b6c035407184220fd4034868d0c6e3ccc30786750d9e1adc242867f01061fd4035c14f05f23b9a034c3f508c60844034806b121e020c1c6838b071e1b3439187b10fea1a8c2e7851f048e111c0a9406b80d20fd423180710d461ec43d9874f0d6e0d2c48d838d05b601aa038c09b05c608441fa8077160601c4039816280ef0b8c1fa86cb0e9601da038c2e307ea01c403bc34b00e70e34035c52100d501c6171852107ea1d2c7088071123501a610883f5069e24cc3a586cb1c221ea458180830fea246c35182e30a4a0be403480718cba23ec2d784ca80d30b8c3b981f680cf1ef40d34065843a04fc066402f90e20a6c3c9802f001d018e2b5862080bf008c409800a80bb000c3c68c1a80b7004468940178006118c00b80091ab60e5c60d405589223e4c296840680a303fc05c848d0e3212d44ea84ea809f306445f8b608087002460c403f87da011a013c005055a22040118005055a006c003820b13de1b347228a1312fa2eb46b58027009d00ee0048c1c8017002c6b3803b0046002461183ed007e0054690801300a6000c6b9824b0036105c0988aa4802b00540048c22802b00ec011805300160e5c6b3400b80a600fc00a80031ae600ec011800b0496006a01fc0530076008c0018d731762010c6b38cdb00321b8c40d8d21007e362201dc8d3007501262fb8064808b06cc00740438012308c1c88e4b09da057a005c00b00a501060258cbe80631e4c14d80768057018401540298bee17d46c24017811a000c68a400f80520012006cd911b7636e46de8db70c7e0b42005c4931d4a231423d400980b60024019800b0a1e011423e400b8016235c007400b8012016c019801101ee01a4005889705820034003807304e621aa006c06902aa051427f8881001a225c167806902aa0514431801704fe02bc040871501d218d418480d4801b1e5c38b830080170aa40aa8069002e002c3cb830109ca01cc24c80c107fe028a005c2a904fe0a0c0058093001a109c05f80c107fe12642b48e5905ea0aa400684270182002c04980bf07fe010424c400d8016024c240805b00320a0c1398881001203dc00b8207043e00c4040825d04c213fc2a783e70932133c27185bb00aa01ec4c38006801703dc141827f05520d040aa8069002e0124006821f00620c84040825d04c204fc1ed800b0ef60afc2dd8e16801b05540348017084e003406088e71d6a01061908924806700440114031807223f407b8207058201a40aa8145000e00c4139808a806309b40218e58801f002402d80f702aa01a4019802307fa027a004c00f00120c040aa806904da235c18882b1015d003e0048797060213941e5815500d2005c00784a5092609bc1368071058219340a284ed0141003e1e580090f2e0204297895f00d2003c27784cd00e201e4018400f801209bc160826d01020f9c1978797060213940aa8069002e193476f8839040e095413080a11c8e13b42088145001e190c2f1400982aa01a413f8283062202bc040832100ba014408183cb02aa01a400b80090ae215e42b484e7008205b438a811704c210144ce8ee90196161c2f040418ad215c478e89fc801301440818155002e021413f805102060f2c020806902aa051402f806902aa051447e801703aa0c2c00481271285017e00b899d0806100402480b91dd2247c2ac855b11c901061e5805d00a20554034801709da017c2a788970582018c4ce806700820282033c0510206055400b81d480c70f2c028805d00be15ac4f6405f8a5202e428a8401010e3c7a02ec05102060a0c13f827301ee0554034801708fa0c4427680af080e0204007805e80a30a0c13f806902aa014418880af01020f9c00b80930922124c153848100b6004400c8273079603dc20280f308ae3b7c103825d00c601546908d130bea017202acf2f1ace19f437e405181260a0c13f83cb01ee05540348017012a0154004800f105e023c03382cf00a202bc04c80f106a23b7c12e8062812b0a0c07b852f013a02fa02ac0930796025404c828304fe05540348017133a125402a80b90a1605ac0338145059e152c05780e90e2a095406a4099850609fc0aa806909320c442bc80af080a020204ac093012a126404c899c813f02a404ec081043d026607b8007079609cc047873300cd025602d80110126055403480170af2125410483e70056024c2b4848102aa)) (q (ReplayFast.packedGroup 5 0x173c16f86a50f821cbc13c40038422001400183f50b0a383431b87631e461b343d487070712173c0c382a303a6284c340803c800b0fd404b8e0d0c6e1d8c79187a90e0e173c0c382a303a5000e00080030022012c03740038002000c004892a8007000400280030012001c005800d1b6e0fb44a98bbf01c200d46e0400d800627cc005800700120fb44a9800d008e2f0a006c00707da002c002828501c2011c08d8dc880170004003800300c2008c6b5803f0031001e00086e30ba1001600285f700c20064002802f03bd001600080611ad600046e185f30009000e00083cb0006002c5df8009186601846b58341003a0ecc64b80dd000e08442c286cd00fa09f414288ac80170184232827d0796000c005859300420a1400481048017002c0068f7d0796000c0038d6d01fa0cd2006c0010902003407e81fa801b164c73b801e8017018401a8464800f00044408056800b00bc6e240038022000400180230096141400080050006008c012804b006201d4139800c80070004001804b076a254a002c01100060004304804a800701bc000c0110026000c00080190bea00b40054003800600040028d71003217cc0094005800e083400080050036000c3e280170eba04d401180330a1a0a2c357854709360dd42088833044e154c031840e806700042d84017800e1c1c35b87ba80271f14003400f8c0618142ed4007800a001c371800900c200040098023001e001400d8003054e16c42bf805d1ab5004e007806100020064009817b0b55004e0078001050a083c160801d1e66081c0cd85170ac9003e03080010032083c337858701ca008c00782c109620b5402180eb0015003e03080010032001410784d50fc20c1c337858701ca008c07f816d050a202c00e801b09da237400581390bea19f400488d70456102405788d913862184058899a800b004400080050012003c0098017054e002a00bc0011812211c00c401380120014000800f1812084400c802300be0af4181400f80020064007802300be0c0c2fa867d07ce22ca007c00f00121dd40008019054e002c2fa867d00262d844c0881b183d004e4bd87b30e0e2782007c009000a088400080130422005c02d8873001e0f2c11583d3081213b400c847d054e230c00582eb0739003e000800e802f004c002800100d2005c4698032802700240008005183230243c2800f91a6008a002c0050026092a002c6330002003c0028022801f000400c8009001e306410880371aca17cc2918059001500de40585750006083c142866f003a1f8426a81090b0e0154109805102e2109411d8434801f00041158019056e1adc007803700d2) (q (ReplayFast.packedGroup 3 0xb5410380b71e65001e0038005000200aa003c005000e0004030896100a5001e0028009000e000414280610076155c13740078002018400340098bfa002c07e800500c200243078bf88017001403084830031001e2fa8d80800b0044000808d01fa0102001c001000e000c0028d5e800f1f140248001003217cc0148a151b05000e00180058f8a17dc00c4003800200ec000800307ea060410880050d9638443d48b03121a08040d386a3048a0be432e80150f7a3cbc00781f70fca1c9c11a80ad08d6009a002c00307ea08443a5834f001e00143d986b704221c0c033818a800b1c0c0c5818705460fd43a5834b0d46) (ReplayFast.packedGroup 1 0x110002000c0024001800e000402540078302001600386e30009001e003800500020a1405d802f043209b413780450582)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32217 : (runProg 6 (evenMask 217) (s32217,get4 s32217 0) p32217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h54 h74 h75 h77 h85 h89 h115 h118 h119 h121 h122
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s32217 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4512,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5860,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1963,(R Z6925 u75 75),Z1963,Z1963⟩,Z2950⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z4926,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u89 Z1338 89),Z6135,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2136,(R Z7104 u122 122),Z2136,Z2136⟩,Z3181⟩,⟨⟨(R u74 Z498 74),Z5380,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1580 32),Z6448,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u77 Z2331 77),(R (R Z7380 u75 75) u122 122),(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3489⟩,⟨⟨Z883,Z5669,Z883,Z883⟩,⟨Z1813,Z6746,Z1813,Z1813⟩,⟨(R u112 Z2485 112),(R Z7615 u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4753,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5956,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u119 Z2009 119),Z6969,(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3018⟩,⟨⟨Z294,Z5058,Z294,Z294⟩,⟨(R u32 Z1420 32),(R Z6254 u75 75),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2199,Z7145,Z2199,Z2199⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z565,Z5422,Z565,Z565⟩,⟨(R u96 Z1645 96),Z6574,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2361 48),Z7500,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3522⟩,⟨⟨(R Z934 u81 81),Z5723,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1844,Z6800,Z1844,Z1844⟩,⟨(R (R Z2649 u50 50) u51 51),Z7747,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3771⟩⟩,⟨⟨⟨Z172,Z4801,Z172,Z172⟩,⟨(R Z1195 u85 85),Z6008,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2038 48),Z7016,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3056⟩,⟨⟨Z331,Z5164,Z331,Z331⟩,⟨Z1466,Z6352,Z1466,Z1466⟩,⟨Z2236,(R Z7310 u75 75),Z2236,Z2236⟩,Z3339⟩,⟨⟨(R u77 Z664 77),Z5486,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6642 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2408 48),(R Z7543 u122 122),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3618⟩,⟨⟨Z990,Z5776,Z990,Z990⟩,⟨Z1866,Z6850,Z1866,Z1866⟩,⟨(R u113 Z2724 113),Z7776,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3832⟩⟩,⟨⟨⟨Z191,Z4874,Z191,Z191⟩,⟨(R u96 Z1242 96),Z6076,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),(R Z7066 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3117⟩,⟨⟨Z377,Z5309,Z377,Z377⟩,⟨(R u32 Z1533 32),Z6397,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2279 112),(R Z7355 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3432⟩,⟨⟨Z741,Z5574,Z741,Z741⟩,⟨Z1760,Z6718,Z1760,Z1760⟩,⟨(R u48 Z2462 48),Z7591,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3656⟩,⟨⟨Z1022,Z5814,Z1022,Z1022⟩,⟨Z1920,(R Z6882 u122 122),Z1920,Z1920⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7815 u122 122),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4676,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u54 (R u21 Z1099 21) 54),Z5865,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R Z1973 u118 118),Z6946,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2959⟩,⟨⟨Z277,Z4937,Z277,Z277⟩,⟨Z1360,Z6145,Z1360,Z1360⟩,⟨(R Z2162 u10 10),Z7129,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R (R Z3210 u118 118) u122 122)⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5389,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1600 96),Z6540,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u77 Z2336 77),(R Z7386 u75 75),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3498⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5679,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1818,(R Z6770 u75 75),Z1818,Z1818⟩,⟨(R u113 Z2509 113),Z7622,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R Z5968 u75 75),Z1148,Z1148⟩,⟨(R u119 Z2015 119),Z6995,(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R Z3025 u51 51)⟩,⟨⟨Z298,Z5088,Z298,Z298⟩,⟨(R u32 Z1431 32),(R Z6264 u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2204,Z7151,Z2204,Z2204⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z591 u10 10),Z5453,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1649 96),(R Z6592 u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),Z7525,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3540⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5750,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1848,Z6808,Z1848,Z1848⟩,⟨Z2666,Z7753,Z2666,Z2666⟩,Z3794⟩⟩,⟨⟨⟨Z176,Z4807,Z176,Z176⟩,⟨(R u32 Z1212 32),Z6030,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2047 48),Z7025,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3078⟩,⟨⟨Z343,Z5188,Z343,Z343⟩,⟨(R u89 (R u77 Z1498 77) 89),Z6366,(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨(R Z2240 u75 75),(R Z7314 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3372⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5498,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6652,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R Z7549 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3633⟩,⟨⟨Z997,Z5785,Z997,Z997⟩,⟨Z1870,Z6857,Z1870,Z1870⟩,⟨(R u54 Z2754 54),(R Z7784 u122 122),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3852⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4901,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R u89 Z1281 89),Z6096,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u9 Z2090 9),Z7086,(R u9 Z2090 9),(R u9 Z2090 9)⟩,(R Z3126 u53 53)⟩,⟨⟨Z382,Z5313,Z382,Z382⟩,⟨(R u96 Z1548 96),Z6409,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2287 112),(R Z7361 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3437⟩,⟨⟨(R u77 Z764 77),Z5583,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1765,Z6725,Z1765,Z1765⟩,⟨(R u112 Z2473 112),Z7597,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3663⟩,⟨⟨Z1027,Z5834,Z1027,Z1027⟩,⟨(R u54 Z1927 54),Z6891,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2865 u55 55),Z7821,(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4732,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u54 (R u21 Z1105 21) 54),Z5870,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1977,Z6952,Z1977,Z1977⟩,(R Z2968 u50 50)⟩,⟨⟨Z284,Z4962,Z284,Z284⟩,⟨(R u89 Z1388 89),Z6164,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u74 Z2169 74),Z7135,(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R Z3236 u55 55)⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5405,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1604 96),Z6548,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u77 Z2340 77),(R Z7397 u75 75),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3505⟩,⟨⟨Z922,Z5693,Z922,Z922⟩,⟨Z1822,(R (R Z6776 u75 75) u122 122),Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z7733,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3760⟩⟩,⟨⟨⟨Z141,Z4768,Z141,Z141⟩,⟨(R u21 Z1160 21),Z5980,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u119 Z2019 119),Z7001,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3044⟩,⟨⟨Z309,Z5101,Z309,Z309⟩,⟨(R u96 Z1445 96),(R Z6272 u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2214,Z7157,Z2214,Z2214⟩,Z3320⟩,⟨⟨(R Z616 u75 75),Z5474,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1653 96),Z6604,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),Z7531,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3589⟩,⟨⟨Z968,Z5757,Z968,Z968⟩,⟨Z1853,Z6817,Z1853,Z1853⟩,⟨Z2673,(R Z7766 u122 122),Z2673,Z2673⟩,Z3816⟩⟩,⟨⟨⟨Z183,Z4817,Z183,Z183⟩,⟨(R u32 Z1219 32),Z6048,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),(R Z7054 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3104 u122 122)⟩,⟨⟨Z348,Z5202,Z348,Z348⟩,⟨(R u89 Z1505 89),Z6372,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2253 48),(R Z7322 u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3384⟩,⟨⟨(R Z695 u13 13),Z5504,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1749,(R Z6704 u122 122),Z1749,Z1749⟩,⟨(R u112 Z2432 112),Z7555,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3641⟩,⟨⟨Z1010,Z5798,Z1010,Z1010⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6863,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z7796,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩,Z3860⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4905,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z6108 u75 75),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u9 Z2099 9),(R Z7092 u122 122),(R u9 Z2099 9),(R u9 Z2099 9)⟩,(R Z3152 u121 121)⟩,⟨⟨Z391,Z5325,Z391,Z391⟩,⟨(R u96 Z1558 96),Z6418,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2306,(R (R Z7367 u75 75) u122 122),Z2306,Z2306⟩,Z3455⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5608,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6732 u75 75),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),Z7603,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3670⟩,⟨⟨Z1036,Z5845,Z1036,Z1036⟩,⟨(R u54 Z1934 54),Z6895,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R Z2892 u118 118),Z7832,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4736,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,Z5914,Z1133,Z1133⟩,⟨Z1992,Z6961,Z1992,Z1992⟩,Z3000⟩,⟨⟨Z289,Z5028,Z289,Z289⟩,⟨(R u89 Z1399 89),(R Z6240 u75 75),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2183 u122 122),Z7139,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u119 Z3255 119)⟩,⟨⟨Z519,Z5414,Z519,Z519⟩,⟨(R u32 Z1636 32),Z6568,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2350 48),Z7494,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3515⟩,⟨⟨Z927,Z5704,Z927,Z927⟩,⟨Z1833,Z6796,Z1833,Z1833⟩,⟨Z2645,Z7739,Z2645,Z2645⟩,Z3764⟩⟩,⟨⟨⟨Z161,Z4784,Z161,Z161⟩,⟨(R u119 Z1181 119),Z6000,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2023 119),Z7008,(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R (R Z3049 u115 115) u121 121)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5140,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1452 96),(R Z6288 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2226,(R Z7170 u122 122),Z2226,Z2226⟩,Z3331⟩,⟨⟨(R u77 Z653 77),Z5478,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1657 96),Z6624,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),Z7537,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3613⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5768,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1858,Z6846,Z1858,Z1858⟩,⟨(R Z2678 u115 115),Z7770,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3827⟩⟩,⟨⟨⟨Z187,Z4859,Z187,Z187⟩,⟨(R u96 Z1235 96),Z6068,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2070 112),(R Z7060 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3109⟩,⟨⟨Z352,Z5283,Z352,Z352⟩,⟨(R u32 Z1521 32),Z6380,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2269 112),(R (R Z7329 u75 75) u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3394⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z5508,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨Z1754,Z6712,Z1754,Z1754⟩,⟨(R u112 Z2436 112),Z7566,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3647⟩,⟨⟨Z1017,Z5809,Z1017,Z1017⟩,⟨Z1901,(R Z6871 u122 122),Z1901,Z1901⟩,⟨(R u119 Z2829 119),Z7802,(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z3865⟩⟩,⟨⟨⟨Z263,Z4915,Z263,Z263⟩,⟨(R (R Z1330 u10 10) u25 25),Z6130,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R Z2130 u121 121),Z7098,(R Z2130 u121 121),(R Z2130 u121 121)⟩,(R Z3157 u121 121)⟩,⟨⟨Z404,Z5362,Z404,Z404⟩,⟨(R u32 Z1574 32),Z6424,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2326,(R Z7371 u75 75),Z2326,Z2326⟩,Z3464⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5645,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1798,Z6740,Z1798,Z1798⟩,⟨(R u112 Z2481 112),(R Z7609 u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3704⟩,⟨⟨Z1040,Z5852,Z1040,Z1040⟩,⟨Z1954,(R Z6919 u75 75),Z1954,Z1954⟩,(R u49 Z2904 49),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4532,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5862,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1968,(R Z6926 u75 75),Z1968,Z1968⟩,Z2952⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z4928,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u89 (R u74 Z1339 74) 89),Z6138,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2144,Z7105,Z2144,Z2144⟩,(R (R Z3205 u118 118) u122 122)⟩,⟨⟨(R u74 Z501 74),Z5381,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1581 32),Z6534,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2332,(R Z7381 u75 75),Z2332,Z2332⟩,Z3491⟩,⟨⟨Z894,Z5670,Z894,Z894⟩,⟨(R Z1814 u115 115),Z6747,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u112 Z2487 112),Z7616,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4754,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5957,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2010,Z6970,Z2010,Z2010⟩,(R Z3020 u51 51)⟩,⟨⟨Z295,Z5064,Z295,Z295⟩,⟨(R u32 Z1424 32),(R Z6258 u75 75),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2200,Z7146,Z2200,Z2200⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z587 u10 10),Z5427,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1646 96),Z6575,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),Z7522,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3524⟩,⟨⟨Z936,Z5743,Z936,Z936⟩,⟨Z1845,(R Z6803 u122 122),Z1845,Z1845⟩,⟨(R (R Z2650 u50 50) u51 51),Z7748,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3773⟩⟩,⟨⟨⟨Z173,Z4803,Z173,Z173⟩,⟨(R u32 Z1206 32),(R Z6020 u122 122),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2041 48),(R Z7019 u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3061⟩,⟨⟨Z333,Z5166,Z333,Z333⟩,⟨(R u21 Z1475 21),Z6362,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R Z2237 u75 75),(R Z7311 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3341⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5494,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6644 u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2409 48),Z7544,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3619⟩,⟨⟨Z991,Z5779,Z991,Z991⟩,⟨Z1867,(R Z6853 u122 122),Z1867,Z1867⟩,⟨(R u54 Z2748 54),(R Z7779 u122 122),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3842⟩⟩,⟨⟨⟨Z192,Z4875,Z192,Z192⟩,⟨(R u96 Z1244 96),Z6078,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,(R Z7067 u75 75),Z2083,Z2083⟩,Z3118⟩,⟨⟨Z378,Z5310,Z378,Z378⟩,⟨(R u32 Z1535 32),Z6398,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),(R Z7356 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3433⟩,⟨⟨Z742,Z5576,Z742,Z742⟩,⟨Z1761,Z6721,Z1761,Z1761⟩,⟨(R u48 Z2465 48),(R Z7594 u122 122),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3658⟩,⟨⟨Z1023,Z5815,Z1023,Z1023⟩,⟨Z1922,(R Z6885 u75 75),Z1922,Z1922⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7816 u122 122),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1101 21),Z5866,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1974 u118 118),Z6949,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2962⟩,⟨⟨Z281,Z4938,Z281,Z281⟩,⟨Z1369,Z6148,Z1369,Z1369⟩,⟨Z2164,Z7130,Z2164,Z2164⟩,Z3211⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5391,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1601 96),Z6542,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u77 Z2337 77),(R Z7387 u75 75),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3500⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5682,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1819,(R Z6771 u75 75),Z1819,Z1819⟩,⟨(R u113 Z2516 113),(R Z7630 u122 122),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4760,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1149 21),Z5974,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2016,(R Z6998 u122 122),Z2016,Z2016⟩,Z3031⟩,⟨⟨Z299,Z5092,Z299,Z299⟩,⟨(R u32 Z1432 32),(R Z6266 u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2205,Z7152,Z2205,Z2205⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u74 Z605 74),Z5459,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1650 96),Z6596,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),(R Z7528 u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3564⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5751,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1850,Z6810,Z1850,Z1850⟩,⟨Z2667,(R Z7756 u122 122),Z2667,Z2667⟩,Z3799⟩⟩,⟨⟨⟨Z177,Z4808,Z177,Z177⟩,⟨(R u32 Z1215 32),(R Z6038 u75 75),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),(R Z7034 u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3086⟩,⟨⟨Z344,Z5189,Z344,Z344⟩,⟨(R u89 Z1499 89),Z6367,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R Z2241 u75 75),(R (R Z7317 u75 75) u122 122),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3375⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5501,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6664 u122 122),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z7550,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3635⟩,⟨⟨Z999,Z5786,Z999,Z999⟩,⟨Z1871,(R Z6860 u122 122),Z1871,Z1871⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z7786,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4902,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6098,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u9 Z2093 9),Z7087,(R u9 Z2093 9),(R u9 Z2093 9)⟩,(R Z3127 u53 53)⟩,⟨⟨Z383,Z5322,Z383,Z383⟩,⟨(R u96 Z1549 96),Z6412,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2292,(R Z7362 u75 75),Z2292,Z2292⟩,Z3451⟩,⟨⟨(R u77 Z765 77),Z5585,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1770,(R Z6728 u122 122),Z1770,Z1770⟩,⟨(R u112 Z2474 112),Z7598,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3665⟩,⟨⟨Z1030,Z5835,Z1030,Z1030⟩,⟨(R u54 Z1930 54),Z6892,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u119 Z2872 119),Z7822,(R u119 Z2872 119),(R u119 Z2872 119)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u54 Z1113 54),Z5871,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1978,Z6953,Z1978,Z1978⟩,(R Z2970 u50 50)⟩,⟨⟨Z286,Z4971,Z286,Z286⟩,⟨(R u89 Z1390 89),Z6168,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u74 Z2171 74),Z7136,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u119 Z3248 119)⟩,⟨⟨(R u9 Z513 9),Z5408,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1605 96),(R Z6558 u122 122),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u77 Z2341 77),Z7491,(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3506⟩,⟨⟨Z924,Z5697,Z924,Z924⟩,⟨Z1825,(R Z6777 u75 75),Z1825,Z1825⟩,⟨(R u113 Z2558 113),Z7734,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3761⟩⟩,⟨⟨⟨Z158,Z4769,Z158,Z158⟩,⟨(R u21 Z1162 21),Z5992,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u119 Z2020 119),Z7002,(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R (R Z3046 u115 115) u121 121)⟩,⟨⟨Z310,Z5106,Z310,Z310⟩,⟨(R u96 Z1446 96),(R (R Z6282 u75 75) u122 122),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2217,(R Z7160 u122 122),Z2217,Z2217⟩,Z3322⟩,⟨⟨(R u77 Z647 77),Z5475,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1654 96),Z6606,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),Z7532,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3591⟩,⟨⟨Z970,Z5758,Z970,Z970⟩,⟨Z1854,Z6841,Z1854,Z1854⟩,⟨(R Z2675 u115 115),(R Z7767 u122 122),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3817⟩⟩,⟨⟨⟨Z184,Z4829,Z184,Z184⟩,⟨(R u32 Z1221 32),Z6052,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),(R Z7055 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3105⟩,⟨⟨Z349,Z5213,Z349,Z349⟩,⟨(R u77 Z1508 77),Z6374,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2254 48),(R Z7323 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3385⟩,⟨⟨(R Z697 u10 10),Z5505,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1751,(R Z6705 u122 122),Z1751,Z1751⟩,⟨(R u112 Z2433 112),Z7556,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3642⟩,⟨⟨Z1014,Z5800,Z1014,Z1014⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6866 u122 122),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2816 119),Z7797,(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z3861⟩⟩,⟨⟨⟨Z247,Z4906,Z247,Z247⟩,⟨Z1307,Z6114,Z1307,Z1307⟩,⟨(R u9 Z2102 9),Z7093,(R u9 Z2102 9),(R u9 Z2102 9)⟩,(R Z3153 u121 121)⟩,⟨⟨Z395,Z5353,Z395,Z395⟩,⟨(R u96 Z1559 96),Z6419,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2312,(R Z7368 u75 75),Z2312,Z2312⟩,Z3456⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5621,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6734,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),Z7604,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3697⟩,⟨⟨Z1037,Z5848,Z1037,Z1037⟩,⟨(R u54 Z1941 54),(R Z6898 u122 122),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u49 Z2895 49),(R Z7840 u122 122),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4742,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1138,Z5922,Z1138,Z1138⟩,⟨Z2004,Z6962,Z2004,Z2004⟩,Z3005⟩,⟨⟨Z291,Z5042,Z291,Z291⟩,⟨(R u89 Z1401 89),(R Z6241 u75 75),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2189,(R Z7142 u122 122),Z2189,Z2189⟩,Z3260⟩,⟨⟨Z522,Z5415,Z522,Z522⟩,⟨(R u32 Z1642 32),Z6570,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),Z7495,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3517⟩,⟨⟨(R Z930 u81 81),Z5706,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1834,Z6797,Z1834,Z1834⟩,⟨Z2646,Z7740,Z2646,Z2646⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4790,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u119 Z1184 119),Z6002,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2025,Z7009,Z2025,Z2025⟩,(R (R Z3051 u115 115) u121 121)⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5148,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1456 96),(R Z6290 u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2227,(R Z7171 u122 122),Z2227,Z2227⟩,Z3333⟩,⟨⟨(R u77 Z654 77),Z5479,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1658 96),Z6628,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),Z7538,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3614⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5770,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1859,Z6847,Z1859,Z1859⟩,⟨(R Z2679 u115 115),(R Z7773 u122 122),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3829⟩⟩,⟨⟨⟨Z188,Z4868,Z188,Z188⟩,⟨(R u96 Z1236 96),Z6070,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2071 112),(R Z7061 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3111⟩,⟨⟨Z353,Z5284,Z353,Z353⟩,⟨(R u32 Z1522 32),(R Z6390 u122 122),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2273 112),(R Z7331 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3395⟩,⟨⟨(R u77 Z705 77),Z5526,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1755,Z6713,Z1755,Z1755⟩,⟨(R u112 Z2437 112),Z7588,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3649⟩,⟨⟨Z1018,Z5811,Z1018,Z1018⟩,⟨Z1905,Z6872,Z1905,Z1905⟩,⟨(R u119 Z2833 119),(R Z7805 u122 122),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3866⟩⟩,⟨⟨⟨Z267,Z4921,Z267,Z267⟩,⟨(R Z1333 u10 10),Z6132,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2133 u73 73) u121 121),Z7099,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3158⟩,⟨⟨Z405,Z5373,Z405,Z405⟩,⟨(R u32 Z1575 32),Z6426,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2327,(R Z7375 u75 75),Z2327,Z2327⟩,Z3465⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5649,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1800,Z6741,Z1800,Z1800⟩,⟨(R u112 Z2482 112),Z7610,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3708⟩,⟨⟨Z1041,Z5857,Z1041,Z1041⟩,⟨Z1955,(R Z6922 u75 75),Z1955,Z1955⟩,(R u49 Z2907 49),Z4336⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5863,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1971 u118 118),(R Z6930 u75 75),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2956⟩,⟨⟨Z275,Z4929,Z275,Z275⟩,⟨(R u89 (R u74 Z1341 74) 89),Z6140,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2153,Z7106,Z2153,Z2153⟩,(R (R Z3206 u118 118) u122 122)⟩,⟨⟨(R u74 Z504 74),Z5386,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1582 32),Z6536,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2333,(R Z7382 u75 75),Z2333,Z2333⟩,Z3495⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5671,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1815 u115 115),(R Z6765 u75 75),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z7617,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5960,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u119 Z2013 119),Z6992,(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R Z3021 u51 51)⟩,⟨⟨Z296,Z5065,Z296,Z296⟩,⟨(R u32 Z1426 32),(R Z6260 u75 75),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2201,(R Z7149 u122 122),Z2201,Z2201⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z588 u10 10),Z5434,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1647 96),Z6576,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),Z7523,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3525⟩,⟨⟨Z941,Z5748,Z941,Z941⟩,⟨Z1846,Z6804,Z1846,Z1846⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7751 u122 122),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3774⟩⟩,⟨⟨⟨Z174,Z4804,Z174,Z174⟩,⟨(R u32 Z1209 32),Z6024,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2044 48),Z7020,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3075⟩,⟨⟨Z336,Z5167,Z336,Z336⟩,⟨(R u21 Z1481 21),Z6364,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R Z2238 u75 75),(R Z7312 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3352⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5495,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨Z1712,Z6648,Z1712,Z1712⟩,⟨(R u48 Z2410 48),Z7545,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3620⟩,⟨⟨Z992,Z5780,Z992,Z992⟩,⟨Z1868,Z6855,Z1868,Z1868⟩,⟨(R u54 Z2749 54),Z7780,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3847⟩⟩,⟨⟨⟨Z193,Z4899,Z193,Z193⟩,⟨(R u96 Z1245 96),Z6080,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,Z7082,Z2084,Z2084⟩,Z3121⟩,⟨⟨Z379,Z5311,Z379,Z379⟩,⟨(R u96 Z1546 96),Z6399,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),(R (R Z7359 u75 75) u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3434⟩,⟨⟨(R Z747 u13 13),Z5577,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1762,Z6722,Z1762,Z1762⟩,⟨(R u48 Z2471 48),Z7595,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3660⟩,⟨⟨Z1024,Z5816,Z1024,Z1024⟩,⟨Z1923,Z6887,Z1923,Z1923⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7817,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4720,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u54 (R u21 Z1102 21) 54),Z5867,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R Z1975 u118 118),Z6950,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z2965⟩,⟨⟨Z282,Z4952,Z282,Z282⟩,⟨Z1378,(R Z6160 u122 122),Z1378,Z1378⟩,⟨(R u74 Z2166 74),Z7131,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3234⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5401,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1602 96),Z6544,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2338,(R (R Z7395 u75 75) u122 122),Z2338,Z2338⟩,Z3501⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5685,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1820,(R Z6772 u75 75),Z1820,Z1820⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R Z7631 u122 122),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1151 21),Z5976,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u119 Z2017 119),Z6999,(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3032⟩,⟨⟨Z300,Z5093,Z300,Z300⟩,⟨(R u96 Z1440 96),(R Z6268 u75 75),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2208,(R Z7155 u122 122),Z2208,Z2208⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u74 Z606 74),Z5464,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1651 96),Z6600,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),Z7529,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3566⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5753,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1851,Z6811,Z1851,Z1851⟩,⟨Z2669,Z7757,Z2669,Z2669⟩,Z3810⟩⟩,⟨⟨⟨Z179,Z4810,Z179,Z179⟩,⟨(R u32 Z1216 32),(R Z6040 u75 75),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2050 48),(R Z7035 u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3087⟩,⟨⟨Z345,Z5192,Z345,Z345⟩,⟨(R u77 Z1502 77),Z6368,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2248 48),(R Z7318 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3378⟩,⟨⟨Z671,Z5502,Z671,Z671⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6668,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z7551,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3637⟩,⟨⟨Z1003,Z5787,Z1003,Z1003⟩,⟨Z1873,Z6861,Z1873,Z1873⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),(R Z7794 u122 122),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩,Z3855⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4903,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6100,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2095,Z7088,Z2095,Z2095⟩,(R Z3130 u53 53)⟩,⟨⟨Z385,Z5323,Z385,Z385⟩,⟨(R u96 Z1556 96),Z6414,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2295,(R Z7363 u75 75),Z2295,Z2295⟩,Z3452⟩,⟨⟨(R Z775 u75 75),Z5586,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6729,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z7599,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3666⟩,⟨⟨Z1031,Z5837,Z1031,Z1031⟩,⟨Z1931,Z6893,Z1931,Z1931⟩,⟨(R u119 Z2873 119),(R Z7830 u122 122),(R u119 Z2873 119),(R u119 Z2873 119)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4734,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u54 Z1114 54),Z5872,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1988,(R Z6956 u122 122),Z1988,Z1988⟩,(R Z2971 u50 50)⟩,⟨⟨Z287,Z5001,Z287,Z287⟩,⟨Z1395,(R Z6237 u75 75),Z1395,Z1395⟩,⟨(R u74 Z2177 74),Z7137,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u119 Z3251 119)⟩,⟨⟨(R u9 Z516 9),Z5409,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u96 Z1607 96),(R Z6560 u122 122),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2342,Z7492,Z2342,Z2342⟩,Z3509⟩,⟨⟨Z925,Z5702,Z925,Z925⟩,⟨Z1828,(R Z6778 u75 75),Z1828,Z1828⟩,⟨(R (R Z2574 u118 118) u122 122),Z7735,(R (R Z2574 u118 118) u122 122),(R (R Z2574 u118 118) u122 122)⟩,Z3762⟩⟩,⟨⟨⟨Z159,Z4775,Z159,Z159⟩,⟨(R Z1173 u55 55),Z5996,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2021,Z7003,Z2021,Z2021⟩,(R (R Z3047 u115 115) u121 121)⟩,⟨⟨Z320,Z5107,Z320,Z320⟩,⟨(R u96 Z1450 96),(R (R Z6284 u75 75) u122 122),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2218,Z7161,Z2218,Z2218⟩,Z3326⟩,⟨⟨(R u77 Z648 77),Z5476,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1655 96),Z6608,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2389 112),Z7533,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3594⟩,⟨⟨Z979,Z5759,Z979,Z979⟩,⟨Z1856,Z6842,Z1856,Z1856⟩,⟨(R Z2676 u115 115),Z7768,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3823⟩⟩,⟨⟨⟨Z185,Z4840,Z185,Z185⟩,⟨(R u96 Z1229 96),Z6062,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),(R Z7058 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3106⟩,⟨⟨Z350,Z5277,Z350,Z350⟩,⟨(R u89 (R u77 Z1511 77) 89),Z6376,(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨(R u48 Z2259 48),(R Z7324 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3388⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z5506,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,⟨Z1752,(R Z6707 u122 122),Z1752,Z1752⟩,⟨(R u112 Z2434 112),(R Z7564 u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3644⟩,⟨⟨Z1015,Z5803,Z1015,Z1015⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6867,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2817 119),(R Z7800 u122 122),(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z3862⟩⟩,⟨⟨⟨Z261,Z4912,Z261,Z261⟩,⟨Z1322,Z6116,Z1322,Z1322⟩,⟨(R Z2104 u33 33),Z7094,(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R Z3154 u121 121)⟩,⟨⟨Z401,Z5359,Z401,Z401⟩,⟨(R u96 Z1561 96),Z6420,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2317 u13 13),(R Z7369 u75 75),(R Z2317 u13 13),(R Z2317 u13 13)⟩,Z3458⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5624,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6735,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),Z7605,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3699⟩,⟨⟨Z1038,Z5849,Z1038,Z1038⟩,⟨(R u54 Z1943 54),Z6900,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u49 Z2898 49),(R Z7841 u122 122),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4745,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1142 u85 85),Z5930,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u119 Z2006 119),Z6964,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3006⟩,⟨⟨Z292,Z5053,Z292,Z292⟩,⟨(R Z1411 u75 75),(R Z6242 u75 75),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2191,Z7143,Z2191,Z2191⟩,Z3264⟩,⟨⟨(R u9 Z524 9),Z5416,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1643 96),Z6572,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2359 48),(R Z7498 u122 122),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3519⟩,⟨⟨(R Z932 u81 81),Z5707,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1837,Z6798,Z1837,Z1837⟩,⟨Z2647,Z7741,Z2647,Z2647⟩,Z3767⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4793,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u119 Z1192 119),Z6004,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2030,(R Z7013 u122 122),Z2030,Z2030⟩,Z3052⟩,⟨⟨Z329,Z5157,Z329,Z329⟩,⟨(R u96 Z1457 96),(R Z6292 u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2229,Z7172,Z2229,Z2229⟩,Z3335⟩,⟨⟨(R u77 Z658 77),Z5480,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6630,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2404 48),Z7539,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3615⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5772,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1860,Z6848,Z1860,Z1860⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7774,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3830⟩⟩,⟨⟨⟨Z189,Z4870,Z189,Z189⟩,⟨(R u96 Z1238 96),Z6072,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),(R Z7062 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3112⟩,⟨⟨Z354,Z5298,Z354,Z354⟩,⟨(R u32 Z1523 32),(R Z6392 u122 122),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2274 112),(R Z7353 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3397⟩,⟨⟨(R u77 Z706 77),Z5529,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1758,(R Z6715 u75 75),Z1758,Z1758⟩,⟨(R u48 Z2457 48),Z7589,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3651⟩,⟨⟨Z1019,Z5812,Z1019,Z1019⟩,⟨Z1918,Z6873,Z1918,Z1918⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7806,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4922,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u89 Z1335 89),Z6133,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7100,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,(R u54 Z3163 54)⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5376,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1576 32),Z6428,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u77 Z2328 77),(R Z7376 u75 75),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3467⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5652,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1809,Z6742,Z1809,Z1809⟩,⟨(R u112 Z2483 112),Z7611,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3710⟩,⟨⟨(R u21 Z1044 21),Z5858,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1957,(R Z6923 u75 75),Z1957,Z1957⟩,(R u49 Z2910 49),Z4348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4660,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,Z5864,Z1095,Z1095⟩,⟨Z1972,(R Z6931 u75 75),Z1972,Z1972⟩,Z2958⟩,⟨⟨Z276,Z4932,Z276,Z276⟩,⟨(R u74 Z1347 74),Z6142,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2159 u10 10),Z7128,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R Z3207 u122 122)⟩,⟨⟨(R u74 Z505 74),Z5388,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1599 96),Z6538,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u77 Z2334 77),(R (R Z7385 u75 75) u122 122),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3496⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5678,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1817 u115 115),(R Z6769 u75 75),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u113 Z2507 113),(R Z7620 u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1147 u118 118),(R Z5966 u75 75),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2014,Z6994,Z2014,Z2014⟩,(R Z3023 u51 51)⟩,⟨⟨Z297,Z5067,Z297,Z297⟩,⟨(R u32 Z1430 32),(R Z6262 u75 75),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2203,Z7150,Z2203,Z2203⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z590,Z5439,Z590,Z590⟩,⟨(R u96 Z1648 96),Z6580,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),Z7524,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3536⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5749,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1847,Z6805,Z1847,Z1847⟩,⟨(R (R Z2652 u50 50) u51 51),Z7752,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3793⟩⟩,⟨⟨⟨Z175,Z4805,Z175,Z175⟩,⟨(R u32 Z1210 32),Z6028,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2045 48),Z7021,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3077⟩,⟨⟨Z342,Z5171,Z342,Z342⟩,⟨(R (R Z1489 u13 13) u25 25),Z6365,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R Z2239 u75 75),(R Z7313 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3357⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5497,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨Z1723,Z6650,Z1723,Z1723⟩,⟨(R u48 Z2411 48),Z7546,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3632⟩,⟨⟨Z993,Z5784,Z993,Z993⟩,⟨Z1869,Z6856,Z1869,Z1869⟩,⟨(R u54 Z2750 54),Z7781,(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4900,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1247 96),(R Z6092 u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u9 Z2087 9),Z7085,(R u9 Z2087 9),(R u9 Z2087 9)⟩,Z3124⟩,⟨⟨Z380,Z5312,Z380,Z380⟩,⟨(R u96 Z1547 96),Z6400,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2286 112),(R Z7360 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3436⟩,⟨⟨(R Z748 u13 13),Z5582,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1763,Z6724,Z1763,Z1763⟩,⟨(R u112 Z2472 112),Z7596,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3661⟩,⟨⟨Z1025,Z5832,Z1025,Z1025⟩,⟨Z1924,Z6888,Z1924,Z1924⟩,⟨Z2840,(R Z7820 u122 122),Z2840,Z2840⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4728,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u54 (R u21 Z1104 21) 54),Z5869,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R Z1976 u118 118),Z6951,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R Z2967 u50 50)⟩,⟨⟨Z283,Z4957,Z283,Z283⟩,⟨Z1380,Z6162,Z1380,Z1380⟩,⟨Z2167,(R Z7134 u122 122),Z2167,Z2167⟩,(R Z3235 u55 55)⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5404,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1603 96),Z6546,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u77 Z2339 77),(R (R Z7396 u75 75) u122 122),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3503⟩,⟨⟨Z920,Z5692,Z920,Z920⟩,⟨Z1821,(R Z6773 u75 75),Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z7632,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3759⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4767,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u21 Z1159 21),Z5978,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2018,Z7000,Z2018,Z2018⟩,Z3035⟩,⟨⟨Z308,Z5094,Z308,Z308⟩,⟨(R u96 Z1444 96),(R Z6270 u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2209,Z7156,Z2209,Z2209⟩,Z3318⟩,⟨⟨Z611,Z5473,Z611,Z611⟩,⟨(R u96 Z1652 96),Z6601,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),Z7530,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3570⟩,⟨⟨Z967,Z5755,Z967,Z967⟩,⟨Z1852,(R Z6815 u122 122),Z1852,Z1852⟩,⟨Z2672,Z7758,Z2672,Z2672⟩,Z3813⟩⟩,⟨⟨⟨Z180,Z4812,Z180,Z180⟩,⟨(R u32 Z1218 32),Z6046,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),Z7036,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3101 u122 122)⟩,⟨⟨Z347,Z5193,Z347,Z347⟩,⟨(R u89 (R u77 Z1504 77) 89),Z6370,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨(R u48 Z2249 48),(R Z7319 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3380⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5503,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6672,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R Z7554 u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3639⟩,⟨⟨Z1005,Z5788,Z1005,Z1005⟩,⟨(R (R Z1892 u33 33) u53 53),Z6862,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),(R Z7795 u122 122),(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4904,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6106 u75 75),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u9 Z2096 9),Z7089,(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3147⟩,⟨⟨Z386,Z5324,Z386,Z386⟩,⟨(R u96 Z1557 96),Z6417,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2300,(R Z7364 u75 75),Z2300,Z2300⟩,Z3454⟩,⟨⟨Z777,Z5597,Z777,Z777⟩,⟨(R (R Z1787 u3 3) u33 33),Z6730,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2476 112),(R Z7602 u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3668⟩,⟨⟨Z1034,Z5841,Z1034,Z1034⟩,⟨(R u54 Z1932 54),Z6894,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u119 Z2876 119),(R Z7831 u122 122),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4735,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u54 Z1115 54),(R Z5891 u75 75),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1990,Z6957,Z1990,Z1990⟩,Z2999⟩,⟨⟨Z288,Z5023,Z288,Z288⟩,⟨(R u89 Z1397 89),(R Z6238 u75 75),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u74 Z2180 74),Z7138,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u119 Z3252 119)⟩,⟨⟨Z518,Z5413,Z518,Z518⟩,⟨(R u96 Z1608 96),Z6564,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2349 48),Z7493,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3512⟩,⟨⟨Z926,Z5703,Z926,Z926⟩,⟨Z1831,Z6793,Z1831,Z1831⟩,⟨Z2628,(R Z7738 u122 122),Z2628,Z2628⟩,Z3763⟩⟩,⟨⟨⟨Z160,Z4778,Z160,Z160⟩,⟨Z1180,Z5998,Z1180,Z1180⟩,⟨(R u119 Z2022 119),(R Z7006 u122 122),(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R Z3048 u121 121)⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5137,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1451 96),(R Z6285 u75 75),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2223,Z7162,Z2223,Z2223⟩,Z3328⟩,⟨⟨(R u77 Z652 77),Z5477,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1656 96),(R Z6620 u122 122),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2390 112),(R Z7536 u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3595⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5760,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1857,(R Z6845 u122 122),Z1857,Z1857⟩,⟨(R Z2677 u115 115),Z7769,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3826⟩⟩,⟨⟨⟨Z186,Z4848,Z186,Z186⟩,⟨(R u96 Z1232 96),Z6064,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),(R Z7059 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3108⟩,⟨⟨Z351,Z5279,Z351,Z351⟩,⟨(R u32 Z1520 32),Z6378,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2261 48),(R Z7325 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3393⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z5507,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨Z1753,(R Z6708 u122 122),Z1753,Z1753⟩,⟨(R u112 Z2435 112),(R Z7565 u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3645⟩,⟨⟨Z1016,Z5807,Z1016,Z1016⟩,⟨Z1899,Z6868,Z1899,Z1899⟩,⟨(R u119 Z2823 119),Z7801,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3863⟩⟩,⟨⟨⟨Z262,Z4913,Z262,Z262⟩,⟨Z1325,Z6118,Z1325,Z1325⟩,⟨Z2110,Z7097,Z2110,Z2110⟩,(R Z3156 u121 121)⟩,⟨⟨Z403,Z5360,Z403,Z403⟩,⟨(R u32 Z1573 32),Z6422,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2318 u13 13),(R Z7370 u75 75),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3460⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5643,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1796,Z6738,Z1796,Z1796⟩,⟨(R u112 Z2480 112),Z7606,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3703⟩,⟨⟨Z1039,Z5850,Z1039,Z1039⟩,⟨Z1951,(R Z6918 u75 75),Z1951,Z1951⟩,⟨(R u49 Z2901 49),(R Z7852 u122 122),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4751,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5950,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2007,Z6965,Z2007,Z2007⟩,Z3009⟩,⟨⟨Z293,Z5056,Z293,Z293⟩,⟨(R u32 Z1418 32),(R Z6243 u75 75),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2192,Z7144,Z2192,Z2192⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u9 Z525 9),Z5417,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1644 96),Z6573,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2360 48),Z7499,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3521⟩,⟨⟨(R Z933 u81 81),Z5720,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1843,Z6799,Z1843,Z1843⟩,⟨Z2648,Z7742,Z2648,Z2648⟩,Z3769⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4799,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u119 Z1193 119),Z6006,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2032 48),Z7015,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3054⟩,⟨⟨Z330,Z5161,Z330,Z330⟩,⟨(R u96 Z1458 96),Z6350,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2232,(R Z7307 u75 75),Z2232,Z2232⟩,Z3337⟩,⟨⟨(R u77 Z660 77),Z5484,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6632,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2405 48),Z7540,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3617⟩,⟨⟨Z989,Z5775,Z989,Z989⟩,⟨Z1865,Z6849,Z1865,Z1865⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7775,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3831⟩⟩,⟨⟨⟨Z190,Z4873,Z190,Z190⟩,⟨(R u96 Z1241 96),Z6074,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),(R (R Z7065 u75 75) u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3115⟩,⟨⟨Z357,Z5308,Z357,Z357⟩,⟨(R u32 Z1532 32),Z6396,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2275 112),(R Z7354 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3399⟩,⟨⟨(R u74 Z715 74),Z5548,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1759,Z6717,Z1759,Z1759⟩,⟨(R u48 Z2460 48),Z7590,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3654⟩,⟨⟨Z1021,Z5813,Z1021,Z1021⟩,⟨Z1919,(R Z6881 u122 122),Z1919,Z1919⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7807,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3869⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4923,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z6134,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z7101,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,(R u54 Z3176 54)⟩,⟨⟨(R u74 Z497 74),Z5377,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1578 32),(R Z6440 u122 122),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u77 Z2330 77),(R Z7377 u75 75),(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3488⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5668,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1812 u115 115),(R Z6745 u122 122),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2484 112),Z7612,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3713⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5859,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1959,(R Z6924 u75 75),Z1959,Z1959⟩,Z2947,Z4400⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32217 ok32217)
