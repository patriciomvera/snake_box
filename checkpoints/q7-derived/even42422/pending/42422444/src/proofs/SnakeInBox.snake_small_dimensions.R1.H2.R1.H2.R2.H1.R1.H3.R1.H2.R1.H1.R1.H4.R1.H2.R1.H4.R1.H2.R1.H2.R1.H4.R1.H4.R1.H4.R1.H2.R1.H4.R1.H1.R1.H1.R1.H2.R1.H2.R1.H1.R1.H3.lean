import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s26252 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 9372026936926361485336) (lf 2113540) (lf 2113540)) (node (lf 6936768500368374268044) (lf 1157516373094875148) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448465) (lf 9224479999337111142412) (lf 14027448465) (lf 14027448465)) (lf 68727731871803)) (node (node (lf 918828892453732493) (lf 8855220868584682405918) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685058213) (lf 1098966830100152346) (lf 12685058213) (lf 12685058213)) (node (lf 67626341195859) (lf 108858899480598) (lf 67626341195859) (lf 67626341195859)) (lf 3547567)) (node (node (lf 101165808427144) (lf 7600878309163263246382) (lf 101165808427144) (lf 101165808427144)) (node (lf 16980091067) (lf 135250735710316) (lf 16980091067) (lf 16980091067)) (node (lf 2105565) (lf 9076689887159191650340) (lf 2105565) (lf 2105565)) (lf 3227975)) (node (node (lf 1319057) (lf 9372026955618059157562) (lf 1319057) (lf 1319057)) (node (lf 1035941177416278150) (lf 1125974681821478920) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16577880275) (lf 1098993765584846930) (lf 16577880275) (lf 16577880275)) (lf 3359103))) (node (node (node (lf 13356032135) (lf 6862945485923151052828) (lf 13356032135) (lf 13356032135)) (node (lf 97318524477583) (lf 1157518572252381198) (lf 97318524477583) (lf 97318524477583)) (node (lf 1089990970819895442) (lf 9224110705267177717774) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 9372076526007534436538)) (node (node (lf 96217938911367) (lf 9297996769550045495326) (lf 96217938911367) (lf 96217938911367)) (node (lf 3825655849) (lf 1157560355171254308) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956933029675162) (lf 738675008532152346) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277077)) (node (node (lf 102814874558603) (lf 9298086850338686091310) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341855) (lf 7305541231908302716936) (lf 8523341855) (lf 8523341855)) (node (lf 1892551) (lf 7748398214159633039398) (lf 1892551) (lf 1892551)) (lf 3293523)) (node (node (lf 161631833538599) (lf 9298239990318203011150) (lf 161631833538599) (lf 161631833538599)) (node (lf 14698537165) (lf 76973196099596) (lf 14698537165) (lf 14698537165)) (lf 139104664576213) (lf 6862900443329807499280))) (node (node (node (lf 756688309946753158) (lf 8043600157037493141532) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3288670225) (lf 141298384551958) (lf 3288670225) (lf 3288670225)) (node (lf 65426781003799) (lf 78072708431886) (lf 65426781003799) (lf 65426781003799)) (lf 69826975227999)) (node (node (lf 82209907429036952849055752) (lf 9371729708147047514152) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622825) (lf 1125991177113255974) (lf 16711622825) (lf 16711622825)) (node (lf 14832738461) (lf 891797395863027738) (lf 14832738461) (lf 14832738461)) (lf 3490079)) (node (node (lf 85837127663781805736280076) (lf 9371765743541136310324) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 6051225685288554807304) (lf 1564861) (lf 1564861)) (node (lf 136354878521512) (lf 1125991174495895590) (lf 136354878521512) (lf 136354878521512)) (lf 3309935)) (node (node (lf 11342766245) (lf 9372026973210245202010) (lf 11342766245) (lf 11342766245)) (node (lf 12249124504285802504204) (lf 9002749775282748817420) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 1684415537923153974) (lf 9150368766067990708240))) (node (node (node (lf 15944059559941) (lf 8855419025868775440412) (lf 15944059559941) (lf 15944059559941)) (node (lf 12550840467) (lf 141304022384662) (lf 12550840467) (lf 12550840467)) (node (lf 8120901717) (lf 90167335747606) (lf 8120901717) (lf 8120901717)) (lf 2105585)) (node (node (lf 1243039680132481028) (lf 7600896322462261133356) (lf 1243039680132481028) (lf 1243039680132481028)) (node (lf 12550758555) (lf 141300532609094) (lf 12550758555) (lf 12550758555)) (node (lf 17114587343) (lf 747687705345048612) (lf 17114587343) (lf 17114587343)) (lf 3391789)) (node (node (lf 86441664369572614550765582) (lf 9371909859828724056118) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14295867593) (lf 747672312182259720) (lf 14295867593) (lf 14295867593)) (node (lf 69826572574767) (lf 1107978974741250090) (lf 69826572574767) (lf 69826572574767)) (lf 3473785)) (node (node (lf 129205167038635) (lf 1157516372826439688) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448463) (lf 891789699281633292) (lf 14027448463) (lf 14027448463)) (lf 9372063017957162926262) (lf 9371648634557661675544)))) (node (node (node (node (lf 9799024774) (lf 6641539521041959993372) (lf 9799024774) (lf 9799024774)) (node (lf 846771849111306380) (lf 88520082161676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16174948553) (lf 6051225688587089690638) (lf 16174948553) (lf 16174948553)) (lf 1702428837122097210)) (node (node (lf 43433863553039) (lf 8043591150937750011934) (lf 43433863553039) (lf 43433863553039)) (node (lf 1499191) (lf 1157562553523453978) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 1098993765584617494) (lf 138003542139091) (lf 138003542139091)) (lf 3293449)) (node (node (lf 972878685320454280) (lf 7896044228741662457902) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12684992669) (lf 141303619682414) (lf 12684992669) (lf 12684992669)) (node (lf 1777825) (lf 9076743930354720194596) (lf 1777825) (lf 1777825)) (lf 3375433)) (node (node (lf 3557138469) (lf 9298086866831360507980) (lf 3557138469) (lf 3557138469)) (node (lf 1477229061658451976) (lf 6051171644292049518604) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1990867) (lf 137447141654636) (lf 1990867) (lf 1990867)) (lf 6346364587667236257808))) (node (node (node (lf 40133315338245) (lf 8043555121041219354652) (lf 40133315338245) (lf 40133315338245)) (node (lf 105015105872015) (lf 141296774512654) (lf 105015105872015) (lf 105015105872015)) (node (lf 7852433491) (lf 9002758783581515202574) (lf 7852433491) (lf 7852433491)) (lf 68727329366077)) (node (node (lf 6420178585566483398790) (lf 7896161313535881281566) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8120639541) (lf 1157562554194542628) (lf 8120639541) (lf 8120639541)) (node (lf 6241869853) (lf 9224110711864247484442) (lf 6241869853) (lf 6241869853)) (lf 3326231)) (node (node (lf 120409073868939) (lf 9298122879135705120814) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325179) (lf 9002641686692668473352) (lf 17114325179) (lf 17114325179)) (node (lf 15503777959) (lf 891803992932794406) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 127005875364007) (lf 9371909876321398472788) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698520715) (lf 6272586616372495335436) (lf 14698520715) (lf 14698520715)) (lf 139104664330421) (lf 9150296708473952649232))) (node (node (node (lf 900812294652559497) (lf 7822257242551085383708) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879702697) (lf 141300532297750) (lf 11879702697) (lf 11879702697)) (node (lf 122609976631495) (lf 1107963581578461198) (lf 122609976631495) (lf 122609976631495)) (lf 1153061709118619838)) (node (node (lf 7674638256168252850316) (lf 9371909852132142661672) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67624193450027) (lf 945849391041364010) (lf 67624193450027) (lf 67624193450027)) (node (lf 6376087583) (lf 945840591391571994) (lf 6376087583) (lf 6376087583)) (lf 3260711)) (node (node (lf 990895282853224602) (lf 9372026952319524274228) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105535) (lf 6125057697579801018376) (lf 2105535) (lf 2105535)) (node (lf 1925291) (lf 9224471006431507546150) (lf 1925291) (lf 1925291)) (lf 3457393)) (node (node (lf 11879653541) (lf 9372081028500401651824) (lf 11879653541) (lf 11879653541)) (node (lf 1679501) (lf 7305658327697637818380) (lf 1679501) (lf 1679501)) (lf 140204444672215) (lf 9371765723749927010320))) (node (node (node (lf 42334217805837) (lf 9372026939125384740892) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308986039) (lf 747686059164614682) (lf 16308986039) (lf 16308986039)) (node (lf 8120901657) (lf 765703198936973334) (lf 8120901657) (lf 8120901657)) (lf 3219847)) (node (node (lf 47832447000599) (lf 7600977387255553949740) (lf 47832447000599) (lf 47832447000599)) (node (lf 9224227824150619963546) (lf 1157560357452955718) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778321) (lf 9224119724561060380708) (lf 778321) (lf 778321)) (lf 3522871)) (node (node (lf 999887088878043278) (lf 8043681238323460374586) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1736908) (lf 765686710691774472) (lf 1736908) (lf 1736908)) (node (lf 1648386740367253550) (lf 108859034009670) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3195259)) (node (node (lf 1053944579064422538) (lf 1157540562082611208) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 999913480378695822) (lf 945832894810177548) (lf 999913480378695822) (lf 999913480378695822)) (lf 113643749955258445950812216) (lf 9371720692151699734552)))) (node (node (node (node (lf 106501) (lf 7526983236581629083676) (lf 106501) (lf 106501)) (node (lf 34637770743847) (lf 1107974028415385612) (lf 34637770743847) (lf 34637770743847)) (node (lf 1522266157846528083) (lf 6125057700878335901710) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 139105067163835)) (node (node (lf 1216014783430656015) (lf 7379535385880762466334) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416639143) (lf 891802896977936420) (lf 12416639143) (lf 12416639143)) (node (lf 14967070931) (lf 137447141638166) (lf 14967070931) (lf 14967070931)) (lf 3244303)) (node (node (lf 50031738724379) (lf 9297996778346138517550) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 1126034058066739316) (lf 4228341815) (lf 4228341815)) (node (lf 1925351) (lf 1125990074984267812) (lf 1925351) (lf 1925351)) (lf 3391821)) (node (node (lf 11544101029) (lf 9372062994310682837068) (lf 11544101029) (lf 11544101029)) (node (lf 13490512009) (lf 639588120282644492) (lf 13490512009) (lf 13490512009)) (node (lf 68727597867061) (lf 1108019656671527022) (lf 68727597867061) (lf 68727597867061)) (lf 5829873768000938803216))) (node (node (node (lf 40134926082057) (lf 7600842270470639566876) (lf 40134926082057) (lf 40134926082057)) (node (lf 855780697969082510) (lf 1157560353694859278) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 16443416787) (lf 9002776797980024717326) (lf 16443416787) (lf 16443416787)) (lf 139105067245757)) (node (node (lf 7600842271574581174406) (lf 8855419026968287068190) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416639157) (lf 1157533967026012198) (lf 12416639157) (lf 12416639157)) (node (lf 14832853205) (lf 747682207921127450) (lf 14832853205) (lf 14832853205)) (lf 3195163)) (node (node (lf 8043618172539944263818) (lf 9298140893534214635566) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819226783) (lf 6124958618387998687240) (lf 12819226783) (lf 12819226783)) (node (lf 15503794345) (lf 9224263840848648126502) (lf 15503794345) (lf 15503794345)) (lf 3473761)) (node (node (lf 1035927981531652230) (lf 9298140915524447191126) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15772278923) (lf 693631315811188748) (lf 15772278923) (lf 15772278923)) (lf 1135041812513849524) (lf 8043555114444149587984))) (node (node (node (lf 1155211) (lf 9150422815860589019164) (lf 1155211) (lf 1155211)) (node (lf 11879686289) (lf 17247862806) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571270) (lf 747682203089190934) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105473)) (node (node (lf 14161240211) (lf 7527055302971760164908) (lf 14161240211) (lf 14161240211)) (node (lf 12685107371) (lf 141298653577258) (lf 12685107371) (lf 12685107371)) (node (lf 8523603999) (lf 1107970178648211482) (lf 8523603999) (lf 8523603999)) (lf 3424553)) (node (node (lf 17044242358287) (lf 9371846809433940754486) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105533) (lf 738665112927502344) (lf 2105533) (lf 2105533)) (node (lf 68727060930637) (lf 945849387484594218) (lf 68727060930637) (lf 68727060930637)) (lf 3211639)) (node (node (lf 6789194545579406164104) (lf 137449759055994) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695823) (lf 9002758782482003574796) (lf 1695823) (lf 1695823)) (lf 135805995245751) (lf 9150666003643397701648))) (node (node (node (lf 95117487743115) (lf 6420241643651337650206) (lf 95117487743115) (lf 95117487743115)) (node (lf 133053122248850) (lf 891801247240732698) (lf 133053122248850) (lf 133053122248850)) (node (lf 14564384921) (lf 91266847391766) (lf 14564384921) (lf 14564384921)) (lf 3293443)) (node (node (lf 1252047979033067543) (lf 8855364991469339918380) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8389107771) (lf 141301337915474) (lf 8389107771) (lf 8389107771)) (node (lf 106390194915959185433296928) (lf 765702103988781092) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3375425)) (node (node (lf 1318945) (lf 8043735281518988918842) (lf 1318945) (lf 1318945)) (node (lf 179226167328839) (lf 891787500258377736) (lf 179226167328839) (lf 179226167328839)) (node (lf 13577380161132323012656) (lf 1107994367904038982) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3309947)) (node (node (lf 59926403964941) (lf 1107974028146950152) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965261) (lf 76973196804108) (lf 7583965261) (lf 7583965261)) (lf 16712130777) (lf 7896026202248525037592)))) (node (node (node (node (lf 11208302727) (lf 8855148809891132719132) (lf 11208302727) (lf 11208302727)) (node (lf 34637770711055) (lf 141296773808142) (lf 34637770711055) (lf 34637770711055)) (node (lf 185823505596499) (lf 738668411462385678) (lf 185823505596499) (lf 185823505596499)) (lf 9372081034555501134010)) (node (node (lf 96216999387271) (lf 7896044219945569435678) (lf 96216999387271) (lf 96216999387271)) (node (lf 16577454263) (lf 90167335747617) (lf 16577454263) (lf 16577454263)) (node (lf 16846119123) (lf 6125057707475405668378) (lf 16846119123) (lf 16846119123)) (lf 3457297)) (node (node (lf 1270064576834273307) (lf 7896134300734210031662) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228309039) (lf 5239505895649074839560) (lf 4228309039) (lf 4228309039)) (node (lf 958573) (lf 9076897052742051069988) (lf 958573) (lf 958573)) (lf 3162451)) (node (node (lf 30239724216359) (lf 9298122896727891165262) (lf 30239724216359) (lf 30239724216359)) (node (lf 1777865) (lf 738667307118805004) (lf 1777865) (lf 1777865)) (lf 8389566517) (lf 9371648630159615164432))) (node (node (node (lf 110512261111943) (lf 6862999529118679597084) (lf 110512261111943) (lf 110512261111943)) (node (lf 7583703087) (lf 141297579147286) (lf 7583703087) (lf 7583703087)) (node (lf 1761367) (lf 945833994321805326) (lf 1761367) (lf 1761367)) (lf 1153060609204125884)) (node (node (lf 82208726765350394861289480) (lf 9372026940224896368670) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416622761) (lf 141298385125414) (lf 12416622761) (lf 12416622761)) (node (lf 14832804045) (lf 765696606296424474) (lf 14832804045) (lf 14832804045)) (lf 3391773)) (node (node (lf 1946378253) (lf 9372026949020989390894) (lf 1946378253) (lf 1946378253)) (node (lf 516153) (lf 9002650693891923230728) (lf 516153) (lf 516153)) (node (lf 16711753897) (lf 9224317884044176670758) (lf 16711753897) (lf 16711753897)) (lf 3178861)) (node (node (lf 10920724719606218129416) (lf 9298276023513268551766) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 128657491853450) (lf 7305649320498383061004) (lf 128657491853450) (lf 128657491853450)) (lf 69827109511223) (lf 7379481334988652527632))) (node (node (node (lf 11476885643) (lf 9371864809538799108124) (lf 11476885643) (lf 11476885643)) (node (lf 16174686353) (lf 141303619682326) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568621101254) (lf 765702099425329174) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 1056881)) (node (node (lf 5704687641) (lf 9297942734051098345516) (lf 5704687641) (lf 5704687641)) (node (lf 12819325083) (lf 1157562554597195818) (lf 12819325083) (lf 12819325083)) (node (lf 14967070879) (lf 9076897047244492931098) (lf 14967070879) (lf 14967070879)) (lf 3244331)) (node (node (lf 52231030431771) (lf 9371900852629469298742) (lf 52231030431771) (lf 52231030431771)) (node (lf 1450145) (lf 9224110701968642834440) (lf 1450145) (lf 1450145)) (node (lf 7315497005) (lf 1098971775352274986) (lf 7315497005) (lf 7315497005)) (lf 3375481)) (node (node (lf 163830319906859) (lf 88519813021704) (lf 163830319906859) (lf 163830319906859)) (node (lf 61029271330887) (lf 7748398199865981878284) (lf 61029271330887) (lf 61029271330887)) (lf 9372063017957968363734) (lf 6862891440528599253016))) (node (node (node (lf 774704907479523466) (lf 6862972508620426952734) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7852171301) (lf 88521021685786) (lf 7852171301) (lf 7852171301)) (node (lf 16711885001) (lf 93465736462358) (lf 16711885001) (lf 16711885001)) (lf 3416479)) (node (node (lf 3825410071) (lf 9371927868729675431980) (lf 3825410071) (lf 3825410071)) (node (lf 8389107741) (lf 1157560358258262098) (lf 8389107741) (lf 8389107741)) (node (lf 2105567) (lf 7748524313849688014884) (lf 2105567) (lf 2105567)) (lf 3506497)) (node (node (lf 270353) (lf 9150566947541339553850) (lf 270353) (lf 270353)) (node (lf 118210990497927) (lf 9224317867551502254088) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846332147) (lf 115456103776338) (lf 16846332147) (lf 16846332147)) (lf 3416479)) (node (node (lf 103915460059301) (lf 141296639590412) (lf 103915460059301) (lf 103915460059301)) (node (lf 7583965201) (lf 1098955282677874700) (lf 7583965201) (lf 7583965201)) (lf 9445854497302812229816) (lf 9371864807339775852568))))) (node (node (node (node (node (lf 1138823) (lf 9372080980121890029592) (lf 1138823) (lf 1138823)) (node (lf 846773498580123812) (lf 891801246301208588) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027432137) (lf 738668406630432782) (lf 14027432137) (lf 14027432137)) (lf 69827243499579)) (node (node (lf 1171471) (lf 9150368773764572102686) (lf 1171471) (lf 1171471)) (node (lf 16443220149) (lf 1107974029354909722) (lf 16443220149) (lf 16443220149)) (node (lf 67626072694811) (lf 108859033698326) (lf 67626072694811) (lf 67626072694811)) (lf 3383707)) (node (node (lf 118757994471560) (lf 7896026214343152943150) (lf 118757994471560) (lf 118757994471560)) (node (lf 12685058221) (lf 141303753916524) (lf 12685058221) (lf 12685058221)) (node (lf 1810593) (lf 9224263839749136498724) (lf 1810593) (lf 1810593)) (lf 3260743)) (node (node (lf 1351717) (lf 9372026963314640552008) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789254) (lf 1125974681821495304) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2023667) (lf 1126015363751723090) (lf 2023667) (lf 2023667)) (lf 3383707))) (node (node (node (lf 891803995215036551) (lf 8043537106642709839900) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 105015105904807) (lf 891801246435426318) (lf 105015105904807) (lf 105015105904807)) (node (lf 1089990970954113170) (lf 7305658328797149446158) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 2072701)) (node (node (lf 113810124955783) (lf 9371783745845017919518) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825655833) (lf 1125990074983677985) (lf 3825655833) (lf 3825655833)) (node (lf 6241869909) (lf 738675008666370074) (lf 6241869909) (lf 6241869909)) (lf 3211543)) (node (node (lf 120409073885339) (lf 9371873826633658515502) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325111) (lf 7748263089678137262088) (lf 12819325111) (lf 12819325111)) (node (lf 1892519) (lf 765703203366191142) (lf 1892519) (lf 1892519)) (lf 3342675)) (node (node (lf 100617059377319) (lf 9372026966613175435342) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772278989) (lf 1125976880844029964) (lf 15772278989) (lf 15772278989)) (lf 139104933028053) (lf 7895918111459421437968))) (node (node (node (lf 900803498022609030) (lf 9371765730346996776988) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7583703081) (lf 93469293232150) (lf 7583703081) (lf 7583703081)) (node (lf 65426780905495) (lf 1098956382189486094) (lf 65426780905495) (lf 65426780905495)) (lf 115457138711704186634616894)) (node (node (lf 79724190736521) (lf 9371765736944066543656) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622809) (lf 1157562554328760358) (lf 16711622809) (lf 16711622809)) (node (lf 16980353181) (lf 891797395997245466) (lf 16980353181) (lf 16980353181)) (lf 3309861)) (node (node (lf 121506572230797) (lf 8043618184630142189620) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564857) (lf 693629116653715464) (lf 1564857) (lf 1564857)) (node (lf 136355549610152) (lf 1098969576329035814) (lf 136355549610152) (lf 136355549610152)) (lf 3342703)) (node (node (lf 11879653543) (lf 9298276025712291807322) (lf 11879653543) (lf 11879653543)) (node (lf 1712333) (lf 9076536751577721241612) (lf 1712333) (lf 1712333)) (lf 1684412239320891446) (lf 9297942718657935556624))) (node (node (node (lf 24740957921293) (lf 9150566931048665137180) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308986037) (lf 738675003700289562) (lf 16308986037) (lf 16308986037)) (node (lf 5973385241) (lf 1098968476816801814) (lf 5973385241) (lf 5973385241)) (lf 3162371)) (node (node (lf 1243039680132513796) (lf 8043618180232095678508) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 16845856939) (lf 141300532625478) (lf 16845856939) (lf 16845856939)) (node (lf 14966972575) (lf 747687705479266340) (lf 14966972575) (lf 14966972575)) (lf 3506477)) (node (node (lf 122606218076303) (lf 9372026953419035902006) (lf 122606218076303) (lf 122606218076303)) (node (lf 14228750536) (lf 9002758780282980319240) (lf 14228750536) (lf 14228750536)) (node (lf 62129856700463) (lf 945864780647383110) (lf 62129856700463) (lf 62129856700463)) (lf 3506553)) (node (node (lf 837765199746654346) (lf 891801246032773128) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14966972615) (lf 891789699415851020) (lf 14966972615) (lf 14966972615)) (lf 9372058511608756486326) (lf 6862900447727854010392)))) (node (node (node (node (lf 872488965) (lf 6715326497336932417564) (lf 872488965) (lf 872488965)) (node (lf 846773498580074636) (lf 141296640294924) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027399313) (lf 693632415188598798) (lf 14027399313) (lf 14027399313)) (lf 1702429936633724986)) (node (node (lf 43433863667727) (lf 7896026205547059920926) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633159703) (lf 1157516374705487908) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439131) (lf 7382859798) (lf 121510733439131) (lf 121510733439131)) (lf 3178765)) (node (node (lf 1269787) (lf 8043618181331607306286) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 141303753916526) (lf 16980091053) (lf 16980091053)) (node (lf 2105553) (lf 9224317882944665042980) (lf 2105553) (lf 2105553)) (lf 3424585)) (node (node (lf 3020201989) (lf 8855419052257054507084) (lf 3020201989) (lf 3020201989)) (node (lf 14027399367) (lf 6272532573176966791180) (lf 14027399367) (lf 14027399367)) (node (lf 2007157) (lf 1108019656671527020) (lf 2007157) (lf 2007157)) (lf 6420151563962208682000))) (node (node (node (lf 22541666230281) (lf 9297933718055750565916) (lf 22541666230281) (lf 22541666230281)) (node (lf 7010555477762724118670) (lf 88520216395790) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564368595) (lf 9076545759876487626766) (lf 14564368595) (lf 14564368595)) (lf 114852675792889672658288700)) (node (node (lf 7600770206283894702214) (lf 8043735266125826129950) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825541145) (lf 765703206922960934) (lf 3825541145) (lf 3825541145)) (node (lf 6241820701) (lf 7305658335394219212826) (lf 6241820701) (lf 6241820701)) (lf 3408153)) (node (node (lf 6862900449933387776138) (lf 9371909855430677545006) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819292335) (lf 9076428662987640897544) (lf 12819292335) (lf 12819292335)) (node (lf 16175128777) (lf 891803993067012134) (lf 16175128777) (lf 16175128777)) (lf 3375457)) (node (node (lf 1035927981531660455) (lf 9372026969911710318676) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 15772262539) (lf 7305604284502109274124) (lf 15772262539) (lf 15772262539)) (lf 1135043461982863572) (lf 9297870661063897497616))) (node (node (node (lf 9597722763) (lf 7896044218846057807900) (lf 9597722763) (lf 9597722763)) (node (lf 11879702673) (lf 115459526115350) (lf 11879702673) (lf 11879702673)) (node (lf 135804653068499) (lf 1125977980356378638) (lf 135804653068499) (lf 135804653068499)) (lf 9445881521099733975230)) (node (node (lf 7674638256168252850312) (lf 9372026945722454507560) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 67623924883483) (lf 1157540564364312618) (lf 67623924883483) (lf 67623924883483)) (node (lf 8523604055) (lf 9002956948562189631514) (lf 8523604055) (lf 8523604055)) (lf 3309863)) (node (node (lf 8117414157133615939724) (lf 9372080995515052818484) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548473) (lf 6272631650169745866760) (lf 1548473) (lf 1548473)) (node (lf 8389533805) (lf 9224480013630762303526) (lf 8389533805) (lf 8389533805)) (lf 3482023)) (node (node (lf 101716168319113) (lf 9372081032898448162936) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832738445) (lf 7748380185467472363532) (lf 14832738445) (lf 14832738445)) (lf 140204444672183) (lf 8043618164838932889616))) (node (node (node (lf 9887652997286160605188) (lf 9372080982320913285148) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16308986003) (lf 1157516374034399258) (lf 16308986003) (lf 16308986003)) (node (lf 14564384981) (lf 891803990382395414) (lf 14564384981) (lf 14564384981)) (lf 3227907)) (node (node (lf 47832447049751) (lf 8043699245025388494892) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124085) (lf 1126008769299300422) (lf 4094124085) (lf 4094124085)) (node (lf 761945) (lf 7305676355290286866468) (lf 761945) (lf 761945)) (lf 3359035)) (node (node (lf 999903581619609754) (lf 7896134307331279798330) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1630279) (lf 9002776794681489833992) (lf 1630279) (lf 1630279)) (node (lf 1648379043718479918) (lf 1098987168515063878) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3219847)) (node (node (lf 1417261) (lf 141296371859464) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 945832894944395276) (lf 5436465225) (lf 5436465225)) (lf 13872528070710259286072) (lf 7379481339386699038744)))) (node (node (node (node (lf 2483134469) (lf 7822131141761518780444) (lf 2483134469) (lf 2483134469)) (node (lf 25841409253391) (lf 1157560353560641548) (lf 25841409253391) (lf 25841409253391)) (node (lf 1522266157846528083) (lf 6272631653468280750094) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 140204578791611)) (node (node (lf 1216014783430770703) (lf 7527109338470707314718) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16577405111) (lf 1157533966891794468) (lf 16577405111) (lf 16577405111)) (node (lf 138003676356819) (lf 137447141654550) (lf 138003676356819) (lf 138003676356819)) (lf 3293455)) (node (node (lf 50031738740763) (lf 9371783754641110941742) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 1157562559563251828) (lf 4228341807) (lf 4228341807)) (node (lf 1990887) (lf 1098968476817408036) (lf 1990887) (lf 1990887)) (lf 3457357)) (node (node (lf 12080971941) (lf 9372081008709192351820) (lf 12080971941) (lf 12080971941)) (node (lf 14027399367) (lf 9076437672385918910476) (lf 14027399367) (lf 14027399367)) (node (lf 8121131093) (lf 1126034055449444462) (lf 8121131093) (lf 8121131093)) (lf 6346382602065745772560))) (node (node (node (lf 9740205152083657170948) (lf 8043564128240474112028) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 855780697969049742) (lf 1125988427059118094) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16443449557) (lf 9076563774274997141518) (lf 16443449557) (lf 16443449557)) (lf 1153060609606975708)) (node (node (lf 7600842271574514024582) (lf 9150566932148176764958) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416639145) (lf 945847192018108454) (lf 12416639145) (lf 12416639145)) (node (lf 14832853197) (lf 9002758790178584969242) (lf 14832853197) (lf 14832853197)) (lf 3244315)) (node (node (lf 8043618171440365453450) (lf 9371927869829187059758) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325167) (lf 6272532570977943535624) (lf 17114325167) (lf 17114325167)) (node (lf 16712081609) (lf 945847188461338662) (lf 16712081609) (lf 16712081609)) (lf 3490145)) (node (node (lf 1384489) (lf 9371927891819419615318) (lf 1384489) (lf 1384489)) (node (lf 128657491869900) (lf 9002704739286475030540) (lf 128657491869900) (lf 128657491869900)) (lf 1135043461982617780) (lf 9297933711458680799248))) (node (node (node (lf 10403045515) (lf 9297996768450533867548) (lf 10403045515) (lf 10403045515)) (node (lf 16174686381) (lf 10805428246) (lf 16174686381) (lf 16174686381)) (node (lf 999917878962176198) (lf 84669643309078) (lf 999917878962176198) (lf 999917878962176198)) (lf 1056895)) (node (node (lf 1728659) (lf 7600842279266732589100) (lf 1728659) (lf 1728659)) (node (lf 12685107355) (lf 1157559256062263338) (lf 12685107355) (lf 12685107355)) (node (lf 14967070935) (lf 1125984577426128922) (lf 14967070935) (lf 14967070935)) (lf 3457321)) (node (node (lf 34636696870935) (lf 9371864823832450269238) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515697) (lf 738665113061720072) (lf 1515697) (lf 1515697)) (node (lf 68727060930605) (lf 945849387618811946) (lf 68727060930605) (lf 68727060930605)) (lf 3252619)) (node (node (lf 1400875) (lf 725156514947497992) (lf 1400875) (lf 1400875)) (node (lf 61028331806791) (lf 9076545758776975998988) (lf 61028331806791) (lf 61028331806791)) (lf 140204310323415) (lf 9372026932528314974224))) (node (node (node (lf 95118293082253) (lf 6862963501421172195358) (lf 95118293082253) (lf 95118293082253)) (node (lf 133053390684306) (lf 1157533966220705818) (lf 133053390684306) (lf 133053390684306)) (node (lf 14564368585) (lf 1098969576328445974) (lf 14564368585) (lf 14564368585)) (lf 3318163)) (node (node (lf 1252047979033116695) (lf 9371873825534146887724) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094074909) (lf 141301337931858) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 9002776810074652622884) (lf 1827037) (lf 1827037)) (lf 3408193)) (node (node (lf 270367) (lf 8043744288718243676218) (lf 270367) (lf 270367)) (node (lf 118211393167559) (lf 9002902895471056437256) (lf 118211393167559) (lf 118211393167559)) (node (lf 13577380161132188794928) (lf 1126008766681956422) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3342715)) (node (node (lf 59926403915789) (lf 1125988426656464904) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448785) (lf 1098955282677858316) (lf 5436448785) (lf 5436448785)) (lf 16712130745) (lf 9371765728147973521432)))) (node (node (node (node (lf 13355786375) (lf 9150296715071022415900) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 725164211931660302) (lf 61026049777679) (lf 61026049777679)) (node (lf 120410953392339) (lf 738668411596603406) (lf 120410953392339) (lf 120410953392339)) (lf 9372081034555501002938)) (node (node (lf 113809185431687) (lf 8043618172535514284062) (lf 113809185431687) (lf 113809185431687)) (node (lf 16577388711) (lf 90168611422244) (lf 16577388711) (lf 16577388711)) (node (lf 14698569883) (lf 6272631660065350516762) (lf 14698569883) (lf 14698569883)) (lf 3490065)) (node (node (lf 1270064576834289691) (lf 8043708253324154880046) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228309023) (lf 630578716099051528) (lf 4228309023) (lf 4228309023)) (node (lf 892965) (lf 9224471005331995918372) (lf 892965) (lf 892965)) (lf 3195219)) (node (node (lf 1324087980348211239) (lf 9371909873022863589454) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14564270217) (lf 747674506507763724) (lf 14564270217) (lf 14564270217)) (lf 68727329169461) (lf 6420178585559972954128))) (node (node (node (lf 110511187435657) (lf 8043591149838238384156) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288703017) (lf 90170758299670) (lf 3288703017) (lf 3288703017)) (node (lf 48934106587207) (lf 945833994456023054) (lf 48934106587207) (lf 48934106587207)) (lf 2089087)) (node (node (lf 82209907356971112272592904) (lf 9372080983420424912926) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416622745) (lf 141298385141798) (lf 12416622745) (lf 12416622745)) (node (lf 16980353237) (lf 9002776804577094483994) (lf 16980353237) (lf 16980353237)) (lf 3359007)) (node (node (lf 4093878299) (lf 9298276001523035996206) (lf 4093878299) (lf 4093878299)) (node (lf 516145) (lf 738665108095549448) (lf 516145) (lf 516145)) (node (lf 136355549855944) (lf 91266847965222) (lf 136355549855944) (lf 136355549855944)) (lf 3211631)) (node (node (lf 97318121824421) (lf 9372062999808240975958) (lf 97318121824421) (lf 97318121824421)) (node (lf 128657491869834) (lf 7748371178268217606156) (lf 128657491869834) (lf 128657491869834)) (lf 66528440148023) (lf 7600842263873569800208))) (node (node (node (lf 1269899) (lf 8043735265026314502172) (lf 1269899) (lf 1269899)) (node (lf 12550856885) (lf 135250735710230) (lf 12550856885) (lf 12550856885)) (node (lf 1108007568553951430) (lf 891802890870751254) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2105599)) (node (node (lf 5704491013) (lf 9371729710346070769708) (lf 5704491013) (lf 5704491013)) (node (lf 16845889723) (lf 945864784204152902) (lf 16845889723) (lf 16845889723)) (node (lf 14967038159) (lf 6272640672762163413028) (lf 14967038159) (lf 14967038159)) (lf 3260715)) (node (node (lf 52228882882575) (lf 8043744286519220420662) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105521) (lf 6272640657369000624136) (lf 2105521) (lf 2105521)) (node (lf 68726792233005) (lf 1107978974741233706) (lf 68726792233005) (lf 68726792233005)) (lf 3408249)) (node (node (lf 163831125213227) (lf 141296371154952) (lf 163831125213227) (lf 163831125213227)) (node (lf 61028197523471) (lf 765688909715030028) (lf 61028197523471) (lf 61028197523471)) (lf 9372063017957968363702) (lf 7895909108658213191704))) (node (node (node (lf 918820095555379338) (lf 7379481342685233922078) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11363716799950966136868) (lf 141297579819034) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14564270233) (lf 93465870680086) (lf 14564270233) (lf 14564270233)) (lf 3449251)) (node (node (lf 5972893719) (lf 9372026947921477763116) (lf 5972893719) (lf 5972893719)) (node (lf 12685107381) (lf 1157562557281550418) (lf 12685107381) (lf 12685107381)) (node (lf 1826977) (lf 891802893421166628) (lf 1826977) (lf 1826977)) (lf 3522881)) (node (node (lf 1319071) (lf 9298140900131284402234) (lf 1319071) (lf 1319071)) (node (lf 118211393151111) (lf 74774173548552) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443662547) (lf 1098993765584830546) (lf 16443662547) (lf 16443662547)) (lf 3473789)) (node (node (lf 95119232770189) (lf 725164211797442572) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448525) (lf 1107962482066833420) (lf 14027448525) (lf 14027448525)) (lf 2056315) (lf 7896161310237346398232))))) (node (node (node (node (node (lf 1204359) (lf 6346391615862070296604) (lf 1204359) (lf 1204359)) (node (lf 792728653582860428) (lf 945844441829752844) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174948557) (lf 747675606019391502) (lf 16174948557) (lf 16174948557)) (lf 1702429936701104218)) (node (node (lf 25840603766799) (lf 9297942726354516951070) (lf 25840603766799) (lf 25840603766799)) (node (lf 16443154597) (lf 1157560354500165658) (lf 16443154597) (lf 16443154597)) (node (lf 12765696389844770185242) (lf 1126008766681628694) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3178761)) (node (node (lf 118759605141657) (lf 9150404811357684154414) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685058205) (lf 137449758998636) (lf 12685058205) (lf 12685058205)) (node (lf 1777873) (lf 945846088949710884) (lf 1777873) (lf 1777873)) (lf 3293511)) (node (node (lf 3020234789) (lf 9372081006510169096264) (lf 3020234789) (lf 3020234789)) (node (lf 1035945575865442438) (lf 9224470989938833129480) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16846315731) (lf 134148204118124) (lf 16846315731) (lf 16846315731)) (lf 3506559))) (node (node (node (lf 1122313) (lf 6420241642551826022428) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 1157533965415399438) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 7748380186566983991310) (lf 1744981) (lf 1744981)) (lf 68727732084845)) (node (node (lf 113811198697607) (lf 8043681222930297585694) (lf 113811198697607) (lf 113811198697607)) (node (lf 8120639543) (lf 1125990077601628196) (lf 8120639543) (lf 8120639543)) (node (lf 6241869901) (lf 9002749782979330211866) (lf 6241869901) (lf 6241869901)) (lf 3277079)) (node (node (lf 102815008776331) (lf 8855401021365870575662) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819325103) (lf 630578721870413832) (lf 12819325103) (lf 12819325103)) (node (lf 16577781959) (lf 9002776811174164250662) (lf 16577781959) (lf 16577781959)) (lf 3391835)) (node (node (lf 96218610196615) (lf 9372062995410194464846) (lf 96218610196615) (lf 96218610196615)) (node (lf 13893214347) (lf 6051225687487578062860) (lf 13893214347) (lf 13893214347)) (lf 139104933028021) (lf 8043492064049366286352))) (node (node (node (lf 900812294115631238) (lf 7379535384781250838556) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7583703057) (lf 141298653020182) (lf 7583703057) (lf 7583703057)) (node (lf 119311441748167) (lf 1107963581578444814) (lf 119311441748167) (lf 119311441748167)) (lf 140204578889919)) (node (node (lf 114908697059469) (lf 8043618178033072422952) (lf 114908697059469) (lf 114908697059469)) (node (lf 1531963) (lf 891806195512819754) (lf 1531963) (lf 1531963)) (node (lf 6376087639) (lf 9002902905366661087258) (lf 6376087639) (lf 6376087639)) (lf 3211559)) (node (node (lf 846764701413228684) (lf 9371864822732938641460) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564849) (lf 693629116787933192) (lf 1564849) (lf 1564849)) (node (lf 2056427) (lf 1125991174495911974) (lf 2056427) (lf 2056427)) (lf 3408241)) (node (node (lf 12416524455) (lf 9372063002007264231514) (lf 12416524455) (lf 12416524455)) (node (lf 14027432077) (lf 9224110704167666089996) (lf 14027432077) (lf 14027432077)) (lf 1684415537855774774) (lf 9371729694952907980816))) (node (node (node (lf 42333143965709) (lf 9298140883638609985564) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308936851) (lf 738678859909857306) (lf 16308936851) (lf 16308936851)) (node (lf 8120901705) (lf 1107975676205760534) (lf 8120901705) (lf 8120901705)) (lf 3187075)) (node (node (lf 30238650343447) (lf 9297996777246626889772) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845856923) (lf 1157559257941311558) (lf 16845856923) (lf 16845856923)) (node (lf 17114587295) (lf 9002758795676143108132) (lf 17114587295) (lf 17114587295)) (lf 3391797)) (node (node (lf 122608365592719) (lf 9372062982216054931510) (lf 122608365592719) (lf 122608365592719)) (node (lf 1671368) (lf 9224119709167897591816) (lf 1671368) (lf 1671368)) (node (lf 69826438094895) (lf 945864780781600838) (lf 69826438094895) (lf 69826438094895)) (lf 3539321)) (node (node (lf 1053937981860438154) (lf 1157533965012746248) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13893165199) (lf 9002902897670079692812) (lf 13893165199) (lf 13893165199)) (lf 2039929) (lf 7895918115857467949080)))) (node (node (node (node (lf 73733) (lf 6862900449926877265948) (lf 73733) (lf 73733)) (node (lf 1433647) (lf 141296640311308) (lf 1433647) (lf 1433647)) (node (lf 16174948497) (lf 693632415322816526) (lf 16174948497) (lf 16174948497)) (lf 140204713140467)) (node (node (lf 1215997190170869775) (lf 8043600158137004769310) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 11437512784544570728470) (lf 765702107411333156) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 16846135515) (lf 134148204101654) (lf 16846135515) (lf 16846135515)) (lf 3244301)) (node (node (lf 32437673631771) (lf 8855274920576303972398) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091037) (lf 141304022384750) (lf 16980091037) (lf 16980091037)) (node (lf 1712289) (lf 90167336337444) (lf 1712289) (lf 1712289)) (lf 3457353)) (node (node (lf 10773132750418941878276) (lf 9298140910026889052236) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14564270279) (lf 7748272099076415275020) (lf 14564270279) (lf 14564270279)) (node (lf 8389599349) (lf 1126034055449444460) (lf 8389599349) (lf 8389599349)) (lf 7895891089861657165840))) (node (node (node (lf 40133852274697) (lf 9371720694350722990108) (lf 40133852274697) (lf 40133852274697)) (node (lf 855780697969082534) (lf 141296774529038) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14832804051) (lf 7748398200965493506062) (lf 14832804051) (lf 14832804051)) (lf 114852675792889672121417788)) (node (node (lf 7600842263877932630150) (lf 8043744273325080887326) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639529) (lf 1157518573862993958) (lf 8120639529) (lf 8120639529)) (node (lf 8389369933) (lf 7748380193164053757978) (lf 8389369933) (lf 8389369933)) (lf 3424537)) (node (node (lf 8043492070650799079562) (lf 8855419035764380090414) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292319) (lf 9224002615577585745928) (lf 12819292319) (lf 12819292319)) (node (lf 16711999689) (lf 9002902911963730853926) (lf 16711999689) (lf 16711999689)) (lf 3408225)) (node (node (lf 1035923583082487942) (lf 9372081013107238862932) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15772377295) (lf 7748326142271943819276) (lf 15772377295) (lf 15772377295)) (lf 1135043461982863540) (lf 9371657637358869921808))) (node (node (node (lf 10403029131) (lf 8043618171436002656284) (lf 10403029131) (lf 10403029131)) (node (lf 16174686383) (lf 141301337702422) (lf 16174686383) (lf 16174686383)) (node (lf 135804116164807) (lf 9076897040647423164430) (lf 135804116164807) (lf 135804116164807)) (lf 1153061709118423230)) (node (node (lf 7674638256168252833928) (lf 9372080988917983051816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11585104751533025091626) (lf 141298653560874) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8523604047) (lf 84669778198554) (lf 8523604047) (lf 8523604047)) (lf 3326247)) (node (node (lf 990895282853224588) (lf 7896044233139708969014) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548465) (lf 7305649318299359805448) (lf 1548465) (lf 1548465)) (node (lf 7584194637) (lf 891806191956049962) (lf 7584194637) (lf 7584194637)) (lf 3506545)) (node (node (lf 12416524453) (lf 17247862817) (lf 12416524453) (lf 12416524453)) (node (lf 14027432077) (lf 747674511205515276) (lf 14027432077) (lf 14027432077)) (lf 136905775308983) (lf 9371864802941729341456))) (node (node (node (lf 9887797121270329483268) (lf 6862945487022662680606) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 102266796671122) (lf 765700457674129434) (lf 102266796671122) (lf 102266796671122)) (node (lf 14564384969) (lf 945847186716147734) (lf 14564384969) (lf 14564384969)) (lf 3252619)) (node (node (lf 1252030385236410391) (lf 8855355984270085161004) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094124077) (lf 1157562556476244038) (lf 4094124077) (lf 4094124077)) (node (lf 1056857) (lf 7748398213060121411620) (lf 1056857) (lf 1056857)) (lf 3522875)) (node (node (lf 8191210140627843104910) (lf 8855364999165921312826) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179225630408775) (lf 9076563770976462258184) (lf 179225630408775) (lf 179225630408775)) (node (lf 1648386740299874350) (lf 1107994367904022598) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3244411)) (node (node (lf 24741897609229) (lf 141296371875848) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965263) (lf 9076743917160580661260) (lf 7583965263) (lf 7583965263)) (lf 13872528070710125068344) (lf 9297942723055982067736)))) (node (node (node (node (lf 303109) (lf 7895918118056491204636) (lf 303109) (lf 303109)) (node (lf 61026049810471) (lf 1157562552583929868) (lf 61026049810471) (lf 61026049810471)) (node (lf 185823237144659) (lf 7305649321597894688782) (lf 185823237144659) (lf 185823237144659)) (lf 140204578660539)) (node (node (lf 113809185431691) (lf 7600896314765679738910) (lf 113809185431691) (lf 113809185431691)) (node (lf 135802102669479) (lf 1157540563961659428) (lf 135802102669479) (lf 135802102669479)) (node (lf 16846151899) (lf 1108019656671526934) (lf 16846151899) (lf 16846151899)) (lf 3408145)) (node (node (lf 1270046982769180699) (lf 9298077843139431333934) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4228341791) (lf 1126035157578367094) (lf 4228341791) (lf 4228341791)) (node (lf 1990891) (lf 1107975676206366756) (lf 1990891) (lf 1990891)) (lf 3490125)) (node (node (lf 12081004709) (lf 8855401038958056620110) (lf 12081004709) (lf 12081004709)) (node (lf 13490512009) (lf 9224011624975863758860) (lf 13490512009) (lf 13490512009)) (lf 8121131061) (lf 6862891436130552741904))) (node (node (node (lf 92918464454791) (lf 8855220867485170778140) (lf 92918464454791) (lf 92918464454791)) (node (lf 855780147877691534) (lf 1157562552718147598) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443482325) (lf 891790798793261070) (lf 16443482325) (lf 16443482325)) (lf 1153060609606975676)) (node (node (lf 1187857) (lf 9298140884738121613342) (lf 1187857) (lf 1187857)) (node (lf 12416639129) (lf 1157540564095877158) (lf 12416639129) (lf 12416639129)) (node (lf 16980353243) (lf 7305676349792728727578) (lf 16980353243) (lf 16980353243)) (lf 3277083)) (node (node (lf 8043618172539877081226) (lf 9150666020136072118318) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325151) (lf 7748272096877392019464) (lf 17114325151) (lf 17114325151)) (node (lf 16712081577) (lf 9002956955159259398182) (lf 16712081577) (lf 16712081577)) (lf 3514795)) (node (node (lf 22542605918217) (lf 9298239994716249522262) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860593524874) (lf 6125057699778824273932) (lf 119860593524874) (lf 119860593524874)) (lf 2023543) (lf 9371720687753653223440))) (node (node (node (lf 11476787339) (lf 9371783744745506291740) (lf 11476787339) (lf 11476787339)) (node (lf 11879653521) (lf 17247879190) (lf 11879653521) (lf 11879653521)) (node (lf 1108007568621101266) (lf 84669777526806) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1056893)) (node (node (lf 3557007385) (lf 8043564137036567134252) (lf 3557007385) (lf 3557007385)) (node (lf 16845873339) (lf 1107978977626996778) (lf 16845873339) (lf 16845873339)) (node (lf 14967070927) (lf 1098962979259269146) (lf 14967070927) (lf 14967070927)) (lf 3162411)) (node (node (lf 34636696870927) (lf 9150512902146787754038) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515681) (lf 9002749773083725561864) (lf 1515681) (lf 1515681)) (node (lf 62129722466349) (lf 9002956957358282653738) (lf 62129722466349) (lf 62129722466349)) (lf 3277175)) (node (node (lf 32438747504683) (lf 1157502079175065608) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523106831) (lf 9224119711366920847372) (lf 44535523106831) (lf 44535523106831)) (lf 140204310323383) (lf 9372080975723843518480))) (node (node (node (lf 112711552868493) (lf 8043555122140730982430) (lf 112711552868493) (lf 112711552868493)) (node (lf 133053390700690) (lf 945844442769276954) (lf 133053390700690) (lf 133053390700690)) (node (lf 16711885013) (lf 1107976775717404694) (lf 16711885013) (lf 16711885013)) (lf 3326211)) (node (node (lf 1253401) (lf 8855419034664868462636) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 1157559258746617938) (lf 8389107765) (lf 8389107765)) (node (lf 1827033) (lf 9076563786369625047076) (lf 1827033) (lf 1827033)) (lf 3440961)) (node (node (lf 270365) (lf 9150548933142830039098) (lf 270365) (lf 270365)) (node (lf 127007486189767) (lf 945830695786921992) (lf 127007486189767) (lf 127007486189767)) (node (lf 140753663295664) (lf 9076897071433748742214) (lf 140753663295664) (lf 140753663295664)) (lf 3375485)) (node (node (lf 90673421238059478307602444) (lf 1157503178955145228) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7583965257) (lf 1107962482066817036) (lf 7583965257) (lf 7583965257)) (lf 16712114393) (lf 8043618169236979400728)))) (node (node (node (node (lf 11208351879) (lf 9297870667660967264284) (lf 11208351879) (lf 11208351879)) (node (lf 61027123585039) (lf 1157509776159227918) (lf 61027123585039) (lf 61027123585039)) (node (lf 1089990970954121427) (lf 9002749776382260445198) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 9372081034554964132026)) (node (node (lf 113810124972175) (lf 8855274911780210950174) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802505322663) (lf 141298250924068) (lf 135802505322663) (lf 135802505322663)) (node (lf 138003407855771) (lf 7305649328194964455450) (lf 138003407855771) (lf 138003407855771)) (lf 3522833)) (node (node (lf 102814874558611) (lf 8855364992568851546158) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341879) (lf 6051162634893771505672) (lf 8523341879) (lf 8523341879)) (node (lf 958501) (lf 9224480012531250675748) (lf 958501) (lf 958501)) (lf 3227987)) (node (node (lf 161631296618535) (lf 9371927887421373104206) (lf 161631296618535) (lf 161631296618535)) (node (lf 1646729) (lf 891789696731103244) (lf 1646729) (lf 1646729)) (lf 136905641320661) (lf 6641539514444890226704))) (node (node (node (lf 110512261177481) (lf 6863008536317934354460) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288702993) (lf 141298250317846) (lf 3288702993) (lf 3288702993)) (node (lf 65426781003847) (lf 9002956941965119864846) (lf 65426781003847) (lf 65426781003847)) (lf 69827243729007)) (node (node (lf 82209907429036952849072140) (lf 7600842277067709333544) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622837) (lf 1157559255793827878) (lf 16711622837) (lf 16711622837)) (node (lf 14832803997) (lf 9076563780872066908186) (lf 14832803997) (lf 14832803997)) (lf 3408159)) (node (node (lf 6241361947) (lf 9372062977818008420398) (lf 6241361947) (lf 6241361947)) (node (lf 499761) (lf 74774038626312) (lf 499761) (lf 499761)) (node (lf 136355549855912) (lf 1098969576329019430) (lf 136355549855912) (lf 136355549855912)) (lf 3244399)) (node (node (lf 101716168335525) (lf 9372081014206750490710) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 738667311950757900) (lf 1679437) (lf 1679437)) (lf 69826975031351) (lf 7895990169053459496976))) (node (node (node (lf 1400971) (lf 9298122869240100470812) (lf 1400971) (lf 1400971)) (node (lf 12282405011) (lf 141303753916438) (lf 12282405011) (lf 12282405011)) (node (lf 5973401625) (lf 945846087204503574) (lf 5973401625) (lf 5973401625)) (lf 2105597)) (node (node (lf 1243022086335823876) (lf 9371765739143089799212) (lf 1243022086335823876) (lf 1243022086335823876)) (node (lf 105015911211163) (lf 1157540566243360838) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114587351) (lf 7305658340891777351716) (lf 17114587351) (lf 17114587351)) (lf 3309867)) (node (node (lf 86441664369572614550798358) (lf 8855401025763917086774) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105505) (lf 7305658325498614562824) (lf 2105505) (lf 2105505)) (node (lf 13429788193594314162220) (lf 1125993373519151146) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3424633)) (node (node (lf 163831125229611) (lf 725164211529007112) (lf 163831125229611) (lf 163831125229611)) (node (lf 12322920488879407095822) (lf 9002776796880513089548) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 9372063017957968232630) (lf 8043483061248158040088))) (node (node (node (lf 918828891648401546) (lf 7600842271570151194654) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416622757) (lf 88521021702170) (lf 12416622757) (lf 12416622757)) (node (lf 16711884953) (lf 1098971775351734294) (lf 16711884953) (lf 16711884953)) (lf 3482023)) (node (node (lf 31337759301641) (lf 9372080991117006307372) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107373) (lf 17247879276) (lf 12685107373) (lf 12685107373)) (node (lf 1810649) (lf 891802893555384356) (lf 1810649) (lf 1810649)) (lf 3547567)) (node (node (lf 1319069) (lf 9371927876426256826426) (lf 1319069) (lf 1319069)) (node (lf 1035945575865450695) (lf 1098953083654602760) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 2007283) (lf 1108000964973789266) (lf 2007283) (lf 2007283)) (lf 3506557)) (node (node (lf 97318390243469) (lf 738678858970333196) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448521) (lf 1125976880844750860) (lf 14027448521) (lf 14027448521)) (lf 69827377979483) (lf 8043744270026546003992))))) (node (node (node (node (node (lf 1204363) (lf 6420178592157042720796) (lf 1204363) (lf 1204363)) (node (lf 846773498580123788) (lf 1157540562351046668) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027432081) (lf 1098956382188781582) (lf 14027432081) (lf 14027432081)) (lf 1702429936701104186)) (node (node (lf 43432789811215) (lf 9371729702649489375262) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098981675520925860) (lf 1125988427864424474) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832853203) (lf 115455969345558) (lf 14832853203) (lf 14832853203)) (lf 3211529)) (node (node (lf 972878685320454280) (lf 7600896323561772761134) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091061) (lf 141304022384748) (lf 16980091061) (lf 16980091061)) (node (lf 2105561) (lf 945846089083928612) (lf 2105561) (lf 2105561)) (lf 3342663)) (node (node (lf 2751766533) (lf 8855365009061525962828) (lf 2751766533) (lf 2751766533)) (node (lf 1646665) (lf 5682236762817187397644) (lf 1646665) (lf 1646665)) (node (lf 2056435) (lf 135247849963628) (lf 2056435) (lf 2056435)) (lf 3539327))) (node (node (node (lf 22541129293829) (lf 6862963500321660567580) (lf 22541129293829) (lf 22541129293829)) (node (lf 105015105904783) (lf 945844441963970574) (lf 105015105904783) (lf 105015105904783)) (node (lf 6241820755) (lf 747675610717143054) (lf 6241820755) (lf 6241820755)) (lf 68727329366109)) (node (node (lf 113811198828687) (lf 9371873817837565493278) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639449) (lf 1125990075454144548) (lf 3825639449) (lf 3825639449)) (node (lf 8389369947) (lf 9076536759274302636058) (lf 8389369947) (lf 8389369947)) (lf 3293463)) (node (node (lf 120409073901723) (lf 9150548926545760272430) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 630578722004631560) (lf 12819325087) (lf 12819325087)) (node (lf 16577781927) (lf 7748524314949199642662) (lf 16577781927) (lf 16577781927)) (lf 3539291)) (node (node (lf 100617059360903) (lf 9372081009808703979598) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772377293) (lf 6125012663782550487052) (lf 15772377293) (lf 15772377293)) (lf 136905641074869) (lf 8855148803294062952464))) (node (node (node (lf 900812294652502150) (lf 7527109337371195686940) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879702701) (lf 108862456250390) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415303) (lf 1098956382189502478) (lf 135804250415303) (lf 135804250415303)) (lf 1153061709118619870)) (node (node (lf 7674566190327676371080) (lf 9371864816135868874792) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 67624059232299) (lf 1157533967294447658) (lf 67624059232299) (lf 67624059232299)) (node (lf 8523604059) (lf 9076689881661633511450) (lf 8523604059) (lf 8523604059)) (lf 3227943)) (node (node (lf 990879889489084556) (lf 9371909858729212428340) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564833) (lf 9076491713382424199176) (lf 1564833) (lf 1564833)) (node (lf 16846250155) (lf 9076897053841562697766) (lf 16846250155) (lf 16846250155)) (lf 3441009)) (node (node (lf 11342766217) (lf 9372063014101892137072) (lf 11342766217) (lf 11342766217)) (node (lf 1810637) (lf 6272640659568023879692) (lf 1810637) (lf 1810637)) (lf 140204444672231) (lf 7896026197850478526480))) (node (node (node (lf 42334217707533) (lf 9371927859933582409756) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550856851) (lf 738675009941438490) (lf 12550856851) (lf 12550856851)) (node (lf 5973286937) (lf 1125990074983677974) (lf 5973286937) (lf 5973286937)) (lf 3195139)) (node (node (lf 47830836387863) (lf 9371783753541599313964) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001260044443) (lf 1107994370789785670) (lf 138001260044443) (lf 138001260044443)) (node (lf 778329) (lf 9076545771971115532324) (lf 778329) (lf 778329)) (lf 3359031)) (node (node (lf 855771900802187406) (lf 9372080996614564446262) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1736904) (lf 7748398197666958622728) (lf 1736904) (lf 1736904)) (node (lf 1648386740367253582) (lf 9002956972751445442630) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3187075)) (node (node (lf 1053944578930204810) (lf 945844441561317384) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14966972559) (lf 9224263826554996965388) (lf 14966972559) (lf 14966972559)) (lf 13872528070710259515448) (lf 8043492068447412797464)))) (node (node (node (node (lf 2483101701) (lf 7379409283991684235292) (lf 2483101701) (lf 2483101701)) (node (lf 26941189316623) (lf 1098966829160628236) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 9002704740385986658318) (lf 1728595) (lf 1728595)) (lf 140204713140459)) (node (node (lf 1216014782356914191) (lf 9371765731446508404766) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 93696104730989123407757334) (lf 1157518573728776228) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853147) (lf 135247849947158) (lf 14832853147) (lf 14832853147)) (lf 3211535)) (node (node (lf 50029859676187) (lf 9150422825756193669166) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 1157560360539963508) (lf 1564735) (lf 1564735)) (node (lf 9445732885817342951584) (lf 1107975676206350372) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539273)) (node (node (lf 99517413531813) (lf 9372026965513663807564) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646791) (lf 639588120148426764) (lf 1646791) (lf 1646791)) (node (lf 68727597867093) (lf 1126035154961088620) (lf 68727597867093) (lf 68727597867093)) (lf 8043465042451602014224))) (node (node (node (lf 40134926016521) (lf 6862972507520915324956) (lf 40134926016521) (lf 40134926016521)) (node (lf 792729753094504590) (lf 1107974028549603342) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 134705007206611) (lf 765690009226657806) (lf 134705007206611) (lf 134705007206611)) (lf 114852675792886373586534460)) (node (node (lf 7600842271574581174410) (lf 9371909846634584522782) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8120639513) (lf 891803996489564198) (lf 8120639513) (lf 8120639513)) (node (lf 8389369885) (lf 747682207786909722) (lf 8389369885) (lf 8389369885)) (lf 3490073)) (node (node (lf 8043618172539944263826) (lf 9150566940944269787182) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 17114325175) (lf 6051171642093026263048) (lf 17114325175) (lf 17114325175)) (node (lf 16711999657) (lf 9076689888258703278118) (lf 16711999657) (lf 16711999657)) (lf 3440993)) (node (node (lf 1035927981128999046) (lf 9150566962934502342742) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14698537099) (lf 693631315676971020) (lf 14698537099) (lf 14698537099)) (lf 1117027414004367540) (lf 6862963493724590800912))) (node (node (node (lf 11476770955) (lf 8855274910680699322396) (lf 11476770955) (lf 11476770955)) (node (lf 11879686313) (lf 10805411862) (lf 11879686313) (lf 11879686313)) (node (lf 135804653068487) (lf 738675003700232214) (lf 135804653068487) (lf 135804653068487)) (lf 1153061708849987774)) (node (node (lf 1269907) (lf 6862972516317008347180) (lf 1269907) (lf 1269907)) (node (lf 11585104751533025091610) (lf 93469293789226) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6375989279) (lf 1098962979259252762) (lf 6375989279) (lf 6375989279)) (lf 3408169)) (node (node (lf 1302559) (lf 8043618185729653817398) (lf 1302559) (lf 1302559)) (node (lf 1548449) (lf 7748371176069194350600) (lf 1548449) (lf 1548449)) (node (lf 7584194605) (lf 9002902914162754109482) (lf 7584194605) (lf 7584194605)) (lf 3539313)) (node (node (lf 11342749833) (lf 17247879201) (lf 11342749833) (lf 11342749833)) (node (lf 14832738445) (lf 747674511339733004) (lf 14832738445) (lf 14832738445)) (lf 140204310421719) (lf 9371873810140984098832))) (node (node (node (lf 9887797121271134789636) (lf 8043537107742221467678) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 133053390700724) (lf 1157518573057687578) (lf 133053390700724) (lf 133053390700724)) (node (lf 16711885015) (lf 91266713174038) (lf 16711885015) (lf 16711885015)) (lf 3260675)) (node (node (lf 1252047977422454807) (lf 9371864818334892130348) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094124061) (lf 115459526328402) (lf 4094124061) (lf 4094124061)) (node (lf 729121) (lf 765702103854563364) (lf 729121) (lf 729121)) (lf 3350935)) (node (node (lf 999903581619609742) (lf 9371873833230728282170) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 179226167279687) (lf 7748524298456525225992) (lf 179226167279687) (lf 179226167279687)) (node (lf 1974385) (lf 1126008766681940038) (lf 1974385) (lf 1974385)) (lf 3277179)) (node (node (lf 59926403964965) (lf 1157559253780561928) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465169) (lf 9224317869750525509644) (lf 5436465169) (lf 5436465169)) (lf 16712130805) (lf 6862999526919656341528)))) (node (node (node (node (lf 9597689991) (lf 8043492070646436053020) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810447) (lf 88520215674894) (lf 61026049810447) (lf 61026049810447)) (node (lf 185823505580115) (lf 7748371179367729233934) (lf 185823505580115) (lf 185823505580115)) (lf 9372081034555501134042)) (node (node (lf 87420906365063) (lf 7822257243650597011486) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819292327) (lf 141298250907684) (lf 12819292327) (lf 12819292327)) (node (lf 14967070875) (lf 1126034055449444374) (lf 14967070875) (lf 14967070875)) (lf 3440913)) (node (node (lf 1270064574955225115) (lf 9371864819434403758126) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8523341883) (lf 1157562559697469558) (lf 8523341883) (lf 8523341883)) (node (lf 16242262246) (lf 1125990074984284196) (lf 16242262246) (lf 16242262246)) (lf 3457359)) (node (node (lf 1368103) (lf 9150548944137946316878) (lf 1368103) (lf 1368103)) (node (lf 1712329) (lf 693631310174011404) (lf 1712329) (lf 1712329)) (lf 8389566549) (lf 8043483056850111528976))) (node (node (node (lf 110510650499207) (lf 9371729701549977747484) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288719377) (lf 88521021014038) (lf 3288719377) (lf 3288719377)) (node (lf 1098999269854716114) (lf 9002902898769591320590) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1153060609606779068)) (node (node (lf 9346855575561) (lf 9371927861033094037534) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622839) (lf 91270270517286) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 7748398207562563272730) (lf 14832853149) (lf 14832853149)) (lf 3293467)) (node (node (lf 1286173) (lf 9298239972726016966702) (lf 1286173) (lf 1286173)) (node (lf 9371806279240076607646) (lf 639585921259388936) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16174882985) (lf 9076743931454231822374) (lf 16174882985) (lf 16174882985)) (lf 3539297)) (node (node (lf 10920724719606218145800) (lf 9372026971011221946454) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 128656686547082) (lf 6272631652368769122316) (lf 128656686547082) (lf 128656686547082)) (lf 69827109511255) (lf 6862972500923845558288))) (node (node (node (lf 1171595) (lf 8043681221830785957916) (lf 1171595) (lf 1171595)) (node (lf 16174686377) (lf 134151224066070) (lf 16174686377) (lf 16174686377)) (node (lf 1108004270019068102) (lf 747687700647411734) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1056889)) (node (node (lf 5704491033) (lf 8855220876281263800364) (lf 5704491033) (lf 5704491033)) (node (lf 12819325099) (lf 1157560355573907498) (lf 12819325099) (lf 12819325099)) (node (lf 17114587355) (lf 1107970178648227866) (lf 17114587355) (lf 17114587355)) (lf 3195179)) (node (node (lf 52228882915343) (lf 7896161326730020814902) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105529) (lf 9076536749378697986056) (lf 2105529) (lf 2105529)) (node (lf 8389500973) (lf 93465871220778) (lf 8389500973) (lf 8389500973)) (lf 3309943)) (node (node (lf 1342104577880981547) (lf 1157503178686709768) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 61028331806735) (lf 7305676342096147333132) (lf 61028331806735) (lf 61028331806735)) (lf 140204310192311) (lf 5829873772398985314328))) (node (node (node (lf 112711552966797) (lf 9371720695450234617886) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 1157540563290570778) (lf 1482805) (lf 1482805)) (node (lf 14564368537) (lf 1125991174495322134) (lf 14564368537) (lf 14564368537)) (lf 3350935)) (node (node (lf 1677910025) (lf 9298140892434703007788) (lf 1677910025) (lf 1677910025)) (node (lf 8389107757) (lf 1108000967859552338) (lf 8389107757) (lf 8389107757)) (node (lf 1827025) (lf 9224137738959569895460) (lf 1827025) (lf 1827025)) (lf 3473729)) (node (node (lf 270361) (lf 8855419042361449857082) (lf 270361) (lf 270361)) (node (lf 113812943986823) (lf 9002956938666584981512) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577896691) (lf 9224480031222948347974) (lf 16577896691) (lf 16577896691)) (lf 3391869)) (node (node (lf 97318390292645) (lf 88520081457164) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416017) (lf 1125976880844734476) (lf 5436416017) (lf 5436416017)) (lf 16712114361) (lf 9371783742546483036184)))) (node (node (node (node (lf 13355835527) (lf 9371657643955939688476) (lf 13355835527) (lf 13355835527)) (node (lf 97318524510351) (lf 765700456868823054) (lf 97318524510351) (lf 97318524510351)) (node (lf 1089988771796639890) (lf 9076536752677232869390) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 9298289549712696230074)) (node (node (lf 113811198713999) (lf 9150422816960100646942) (lf 113811198713999) (lf 113811198713999)) (node (lf 1107989974287311014) (lf 1157559255659610148) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16846119067) (lf 7748371185964799000602) (lf 16846119067) (lf 16846119067)) (lf 3178773)) (node (node (lf 120407060603027) (lf 9150512897748741242926) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228243487) (lf 6124949611188743929864) (lf 4228243487) (lf 4228243487)) (node (lf 2023655) (lf 7305676356389798494246) (lf 2023655) (lf 2023655)) (lf 3277139)) (node (node (lf 161631833489447) (lf 9150666037728258162766) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027399305) (lf 945832893064855564) (lf 14027399305) (lf 14027399305)) (lf 136905641320629) (lf 6715326490739862650896))) (node (node (node (lf 110512261243017) (lf 7896026204447548293148) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703085) (lf 91270269943830) (lf 7583703085) (lf 7583703085)) (node (lf 47834326425623) (lf 9076743918260092289038) (lf 47834326425623) (lf 47834326425623)) (lf 69827243728991)) (node (node (lf 82209907429036952849072136) (lf 8855220874082240544808) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416524441) (lf 1157560355305472038) (lf 12416524441) (lf 12416524441)) (node (lf 16980353229) (lf 7748524308352129875994) (lf 16980353229) (lf 16980353229)) (lf 3473695)) (node (node (lf 6241361933) (lf 9372080992216517935150) (lf 6241361933) (lf 6241361933)) (node (lf 96718788214909369626001440) (lf 1098953083653898248) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 131956832010408) (lf 1107976775717978150) (lf 131956832010408) (lf 131956832010408)) (lf 3285391)) (node (node (lf 92919941079177) (lf 9298239996915272777818) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495245659191222284) (lf 738667312084975628) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 1684415537923154006) (lf 8855220860888101011472))) (node (node (node (lf 1155085) (lf 9371909845535072895004) (lf 1155085) (lf 1155085)) (node (lf 16308953269) (lf 137449758998550) (lf 16308953269) (lf 16308953269)) (node (lf 5973385289) (lf 90167201529878) (lf 5973385289) (lf 5973385289)) (lf 2105593)) (node (node (lf 1243039678521868292) (lf 7527109346167288709164) (lf 1243039678521868292) (lf 1243039678521868292)) (node (lf 138001528610987) (lf 108862456561734) (lf 138001528610987) (lf 138001528610987)) (node (lf 14967038111) (lf 7748380198661611896868) (lf 14967038111) (lf 14967038111)) (lf 3326251)) (node (node (lf 86441664369572614550798350) (lf 9298122883533751631926) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9445588753034933305504) (lf 7748380183268449107976) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 69826572574799) (lf 1098971775352291370) (lf 69826572574799) (lf 69826572574799)) (lf 3449251)) (node (node (lf 102816082665643) (lf 747686057956655112) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448519) (lf 9076563773175485513740) (lf 14027448519) (lf 14027448519)) (lf 9150697582724241866934) (lf 9297861658262689251352))) (node (node (node (lf 918828892453707914) (lf 8043564129339985739806) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16443187381) (lf 141297579835418) (lf 16443187381) (lf 16443187381)) (node (lf 1794139) (lf 1107978974740693014) (lf 1794139) (lf 1794139)) (lf 3514795)) (node (node (lf 84628054252200188107210760) (lf 9297969756748374245422) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107357) (lf 141303619682412) (lf 12685107357) (lf 12685107357)) (node (lf 1810641) (lf 9002902910864219226148) (lf 1810641) (lf 1810641)) (lf 3211591)) (node (node (lf 1319065) (lf 9298239979323086733370) (lf 1319065) (lf 1319065)) (node (lf 963883583378350214) (lf 1107960283043561480) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16846348531) (lf 1126015363751706706) (lf 16846348531) (lf 16846348531)) (lf 3539325)) (node (node (lf 103915460010125) (lf 747686058225090572) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948559) (lf 9224470992137856385036) (lf 16174948559) (lf 16174948559)) (lf 69827377979451) (lf 9371909843336049639448))))))
set_option maxRecDepth 524288 in
private def p26252 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x230c2c585911282223e0c7828688c3196c35c895308c20094285835d06b6033475187c88d733aa435c8aff06c2196c32f865d0a0e13e42d585770af62c0c578838f15c2114421e89608d73196c32f89650cba259c2c7836112b1050632e865b12ce0be4257866112c60fe412281790cbe2594328835d0bda1d6c3ae86790cf61ae434b872f028202f4278810b02ae020c090888e9d53196c33089630cba259c2a988dd08c20094283850106ba0d5c1a8836112b204243f980d71d513a8e32d866112c619744b3855114160194749884293df016c004446193de3acc23049ef8cb6197c4b2850706ba0d5c1578eb51d45118632d865f12ca2564230865d12ce163c33089631d6215444a9855311ba19441ad83510bda1d7433d8697073a3a844f787c9048a16cc2d58eaf0a263a741054eaf80be01d43e481791d5d3ad615682af118600fc3f94eb38cb619844b1865d12ce0d844a985511d630e744f54eaf87f20302756c24507f215ca755c2f50c5d3aa6421807702993a9e17c84af0bda18bc3ad8ea58ef21dda751c1090fe53a86285835d06b601d40664e9f848615ca74ec18f0a793a6e088860115113a6606782e89d2f2b3450581ed152d3a56283835d06ae0412749c50106ba0d440a64e918b0e0b9406782749d1f2b3457e82151571370e2be8dc29d1b1064745c0010e3e1cfc33747679b621c72342c7670d0937de5708ab906b60d5c1a88349002e026452889eb1caa37da744c38706c937de28384f906ae0d242da84430516116414f87f103421f1c01686cd8d9a37dc1b74e87871e0e02742c0d300113a0e068805300113a0632d84e10a1d0496193812502d939fe127818f03a139f627c83e882430d2427c816c823b048408e80089cf705f40a44e7987f60d9273bc58304e9396e2788e5b0e5d39d606781349ce713c432187810e5539c63ae85ea9cdf15e428b4e6d848e081a735c6ff06dd37a6067812a826311cc21b412f8262001c0974a0f87fa37a2504ca090a32283a734c4f909f60d7a6f4c4d51cce37a4239850e9ccf12c425983688de71bcc19f41a5834a08ca71ec5dd1c7a176c2c0800906f2114a732c5770bb517861bb80088bbb177428985e09cc70a7c730c58304e5397e06781329cbb1a0439b4e5b8bd6396633d875c8e6705f4260807702951c5633f873309e11b8e256855b03ea0f0437187350e291e063c187808d471dac3514e578e3a1ace3a986b295532a94554835e9cab05fc71f850706bd394e2bf85169ca315e4727c5470a2d39362948516820305fc0804e4b897e18e2724c5191a45391e5558aad06bd391629185169c87346c28c8d108d3f1a7c3514e418d6a1cfc36d4e3f82fe041a0b3c17b064e059a71ec5270a4a008c0044e3b8d3e1b1271cc6b70e521dc271bce310e0138d62a485169c67024c3638e318ea61a42717c549077538b62a283ba9c57151c71546eb8f061baa715c2e303d138a632c85711c4f0cfc3a4874b0ded389638e876d8ea61db2711c38f06f938862c185168e731d9c39c4e1f80a20f2403d4e1d842619a633481d89c371b24352c73f0d492686330865d0cb6269c2b089a09c33085410d8a209c2f198432e865b127e24e42a889169c2b140427c80d3019e1282709c35b069215241164e11890636aa707c50b06ba0d6c03a80c89bdb37b41b64e0d8e521c1233bc6cd083219dc3914e0b84260772704c0170155381e0088e059bde380e0008e019bb21aca6ffc6770dbd37f636e8671800219cc3384dfb8cee1b326fcc6cd06e237de33b87068d1f1dac3474df58cc2197c29d853d070e06cc1b6819d1bdb1c1439486ca9b732a3c1b84dab887a369e1b88419151f1bfc34fc76b0e35038e32e865b0a8a038c2c386168ccb0e3c1c140e38a8a038c2cbc5870a2d038e24c85450cba196c2898619058a0b8c2cb8af31596367436a86650d3e038c6d346d987920da2071ca770cbe1974280835d06a216ac2d68dc3084a09dc54a8149002a36e40718139140d165e2a2865d0cb6144c30c82e308fe197c2cb85ab1b8610946d582e30db22a3c28d8acc9b730d6c1a880510792080c03f46d9858a367436c866d0e3a105a6d5ca9d0a362bf22cbcdab058a11fc2cb8ad31b3a1b64336871d1bda10622cbc2c508fe14640cb834906b608b432f865d159a36e410a86d90cda1c7420b85930b2e24ea6f9c139002201ba6f8c7670d3d37be09c81189bdb147c587843d0a422b926f5c7290e4137a61d083689bcf1cfc38f4de5871e14ea6f1c21503b137865878ddf8a322c0a6eec21b0341376e09c801101c51a2e3b3868a9bb31d4c3354dd7806e032a6eac51f1615374e2de893c9ba316ec4d24dcf8a322b926e6c04b1b95370e32f865d050a16b246cc6610cba370c46c4dcb803e00226e4c25b0bb5371e28c8ad29b8b14645844dc38cc219742aa855b126d236646c855111ad370628c8b0e9b5736ac58446698dae19a4362819c9b7f012c6dec017001136ee0f78a9c9b732b346ce8afc9b6f012c0044db58a22198432f835b06ae14ec29e839d03a136ce3b586fe9b631d4c36c4daf834219b43634dad88a617626d5c51915f936a62aa855b137d369e57a851915e136960d08da38dae36863b586c49b3f295410a8a449b3b08540ee4d9b842a06826ccc5270bb5365e5798215156936561fa82430ae1) (q (ReplayFast.packedGroup 6 0x271c157846902ee017c32e89c90ca2028c05288b912720c7c11b82f7017a02e427483f301ee07d40b083610d7626ac341858f0eb217b217bc65b0cbe19844e382af08d205dc32e89c90ca20d5c34b86990cf619f43ae86f70bda0cfc2c882f7129239fc47d44ad8cb6198474a88010fa60dec28589531cfa258c32d86610fa6197c4e38e95100211a40bb805f0cba272432889a312ca24e40448237145a289405e83d90d3219f41e4873103ea12b4278496586b60d240d2437b800a000c330865b0cbe13e41ae8349003e05bc45c852106f614ec4db85e101ce268c0438a1892c7196c33087d31d2a20040bb805f119600ac12089630d2a259433d8697018202e4041895292cb0904015865b0cbe19844e382af08d205dc32886ad0da21d7407f8965036e17ac0cb85b512b1259600280030cc2196c27c835d0692178400f89a313ae05bc04388b892c7196c33087d31196090474a88010056197c4e382af08d205dc02f8651002e006c00c896501821a5c33d86ad0eba258c07f49658cb6198428584f907de0fa44d1496392b216d42f549618d5a1d7c34b49598cc2196c28384f906ae0d2422c829f136e03a40a0437b8cc2196c285835d06b60dec00d83791346032c4c187d3005a021c4eb49538cb61984285835b06ba032c3e983f3079207d23c1c21715751b9e3c186e692a310fc4db4945847215ca4a0cab1158e0854571491780ae2372477c4af09e1237600e8008918f164475548c3957a29641ab8349053e2c3c1458140908719f434c47f98a0e13e41ae8357069238fc00b816e8fe71aec0af47cd8f061aea3a8c76b0ea11d860df81928e930134090470d8aaa1c3400446e5839e064a038c07100111a065708af1087a2c0a2aac6610cba196c340855513911b862dd89b68da7197c32e865b139616ec4de45558aaa23f2340c6610cb61a02367c35b06ae0d441a480191ca91a56330865f0a851a062a8855b11f507d6330865b131e19744c9854b03ea09ee1ce8364843b198432f8523038e14f20fac9eb0cb60d6c1ab83510692294472a80f70ff100ee01d86610cb6263c32e899306a20d6c10588ef03ea1f343858e9310b107d601d86610cb6263c32e899306a20d6c10588ef0aa63a5c285835d019a032402a80170012196c74988590cc2263c32e899306a20d6c01d820b11de154c5058139019e29ea039c6810d3900ee03981910cb600ec32e89930cc2263c1ad834903f61f2411689170a963a3a039c3650076017c0c1865b0cba264c330898f00e6009401e87cd02f209141fc80c10d2a19e4370821d128a063c477855305ee07d210ec65b00e600fc3fc865f132219744c98591043901ce32d865f132219744c98661131e141c1ae835700e616444a2818f0da501ce01d865b0a16141c1ae835b06ae09ec3e680cb009601cc42c807f031e251406a86ce80e70d7401d865b0cba264c330898f0a0e0d5c03986d391de154c4f581090ff203dc528427b807614041ae8351016a09ec0c7808100fa01340a4427b8cb6141c1ae8357128a1b3c10ec65f0cb62644154865d13260bd40c18469043a19e4372827a843b197c32d8991055219443ad85ec8077196c280835d06a200ec3a4814d10b100ee32d865f132219744c9858d0cc2197c32d8991118e0ab42a187c90306196c32e899306a214041ae814d10b20be425781750a0e0d5c01d87cd043a009401586cf82121fe210ec6610cb6263c1fc82430cba264c328835b069206e436786d10cf219ec3bb86970dea1d1c31780bf067e15c4041821d0466385a01dc6610cb6263c121865f13221944285835d06b60334012803b03721fe436984690cfa1d842f647498cb61d244a2865d132619844c7850b06ba0d6c0c781cf11de033438587cc8f93198432f8523038214f23a4c65f0cb6264432e89930b221d246e18afe8e93196c32e89930cc2152c4c747458cfa1d22389c35706a2162c143470d86b60d44105804f04051c2e09b81eb0aa6018c0408a0a88c317b419ec3890ec21d2c386423f8a3e176a0a0c6610cbe197432d865112ce258c4b2833d12a20fd4232846111ba08fc2a985730e8e19ec38583890282017c32d8e950fe60cf44a8850b06ba0d6c012802d019a1f220a0c65b0cc2258c19e895107ea197c4b2865d12ce118446e85530ca208fc2b987450cf21b840a08aff0b22250417b835706a207d435cc183050d118632d81410cbe259419e865d12ce0d5c1a884610b22250414386610cbe063c2a144618cb6197c4b28e950fe60abc0a0866112c60cf44a8846507ea19744b3865115fe17b42a8876112a619f438683890cb63a543f9833d12a200940168ea10f910f060e781908283196c33089630cbe259419e895108ca0fd432e89670ca2141c1ae83570b16050446e823f0aa615cc3a3867b0eba17b415781050fe5050632f865d0cc20cf429d85130b5a148c2a1858b0cb60d6c1ab83511cfe063c012820b02823a543f9414180be196c33089630cbe259419e895108ca0fd432882af0bda1d7433d814102ee1a5c42180730f920914060414180be196c33089630cbe259419e895108ca19744b386511d4e05042a887c900ea254a19ec65b0cc2258c35c895307e219744b38551095a197c4b2865106ae0d44230805f07821c4438986790cfa1d143bd8573067a08fc121862f11ba) (ReplayFast.packedGroup 6 0x270424f8e150cc2196c0ae89ab0cbe0dec289853b0cc2196c0ae89ab0076198432d835b06920d441ab80971caa03dc400437b8cb619841ad834906a20d5c04b8e551002142c1ae8039019a1f4c11b82631382126c02d850709f200241df803b0056232c1bd853108a60fbc4db80e7117100ee32d86610a160d6c1ae8039019a1f4c4ea806506c200ea1dfc65b0cc20d6c1a4835106ae3954400850b06ba00e406687d30a0e13e44c1802d06f627a4229895113c9098e23f823700b604dc72f847f046e016c04b81370cc2196c28384f906ba0d5c1a480cf025a05bc082880101aa252412d8263028203a44db83bf0cbe196c28384f90a22176c6e5845887df13e41a4835d02de198432f865b0a0e1fe400f801d1002114c2ec8958877f13e41a4835d046e016c09b812d02de0eec0518008846f025c330865d0cb613e41ae834902d622e411b89c1021e3a5440080e5028203544a483bf1512151412d861c877f197432d86611392180412d8980846f196c330850706ba0d5c17b865b0cc20d2427c809706ba05ac45c865d0a0e140407380e5136e050411b80d71356106c25084550a8a174430c42378cb6198417a823701ae26aa17bc105100108de32d8661069213e404b835d02d622e428380e701ca26dc0a0841b046e115217ac351069215242a282e8846f147c2e88516823b028c0904097807227e404b865b0cc200e41a8835b023a082c47d81f31479025e32d8661023a025c33c87770cba272417c84af0cbe271c32888c70c5e1c4c4a4411d823a0e7408e81cf0d290476330865b02ba26ac08e865b0cc20d741ab85070212200406a89490a160d6c01c80cd0fa6260c34a8237031e018c47d415d8cc2196c283835d06ae035c0ae42378cb61984285835b06ba00e406687d30a0e0d5c4ea802d02bb0424400411d8cb61984285835b06ba00e406687d3012e19e4388865d139212bc1b081f500ca0fcc1df40978cba196c33089c905f205d401c865f138e142c1ae835b0d561d6c04b89491d2a200423482af01fe009406b80cd13561f4c015802d1196260c08e8183031e23ec031823d06c207d41f986e2823b19441ab8351050e162c2f640978cb6198406a8e95100100e632d86611d2a200404b8949046e0bdc32d866107de22e401c8e95100205dc280835d06a20524085804d023a0bd400489810eea047c18a868313821aec264815c85eb197432d86611392197c4e380971292164417a80390ca2013408e80091302047c4e084a70c0218aa17bc6610cb63a5417b88008633197c32d8527053608762c185da812f025c1ab83510f920a1c04b85230f92196c32f86611d2a200432e857d0b56087429d866d06c219f412e8319028219ec339467d8072142c280835d06b60d440048db7009e013406581490406020233dc65f0cb63992339c65b0cbe19844e3850709f2297422a86e08cdb197c32e84310af616aa274c04d00110fbe1f780390012133e27c835d0692033c0b544ad8dea0cfa1f7c35d00961d2204bc65b0cc23a54400809705ef014401c80090a020d741a882f70633198432d84f906ba0d2412e80cf028205ac07288b885ef033c4a48149046f035443440b9872a010a04bc0970143198432f85211bc9025e52086610cb60d6c1a48097143202e411580a1148902e601c865b0cbe19844e38e9510020abc23481770cba272432885070a02013c05c802501fe0024357867f0ec617b42c5858f135602ee06984368173013c1a4809706b608cc17b40979482292405c820d0176025c11b81fb032229540d9819d0d8e19b439e85688177020c01c865b0cbe19844e38e9510020abc234817700be009406180ff0fa6010402186ad03660e1c33d819d0d2e1b2c05d867307de1c141b6423786920d6c11640b98096290432d8661127202e417b8d9e8173020c32d865f0cc2271c74a8801055e11a40bb805f004a030c07f87d30d5a08dc33d869701710bde01c809703f600240ca826103c5025e4ed8a410cc2196c1ad835703a228f40da88ca8073196c3308003007200dc00e8099013624e404b8a411b3e15240f28075076d025e32d866100723a544008037012e22e404d89a3099e026449c831f003e0074041865f138e0abc23481770ca214041ae835112b203942da81410bd61d6434186bb02be042c0a48869021a260406a825b129100de32f86610a160d741ad80cb006e00d42a140a1842624e201cc65b0cc20d6c1a487d312c6028401280170036006401c898307ee0bdc119893885ef196c33084f906920d740b788b90cbe271c74a8801055e11a40bb805f0ca208dc04280c114321a5c4ac867b0b6a39c2050c65b0cc21f4c74a880106f602844c1802d05ee275c4f286610cb6142c27c83e913da0f6c4d142f78cc2197c00e89db12b2147c29d40a192c6196c33087d30cbe271c74a8801055e11a40bb865d13921944280835d06ae0d442568083003a13a44d183ef063224e405088b9099e0bdc19d823d11f639fc4a4859101aa17b4434875902921a0c08587f285ef196c32f8661138e3a5440082af08d205dc02f865106ae0d2405e869705ee19ec18d867c8633196c32f8661138e3a5440082af08d205dc02f865106ae0d2411b80bd0d2e0bdc33d83190cfb1d740a085eb0b6a0a7a274c4ad003a020c4b1865b0cc23a5440087d30cbe))) (q (q (ReplayFast.packedGroup 6 0x23642b0855b13411abe02b850b09f20e941f486ad86ea0d92355c1f50cc219744c3869d8abe23a42a989888ab7156c478469b86ba04841a883491c32038c43e883105d20434483469182a218b604980011bb21a4208ec35d023916862d085168bbb196474f45b384a20322230c4d70c9d100e4828dd3124d0fd66d181d687e30c3431b4377880612cc287433d8cb215c211fc65d057a16942fc414d82fa053211cc1df1cd90696128820682eb160c0adc0d30845052617c862c827f11b426d83fd0a1d04260ba865511dd02ee0008e010229026602883b4804b009402b80990012196c32e835d06ae00942838017020e200c00e80a10cc2197c1a480bb05120a7c28f85830a7a14ec35d81b3070e10e408480e9148203dc4f04109949203dc4f240e98d9a067a05dc65b0cba0d741ab80250a0e005c08388030142197c4b385dd0cbe196c28384f908a611642c4823e8133001432e865b06ba141c280835706a203a41ce8109100602644d680d710d605240a640998132141c28080ba81d30264283850101760d9a01bc22503d10096012838f006d020615681b8806f0094330865f0a4214ea012c65d0cb60d742838357004a00dc084880302b6196c32e850b06b60d7401280cb0faa1f2407440378cba196c01b805f0a160d6c1ae802501961f5432f89cb0072141c1ab8109100606944c2813f00560204466413f804a275c4f2813f13d9069623483f9048a05e401680c107121a7437e870e806f00dc0a4c35d0a020d440a4804d0d05020604c865d0cb60d5c1a8886b01ae03544d6894b06c20a1c0c7808082b7026432e865b06ba14041ab8351029a0a1c43580d5129500961ce8024827f197432d850b09f20f6c1f489a681d3142c27c835b069204fa012c65b0cba3a544018985004a198432f8543039e03a432e865b0cbe272c1578099007219441ab8351050e252c13c846081d3196c32e8e95100613e41a4835d02de22ec4c28025147a197432d865f1396119401c83f50ca2141c27c82af01ce26f422c85b5067a17aa01bc65d0cb613e41a480e90032006c285835b006e1f5409fc3e9046604fa074c65d0cb603a44c2835d0a16141c27c835b06ae0d2406587d502b60084083816f100622ec01689d7010a08cc49f415b8cb61974285835b06ba032c3ea80e90cc2197c27c83490a860fa40d2813f8cba196c4d38039127e158c09f40e982b603a209fc65d0cb6269c49f8089145903a632e865b134e03a409f87d506ba13e41a4816f1176021c51641a78e6a1a6a09fc35d0a160d6c6eb40e9800a000c32e865b0072197c28384f906b60d242b1893f04661b3c0d380190042200c4b38e3d0d55026632e865b0cbe272c01c86510b1603a474a880302ee0abc23485ed0eba1d7c34b8747027e017c04c80370faa09141fc8571018200b40158985119a056c4d389650d5d056e28584f906ee0fa204cc13f00be197432d865f1396162c0748e9510060abc32884690bda1d743af87470d2e05dc01c8083017a1f5404c809b127e269c11c83ed0ac615c205ec24507f202f209fc65d0cb6197c4e5858b01d23a5440182af0ca211a42f6875d0ebe1a5c0bb803906ba14041ab8351029a21ac1f887d5048a0fe4356813f0106007405e80bf00c60194016802b11fa264c4c288cd1cfe0d842d9413f8cb6197407483f10faa3a54401815b027d1abe2b1893e82b7056c05b80f71431056e07b89f8827f196c32e80e907e21f54356803907f20d44280835d029a21ac32f89cb0b163a5440182af0ca211a42f687630e6a1abc3ae875f0e5e05dc27c834913ae275407f813f09e205bc0ad88ba8d5b00e412286510cba196c32f89cb0b1603a474a8803055e11a42f6875d0ebe0fe434b817706ba142c27c835b0692009400d8019002e02fc0b783e9046622ec4d3808b127d0fc61ae850b06b6033400b80c881d303a41ce83570cba196c1ae850707e2041440143f181d2197c32e865b130a00942c589cb00721944157846081d31ab41c786ad0cba196c32f89cb0b160d741ab85070212200c157865108d217b43ae875f0e8e00e433084f9069219b42298dc30afa16b42d5836113260fc435d80e912ce0a7c12e85230a7a068c49f870d12891aee32f865b0a3e1762356c65f06ae19841ad85430a76148c6e181d08d571164074446187ea119423045dd8bba03a234cc5770d2b147c28b4683819e002233fc39106c903a632e865b0da603a44de467d884a16aa33dc521070919e61c8804681d303a452e43f387e6219c42a8113103d0fce1f988a3021e25f2339c5210a2d1556280835106ba052c01c865d0cb615544358553105915561ae81210a160d6c06480390cba196c2aa85530faa24fc4d38063011227d22aac0390cb623cc46d887711f2158c0878a7e82bb07d42aa815c8c5f0ab42b9ce270ae517461c8804487e7044408688b687df148474343bf86b6081a17bc65b05ee20da1bdc2cb03b50bde32e865b127e24cc74d891284c7044454442378596244a0aec65b06b60d445058207012f025c3cc80690f69025e0328067105900ee1c783668073198432d850106ba0d4401c803b029a21a201dc03b046e198432d82631382126c02d809702ba198432d850709f20d741ab83490012005c00d816f08a622e44db80e705ed057624f8e14807708dc330865b04c6) (ReplayFast.packedGroup 6 0x207e31e860a90072a146f78a12900329fc6f78a0c8ff72a246f78a148fa716ac3e947f98a3e1fe21d7c65d0cb60ebc4b947f9946a28c4516863d004a00e42a58a288fe7146457a47d5956a29ac31e843d090626ca3e9cb130a322c1a3dfc7010c7a1d4c39e856c8f770f443a347b783421ed633886ca8eb72c2c2218a548e2308443ad8ae884231c4410846e1934a247c2b0899e8cfb198432d86e11231049e093867d0a46196c28985110cba0d6c1a4835706a2391c3bac0e305ca186233ec51f0a4619f23b9c5b9132d1d762838501086e0d741ab810509f211445748af914ba2c3c214843f1152255c07287fa8eb72b7438fc44114911c4621e844314991c2e00081dd1b6219aa34ec43f0e8d19f609385210a22196c289865d0c32185c23f867d058a0b940718abf1562126455a843d08321c7c39f86db03ba158c6d5467d95760b940714127824e147c2918ad115b22b5c31e835b06ae0d441a48e47053e05041458a448c7f141c27c8458824f148c093421195f210fc52e415d8c16389420c41278a42147c1a48357053e0d6c1a4822d02ba033c28986610cba196c28384f904ea1c2c22c81270422100c5748a5d0c7e2be421f892b124a24a42af85fd1b4d18fe289849b0845084627c850708b2144c32f865d0cb61a744a08563042a18f452080250e22110c1b8899b13761bfc1d0876b08461c6c6cb858d157a19f420a412789f2141c22c810b0cc2197432889cf15c62aec5858a550806110c1458211028225744af863f0bfa256c24d812715e6222c20c815f0e361b043b587350dfe1b143a6836f1b2a067a385c50709f21c2c58b845908051d2621f84188dbf110c3a346d38ac6198432d896d0ac225ba0aec52302b908de36f860b0dde1dca0aec51f06b60d24116835105d2196c3ae85210e9205743698abb14d608dc55f46d387a2197c32d850109f21ed43ad82890f6e244c487863d0da616dc25089090eea2bf23dbc6ab0c7a15b46d7873c8f6b144c32e865b150a0b2c0ee891312221b5c2fe876b12161b1470a879983421dde144827482bb0d441a482e90a26196c28384f90d3a25040ae8abb14d618f41658711074225f42418ab501a61164211415d8d3a0f441a8834905d2144c1ab821514fe384457980d302b91dd6289865f0cba106c2d58dc4846f18f411b475d86ae0d2458b870b0a420a7c3adc5130a0e13e413a840301a6114a3a4c0630a2614441ab8349077638540ae474786e21cee00086ff0ed6199a388c039004a07d42a88e8e8e1f1dac735470d921a17fc49b470b961a085456147058c7a15b2371c0630011100e32f865b08051b864cd85611329100e20186e10b7216dc48146e18cb6197c20181410b7624aa366c76b0e751a765858215157d15566fc81a0877f2c3c3368af8875f26c42ff89b28753144c1d2c3570692057614f8274825310e41b841258c06180401240638a261444330865d0cb60d74285850109f20d6c1a8834900ba155434e80830462018c30c86170252049402883af075203240a5820702ba1c2c031812901c61b8a031c05b00c50bde32d80251266180448942638cbe196c01281d58b1a24f2031c35b0d3a020c1a4805d04621554330865d06ba142c28084f906a20ba41df80510192052c03183e9074a0ebc294815d0e221b8410b870f0d3a01742aa84f90a16020c1df806307d214a4028835b069208c41d283af06a20ba41ae80c90a02052c0ae86e10e0a1c4410b83d1000e144c13a82890e1a3772031c50106a20d74028814b01060d6c28580c906920ba409082310cc219743a383a90d9a085c13182f70e261eec418890703aa018c50a46cd8a020d441ae814b14fe1aac366882710e6043c47147478a020d441ae814b01060d6c28580c906920ba409082310cc219740ae87110e17085c389872f123a24843dd870b10611cbe2af87bf010e2202389c8d70abe234a388c50106a20d740a586ab141a1b3446f882700ca1eba369c65d161a1aac369426385ee1984131855f12591c3e486882f12221c2c3db470d8d961ca4349809101261c34089860315111c36330865d125a24c438588328e0b28040f88ab88dc30d7404181210dc2084c46888d510e2233c46c811314f51b8632e8ac30dc229aa0eac1d50bfe2482371c52315751a7602b869d00ba155428985110cba196c1ae850b0a020d6c1a8834900a2016c1d283af019227d40a58a1d0c2e081c5148a3505d205740f886e185961abc2fe88e48d3b015c34e46d3921617f448846cf8ed609d4362828903411a7602e85550a261444330865d0cb60d74285850106b60d441a48231145a014402d80c913ea052c1df8a2903e21b3c36986170752057434e88ec8da7287432d8351069228d417482cb119e239c2b288e08d9f198432d809711b215942b088f0877f0d44028805d077d1b3650681f115f91aee0df81908d5f238c2ff88f684c7098c2b1c5650ac600e2131c66105ee157c48688350c06098a355ca7f05962c3234dc2e30c3115562aa8acc8253144c288865d0cb6186409486168ab726344c5855311d515561ad805106a2081c28985110cba196c1ae850106ae0d24568805700b628841188a6f02961abc2ad83a90c2e155456c863d15ae149c2928e47158e0f6c34d455b94420d6c1ae850b01920d44103866102ba148456383db0d56)) (q (ReplayFast.packedGroup 6 0x106c2c687d28213197c10c86610cba196c328879b110e2204442887b100e0fe412284cd0e5e119408485710e8a1cc210cc883010e1f02107c089020e020c1a4835b046613e428583e90246103c32f865d123e2484107851f0b1a0efa107c089020e020c1a4835b04660ab2044c35d020e020c031851106920d6c11981e905c204840f284f90a160fa4330865f0cba196c1a885bd024e02240458563076e086410789cf15c6383c39983d50f561e443d387ad0f520be46ea85b90f3e096c71482a90f3916f608385bd0a3e2afc10d8b0a8b7b0d241ab85b5053e16f22f3c8a7010a1f3a2dec063020e020c1a4835b046614440f284f90a160fa40f482e10b6a0edc707835d0242141c22c85bd0cbe196c3588773133516f632f865b0b7a37440a045bd8b6e16f44aa422b8a46148409181070106018c288850b09f20fa43ae822a855b13e4285810701060fa41ab83490b6a0a7c3ad422b820e0ab43c184f90a16020c1f4812301a60d6c1a4822b0a26197432d83510e420ba428f8275051218fc4918921120e179c2ff8b168c7f041c3c1812703421b143b586d70c7e2bb41ed8b0c8c7f19ac1a8834905d218fc35582cb07b629ca335cac707b62b4231fc78306b60d24041822b0cc2196c48689130abe077456845e78cba196c4918921120e18fc2ff8ac30aaa2bb2156c52305590c763358000855b041c041835b069208cc29087550eea1444083876f0eaa018c0f480830cc2197c32e865b0ca20d7428584f905c204841f4851f0a8637545748a85070e0f6c491891f124222f443e83a5063a0ab40a8828d0dd21bf42c687650bcd1dbe3aa876f0eeb147c55f476f8eaa041c10d8dd48ebb126c1dd475b9202197c32d89230b72247a3aac65f0cc2150c29084f90b6a141c22c81070106048c06984f90a160fa403185130a22107c1b083b68e43048c28985110cba196c24c86168d031cfc3aa467d8e7e1dba091c521024518fe32f865b124616dc48f41238a46048a208c65b0a26144432e86191c2a09d21d4c7c5010e221a152caed0c7e2c5a091c51f0245049e55883db1575038e1a8834901c60ba2091c1070106144c288865d0cb6142c28384f906b60d2422883a915d22afc57c812704560fa458583db0cfa10ec3ba865d020e2b5c10989210cbe247c32d89230cc22474328835106922c5c2ff85fd120e382c48d82e902461b5c418876b0d8a37742c682a50a963a9a201c1e905c2128471743a98a0e13e422881070106142c1ad8349024e08ac1f4878308060a2420883a90eb61d746ee86c50ed61b5c0ec86810f7e370c2c783db1b9d163e330865d123a154c490441188060a2427c850b020e020c1f480630a261444330865f0cba196c48c8925125624a4493855f15762bcc0d086cb0e520eec390847f082210942c787d38b562c223c1c7830426086c56847838f062ab23dfc75b0d0207640f78a95087a2a4a3aecab1087a2ad23adcacb087a2b1a39ec3711b661b5a38fc35b06a2080a37fc62500491b8e1458a4d1c2228e2358c7c7010a222a093c10701060d6c1a48233024d18fe21e8afa875f2b0c1458a6087532b8c21e8af2824f13e428080631c5614440f482e10942041c041850b07d238ba083c5230a42049c083865b0a26144432e869a820f049c3fc851f020d0e966f681a0820f196c28384f9074a114408380cf1c2a1ac41d4820d06ae0d24083829f099e3854067850709f20e9422880630a26197c32e863f042238bc1e886e3150a2be43ae84830b5a09841d746e3823a19b63df83708b371d4c39e43a986ae0d24083829f099e385406780050a0e13e41d2845100c6144c288865f0cba196c0f281e9015209842d683b90eba01d41d48ae30cda2bb21d4c5070a02144c32e865f0b5a10dc27c84510cb618fc3ad82110c7a009446189a90b36251a083c10705c20ea2358cae315da2ba4336cadd14e618f4241871f1365041e27c8501074a128408380631c5e06660528008820f141c27c83a508a2018c28985110cbe197432d850103d20b84250810715c62bb45748add14e618f42418025136627142dd814104b616b42c68ae4820f0e94031851103d20b8427c85010942079428384510c7e38bc1e881070cda047431e80090a26196c1ab8349002e0a7c10882710806050473f8199119119b632d87d5157504765798e1114fd041e0318e2f06ba141c1ab8349150a2be424186e3002e047414f821114ba041c456895b01ca1ff231fc4f90a02128403185130cbe197458b8afb087a38bc1e883710dfe1dac38d8415084a1f4a1d2c51301a618fc20f842308fe19b41d282c505c21ac43fdcae315da2ba4570863d004a1da62a580388d63144433080630cbe0d6c1ab86e3002e02941db83610a8607446e183c90eb61ac43fd8a1300221da23fdc20d0c7a009446186251bed1ac650a80110d611da670188028eb70d5c1a4829f0a020d441ae814b15762c2c53f8a550eb628341458139107d1ac65868ac3162e19841ab8349053e2984221828b0e8e05042af895c874b144c06983a48cdb034c1ab83490dc619b414f8a4915c62bb45748ab1051618f40a0466d8a26034c31f842300c614440f482e1058a079423f841f0cc2197c1ab83510692005c14f82711cfe150c1c383610cda0edc14383d103f60db437f876b0d621da43fd88011006) (ReplayFast.packedGroup 6 0x23ca47dc057001123be1848206849b09342ba48ed804206c20b6c33102d900fe01f82bf1c7d23a62c2849d01a2108239dc73b06d9239e1c3853e91cb02cc05588e184960332334c2150cd1237e22086fa91b318ac75286f291af37f40ed48d583e2234e008806f827201bc331831c91a307c4008888e919f127406887aa8e2f07ac38b46c18d82076a466c24f040d045e232866b022d232e0b580b2918f0c0c123835e8ff7188430c84b50ff5230e5038a0506bd22e653b8a7506bd22a628c8a80914f07c4447cdfd03b11d56221875491170aec443c47702092216202888384a615d2364c6810d91220614281928d07014c34148678a46219a43ec2b3032521ee144819e90ef18a4253820e90e3110414580f290d710f41b7486987fe0e02433c1c1035921562208754906f0a14138483588da20d2362c3910d8920d626f84549067101c2d94831839e0e5429f480788621f52401c0d304e9200630f8619065e11823fec6210c2e0c042fc47fb860e17e215bc2b70b711fe606982728fab0ef41b447d381a610823e7c20d03411f1628c8c628f8310c41b347bf886200ea160c2c10b71124e24484930a1d1ef61c783648f5b10c41b447ab8b0a108a3d4c00d08c91e9e20285748f3f0ffc2ba479d8a3230723cdc63f0e461054212863f0e0e1e0e1b7838706cd1de6212876a8eef146467f4775838606b23b9c42908291dbe09386dc8ed73a2c20a475f804219923aec39d06cd1d6e1c883668c3b0e2c1c0461b8c3a145430d475585161bea3a9c21703b1199629086648e97003c338473f8516068234dc69b067d1cde1e8814f01651cd610981a08e670d9c1b2846b0972143a398c53f0a760b04397c46f0b711cb61c3872b884a0d9a394c2c50eed1c96162826e8e430044338471f8426076238bc1b303211c461c384250e1f0dbc37eca8f08291bee07b800d0df303c435284648def003431f46f5880e032a378c3cf06d11bbe196816e8ddb003433846e984ee16ba371c43d0882316a368c1b3008d1b161e8838080db02dc005831d0cc601b2360c1eb03291ade17e82068d6b161c17286b1819e09ca355c00d0d531c3c0b9462f8722006c0214243848618ba353c6551d4d190e02d875c829319540a445ed8cae17b22f5c6570bd517a6329864282ef195c2f440c182f2030207fc17701fd18ae32a862a8d431bf4376469b8e6a1b0231fc6ef0c7d1a4e37786a88d1b1ca435b46898e521a9a343c7290d1119d63a587168cdf1de4392466b8e7e1ad2333c73f0d41198e3a9868c8c9f1dac34344f18e6e13c2326c73109e1192e39684f08c931cac278433f8df20cfa323c6f7067d000633180008c7f19d400041738cce00020afc17302bd02fe0bc80be82c305cc0b044618cb611821f8c65d07e116ce0c085b284730bf411c40bd82f202f231cc6591d5918de15c8e7e8c6b197472546338ac62682066c1810199031e0c080c68197060406540c9830203220a3c17d028d05160be8144829705f40a5416f82f605ba0b5c17b02d515d63308574820705fc081410582fe04122fcc65d0c7116f632d864e8b73197c2fc416982f605a20b6c17b02d916de32d864c8b1f196c32544518cb61922208c65b0c8d100e32e863687ab197431a43af8cba18ca1aec05d1c5d0a9603b8ac6846b06dc19f86f5045f1d7c368420f867e13c472e86fa83331bc419f4141867e1bf437d4121803e0e1208ec04b018601f2084c42508fe105a083c22f068a08d203bc549041e01dc2a3810880ef04843fd8549024204743e484f90a16041c1f4835d0a020d6c1a8834900ba0edc1dd84a11c2a0b840f3820b00ee05bc095411d820e0d241ad823309f2142c1f4850100ba100a083c06300aa041c00e8411006e099c004410780aa13e403186610cbe14041ab83510692041c1dd84a11c2a0b840f3829f0a7a145c136857d111d041e28384f908a20f4408e819907aa0a945618b170cc20d5c1a4829f075e0504083419980aa0b84067819903d10f5608e84f90a0e114438883d500c6145c2be858f0c7a37822c7c0250b1a230a08ec05500c62aec5868b0b023a0b840f4820d1be900de02a80368243018c32f865b0a0e13e409045718a8e14c62c28516841f018c10744cd8cba196c4cc896b0bfe266a232c66f00011046112801d03610f562fd865f0cba196c28084f9137226ec2ff85fd12ea26bc17084a084d3089400e851704d206c20ccc059033105060a0856112b90efe05b8090855b146455e42a98906105a115c0630cbe196c2ed85d904330a2421c8554841f162428b41278e521a4a091c44306e104862c18dac8213197432d85870d35041e2aa86e3075d038e2418418811336ec56840638a46148409181070106018c288850b09f20fa40448109024e0eec390875d01c61044144863e8213041c27c850b01060fa409180630a221d7408380890f0613e4285808307d219741a4835b0466248432d892306a21c841748907021217fc469858f160d042609180d30a260d4404483490e420ba4139822b031e1c7a044c4f90a16041c04183e906920d6c11980630a220d741a881e503d20b840908089041e0edc70787330212147c6ea83db15d1042632f810701060d241ad8233043208ac28884f90a160fa403183bb0246144c330865d0cb614c408480870f8a1f0c39785b70f7a)))) (q (q (ReplayFast.packedGroup 6 0x108210ec07f00f609440654211838a0a540d74025804a231a0fac0250e6507560128492827f00941bb40fb804a04fa07cc025141d01de012850e80c700941af4035860a033c73d4025804a15140318596804b00d42be8024807311fc1e883ba804b03ec012803900ee152c57f407791ea03ec01281d500ee0d6c1a4862501f207d407d826281f303ec01288f50c4a00d42c18b0300ee2b3407c840f00c6196c28384f9041a3a3c10b8a29003a06c412f845514a211042cc894683ab075457e40fb806a160c07d41f58a3a23ac11640fb91ea00d40fa8afd0afa146407d41f591ea00d431e81f50afa2c3a0fac8f50c7a377a07dc929161d03e601a858903ea00d457880fb01f107d6012803903ea152c57841f58b1200d20eac6251611049623f835c81f715dc3f940f9921a2bca050c959116902260878852806b018c71a8089159a00d449288f50cba196c283850106ae0d4406984cf019e38545288af1020a39ec53d82cb09060fcc3fa897b124e21342c680f901f61a9a01ac08915fa2b3401a8e8f042e245c514403580c6145c01a808915fa23d456689cd0cb619441ad83570692049416282c9058e09d4050822d0dc21c342ad85ff05ee248c1d383ed048622f42c68aff1b8609ec0e840a195fa23d418c8b030c7a028401c8a511606273432f865b0ca2141c27c8ae108b2110c26689bb12560fb40d18243119104960318517006a022457e88f5159a13e41ad834903ba1b5c6d086cd024a0c64581863d0e0a245c514823102de0f6c36983a915c2246c17a4125957229440d082890516087458140679222244c2fe890a806b0f440448afd11ea2b34031865f0cba196c28b83ad03ea370c57f80350f92384c74781d90dae1b340ea893112761c140928595160624446e488fe806b02240fa8dc315fe018c28b83ad074623d40f5803500ce1f240eac65f0cb6384c74781d511ea197c2fe858d125d019e50580630a2e0e8c1e88afd0cbe197432d850b06b6009431e8b030bb2176c18c84390512384c55c8e8f0aaa2454570806707ca03243e141f580c6145c1d183b100c6198432f850b09f20d6c1ab80a107d214f413d88dd03a10226044893d0112370c6e240358a1614041ad835100a201f404c819100fe39ec0678009013600d406541d79d3a080a044c0630a2e23d404481d70bfa1da20ebc8f50112049403186610cbe197432d802503ae24242ed81f50ac225fc12d85ad1b8d07d601281d71212018c330865f06b60d240fa822d0ab60f4429d80630cb6197c2ec835b06ae0d441a4822d1c8e156c11583730549075e330865d06b60d240eb81f5045a156c49b83a30a9a24520fac31911ea009431e87c911f1075e47a80250c7a0224092847f0cc2197428384f9042a158410b863312fe24940eb831914620f945748459136a108c10841d780c6197c32e865b157e176c12d82ac8113018c330865f0cba196c1ad83490a2e1bfc0fa85630bb60c64144822d0112370c0eb855b075a24c42b089be8ab718cc48c41d791ea18942ff8abd042a06843638db10aae075a044c35b0692158c18c822d0cbe018c32d85db0512176421c88f50a2e07d437f83510406156c38981ef151608540d089190c4a17fc33b80888ac723d4031851703ea18f42b188f98a362a822b1c8f503ea18f46e18dc083eb196c1ad8351069200e401281f50aa60e8c1d3899d11f2158c101891d12651bfe03185170cb60d6c1a8896f0dfe24246e18039004a07d4101855312a925be0318517063214646da8dc315a525561d388f88e1b1c3401c408980c6145c2a4835106b6080c32f865d0ab625bc04486d304b616b44aa8a9e81131524044496f8cbe19743898af3161216ac2d6841b04b6238a2adc3a3075a156a47acb0711ea2c1c1ad835706a20d2428d8dc3155125b61e4827a92d70f941dd496783e207624b2c4d1064239ca3edc81501ca1f6a43ac57f1c9d21ce4028875022221ca4a8c0c3008523de2a382e703cd23d628c8b1291d71f2454b41f592a207d22adc6610cba156c47588f70aa223d22adc1eb0cc219746d4855a92c70b2c0ee42ad8b5a0ab2487c547121d01de050807692b715f428b495992f60434432495780b239d22adc6610cba156a4aacaff03de2b4a490c021035d246601286610cba24644904953829e0834059495180721544012494b8c7a05724a4c0190011251602d849b07711dbe3b78092914717f4451494180ba079a37fcad912121bfc569490380ba07a2369c6d3120524fe02883c9076d24f628d8a9c927300841c1421d80c6197c32d821c926b07ec0c8492d803e0e02494c63d161116fe31e85be8ba3006c2e849278cbe19744e185ff12f124961a883491d3124264848ad0923f05440494237846e077248ec7c90459230610d819c917f006c1c148bd8cc2196c46088bf0abe22f2386c6610cba1c3248dc50b06b60324065804d0bcf006c00443a98cb6179c1d489228bcf196c2b185e691e33a9432546e191e2198432f865b0dc124662af8936921f016417381e8920f17fc4984903920e198432d89031225243657c863d15f5242656c863d15ad241617081e89207157c48649018f6a067a43dcda110f523f66d9836c8e27198432d871291e7002c33848f18ac6198432f865b126a157c49e471391e21c4c46d48f18ac6198432d88f10ac2) (q (ReplayFast.packedGroup 6 0x16f211ec17b02fa205c18a81810f2e039c28682f1051a218c15784690bae08f4311861b08d20abc32a84fb02e20d1c0a087650bd616d42de45d782fa05ec03384fb068e2c142eb858f07e605ec0be881709a219540c0879702e21f8c430824507f2050410787650c4e17b23f1c50d06b215d22ebc65502fa06043cb81710a1a16d42f58765028208f611e82451052220c43041758b06034c13a85d702e90a3631180e7051a186c033817d03021e5c0bd88170dce27cc016802b10ae14e441146e78dce1f761ce818102fe010a373c0171466054452f428d89f60d1c2de82f10caa05ec0be8817062a06043cb80e702e214341ac85b50b96210407282a30aea218412281990dce0a32033c4fb068e17ec2db80668d5f06040bd87a1048a227234dc17b02fa227c0878850811305ec0be80888c8f05ec0be817f0fb2043c3f1428f82e2028205ec139017908d608684af1169039e0bd817d02fe1f9c08687dc8143195c15784691cb5019e281834f0bf6100c0c0817b02fa14341f980a113221f2c03380e7047a0914357888312ed039e0be884d0a060d3c2fd840312f612bc17c817b11361344190817f0fea06043e5865302e2039c0a08765046a25dc14789790a6625a41fb8467041d0a3e281834f0bf6100c4bd817f0fea11a42c685ec846b05c40a0874f0302116c3e540e782f6226c268817f0fea06043e5865302e20aac15788c512f214d44bb83f90a720cf44b4874d08ce1c52033c503069e17ec201817b02fa0fcc0508991109a25ec17c889b09a20c840c087cb0ca614341ac857512ee158412283f900ce039c0bf87f503021f2c0bd889b02e20d641a3822d0462020c34d894f0346231401582ab017e210c32340e78a060d3c2fd84030142264428683590aea25dc2af81810f9609142b0863d02f6226c0be884d12f60be4268832102fe1fd43298171068e039c1198197046a23140d1894f01ca0a8c0cc86e7051d08d6122802b055608d2073c05d03021f2c28683590aea25dc122817d109a0be40bf87f502f6226c0b880831252089434d854b15be2adc2aa80e7149d1a6e07282a30d360582050c17b02fa180c2ff80a0932305ec0be85fd01130224450498f87921fcc49f498d85620a7a4c5c039082d262619982330a4e16f24c3c2470415261625b83089307033c169827285a30b44139800703cd197e2a4865e93030944066497f886610d403b476f8ede07724bec3b907f60eea45fc391117d25d6170850a8b630a142be85b092e70344321849b12df1454211421f844e087c03147fd819e09cc15882748f570f241da45078a8a1ff21bbc323032a141c0c9422b87f6161411585850f560ddc210496188560d9a304c4171c4a18224aac29304fe09ba4a3c521071e14fa4a0ce8906d924f60c0817d00f524ee220894a926f06040bd8359068e02bc055801d045924ce21e843f14b524c628c8a4e925f06040bd8e089257152434c4929830205ec00f83e50155133e06784ce924f27640da8a3a924b17bc2d6492385f218aa48ec50909f6149c294845892370f4405548f1880223c2058c2b9056206ba057c0af000602c23d1c12b096e05323c6c39500360e022cfc53d0a7e11e415e859f0b0616e2104c7a301ca1e32102c205069a082248cc2b103252456023804108da102c03b445b848a0fe419e40ff855e11a407f8961017d115e22d84f508ad244e042831f02c105de157817692230f241b2490d88e611ac1c141fd83fa07fc031490b865e13742eb85bc9213015c1f283b68d7710fc20a41bf837e0064291886703261aec47fc1af06560ac401248f9896a100a0efc1f703bd23d60f381e903f207dc111806290eb070415e819283bf07e429181c103be06ac19181930562018a121c1fb04851cce28f8874848707940f382430e6523c6125809f019123b62a483330652240a475c47908ea0d9a46ec54906560c8c48148d9866619423b4c61b0c4215e42fc46ff80ba152437f81950322079c17d876886030c040f348c980ba15243f9865e918f134c03b846d08d60d9a45ec0fb09b60d9c23580768fe70da41dc836508e6135425883fd00ed1f262a4865f06ba0e041c2813f89a604fa399c1fb126a1b8439981948f8723c4315473385f61cca3b4c5490a16079419287338492018a389c4c102991c3625e814c8dff065415c81908397072c0c946e183f624d415c81948da711ac22c43b180420ec2363c1910606064a353c1c10321198601083848cbf01741db465d860a065232dc4e10b6d194627085bc8c6714a4476459981ee00ca2b1c4990f55156e0f482fd03c904fe236813e8a9b0f1c1c680768a0f0acc283416f865a137c0b7450f864e05ba285c5491281141e12782fd00c514060e085230a81124e00e849289f328ec4ec84cd830205fc00c84cc89df04e453444cf82f605f4170812a899b06fc0204493844a02a223ec43f1b4d0fb62c4841e876314a41c043a989be05a21d1c6930e0d0dde235837389b601da1afc49907710d6e2c3827286af0a1413743518b0e09c208ec04b0186047403d8309861239ea1a4c0570a8a0ee218cc46b0836115217bc4eb09da13bc2ff831711b10bd62a481e903ca0bf4128820a855b0c2c20142a588fa0b0c71f42838afa0a0c137426388fa041212fc3990a81090e02781e5064a079a115c4b30972) (ReplayFast.packedGroup 6 0xb4033817d069e140c329865513a20fcc2f588a0808305ec016817d0102191c033846308ba119c44b88991122063c1f980bd0a661abc0bd889d031e02240c087a1069e140c1ac834702fe14e4436802b0556030434b81a7045e1d340db833d032e15842af8879112a08b411980a50a921da402089f2817b05ec0c087a102fa20340328361112502260bd81810f420fe41fb889d0a662242039c08102f605f4016880d095206043d0864702e21c54278877d00e6022444e85350a6621b4448824105d90226040817b02fa00b440684a903021e843238067069e140c12280bd0b1617e404481490aa2224c06a889705da0d8444840d582f605f406b880c817b05ec0be880d069e140c49188a10bf2168c06b8896805b0204323817d069e140c087802d0bf202f434d85a30b4a212406c8838817b05f4040810f0fc613240bd80d507e6194c281834f005a17e42c584030ed2191c15784690a2217940c0817d0f2a213c1fc81710a7617b43b18715094a128c4238361109100b60c0817d0102043c3ca87e3109e0fe4122817b01aa0fcc32980bd0992191c03381710112186c2538b05005a1a6c1578469041e1c5431487630bd900b60c0817d0f2a1b9c4f9802d0056211429c882081ab05f4040810f0a1a0d6406a8575109d0356040810f02fa03fc41780bd03021e54264864709f60d3c28183470b7a16dc07285b50d3611a407384a710a617e4307858b01aa05dc2e985d50eb2212c41e87cd01d6244a07fc0bd01021324087864709f605f41a7850306b20d1c2de85b70b6a039434d846901ce129c42985f90c1e162c06a81770ba626242ea87591096020c41e87cd01d60582073c0810c8e06040be810f0f2a0fe4264828e81cb13ec1a385bd030205f4087879507f2091432c84c90c8e05c41a785030626063c41e884b01ca0a8c527845d0bde17e452b8877011103560be834f0a06129c2518853109216842fc40bd830205f4040810f0f2a191c0bd833b064205540a9831f06360fcc417883d0fc60c4c427869b07f203fc015859110410206040850d06b2039c0bf80810fea03544bc8469055e04340be884d03021f2c0bd889b02e20d3c281815712b2100c2fc813d027602f209ec17b113605f419085d707e502f605e83f9048a04f410740bd848a02f20abc245055e0be40cc80bd82b2055c19f81a70179066617c84af07f2091423482af041e13c40aa807301790356086808102fe1fd40be884d03021f2c0bd889b00ce14241aa8171069e140c0eb80d505560a8c15388c5129e250c29a831312ee0fcc1fc84d1033217e42dc853912b216d44b484af08ce25920ccc17f0fea05f4426817b113605c42c585a70b4a25c44ac84ab08c61f0a086c0810a1a0d6432c80e78aea25da06ac0810406075c06a817f0fea05f442681810f9605ec44d806702e20d3c2818359067e1bcc25681a7021a3a9411789690332231401580d712e2039c2fc89590a6612bc0a481b912ee060c1fc85530182238c02f820a8333020410181d701aa0662101c17b113605f4190831b07e60c4c4a741d782fa0204426817b11360d3c28182f305f2250c22d8958833305fc3fa817d109a06043e58171067e043429c8968821b069c17640e78b16168c4ac84af0c5503560c087cb04820914462853512ed0206033818102f605c40be80e703ae043417787a50102139c27684eb08c611742338469115622b445288b301aa063c1f9819904060504120824510de14dc458420382f60aac29c886e833314241aa817b0f0e1dfc2f485b50b72162c2d18198831f13ec1a385c90b7903560bd817d06220c5c446831307e502060bd81d7021a06043d282ef01ce0d540b8817d069e063c437802b04820aac10183f30fc622c432c83f9046a0c444468313116604e406080d50d2e222472c822f0bda02042c586b8846b0aac120802b067e069c175420381ce0aac0c0817b021a1e94120802b05de05c428683590ca60c5c19f8139034e03041fc8202831f05ec0eb810d03021e94073806702e205f41a78503047a063c19c82a3055e0a9c44688b3111214d445883f906260fcc11f85b50b9a22b426585e90f0a1c5411a845b8b4a17e211fc17b02fa043418983f303021e941fc82ef0a1205c411f82b7046a22d430d858b162a18ac3bd877d0e8a1c54320845a862713ec1a385cb0b79063e0eb810d02f605f40c7831306220c5c43f888d07e616460d1862309f60d641a385908c470d3c28184030bd7175c2fc45918b7a16dc116857f059b151c30f418f83ae04340c0817b0f4a14341ac818f048a080e2ba88b0831f075c086823d030205ec3d282ef01ce05c419f81a705da22940c785391165066631588b4831f075c086817b01ce06043d28171047a0bbc19f81a705da229429b88b103321bac0a0877f0eca0d3c281818f0bf2162c2f6418f83ae0bbc086806702f605f41a78359046a22d40a4862b0b22154c4448873031e080c0e982cc85db00b41fb82eb8272030211ec17b0cb2195c45885351165075e073817d069e140c11e88650bf2075c2d285a31076036442d41d782fa08f443280e710c60abc234817d10c6195c281834f080617e42bc858b02f6205c18a81810f2e05c428683590bda15d43b28861048a050417682eb105220ec2eb86210a22151c0eb45d789f60d1c307828d8d32))) (q (q (ReplayFast.packedGroup 6 0x129617181e68277254409d8044894718d430f44938536177a23dc43f06e111a610a888e88cf10fc6dc86ba88c70a6c0d8445d866205aa22dc43f06dd0fe621e837087e713cc27e845280f301e403e84c11cf50fc60318e690a12114a1f6c2e904e90f2e1dd83b709a612cc25043c580f21bd403f43a5800a19e21b9c2fb02ad0d7e1db84d509410d5e18182fb0a150cfe0f5850a867b0cac012433b8666176a176c3c505d90ce6184807c863f0eec4be8372863700640d74319896a0eba18ac0d306290c5e13c80e0862b0a6c1384313838e011a188c29b019e09c217ec0d304e10be61658d9c85ef12c425c83b885eb0dc401c841885e7126411e822b07750bbe17086b0824b0f4409242ed879601da175c4a100590b3e09f83ba858713d425042bf826e07ac03f41799d16105a074c2b301d102f60bc80bc855f144c2cf42ad80a2263a155c38b0a990a9e02e82f485471fcc1db410d87f60432147c2b31231020628f8080851b16240ad426387322582122c57d12a9090602887aa847f134c18c42118a3e084211ec54506bd08d602a8492846315f41ab422f85c2255a107c0591209080e290883083af006c33c41138a92044a06ac32901a906fe02b8928837314a433041b78a421e320d3c5291271066626681be831f0164267417780b223da0b8c0d307d90586161826282bf12fc15641598a92240a01fc47b007d055e2c4880282ab16243fc415389860fc20a4c57d050a0d5c16286c0827b010c09dc2bf0209044e02e83b882230c2c25d8402821f09d417d8286821b0ff41b240ff87b6086c2aa40e986560a7a073c2fd068a0b5c10040e588860dba06cc51107860d941fe83b681ab1854060c4d70b6d02f612283f90ae502e66ed8df10001025e02883b8810f149c28b40678c3e186c2bf865080cb0d641a38230808318f42e2402d817e05ec0be812f005a01940338359069e081c53c8a6d13f607c40c087af0f62021c2fd879305de12a402084c9062a121439386a1059d021e0c0834f0a06100c54386010f650196016817b02fa04bc0338a6d008229e40c0817f017a0194001805100ae03044fd8a1b13ba07c40428087008607641c380b90dae23f45384065877a0d3c281834707720ed42a28403150e196c49e8a6d14f206040be834f06b227ec103806503e2025c41485fd10550306028805713f602dc50d40bd82f605f4097802d14f2019c5368181017a07ac0f889fb00a201e205ec17d00ce06041a78359017a387c10340bd82f605f4097802d00ce29b402080bf13f6030405e882700c2235a060ca6d017e27ec0be882900c2030406a888e818305f4414806114da286c042888e817f06040be8e1e817b0104264831502f605f4097802d14f2019c53689fb017a286c0af86bd0d7e19bc42180c101aa076436e86d50e72157412283f911e602fa06ac057030205ec10680a9003a29f410a8a688183129c3008484817b00b40bd817d025e27ec53c80b713ba146c1e08a64810317bc29d40738a3229e2033c17b02fa04bc0168a7906ba01742a483b9115229e42858549120601cc53482251436019c1de81eb03f613344fd806d13b901ce1ac8549120608341e8850b00ba0d541a78347032e08cc4948a710afa145c0398081070e0d9c21284311172147c54180a5887a028637e8370810315f41d2828906ad01ce0c0817d069e0d6470f820a80cf146c53240418082019c27d83470b7a15142bf834f0a0601ca020c04100cf00b40bd817d025e13ec1a38a8700ce16dc04086010bfe22da040c8a31135019e0bd817d025e00b45438503069e100c27d8347116a228430185b7117501061a78503014900b627d83470142144405e828d017a162c0508511008205f4040802d022606040bd81110f221f8c40c83f9048a19640bf87d700ce05c41a7850307e61da418b8403103a129c178862b0efa1dfc29185210e2a05045608aeb08ba119c15582a301d102f6050804102fa02040168113030205ec08887910fc620641fc82450cb205fc3eb80670a120d541a785030bf202f440e83f3094e0bc418b80c108d2147c2dc881a814301040be8081005a044c0c0817b02221e443f1881907f2091432c817f0fae019c1a78503014217e440e84a705e202f41f9861b062e2c142a888110182118c233881306c2203a060c17b02fe05f43eb850902e21924107878105460abc2f4880b103616d415b40bd8a060d3c2fc84fb068e16f42db857f0a8a187a050c04102fa02040168113030205ec08887910fc620641fc82450cb205fc3eb806702e2162c050881d094e0bc4315877d0e2a118c22e84691026205440d85a7031e20241f982a705ed0286281834f08060284052c5450ed10286281834f080615e4044c60f0a2d0106040802d022605f40bd811109f60d1c26284c7102a02f41f9402d830205ec2868359005a1e8402083f90aea2272020c50d06b215d4040864700821a6c234817102f605f4016880d0952029404483f3098e1c543a68763055e06043d0889d0bda146431c40898102191c020869b02f605f4016880d095213ec0b88347011216f42da80a0817b16f42db85d30b9e151428b4089805a05ec04084c5113213ec1a78503068e16f42db85cf0a8a01ce34c85f90c3d0106052817b005a02040be8089008201cc26284c71132063c1f940a582f6) (ReplayFast.packedGroup 6 0x182448c58705c609d2446c355068e0a7c33b868785c6055a33bc9330f16292a2aaca3708862a0a1f8c061148e06040bd8235155e38ac10686ed0d961cfc3998ae680c3018417184990059018644689e70a8e0d541a78359068e06fc1f882e313b206fc4f1843f030205ec11a89df08fe07a4106806107a202ac00285550cee06822aac9d905120a2c73b89f080c327640c0817b02fa05fc2aa874704121f6c03080bf13a515863438560911b0b8c0164889884a05c243fc7b5033921e600981ed11ad21de5388139140521ce00681d890df37f44b1486d801618fa434c51f1c4120965598da7155d019603280851049219e2a2869490cb06d4480486388fe04b2430c47f1d19216e21b803a90af016c0954853801a00444e9478b887e110c57b41ab8382148c0d5402f806200bc3c54851819e04b2427c3870e7521360c0817d000e01ea425c3db06e1212621f8e8c908f0d3c1ac820a908b073c02448439bfa0dea420c47f058a00b241ec58304e120ee00b88fa90730ca417448378afa20da418c4b9086d20be0de827d032520ae26d845484a30724128436f87460dba1b9c29b06e60c52413c4d70519208e14683ff08d6136c22c448987aa17e424484bb07fd208600e881d80ae02ca40dc1af049206c240cc5bd08c21374146466f88e211dc20f464b84aa03321adc32b064a0d0c1a082870afa09d2184c4bd06110b5616a835a890b192c3378484902f01440044815829a1c4c25e8368820b041423b836686470c8c14f424b84960792206c055081a0b8401b440d853e0b841078e61004a079a12cc40d04b1204e02781fb03c51e962be82850f49204612788ee84a309440c8480f897a10da406c4410829202e35d872d08b52026182870c885f10bc3cb4803802205ca3fcc21503390cf615884a5067a38aa3fac57d04e51fce06985890df61ea4144866704e209dc07047e7872e14fa3e9c6e3087e3402134c54904d200da111c54900ba0b5c11181e887ff16243e9431f85ee0c7a126c3ff04991f8e02e854903c91f5e6308d15088633f23e6c5830536149c2f147cb82ae26340aa47c98d9a1c123e1cca70c7a328a161c4b1058610da3d9ce6709411ec622b845508da0e023d7c4a10966197a196c0cf02560cb413a44eb83f20a040ca41bb83761eba261c0a909d602b217ec58905f9052e261814a84b3096406447af83ee06423d5c0050afa0a1413887a586ee09ca3d0c57b000a1e1c20f47978af61082200c07b0802026c10e40e181ee003407047958af610c420f431f88d60c7a3c8c4b108d6134c03b47878f0e0d9a3c6c51b1a4504fe09f83c701f60eea3c3c369027e10823c2c39310d214ea1dfce31077d1dfe05181348cb314842ec42ed809a0bb2074c1a901d102f632c80bc82c314840b045ed8a4617b2167c057059d1666006859885e71514179431380320c4a114c52704510c562c08314894b151c252457380b615ca25fc05b097d1df629088be8ef7007c47d476f829e04aa3b4c2c50ecb053c09a44ab887e12aa3b1c24f0616081a18dc4091105071e29181c70635090e02782428bb3015c1f2801f0bb104861f281208cc30f94496454d803e15322b5c56b0cc11d661e880a08cc336cc6d0836d0cc206722b9c5450ae512fe2a284be8e9b033c66347458a3e394a1fac193032a06cc0f583f503391ce623585de8e4f15246774229853a08a40d8471f8a92353238ac40508311bf60d9853e8deb150420cc2570ae9049609284188de710f44a546eb8aee24922e6c5230b991b9e2bb85ef0b55021e2bb80868dab073c44046c18b061afe28f8e348d7b1b2c46046058c7a181235ccca70e7e3262358c4830d5f110474646a184aa032a34fc4dd08211a6e34f84148d2f120c16582170c7a08da348c1eb11ad19e623f8dee8cc306cc473465b88821daa19ac3350b7915be10b89628ad715bc2b546578f6a377232ac0f701e1046e0a8811a83bb085c0ee46538dee1c8a328c0cf18a1192610a85908c8f13742db4641819e32b231cc63908c917661c082cf0709154e0a8855308c914de29b85d88c731a94079462b897a0872314c2170e15189e2bb862683b3085433886cb0dba0762313c5ef0b5d0b3e0df83e5059e24220a1c1430439188e14481488c2b08540ecc1d90e2e0672307c1fb032918062f785d8874b151c0f44395859617220b0c1cf072a05841d245ed800a07040d7825d032517ae2f78195022316bc08885ac85db0bb403b848f0769175e2a285968ba7161c727416182c215022e7c3e5036d173643381c1032623fc0c845cb8516067a298c5450a6117266fe8d9c8b4b033c62945a3819e313a2cfc43901c5051617f81448b2307bc0ec458b842e1a4209ec13d008915ce24f83b88ac31b2c0cf44ad8ce212b22afc0c300f5157610b888e8aa719ac08d45519bd61d5a2a6c3e5037e1f2229bc5df065e196a29ac447070514ce0698c5c864f10a420b416b864e05aa278c1f103b513160a884c489db034c5cf44eb89c605aa273c0cf01a62eb213cc2790171047e08f8146899f116c54786ba899b10a435d44cb819e327a047c68f011d1326239847712a1131e1ed821b0d21131622180f289830f6c10b81510edd12fe24f83ba895f1b740ed44ad8dba1c7a255c74700723a32254c7070e460bd2253c43f0d5104ee06180050275)) (q (ReplayFast.packedGroup 6 0x60470f8a1102f602bc1068967160114360d4850909f6078422c80d7004e045402b806502fa060470f80bf06aa05ec1a78359068e14343c582010e8e1b2c36e83d1015e02ac106801d0e7e391c4ff8967156d14360d4850909f6078422c80d7004e04540328ac515b6110456d817d0302387c50180bf04023a3436e847f005a0fb616284f115bd0456069856281af06a428484fb03c211640be81811c3e1ccc3c1850d00ca054405f817b02fe18fc22181150e461d1c3f283d10d7e04e406b841507d91e0e0be81811c3e06a4343473380ca06a428484fb03c2116405f8a23145e110c0b984650e8e36cc6f383d10d7e289c20a842500ca110c3c146bf8a8a158c24c800707751a1e05f8a11145e04e408a4571817e01943c586a88a1b078405f8a7110ee0454511423f82b2261c28541e1835207840168355068e1484343829f0ebe08fc01d41e18ae214843998517035214241aa850d06b207840ca82850b721afa399c5090a0615f42c4885a83c314441a7834703c2175c174468782ae175c0cd457183521a1c39984fb0a1211540bf81810c5e0d541ac8347053e0744290838f0cca15c42a080050afa00ec2d382708e6713ec28481a90d0e11543af46cf869e0d1c174819a8d0f06a41a783470d9e1a1c39982e9005a1f2c1d6879380420fba399c5490d0d1b3e0d48355069e0d1c24c83ff051a10c414382fd053e24741aa8509035216e428683590d7f15d46f246878b1219ca335c5250bad13be2c188668353160c4338583069e0d1c0d4819b0d7e0ba21f6c355030205f41a78359068e387c46141a9869e0d1c0d4802d0d820ba20d4c0d30b060d3c1a381a90a4e0a6c71a83ec83531b040d44201817e19c20d4c66b068e05f40c08e1f0b0602fc1a782e902ae0a2410086710d9606a402b8695075a24da100c347069e0ba4032817d02fe27fc4ef84ef040203dc3ec466b81a602fc1a7834710761b041748157051219c423286cb0cd61a1c0d4c1a1017e06a439a821514551a1e0be81811c3e11fc53489ff09de080408c40bf817e0044343801513f91a1e4298677830205fc1ce88448b93109426745718a42142427d835506b216e422a85410efa069c0e840dd81ee1ea433380dc89f31eec1dd43f180ca10fc3dd43bf8366387208ac06508ca19ac08a43758b9208540b982c50d9d04560a881151082045a1a4c51f0bc50bae56d81b914e108265468aa50596299208bc151022d08065558a6905962b020d4ca1f0cae2b3a0cdc02d09f605ec0be85030942033c42b40a9877e0c72042c0151d1901a6338877080cb01a403280a9077a24c452b84fb069e140c1a387ad019e021417482ea810b019405483bd06ca21344fb8011000e0dd2034c0a9077a019442689f70022001c4988a570afa033c0698a3714960da4212867108ca15c43658de704ee0aa452f8e5105c638ac137820d051206a40d08a3e80cb24c452b834f06b202fc1f88065050a09cc138819500d2066c50b4069817e0fc433b8a4b00ca24c452b8285032a07ac138828904e60b1444081b3030613e421289f7002205ec0be8465010a379c51b841700b6218a032c069017e0fc427c842513ee02a41de834f06b228ec1048573069215c413b827305c6290c10081ed00c90d2605483bd0ae628dc4988a57017e13e421289f700220d2423f8e050ae20b1413b87f480cb06040be879302f620140328a16841319dc05483bd09f60d3c281834714be0824250802d02260ba2104c0bf0cee292c27c842513ee05ec0be805b025a063c23f8a43082e07b41044069817e13e42128677149627dc05483bd02f605f40348139146e016c2b9812d031e297c23f8a43082e08263b3820886eb0e1c05483bd0a8a175c1db83d106ea1cec52346779262295c40380a889f31f5405443f1926215f452b420982f605f40ed837b058a04ac51b40a9817e27dc008834f06b202a42a48a53149e290c103851b0ce228ec36586dd0d4e185451f41b981a20fc2054ca530152285c05f89f70372083410b821b148628fc02e81e503d6211c0c1806d09f106e60548a17017e27dc008893114ae293c10486dd12ce290c0dc8a4707b619da0dcc0a9142e017405f89f7002224c452b850909f606041ac834702fe0c74718862f13b202dc036809103d60f440f282331c9a021c0dc857b08a9082605f872113ed02a60c0817b041208d45218057003a02a410680bf13ee00443434209837e291c02b80bf13ee00440c0817f0e66005c497820900851cce51f893114ae06040bd873307a202bc106887f0366220449347339262295c33bc73b0e8e0e1c34c87c10ced1a1e33886dd12ce293a2b8c0110ae10fc60bd817d07e1066e1038355030205ec1a3823503c21a5414f408582720044390800101761b2c345806b016e021427c819b147d15c605c8a36804f015401343f18936016c096420987a2213a030c5210ba5009e01380170fb9009e013801f0a42151c28484fb0cca1d142b88454804f1ccc03083f1030205ec11a850909f605fc22c88930d96225444b888d041206040bd823506aa0d1c14f858705c638ac343802d04ea083423f800501560f444128747004e067244bc895030205ec11a8355068e0a7c343878b0df522560c0817b046a0d541a3829f111a161c1718687005a09d4525847f000a246c6d348938dda) (ReplayFast.packedGroup 6 0x109420a871b0d4631e407880f50e36368463c8005033e06cc07b867716d116560698d51083e356463c8425051611040be8415041a1c6c38c86a31b421d446f88871033e170c2e2814f036618ec28e859519de064c0c8826104ba09f40678337197207f46ed8bda8c030bac28e8cee883f107c2188d5089f3147c300441f883e033c65c441f883e31e421a8425087e1d846ae80070bae03643f084f88ec310fc20a871b1b42379c08584830f523a345b48015002233bc5ed828511020f2408e87610366355c61788c11a4502e600880b88fc315141558361092a0ee227cc54506ce24441558bdb092a004427c47df88b6353220fc41f1a9904ae1ce812b0eb91f7617182b184e60ac413a47db832a064413b81b301c21cb42cc47d989360f241e183c700b610ac03b82ff0e27137c271897285ff04d409682ff0e250ac615881590a1623740124105820a011a3eac52912411eae6448519190d00ce1c380328f4b017415647a1825a143c0994791893210823c7c24107920f444a0478b8016119218fc28d063e0ffa3c4c0cf04e61ff401247878566018a2d9c5450b651e0e16d8621065e09d20d3c50508de069c1f4430187aa0c2c18047598a363302399c51b199d1cc628d8bae869f0d3c41b460d87320d9a044c60d011115c62b88ba5193607c465040bf880e02fa395c7310e5635340f98bd68e6333ec5dc81f119d51cae0f781ed17c1112e2c0844b08451bfe66b8c55051632c2367c2fb064a018a35fc42b00ed019e2a484bf093e0b9c03346bb8a221cc2348c6d905da0902343c003076e03e607c83b88cf70a2c22180f0862710c4189467987fa01da33bc39d008d18be22783848bff31ac63a843d18d917f628d8c8e8b9b07b4009888e8b6712341dc458f8dba1a3408c45718ae207cc0f68cb88ae32ebc0f78ba885770aec08044d589aa19ea2aac73f02a238ca258c4d5096210ac03b80f91cf1045e0088139022d143626c84df051914262a385b68a070b8413a42378c7a0b2c10a823689f70b2c11b44598db224fc2128758883f00141f786650076043426d82aa881b0a6c13a43f1872e0d921f6c4db06ca0fec0dc43778af610c419e407180360f040e7816100e2174219ec33d083d0d66003800501590d566fc819c804f009c206434f804e1e921a3c0270f550cf60138786863f009c18f4313804e1e82179c02706790bb60138790827f009c09f42eb804e173215ac02705d9090e0138242855b009c17942ab804e25fa151c027055907f601381fc8497009c47a4235804e245210fc027043d08ae013837683bf009c0ef4209804e08aa100c027118d07d601388bc83c3009c37f41d5804e23220e3c027055506fe01382a2804b009c01241b9804e07d20d4c02703a903ee01380fa81f3009c07c419b804e3a0203bc02700ed018e013806282ff009c0c783ef01ae000c0bf418f87160f0c1b24181804e007c02b837f02ff1e441dd417d8e7e38ec20a417b90e2254c39f412b838e0c4c15a8886817f01d44c04065819216cc125402d9a8214646a4402782fa060470f802700b6009c0bd817d005a0b146f4402d804e063c01381b9017e019401686710dba04ac0bd817d019e04b423f884915de13c456440738a4e3882016c02d08fe01ca095c12b140a066c5018065087e02fc430817e83370dac016847f02ff009c02d8072825706e40134073804e05ec0be8850805b00b40398027017e06040bd817d063a36c4067818f158a387c02d8a0307da04aa039c0730872000c3324073887201ca06bc5211c4501ce332802702fa10e40bd8005025a14841c7837d07420d92016c027021600b40d482ea805b01cc01381b9030201940bf862f0336035c07b802c8337009c0dc817d0302387c05f8355069e0d641a38e8d118500b601381b9037e00b405b818102fe009c05f878f093e3a3401381b903360b140bf8181017e2b24348878903e22bba0d4c0bf1d19035e05f8e8d13cd01ce0c78026805b02fc7468a26804f009c0d480bf030205f41a783471c3e01cc58a8a8314220c7435980d705d22b5401682cb0cf1035e0d4817d0302387c0398a111506035c09c81e10d0e02fc18e86b30a1213ec22c835502f60d1c11a829f051a055c23f82c50231035e0d4807303c22b9c01384fb017e140c2508af70d9e0fc41ae407380e607840be81811c3e035c50180bf00ca0c74359802715d613ec1a381a90b1e0d3c281817f10ee100c56f851b152219dc4f180f70fc21f7c2ff85fd1bdd035e032807302fa060470f802709f602fc1a78503068e110c354838704020ba4016847f09421f0450480d706aa14240d484fb03c211642818027068e0d3c174802d09421f042dc847f017e01940bd817d02fe2c4409c8e050a3a1f6c41f82090a020a7a100c06500e602fc22186a9070e1d1c1e8817d0302387c01384fb06ba11fc3d787c11412009c06b8b110a322c1206bc0270a060d3c20184fb068e06a4013858f0a12078422c80bf02fa04e4702885f0bfe2172039c1a903c229c42aa8027017e01cc3678a750c7e01742a484a880e706a40f08a710aaa02fc35483870f8201cc5404027804e06a40f08a7100ca142427d8459017e045453a857108ca0e1c6f3872b0d75009e0d4850909f6078422c80bf00ca035c01381150a1a2bdc5738ad5087e080436e87bb02fa))))) (q (q (q (ReplayFast.packedGroup 6 0x4ca0eec3db0e7a0772236c43d08521daa217c43d095103ce21f80f2828f051c25b842e8163007405841d183a209c21d6c2b90d9d01d603a8832838b0c2c4c341a38566068a0b6c54911260f843fe41238a2a14440e285f30bbe1a842a080f988da114a07ac21310fd022e31c863f0e0e0dc404587b681330f6c0914047800a001c1e486d91222011c04c867f0d5a24341c583e507c618ac03b4047800a0a8c28883ad02d900c62888007006200e648883c901f224fa018c4f7099618bc0188039084a10a402383870a3e148c1ce852b087e116c07a870317862ed458e86a50a5b0a2c32a452b89ee132c3178031007210942148047073a0e1c2888805000e10f425480f50dee2c7207ac0110d51011e5dc8cff0a5a0e7409c85af169a09dc06e8c5a807318bc27b804701ea19dc01c8c1481eb00c41c3862f01ea104e21e870e81eb18bc28880070a3e2f0c008863f0e761c8c4c5404780620e1c00380d90c5e132c27b80470a6a147c5e18d150022037e1ed873a808f020c5dc867719f6147c296852b073a004409c8cfd1a022d34063876b0002195c05b868b0b761f442a7806a806318bc26584f706ce1094209885f006219dc28f8d010d36316a018c535000a147c2918bc319ce34543dc801102721c8410d83db0cce1cec06f86cb033a03d40d98031008e2d5a29ac43d014214d41ed8bbe8d37054434d485f982a2e2428f8c1f087a14d2209c367084a18bc27b84130cee217c2918bb490bf217c21f853490bf148c62b48058a3e3192209c62f09ee00e6288851f00722ee468086e30a6900e6003880517860044632863f087e1c8c20980390e8d20160028007087a12a405086931bf60f440bd8535173118be06985330a2213dc002800719f2036428f85231a0e342466f80ff08860a2c60b87fd17761c84008862e8ffb001c36c8911127e1b4617b84730cf70f9c03b46778a463372265c67701a6132a33bc51109ee001400380cf193a147c2918ca7193210f425486931bf6168c145867b0b96195407a81b30cee2d02317c6fb0d521be43658b4f070e03d4368438d800a0e3400383810c5e071c03b8e6707691fd616587c88a6b00443b543a982a203dc3d486a501dd0e361c6853482d30ea40b484e307091fae1e485728f73004423246d18da2172a38ac7a90cce038237ac5410e2a14ea017c6f50a7500ae01787b900561faa243c48700ed03062f784f90bbe0cbc06047e1853607460588274834709240d181d08c3b09cc115883c87db22fc1c883ec8bf3043430e44b5896a17e23ecc0510fc1069e23c81a6811f002c047418187ca0602200c00308011e0e2c3878289a303443ec44938a4e124a196c2d906590c8626883208f23033c42f44f98aee13e2281c5850f21139606785028623160c188433589ca0cd213cc01104f11f7e2f785770b560c1c31346a18bbe13742ed440b881600f435044f7800a11be29087f481030d9428f87fd010217bc27b86f48157001400380b3015620143ef88e085db213c17643f38bc6176c1f9884f09be11bc03b40f18a3603c2449c549127d20160028007100a2392433c86703da07bc5c7488f8a3630ba446c1ed03e630ba445c51b188108d611a8042888f111c03b423580ee11c406480c704aa08d21cfc39f00ed21de1a6822c907f06d4334c1ed0cd120661a68e7a8bff17fc40c8d2f087e34da40cc4410886349a3c4c51b18dd1ad619983250c31080630f84d70c310096192802483eb07541e183c7040207d41ae45a9862a0a6c293883e869316241a441e780b20b84107878903cd0a7614e829500c505d624e88e90d6a0b9474885a90c360cbc0ba881890e3151424c83b290cf2e240f88c188963001425883828f93077410b87c90dad163e1bd82cb0b1d218e13d875d073a0f0437281cf00ea0126445804890c3033c2c182e10561097e475825e90bf0b84136464b817e192c42ec40b06c9037600680dc90b7008429481ac90af125c12048538a420e3c29d8475007503fe221828b01fd1fd61c787f488bb02ac22e80ac8bd3001c1bb4321864217a2428c0cf069d213e27b850508a5213607d8364908f0f0c03b47e18a8a24fc48886d907fa1f82422c5ef0a2202042a0825784ae0742420c3db08cd20fe05881568f2f10c43cb481b8bbe176c19486468163206c0d880b10d9d20de02b82ac90571124412c42d00ed201e28c8b6a80f701ec4c2807c8c2f206430b45af8a2616ba0bec44102f918be292862e900b0ff420580aa8ffb0d9c040840505550ede1f083b68feb0e0c1f6c3ed07011f961c1882b07011f7e20383648d37110434d88708fbb14844ad477d887a10523b0c1730d4603ba3a8cb510a322d52114c01d04511ce65b8851916e51a46069834e83fb018c0fe8665839206422c5c3db0b1512ce6a885191aa9128613e802482db0e1430e8690814f13640b684a100ae029c25983b682db13640b6408f816e023c0b946018b0e1f722e1c05712d5165623c85b88963136c0dc444d8efa1d7433f81b708d612e426d810d00ed107e1c78521089a16041c1837d000a00ec258842281e3107c6ac80f11a46001430040f181a6354463c800501e210e421f86651a9903c60698d510b2a356c28f841f18f2109420a871b1b6603c414485830b8610dc25c8365070e0e3c3ef45c388ea1ce2078c0d31aa2) (q (ReplayFast.packedGroup 6 0x17ac6ce40ad841a02b2037c197115601ba361ce0d1bd61cb226ec51b188912e628d8d8a8567146c6a842798b0a061e1e184b9056504a628d8d5a80df15142c38187025209e403786950c2e13745c646178b0e151424c80d30f2e185a26ecb35107e30ea037c1870252161c13d875d09720f0c387806f171a0ace06982b280df09ec1de801300dd09e65c58c2d0932034c3cb85031862109413c41298252111600a8184856712643cb856303161112094c18706fe005431f87070a3a146c094818d891a35420c5c4dd0a0d061e2c3837f0a8a061c0c5800f036a19c436186cb0dba067c144874b111e0acc5c881ed031a09dc39281da8e97161c2a28695001e06d407a874b0c7e1df46b0418b802a19c40c586dd16662c640f68de3166d062e31f81850d2a1df45b6418786fe061c0c581b78026146c5c7418b8a8a1d1433886dd030e06dc0c581ed1bc6222a0c5c18b172506de619818b912e1d720c3c5450a361d143c18013030e062c5f881b71c3a10f45ef47838a8a1d1433886dd0c7e22643bec7230e0e1cb6435872d0ef9131614584c48c2f0b543c18616825335546af849907b604a414648999132131c647864918fd22666b08bfb1132361a45ac545054522ce007851b16492296282882a86ff175c29088a4830315142e1849507ca242400f8181038e0dfa458c01311651ff672b8118876f0f241db87fc87370e6c48848a5914a151473788a98a3a146c6b548a5914a22a400988b0915322a445148b383da12b2458c51b17c122b62ea826e9153229445688a900ae144c2a282018a3e0802456c8a5032e22a4455c05d05c61294715824704660d041d248a98a3617e46a64185895a061407a48a58a3a146c3ec8d6a8da3014448886d9127e043436848a38a3635a2450c51b1869227e28d8c388f6b1ed439f420185c6129471581c50401219e28d8d628f5b1eb4433413f86ce04fc20e44a38b7a0d0419484a287670ecc33c489d8036205a3a5c1b50e961af244dc21b0e09216e14d81af0a721ab2429c57710a50ade2dc82b7057a09c235ac055003a3a12100c6b50c3208042de48538bde06e2427c02109ee0d52422c43d1d19206e00e8db68fe7110c3f9480d8a3a329a3e0c02108dd1dd610685908443007411087748f330054338429d853a22423c2c01f08dd1cce28d8c528e3307bc2344633889a0e3c04446138b06206c13a45f982e611a46d081850ff117ae16287988ad71b342b545e9884a20322e8c43d0f3514ee2d383668a13146c66942c1928e379442982c087db006c1f644938a3a3362227c51d0e650e0e28d8cc8867718f43e042f399921464665429d85c60bcc139424d83822202108c7191be2038207cc5ef0aee149c14d80f9092506e629385df01f31a8442780f90371070e2f785770a4e00843af824d0f0a084422781c3053a0aac3ef42cf859e0102126c02107de216c1268946853b149c14e8063067618ca1aac5830536074215cc577050a17aa159c7b50ff1095e29283910036095a12cc525000a095e1c185f9089e06e2044c51f0aee17bc34c88450a820d0c15982b90d42176c37580890b6d08ae350822a8407110414586551c36172a0dbc3db04360d5204ac54104ae14ea038c1cf036e01c410185d1012a09620d5c82f004b06ac01286a6891b0c4c2f48e848457176c19486130a1220e20aac2fd045605521cfc495091a0d9c1cdc39b073d22661098966808711dc23980428ec3002c3b04897887a1de2045c28b011519be5d08be308862fea2cfc4e108210ebe36e863b1bd6167c3e6431983da3872081c66f02050c361d78319085a0ffa185c30b040e23e4089414b861a052a43bc4330db10c96192887705d12176028807a909b22241a282e887fb03444b789448607014421683fd0606223442e807a860710b418143fd89360c0e146884d0481082e181828706a6082a0cdc3fd033519ee1f0867a8d7f1ff46db443789e613d421b45af89721afa183c5130b5e0c1c2d548958b12034c158488d8856121a26cc89509b2223244ac5c30a220482446c0ab0ef50c1e183840291130c0c103487f8272163a433c4310af61072415c8eb106520961e4805b01a20bfa224c2530a851116235882487171124222880510560e2c1b2482b88921114402882b06d10de6028804700120de448847358e6a2fa40f68d048e6b07c439a8bba8d6f093c35b485f81f62442423c047102d20de21686f0859f1d5c3448654830315140c7801f00ae170c1f282cf0302134c24f893f0eb61172223c44f088d20ce290838f005d202e0a6812e8cf3201421688710cf20d923e0c2150d910e96102898707491eb62f487ad027e1f0222ec45d019a23841a288ca901314847374805878e211a08dc2cb12c6390408d43b389a6136c1d943b780ae0eda39ec2cb0e791f8628987d19bf637fc29547b78a3632e23d9c4d30f651cf6241815c8e77146c5f442fb84ea0bec138473583e607bc5ec44878922121a364c28b0e7e1b242e2470f90ce2e2c4468c128d9f08546d28de28b5b160c00380030fc115e62bc86310b591ab61b3883106c91a6e16b80628cef1c0438e880a8c5f034c41b416b8a1a05aa0b8c47502e117ce21c88888b77017418f44898b0e09d4485861a85ab034c244830705a914d617f83628a57382c394873489970ffc06881551012) (ReplayFast.packedGroup 6 0x30628f80c088f713cc23d430b8a52213a0afc15f06150a560e9873482470a54091438d8a4a0e3225bc5830c390c360e1863285ab0b5418642c18a420b021e1c3c306d112d624d8824834f13d40d344b189a613520bac0cf02e90d56293835487fb126c1fe44a38a4e16b220dc3c706d10cce2a485ba85db106c176411f896e047a0bbc33302ed0eb612483ac893f060c014449d8a420b04419879f06a616e20f3c4e503ce0cac107448b8a36350223dc0d3091611ec1ff44898a36322a23dc4bd0f4103462c380d086b302d41ac413b800a04ea1eec67507b9108e28d8c788277132409d441d8a3616921fdc43d002a1e6a029c0531b790f8621f879a87670dd44514081873a020219ac51b16fd0b9e28d851d1b090b9628d851d1ab105d6467849d02ea0b9416a84888433147c10c429d870e022213cc51b16e908662f784f90432176a12cc1ef1af108f664a8519191d082648f8e3708f5071e25a8618830f006c362413f8a3604fa0c0c51b190d04fe28e8d7a824f146c28e8c4281f7161c14e40d18ff609ca033c58509321514003823d01f60eea014c0670052161424c85451116108c210846b030e0eca049c3db0e8d01be1cc8910805300a4033812701260ccc64f402980ce049c0148177193d019e03787eb00de127c25f857300ce0f841f38545078e20141cc874506ce0aac23a86f50a26141c19a85bd06820ca4405406f80ce015c2a280d100de049c1c140d18932161411e83bb12fa0f9c2d7813e80cf22d40938181097e15cc24f80d1113e049c0c0849f097e15cc068873b024e060403388b1093e12fc2b980d1056506060378181038e128c5c341c780de060425182e681f709e41e3836701f610720c0c06f032e1b4400981c7032e049c0c08499051a0ffc21c82790f7621c20e3c19700de049c0c088ab038d03460688208838f32d42908530830322ac65b4127916a060419982590b2e2e94008859704b2060402b81270a8a18fc254843d038d060612c8597030205dc5d2418182ee0044258859704b230241098180838f1d1465341818ce21b744b38ca0824f09642cb812703020ccc64e412784b21da425f857307f6049c3928bb8824f09640938545182a306428c88091839049e39882590ed2049c10984bf07a2016c24f86710dba259c67d81c70c591da612c85970d7e3272316c2130e161da4316473184b2165c2588181193a019c675472587c620ac40244b1832e165c12c88ab02ee326a12cc259066612c2384c51b19011bbe28d8d4c896312c412c85970e6215143a28057002618fc28d84a9087a3342270c51b199912c612c859703021d62199c0cf093e12fc02b82e50efe1a0a12cc17704b2165c0cb8b870da20b9e00a82130ce21b742c88bae84b309640bbc05b093e12fc2a284e080cf127c173890f02ee071403383330c3509662cb8197094622ac12c44a3802607b445886710dba378c60642598b2e1eda0e3c573097e0f8c0e383c707f6127c2a284b104b20d9c28982ab0946141a368c8ab1751138606784e08c5f0a2c32b44e18b0e0b9431784e10c4118be74882e50dde04d2316c2130c59165e207809288d31e7460c443b801a2d5a100c00308dd049e3da844d0641024e01485450da201bc04980291776049c67680110e6a11a468341278b0e015c2a282008127042c01480930a8a01ea049c093024e00a21fbc9671a1d0e260088bbe864300440068b1c85eb37ac706843d05e9049e2c3805700de15144458601024e0c841fb8389085e37ec2cb800b177e10ec5cc459796a62cec21dc2150e7d0e2634a838907f3002c5e143f78a8a01bc2c3888b0ce218fc2f5842f0d2a34521c4c69516ad0c862a2806f0b0e222c41d41279116015c5db8695107633d45a5886d085d024e014858700de151432c8cfd0b2e1b440188bb9107618045a68ceb0123002c1ba4029916a065c455806f0052305c5dd8ced04261c8431740298e4a01bc2a28587111600a46098695183e306c36185ea805315140378587111617ec40c80290a8a01bc2c3888b0b2e1a5468a87e10ef900a610983db0bd63834093867107f20dc41b68091012610ec01483f707121c243c083210ada1f443a1488b8062145a40ccbb70d2a33d4678843d0efa0f6c050863f084a002c3ae8b4a8c5f01bc317478380222eda392c197115601bc2a287250f061ed60088bb88e4b01bc2a286710e4a1e0e29085968e4b1b743658545182a33ac2c38597006214aa35fc5210bad18be36e89671a0916ce36586dd0a550dfe10985eb07b6049c48f4097842a1ed2037c06f0a8a042c03d806f00a21514085837e80f701441e4893f021a025c35f809b00f50dfe1e4893f021a025c2d9885d06fe0e6e10e881901950dfe2a283c9012e125402885b3073501be037805706fe15142c382018402175a276c51b1af90dfe037862f0e4a0dfc3c18545002a19c436585870e8a2fb45f582150bd61cfc27647838a8a2f6424c87ad0a3a2f721bfc7830e4a01bc1bf85450e8a015c00a863f0ce210bc36e8bfb0c922fd23c1c7250a362f6a392c06f0e4a1e0c0f6862f0e421b746f1883f8a3635e23c1c62f05651c961bf806f002619c436e872503da378c2c3854500ae004c31f842f0d2a146c6c347258a8a161c392474b870e129a392c057002618fc2178695025117ae36e86cb042a))) (q (q (ReplayFast.packedGroup 6 0x2f144b68b5907b300343cd437f91a23442052c003012a042c052896d12221b641c3842506fe341c2098d1486ff0dfc10a83a30826329c15a8b568747327c5a782b5801a21ba052c003012a02946518d0707121cd468a40a580060254085837f014a0ad4149843d0efe14d215ac5330ab23422052c003012a042c1bf8215056a20ec3ae84250ad60f6c1d180a505250e8e64f8d090aaa31721bfcc9919be1e7467342b5842a0c844378c9f174a329c5a0809108da15f4652410b99b6326c67a8ced005210f467b80e30e36379c6d987b910d62edc1c38910812b0dac00180cf02ee042c04a808104fe0c840a18d071a1a31842538519070e0224689427f879201bc40b89110db2008c1cb814705560ad44078400828f0f9c42b414381020c840a18cdf18ae33842538519070e022467240818a3e0e7413d80810dea17c435641438b06171204ac51f1c42160c3938ced18b210fc28c8cf30bde09fc0408613012a2d2c14483870caa0e8c22d410b82ee000c0a3810b12221b641c3842506fe0f640a184131a0d0f662098d0a8287050c1e9ccdf099e315a0a1c5590826317209ac63d00b6050c03b849710ae138c3c7813507a21c04162859b0eda1f2430385670a9630621bfc003028e0dfc678410b8006033c0bb814700b6042c6718a9b153233c468383891a2e10f43a386a90ed63a3431f81730ce2117c1f58427090212a46d086dd0c9a145429583dc8217000c0bb814702160dfc2608d0b15462a9c5e2843d00221d1c354876b1d1a0f641e9845f084e1212260c1770a6a12bc0678565002220ec608821509811596067805b06d60c842b28cdf0bfe2d2462b87a901ee0fdc352814f01dd1596067805b0ab2317459d843d0dee0dd428a84a88ab3110c19d4535976a2eec5cc843d0ce913064538c18895f0f6c10b866d087a110c62e437f82ee033c66d8cf719da10f41bf8c1310762d2c3628c5887ef10f4354876b1d1a0e1c212847f0a690dfe1ed821b0cd9051e6848ce719ea345410a81471786244436c8387084a0c7e2678c64828f004433886dd07ed000e1b585890606053418f80030256391430b861d0642040c1bf84af028e33c45df8d1716a631843eb83a90ab1051e10281030642000c0698147098216345ac8c671a221b7c07b88d103e215943f4458d86d6136c2acc2cb02721c84703870b01761b7423f820d029e076c41188210e1d136e1ed87f489832f1458e8b99177a18f416587a901ee19f43f485570c0d12be1028ca90f862d04627857101ee1fa20a3ccf70c7a051a1bfc31f060604ac190814d0006136c67a8ca71786343c165867103e212ba18fc14d06060dfc2da861709820dfc2da86170c3a0534181831f0ab21624069858d0b8218b405ac0d30b1202d22e2c32106e917065da8b890bd620ec398458d87b61fd43928ce88ab316d430b861d0606326465487c3042a08142b886cf11b60a241928156863f034c66d8bb719ee326c390863d0e821d5c3b885311826015c0a3831f08fe381c30282c502ae0a242e085c50b1a10e43ca8cf2828f326c5db81390e4e081428c8cf30f2e051c1d3882d0ab22162298c3db11350dfe0a6830301a616243d1851f0a620dfc260ccf11a1a328c5df8d170e4207c436e837a86ff147c710853101a616241bf84c10ad61eec41d83210dd219e4316cce10e4218b436e837b19d11ba61ba8bb48ad7304460c8b8909fb085446844c18e4e2edc6098c9b18b204e441d8519169633cc06e85ef08621ba21bfc0d30b12020c27e87bb098233a41bf8c668983085c1ed856f05961b5c260856b18ad1eee64c80b5174913f666d878309f91e8e6738cf5178602d468a479d887a18f439e447b887a1dfa001c0d30b5211ec00182ac89b7185c68e447b81a616242d4829b06260b4e17d8156829b034c02d849b08d60c0c1ff828d099611ec26882d3029a0ed426d87a08f030a243c8446d802211b23bfc0110f350a4e68e8ca717860a4c3b4c4831c0d1cd624188448e630c8433842939a3a0b2c653427f852609fa343c68706c91c962f587211789039e02b87e302b20a9c07384c28e2f15f41ba446b89360ffc146846b00b610b41e7c4d1079d0c0e1e483030db102d639085ea815b02d405645bd9a1a146468944fd98b2326c2638c1288e3308431e8c1e879f19ec1da4143809a0f3c0a144078a3634ca09ec04302790e061c8801b086604f420385bc846b0e4400d838b117e0e0426d87e50a0a11c427e82348da32c9428c8b2883a30a240e846c98272037213fc27f04e11b1614582ce8d3f07bc1bd467981a616241ba4675978a0cec5df46338c7a1b22316c1f103e6336a2cfc51b17010e1634f859f0709040e069858902050f7e28c8cd887270f7c1c983b08c3b1a7c41384108bb7126c02d831e8b2b085c43743438b2a14f20b7c00d00222c9a097c27502de04ba17dc27105f60a1c1a182e88b7b03241a98255110e075a190c321002222ca2ddc00d002a2cba2d7c00d00222c6a2d6c5191971165e4038b688ae700340088b2a8a0f003459d44f9801a2d22279c6cb0dba185226acc790a3231f2264c4ad0e2e03d220fc193102206521c5c7bf0a42107c1c7838b114a0b043de837d080a1272117c2e100b208bc27587a2851f09dc38a4161851e0a7a038c161003601c4004422b8a2a08aa25fc42b0cf1) (ReplayFast.packedGroup 6 0x2d32064c01b031e0e44423836706ca04f41c080c90d5a095423b81d682db0f243de416780b600840c7838f09ee1d7c1f7883307c6069c22a8077100a070c2478363101e1e820aeccf718422f1410b837e826b03dc37c85f30e29000e0398003021f098c1998491100a075207fc00d16a502862a480a081cf019c3d240bb879a0fc2053c549086215ec3d6841b06ce0f0c28b849100ee11e418340a18936190c4a2897d07d2024e38984b480e7000c0398093019e318465180a1183605440ea83bd07922efc1c48139063a02ec33182c5067e37ca050c09300e631840508d06812701cc683800300ba15240498c1b18c210fc0538ce305461b042548d150d2637ec26281a11945029e00185491a1a1464689857d1c89024e0398d070006152402e8dbd16a63184112843f19c61b042548d150d2614b2039c0ff0126033c0018549014e327c0738c1703aa0f6c1e48bbb0022131c36f8cdf00e63422073c0cf000a05b45dd803701ce1c8466f820d0d961b0439f8d08814f000c2a48093014207541e480a7069a222c135823e814f000c0ea83c907c204ac19040a1887e000c2a480cf000a001c0b6803701ce083436080310bae256c2548dfb0d72029c1e88da70142120c212875d0269029e0b6854906ba0b0c053875d0155024e2998003021e075460183c917320044049843d0d823192087c0030a9214cc003816d17320044360863f085e319207fc0ff0c02000a07fc10f000605741348c1702ce337c07f86c11a11059e0018549044601cc60b83db00061524685836b1a12115c22884430c7a0fe41068159041e059c64f8151115d09a60ae800300ba043c6858dbd169e089466f86c1057a3422112c52304d1057662e810f80061b040ae843f0006152402e836b08ae12a46fd822508b2043c68e8ce70342329c26d848316ae11f441d83db183d06862a4820f12ea08344c381a106ae1e02087c43f0006152422c805d095237ec17a87410eae119c236810f10761d74212884118420c7c608410f887e116409a810f01c60a2c6f38bb50f162d22233c549041e25d423384c088db32a418f8c9888cf15241078975090a0834123822702be18f439f856908a226f42a58ce0863f0a2c087422580060574112805d12920c7c40d8036844b000c02e894908ce057201bc549006e089400e82e101cd119e21f854908b2017417a87570a4609a44ad846d08d2119c23885930a3216fc688415d8006152443480030902057463244db81c611646f3878b1785057621e8c6718be18f4241851902ba318c162857d056104d65ac8135178913061a68986895f083c4c38974890b34440f385190afa346a240c0030a92317c62781e70afa1f1223dc57d03cd11c65e08b5500160472236c3db08d10d362a4805d06820d34119855a863f307c42084250db20c7c08e445f841a07ac3f144338cbe0d7424b880487f3110c33643f78b2a313a1f5c3ff0da60a321ecc01d0b5101a616580690c150f4e1ed87c886e700641aa431399ce1c5c68c42bd88861b12143c5a9062a0dcc293829b0626184c15e8286863f0fe45ab420987b6085c1044311801a0f8217fc65309990bee1ed82170cd90aee0068374856b007474140a9801602a20e8c00d16b105de2198435055619ec24a8e2c826b002c3cd4123884a1b6208ec3db0d39043e21e804082170f2436c8435023902966048c2108e21cf204acd0f0a323462001c36b00060254052810b0b06149c14d85d701f206e42f8885b000a0bec13a410b814a0254001810b0a4604ac2eb810f12220e1c09181351a2a05dc5a941358db210944888387026a34745ac8177887a0f6209ac4cf18ca10f431e873d189d048e6838c9f1a1634245a784db001a305c3548917088614ca087c5230bae04ac190810f0526048c65187351a2d048e21e81230efe2f12091c43d0c7a1cf43bf8ba4821f327c6858bbb169e23cc36e829506f5042e05280950006326c67a8ced0a4604ac2eb8b4b19ee003439a40a5812a000c1b580cf014a160c14d831100e6048c429810e814b0254067805b12920dac00180a51a0e34545a98c610fae050c07b800d02162efa052c095019e016c4a48177000602946858d1d18ce2d6409a814392221b641c385c8826b03dc006843d178a042e3b0814f07ed02960528095019e016c4a48003021601bc48886d9122e0e1c1cb8425026a0c7c684410b80060254052810b019e016c4a48143087a12bc29182b508f62ef40e885190afa2f020e8cb1d17120b3c00e81d0856b11ec5cc41438642016c5ab8bc318ca10fc07b88490d3a1d8423f83d1029e0bfc1da410b819e34242578917182d02961b5809502ee033c02d8949000633c467a8ced19ee2d2c31e843d19de1464679857d08ae316416780f7051209c413a82bb05b211443ff409580060254052851f0bae0204085814312221b641c38425056a341c2678c60856b0ad46858c6716b210fc35542b5856a08541e942b58746133c62782b51675050e04083210286328c6838d17084e31820a1c08102860fac6748d1109fa2f121f5c32107d6085464c8cdf18ae109e241884887d70c841d1886f0b462e941eec43f0efd042e0408c9b19da33dc62c8b4b0906194c3a440a580060294014854519be339c151847b176902960018095021602946748d171a16347410a843d06fe)) (q (ReplayFast.packedGroup 6 0x14c60a8ceb1a06034c00c814d0b2a3272029c01f01a6014c02a8dbd00c101a61c580030b12034c36082b106663404162847f04d10186029801f0716000c0308c9d0b12034c1c580030a920ac419982c508fe381c1518bb880c3007c1c58003169a04f42c484e505de0a2413b813518b5014e00f838b000616240698ceb00a633740308dbf0f6a0dd2030c01f0b12034c1c580030141014e00f80d31076007c1c580031a060f64680863d0c3a00746758053193a0b2c5a6813d18b6040c07b87f710de01a40b5820d08fe208c40e40538006007c1c58ceb00c23374001801f07161624069805280c30ad400fc07b003e018403d801f010e15240c7805d071e1484360895b114a12741e5837c803f01ec35f801e812f0a2c220810b01c5021e00f807b02ce00ae11f82e1069a15244ba81590546261a00fc02b19da342c03d8087193e0b2c00f8c17042e15bc36b86db0d1e1b3433e80971a12149462e83a3030e247a04bc2170c7a181c2b4854b1a09007e015808719da342c03d801f19be08542e783a2803f0c2c294801f07ca1dec2e7884702420ec441a80aa810f00ac0438cdf19da091c60b80cf00f603245a7800d095a0dd414a85150545021e0158ced048e305c10b80cf00f614a4010835509d208d45dd8b4f045202a2015c07b014a0a3c08380c7010e33dc66d8c9b0056075c00d8782805718fc39182a9084a1d6c0154087812e01ec052828f018e0374001808701da03d409b800504ae068209bc58304ae08ca07ac0f5026e011c149413781ea0a4c44e843a81eb05a411b40ed842a01ec07a863f095a195c338862910de0a8411d8743058e0b245318a6702821d3c07685830b66011c2b840ed994e1f0c382856907ae153c2ee40879812120c043409780f6025c00881d1178a006e00d8846812f01ec052828f018e03746108671012e16cc023815c812f160c04b81c281bb33a464c8c110906085c08d8c56818f029406e8cdb051e041c03d80c900572d2c0eb818f1826086c1c7883312220a94063867100561af206ec0a5051e01ec19380dd01da05a4067807b019204dc2c1823386ea05b419041378876343c28c831281db0294147807b064e0374067828f00f6032428380ed1676160c15d40ed842a300c6328c5f0c7e12b431e854f0e8615a206ec0cf00f6304402d80c9169213e43148465058a1a9462b80f70466160c730827504ee0a2406e80ed026e1dba119c4650d4a339c119844108fe1d940774327819e33a4064815d16b20aec42383c90a2a1a1a147c78500f509fe00f827e8227120c089427f87ca015c2e7884708b908de6278c65090608da123c07b047f007c34142338d5e339a04bcce9012e34720b4c4410675044e165893a814b01ec27b8167022601ec010852906aa0e140b480a519ee304c67a8c9b18b218f4220848302a222bc3d988b6814b01ec089802106aa059c00180a48387319c6018c4f0d2e3192052c0210a52211c11a81c304660a4c22080a50aba18a42b882cb07522d62119cc6707ee300a0b3c11302cd08a61e8879282cf059c03d411380f61dec010852902420f9408983e5076214a42ec851502420a6c11487d50c8e14e46cc41138f62137c086c3e50b9e211c055410b8aa20102029c0530141036e14d837318b60d441478b4c803304f43da8019102d01ee001807b00523374048c5450b0e3912043c2cb05f21b743468deb02320aa406d839480f7000c0188cdd00f6021c64e80910a92305415186c10f6a34043178c5a8123024467c408780f6000c01880cf010e33ac2a48975041e091c11988dd06b61e42043c00300f63054067803119ba340c0438d010b060204050c2bb1699021e043896d18b61ed4317408784362d3409e86f7014212b203dc031000633746818cf9010e327424180910a921b0403d8d010f6a1abc62d40919a06120c67582f9046e1b746808deb05520c9c11f8425044633fa043c0030062337467c8d03010e0b84430815918b6340410687d30c65021e001803119ba033c0298b4d1a0633e467580871a02160c048827f1771021e0018ceb19ba316c371833a8063000c68180310256000c01b8c1519f22d3409e811308fe021c26984d70f9a316c3578d00810f000c5a6803719f204340438bb8806f152448b83b7006d00c66818cf919d600c460a8217021600640a98c9d0906046c62d4153819e27ba085cc15042e04f4314863f0ce221bc16286dd193a1d4c06780a11a02160c20640a18e8618f42b4854f19f500c66758d03003a00c4341810b014100c600e8cf91a0604f40a980cf18b63274241886f0d5e00c410684631a01054e00e8d0306aa36dc6808bb902a63274165831f890609a20a9c01d06aa34046db8bb9169a015c6818c5b0dc61ea407b86af0ed61a043b0847f084a10a42df814f19fe1794096857d02a616aa17ac38f00761ab423a8832858704c41b441a79066069c3f240a18eee33ea02cc05907160282135c01f0a920f942e184b10f5d09a66f78e39103d042e67c8c9d0906042c11fcceb17721cac43f42238de21b9c3ef8402821b224c08683e8810f000c60a811308fe15243dc8de70cfa105c193842519fe021c1e18d0107d2181432f83bd19f6155c036411382260d741de83c907a22ee4036845f0151075e0068b4a83870684010813c83430c84423813d801a) (ReplayFast.packedGroup 6 0x2dd428c8b76834f09c419182728017002c1f04105839e0e7400b81048343146461b418b8a32311a052c4df0149062628c8d4e830f07dc16e806282ef06540c981eb077d02462a38090803f147c00f4175871609aa0b3c18f04fd054602b8176824f144411540c18aee0302092c0e70ea10436002810c823f049c23440f1823e390a04ac0f101290476025855e8237033c11740ff802a1e0a07cc18f071903ae0018cfc81a300c466f40a7885a106a018c031011d02961f384d8812715dc10c401b8036006460d401b812600fc047801b006f0064671401b800600dc01480a5003615f400c80a10a92079c6518483014e0a8c5df40a78a92079c651811718c1006e0528019014233c400c857d014e03fc00d8388814f084c3858671059616cc0678ca2811b03ac04640a5803216f204ccdeb1c1a04941b8409185c60342047c091011e024e1c580c68123023c0018167006d023e047848d024e023c048817501a60a1c08e4091812205440478099053602940ab8439058a024c0ee84888133024c047809102a2185c244873301a6026410b81dd059617341818ba2813310e43ca805281270244047851d0a3631e40538c8c8123023c0a880910132029421c829b02ae0b140ee829b062a128c0698527055a184c2f782e68123023c1c580930132054404780d301f210e42218563030e046c04841878f2a124a08dc21708720a3423f80d30ac6110c2c5811b002606240288c0081f3185c07c84e101230c0c00a851b1b1202445f840f987b6085c42587011c6236c448f859119a20bec66940a58536055c14680d50f9902660478099062a149c14d80d309460ab430980a50bde0b9204cc099011e03e42ed8549025103e6047818708720a3423f809901f232f4181811717bd03e6047889500ba0b140c4855301f233420c4c0d30026003c4a483031655061e04781510132061c6b083db06061d1c0098bde830f023c0698333112a017423f82c50a3633442a9800f12922dfa07cc0a707bd026628d8151011e0e2c30b80930886034c18180f9030e026438087030a3a1db434080410512055c162881f08fe0ccc3cb8d58830f0c0c5f88d57199a0ccc23f811681f3362407c8bf702d7004c31f4151811e0e2c3848015011e146c1c5858901a604ac5b880f70f52199c1bb833d1ad6109418b411d89360ffc02d838b104613441da40938936016c1f5882301260ed207cc7070131037e2a4847a814b160c2938e34811f0054095808e812307b4421408f81f2227c0b580f9023a02440478181019e02942c1829b04ea0b1441f86290565029641f83db0566085c05283f909d9023e0b580f9023a02441c1818102a2061c5b38d5307b6037c047838712222f620c3c58b1af2360c0f78842823b03e42a4852312b604fa07cc16b023a0dac07c83e100a504760b5818709ba146c2fe811d1b0d061e2e8816b802a05ac3e088a082d7059c0b580f9115105ae0b3886702ce05ac28e851b1ad2148c64081870c7e1574391872b0db217a46b641878e3e256c6a7416b8a46059c2a4895b1151059e1c980210a520fbc1c7830b034d057621f80e2822b10b424c8115031612fa0a2c54900ba12aa073c51d0289029e07380a6829b0e6c19c821c8297144415141458a362df20a0c69919a104f635084530bbd04de1e4849b07fa20dc42f8240826b07bc6b440ff803203fa01cc0070071047e28e851b1b190466400826e8207052c0a2811f0c3d00c6048803081e3147425c40c7800600da056c20d06b101ce3778cea806f006467e4031806e245c27b8030807f00646834031806201cc1598917006201cc05280ad0596007428d8c870f32005436e870b06f608340c482950a4604ac0d881ad122200fc5ba826704ba03dc3f740ad922e00c4067838300e500c601884f7122d028600c8d16806308940184087802a0c74331800703da04e42e680ad00d500c648b8031018e021c05083c90db2109406e848305521c743598db1020603c206ec0cf0eb10286043891700621cac06780a0810f245c0638031019e007404383b707921b6448885110a2a10941c3813701ba03b424182a90e361c746d986b31b62040c63d80e50251040e00382cb06f60afc08c40ed899e315206ec425099e1074078848305961bcc2fe40878062021c28d8bf101da322a043c031019e021c00a87b70906146c4248c78810f033c06e848305961bcc28d80870a4e0a6c0d8820d12c60ebc27d40dd819e146c06e8bae818f00c40638135020600c209bc01d053606e429c81ae820724441c386d9084a040a09ac0310a362fdc0768c90821703c436c410785521d9c1bd4103899e146c64840f58a363572076c01307c1037600983e10839036e28d8bf08193146c5fb407380e633e2018c0730061031e28d8d6e8157110c36f87370c7102a628d8b3c814b146c6bf40a18a3635345f08cc11ade04e403d408799a22fd46ad8d8f027207b403dc4830b1d00c60188cfc80d3148c110406186de195202cc3430a7d014e28e851b1919007e28285f1073200ba00cc003003e0e2c00c805300523372029c003003e00641c580d30a06109406d86168033000c00f838b1a0600640298c9d0716000c034806080a7006400f805300b1006600f838b0006014c60a858901a633ac00c8cdd0b661c84030c3031771006600f838b0006)))) (q (q (ReplayFast.packedGroup 6 0xe3c44186fc811b10a428c8bdb1a9a2da40088d57014630bc10d8657016e05cc26a876b0d1e023204ec01700460024135409b84660622011c2670013008c2be8285001201860ca811104f62202011c235001202d40a5802307da0482011c051079202d436c891108e6203c03f81ff03d606fc146824107a2387c09884bb09fe14541c38437084a052c1f480c30136027c04e84531b6e054c13981fd00460f441c380a5042a02e42b6863b015e064c1fa8539058a14dc1378257049205f4144843f00c102e610c8742814b35cc6c98b8305fe324a011c10700460854052856d0c7602bc1fa8603120d02be130825d066d02963a08e0d06da070a011c0ed198500260048285068e15f411a819704e206540c9885103d606cc127820702be07440888341050616c44758289084a10d411681770046067c0528da1029e200c5ca867b103902960cf86cb1b421a244018be701e62e8a011c107033e1b2c6d08deb100610545d5843f172d002600b800904fe008a051c77b047e059c052810c804707643c284c90315002605780cf000a001c00481970046064c0ca864b049e23341a0822d0986028a057c197004612dc0c98195119a1adc1a0816104d9008e004823504ee008a051c0a303b2132462540a3802200345964023804600440ec8b831ae6364c1088c9280472ffc5f38b2d04222e8a004c2350012028c0c98195049e033c0028007032e192c4668341045a130c01140a3846a002405a826504ba09f414080cf000a001c08480a3004709fc26481b9022a008a051c51f003e1ab405183451112064429c813c8147018c0e48251032239b42614009801206540c9824f032e0744103826d06820d2c7314009846a028c0048281102a065c13f84c90172008c401863f03b236cc0d087230e5a3122011cb87072a2e42004c8690b06028c13e8281016a065c011815300120eac1b48437024e09d4144829900c607240c881eb02ca210c0ec81e4814708d405a8197015e028c084c27f032e18fc338800103b21c8c36e86851be2042408782cb0dfe335c5a288df18a9043e0ed84f103d6322c3ed8b7a82132ec433780e28147015c140881504fa04bc05181bf10620d8447586f50a260cb403181c908920642051c057001209f414085110a2a0a34196812d00c6028c0e483b504be20c205cc27d050218fc33887230dba042416282d903b6043c03140af846a0a0413e8583032e02d402b801f0d5a0e5c40a8869051a04cc05782750532018c0e481911cda07ac144838702020f540b280b91006210c0ec8db30386116c62a40b98172210c1f08b9682cb1b3c0b740af8502049c19282e907ce05941a280ae8267147c2c1832d025e04cc096843704b616dc1f9428d874e399c143c2c306c9042602d8133021204ba13fc011001a1b4211ac27f050e08d201ec6d912220c2401e8e1e850f2204142857d032a044413dc539122108d605a823517de09fc13d8880846b09fc142834f110206540d981eb046a139c0e8837b046221ec36b427f84fe0a1c03880b50243014436c818f06f2052c1e4891102620484315428784fe014405a86d90792244421b8131070e13fc73384bd0482387c03f83d107d2026c0f580c302a60a1c5bc88731b050a1e05a828716de359465f800d07290a1e1b687011b620dec179427f802e08ba0b1c18f05e904be02d80cf025e0da43068153100a125c0968163004508be05a81ad04fe02d411781d91b0108be05a822f11e614642798d78845f02d4117427f801a0044591427b836608d20e5c27d039509ce13e81cd032509c627b834e84d7165c18884d484cf02d42594257992e14646484249970a14645c04247967a146459f423b84ee12da11bc011109108d600888030ce2368436e8623033d08ce1f084d4842310a410884cc802f011400b8048845f14645f441e996461d545f641d1832a1adc0c941278b060a0412d88390d2a147c09385e30be2114a0d2cc3f0eaa2cd2097c41f060a2052087c1eb0cc902e65f28be717c22f8c5ce8b210c4a085407b87ec816b162405a80b90606034c19e870d093611ac02d828d025e04b4286850e81730a044c140b5821e02e43488303034a32ec5d980b519a9069605c8303034a074405a85ac834b14645d740b980ce1624069833d017201741998e3501b2223205cc15504ee1624069833d084a1a4418181e9034a07a42c480d3067a1a440aa8277084a0c0c05c8bdd17f20554140830301a6162417c86d71b421fe46cd81b305120644426827483d31624069833d084a055413b851901720c0c5ed80d30b122fc41ba800d164a20ec02441a581722ffa03ac5191685013602682e109d61b842728813030e0cac0314049839e0f04372839d04f61d7403a8048808b073c1e0839d0d8e0694022411585961da2033c06706ee161403381150a0507962648c0c81f30f9407c877a83c71e7c3d3865e830f07dc0c8824903c5015602a821f03d2061c0f240af819a02ba115c24f0a8a145c10387630d6e15e42e3861884531d8c37542258d961f3a110c57f0a8e0b7c32281c7838e188210ccdfb1bfe18520d0c1a11869084e6ba85191ad9079e6b385191ac5075e3c281888317062c6204189831235320e8c5191999070e6628519198106e66078519181506c627a83e7086506be2a484ae82fb32140be8d76835b) (q (ReplayFast.packedGroup 6 0x16c5e88051079204dc65982cb01fa235c0f581ef00fe339432e8e7a80b734f46a4805f002207c40808cb300b6126c46b82c5099504060088842818b2f4469e81eb018a07c467281e11a4903f6006801116c625b45e840dd8a363392055c5050b721402012c82f0bda0a6c2c1883d004a09d2010c0dd004203f406e8021184602ac61340fd984e146c138801a815702ac612851b01fa006c5988023001a174461540fd8a361b5400d402380460ae2079c18f018103b600684290cb5039e073808e81cb1cbc0b885b88043047c0048c2903322ce4006811f001230a41758021186e0014603817307c236cc61e826301ce313407283870a02162415b40ab984e034c1bb80aa81cf20bc14d8315004a055a06ec519184d036e6c58ccf0e6a35aa045cc871ac635f4221808a819700c435a808e818b34f40f98bd08187002401440bf8062336a043c0870a36021c06181b5017e0e2c6bf82031921030e226859f010d02fe0438009017e0c3428d8d8e81830b04419857506a622942dc40bf801203c205ec23903220eb40ca40b983c207540f583bd11a5023645a80670a8a02343a2836b18da2e6c2ff877e811b31ac0468c690f0a30140b68c711736085c4688c6e811b063c2a48c6f0a32023463940b7890e112a057c35f077102ae28c8c2881530e2c0b140a58a3a028e28d8d3c813f146c694409d85ca146c0c6404b809636f43ae839d0275003e007816d013a003c22680090642147428d80a3036a1e1405286690632027c62340a5830a2e3a051c00906421e140c285f9166d027e2be84f701490276007800901371e1400d408780120282007c009001e006c22280090036146c0438009003617e462040878012006c0db896d0b75003e04d800f013a021c06e8015013e210c1ca8134813f127c6b787191ae5021e04f80a3002a19c431f86dd0e46021c0ae82f90911021e33886dd093e021c64986491921021e33886dd000a129c34e838707a22444043849f17fa19245fb40a3813e005406785f907c2315204fc09f002a19c436e80a3093e360c3248d7e8147210c17c8258813f033c1c14033813e35f2007c09d0066026c24f80ab0146003c28d8d6d1ad235bc0b48c80801f02a40da800f0a3602dc05a8c8b015e1fe205bc5f91b0d02a66df83350efa37ec054828b1b36146c5bd40b58b9602be6fd877c814736fc05140ab815e20ec00483210bf2146c1738b7b0afa02aa057c83b00120c842fc80da815706d405240a390ce09e428d8d7d0eaa321a019c09d001200a404d8033014621dc36c84350cf6090417680c0814736dc41d83c902961b647108287051a12f42008240806720ec055800900660c842c183b31076160c051800906420dd424440ab90760024190858306ea0b9a019c0150065028e0048321032e028a052c8790e522402019c1810012065c28d817316ea193c0da80f700660222051c29d094d027606983770139027e1458671044a02aa04ec09b001200a441d81d30b12027c04e828906060024190886501cd027e05380570936108421583ce813b034c169409b8012031a03ec05107922444205807c808f052c1f6805107921b644888047031e10d42f082ab10ae0532048c2ab060d0236339803b0b3a20ca02ac1e103f207542a481b100aa20140e688eb0732150a027c6d9085604dc05383c90cf6090444680c510b9002600485870a8a0244171805d0bae02340ac8187013a071c027809b11b2197a04ec231110223743c3409b8b0e151404685d705c6071c027863511da118416640918012024404cc2850a8a161c3ec8195032607443b1822b0231024600485450b0e19cc00488b50122026400b827f013502661338091801222d400b80090bae148404c8009116a024413f81d9013a1ce46b888551905027604e85190ba2364204ec5d11b0d026600488b5045d02462778008811b0a040fc82d0809f0b8c2a38587009e001c27584a51c56071c11084a11159013e04885d51121008e14286eb0c4e147c01186310b42184412280630392064a011c58705b60a6413740098012008c2be804d9c6a0a142be8881032a14bc08840238046012602481cb0209008e026804f004501e627587e302b207dc34d404f8012017427580350a920c040fa81d503c20ef405f81eb03ee1b041398063061e0b5c46e8159041a087c0f182c10202013c03c808d051611043f8895f0f8e25344ae80fd05e2152c05e408d8b5e17440d0806d173901e611e857307c2084a027c2470e7219dc21f866301321b2c39f8b2b1be62d1a026c009006a13ac2a4811b12ea083c0fb833100c6128443e8790806b013c27581fb0486183c37089350a2a013403c825500c60b5c409822706560f14065827509fe00d2011c0090a92090c00484eb016a07540f083bd03d607dc0d682730d82018c16b8159043e221416081e700461eac03681a480c314141cb86ac804707a45cf400980120a142be80610012065c142819303a2065411481cd046223341a0829e8013023402880b50db20f244888437037e11cc098828d101e13fc1208009023a19fc1f44009816a0024046805107921b64488813109fe11cc4078387084a008c10e81d7099e1352046c01700460274004808d013a00245ee8d4f16d6357c008818f014630c433881730002135410d86cb0c9e37c43ed819d0a42) (ReplayFast.packedGroup 6 0x8c004803f002a000436085490052196400880d310ce146c06980230022001400380328053000436080230022034c002846f113e146c04540238002152401c80f901a60044699801101a603e45e5803501a2008c0f988d3000215240038028806b00042a48023002203e4069800704862f2c0538029877a06fa011c0d3019e004466480f9195a002428d8c9e802300a4011801100020b8c0038e2b094a174c2a3857d01f21f641d281c506820d2c14186190baa0a7a014c04d005200442be80f9004600dc0008549006a146c3398d28809b00a407c8023008b122c01b4035805203e40118037019e146c6578015084d008e008857d000201344408001000e174c71582e30462008c0744029806a00240008029010e028400a851b028a35ba01ac0090002033c2fd8035018e05d400d4035802215f40008e35002215f42888695006a000400a86b1000a051428d846f1ad900d60678009008200a428480110002152400480cf008200d4021c51b028100d6220828b0069010600c8ca2806b13dc27080410eae146c3618cc08023004407c800100fe00d4002846f0a320f8407c8d28806b004407c8015006e004407c8001009200d406240118002152401c80090052004402180f10d820254220809701c6379c3dc8bf88087002428e803d89ee031a008c03d0022033c002846f00861d342668653168e012440640438d82000201ec0110002033c3608cd88023033c008803d089e329201ec001001217b403f4011802211043b9871b1b421a8c00080d3000a001c095839d0eba012403086ad00de010c2a482a700ca23c40bd80d68023033c07680748003034c0028101000203d469184f71a3e02c463480cf0a3201f41f080150022003466d8bc716b60a14440803d0329000627b80b101ea033c0008c51195601141ee8ba6808b03d4067800118a213dc058814319550006042800100f6161c28b806b016203d400280070072023406c847d07a20eec24a809900fa212428e80c5008a222a04cc0b101320aac0018367002a1d2a042c00100f601ac05880f5000a001c23f8039011a38b421f83d10e8e00540628045006d01ee00080b101ea001c03d847f09060ee401c83bd1a8223545ea407b800201ec01c806b016203d40028139173610fc4248085018a01145da407b80d6000405880f5007201ec5cd8bd505961ff40ae407b80d602c407a823718ee01ec637406b800213dc05880f500d634c42418039015a34a2035c0f509ee00040038d2900d611fc01c83b917920ef446a406b81ea13dc69480010b0e145c63580cf000a001c28c807d00d62f24081813903e2045c01080d901320544102836910520e7c1d0849508b901ae01c800181ea13dc00080b10a8a34a4698848300d60aa421286d9015b2f2409c807b83e2163a035c2cb0e3a379c3598db10f5237bc34f8b5d1792218c66e400181ea00040358b9b0162023436c8c6f18ee109424182cb020e155c304406b800202c407a8139011a31bc63b81f100f5000605880f501de02cc3dc8de702ba0044000868b027210fc2a28d451a8208243a381f111a200841e880ad00d503be0a180b0816703d405880d30a8a2f3c5ea8483022621245e98081018902c607a80d301fa03e40588d3302122d7c27b80d30c8231b400686ed0dba1ea435280f71a6e00140038d270bfe1b7c28c86fb075203bc1e8807d051200840a7814901661dd4068410992da034c07a80f9179603f407c80d301ea34cc0f880110c82001c42188d31a720ef42a281be816303d406980f91a66146c06880b1002200345e5886316bd02c607a80d301fa03e432081091a66146c0688c6d021607ac0ca80b1039e2d7a085c0d30c82210c2778d388213034c084840701a10426069864118da064c058810580922d7a07cc0d301f10406175803081fb034c07a8d2101f317b401840f581a6003c07a82b301f103d607c800f019e1edc00780f90846003c07c80fd001203fc07a8483000a05e4424842506d20ef42378bd70e56234a07ac49f01e903f607c800f021503e60078009003233c2079c1bb00ba15240f186a70a46070429e81df10ea092a06ec07d0a3234a206bc51d006d007600e808e816f123401d407784c6160428f80d305020cf4031842d0392064412987e7016e01da062c00d00222c7a05fc8750a79029e05f8b5f0d92234c13b81eb014e065406840bf817e034405388d2817f0f040f588d2816309dc38a84250d921b645e540a783e634ca038c5191a6500ee28c807c805f00bc207878d017d00be0388b5b0a420e3c01d87850f7a063c0178021077a0f1c23a806d00ee07ac1f181950322035c0bf85a70832111c35d40a38162023a03ecd43003f029c00f807d1a5a19ac079407d80fa01245b1407d803e01f469a88b517a2002c639407d80ce007e03f801f00b634d200fc0a300fa00842078c7301f234b4024801f16c61ab4005838717a2048c26740a39a8e352431e807d004201fc6928c73022632cc0678d4718e61104207823f107634b422b8b6301ee002c5e882730db2051c44384110ffd01f6041807f1a4a01245b1800d0aba07ac0c8807d018901fe0518ce500fe2d8c0ea81e1079203141de81f717a201b401081e300aa32cc0518ce50a92090c05c8bd0814f037469e407f9a7a012406e405b9a4a019c0538d491a7a))) (q (q (ReplayFast.packedGroup 6 0xe403e80150ba200a200ac007002201c2002c03900c500060028011002e00540008018802f00046788015801200e403e80091c910046003801700610006008800105c9004600f8007013a00840c18031002600540088022803f0b9428d8007010231e45b48007030600c400981b5093e17bc044851f070e007c03d4015800e146c0c180310026127c1728d51002a0084012804b16d231e40da843f016a356c04487110445009600380bb1aa230bc36c8911079221dc028896d084a10d41558387029a355c209885704360f6c6ad819b012500560c182e500d60c34003851b1aa200540238020802b0054011c5d102510006003857d030600c41c7830d031e20cc2fb853b0001004e00a8013004200f41f087888027004c0b68022802700f401281ed0026146c290838f1a7619840304025807e00ba010c021000e00ac0128031013d00ae00480170089009e01c803a802f00e400b8026804b001c0194021801e00140048072803f0a242b08598803b0e3c2f78042802f001c01280308023002407f4007802e055c17e80070a46007a003c48d000e00440048003001e00141724011802202dc69d40118022019c016801702ae16240428007058a00741e981dd087212341a4802900f90076010801705fa09dc246807d0a32013c235806d179a32bc5b086c918dd00460028010802f001c00b8003000a123400e800f05c9007600380170006123400e80a4802f0074139815504b6005c03b87ca802f00740158009000a005c2c4806f084a123403e8007053214646378d3f0fe62d82015c009003a0554140825b04e6123403e8263009a0a2400381fd0176218c14c832f005600b428c8c6f1a7e2d8422182cf1a7500ae0d4861a803b123402d829101ca00d40478069003a0a5c291812b0081001e02980070a4600aa029c00700b6001c095848d000e0a4401a808f00d2007414b852301ca010602a80410346014c066846b00ae130a029c39700871bd41b2404180b201e42a040358382093403281908057055c17e801f8356028a003c38b003e34ac004800701d5007e246801f00120e2c00380c6803f0e2c6948519003d009e03286a6800f0e2c24688a8800b00142a4803f018600240158035000e01040138086800f00fc0048007003501063ee82e6806b00d4020402b807e00240cb802a806b1f742274027807e00242a480050032010c01384830069010e1c587dd027d009e2a487dd004d00d6002803f0012065c02f8e07058a142c0ac8075130e144c2a6834c800b00142a4803f0186002406388a90a361b0403f857d08f612346b48d6f1ada2f8403a8cc11ac60b1418f40078a9200fc0048659018d001601a80070009009e28d8052800f00d4003803f0012000c02f8027027e0ccc44a847f058a381c22740278a9200fc004819712ea06bc105834106960d340138790806b001c01f8009000601742a480c3091a15f423d80750a2e0b1401a851b1af235fc66486990e42381c6be874108fe14c41dc835d12fa30e41e383e70cf617d40484035891a00d401f80090e76000a002c03f0012000c0028052800f00fc00480030a36010c003803f0012000c029c51d00fe2fca021c007000a010c01f80090006152406182e701e2047c434806d012a049415e8052808700fc061805f0012000c00a836b032e020c1a681af0a3a03c436080da800b001401f4007881e00fc00480030a9215f423d803500ea0b1400380430a362fc45d7869909061bcc5fa4043807e002400180c30191001e2a4803f0012000c02e80c30086146c003816b085d010e01f857d00ea0b143b4854908f600240018043007e00241fd8002810b0354194864702b501e6204857480cb01940e0852300b20c6c055888280cb019443a831b0a01018e038807c808b00e406e403f807e01140318549048600f401b403f807e018c2a48079179a02142ed8cae810b018c01f848d017201f428e8ce080f3018c05b803e806b017403c854901be00d201fc04500c600fc5e5807f87920752000c001034d01ee000861280f3000407d407580020ac2013c001004d01be000833c80db000441d406b8002373202ac0011b6d00fe022806300ba152403580d1007e01bc65681bf03c207ac4428055004201b4082406f808a01ac05c80d080d70114203806381e6032a022c063008901960de8523017d018e20780f3006101160008045006e147403e851b081e01742a480fb0afa037c01682b1058a00d46578bcd1a761a5424182691a7d011600081e103ee07e42a4824300ba06fc024827300f2018c05e88dd056222140228637055d00fe1de81d4807b147428d807d091a34ca016c02d091633a401f803d1a6101862ae802080b70f64073404d891a0b52022c00104d900fe69c8c77008a00fc5ea886306222d9201fc04d007e33a2026c00b00922d9201fc00b16ca10fc00987790eb900f61008001071634e42f3803916ca01f463b87a901da10a43338d4b0476038201cc001069d00d636c83c905ee02ba016c48d005900ce0188cdc8053146469f40238a362f32008c48d1c92016a003c0f11256363a002c0090a36000a000c4f70046001c008849f000a0004360851b0b4a320464880150e6a323a011c00701a600140c04011800a03e43c48007807a002400280f9000219442a4803901722e6a002c0d30022) (ReplayFast.packedGroup 2 0x2c0138c6e8017003401c8011001a002403e8519000e0034004801116c22f340058d32801b004401b8001801e0002001c0030042026c01c800300421ef40018021058210140604003801a0124001400d803601b4001c015000600040078011007201f428c8001001e00440068b60802b000400780110006)) (q (ReplayFast.packedGroup 1 0x149400e80a8800b003402480070042003400480110016244436c8387084a003c2678004801f0034004801118de00340048011004d002e008800d0012) (ReplayFast.packedGroup 0 0x2004400980050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26252 : (runProg 6 (evenMask 217) (s26252,get4 s26252 0) p26252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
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
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h10 h50 h66 h74 h75 h89 h98 h101 h116 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u37 := (R u101 Z1871 101)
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
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s26252 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z5053,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1142,Z6052,Z1142,Z1142⟩,⟨(R u112 Z2065 112),Z7036,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3115⟩,⟨⟨(R Z299 u66 66),Z5231,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u89 Z1338 89),Z6338,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2307,(R (R Z7365 u75 75) u118 118),Z2307,Z2307⟩,Z3339⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5524,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1549 96),(R Z6682 u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2479 112),Z7537,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3645⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5749,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1814 u97 97),(R Z6877 u118 118),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2933 113),(R Z7827 u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5077,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1180,Z6124,Z1180,Z1180⟩,⟨(R Z2134 u97 97),Z7094,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3157⟩,⟨⟨Z343,Z5266,Z343,Z343⟩,⟨(R u32 Z1418 32),Z6396,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2344,(R Z7406 u118 118),Z2344,Z2344⟩,Z3417⟩,⟨⟨Z652,Z5564,Z652,Z652⟩,⟨(R u32 Z1582 32),Z6722,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7571,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3704⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5833,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u101 Z1899 101),(R (R Z6928 u75 75) u119 119),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2978,Z4773⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5133,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u32 Z1218 32),(R Z6244 u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2205,(R (R Z7163 u118 118) u119 119),Z2205,Z2205⟩,Z3228⟩,⟨⟨Z379,Z5339,Z379,Z379⟩,⟨(R u96 Z1457 96),Z6446,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2389 112),(R Z7456 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3465⟩,⟨⟨Z695,Z5597,Z695,Z695⟩,⟨(R u96 Z1643 96),Z6779,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7626 u118 118),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3824⟩,⟨⟨(R u116 Z1019 116),Z5865,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1950 u34 34),Z6956,(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R (R Z3021 u51 51) u57 57),Z4823⟩⟩,⟨⟨⟨Z258,Z5183,Z258,Z258⟩,⟨(R u89 Z1286 89),(R Z6292 u75 75),(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u48 Z2254 48),(R (R Z7316 u75 75) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u10 (R Z483 u9 9) 10),Z5456,(R u10 (R Z483 u9 9) 10),(R u10 (R Z483 u9 9) 10)⟩,⟨(R u89 Z1509 89),(R Z6584 u118 118),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2435 112),(R Z7496 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3528⟩,⟨⟨Z749,Z5697,Z749,Z749⟩,⟨(R u98 Z1749 98),(R Z6813 u118 118),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2796,(R Z7683 u119 119),Z2796,Z2796⟩,Z3862⟩,⟨⟨Z1077,Z5980,Z1077,Z1077⟩,⟨(R u101 Z2007 101),(R Z7004 u118 118),(R u101 Z2007 101),(R u101 Z2007 101)⟩,Z3050,Z4920⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z5060,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z1146 u118 118),(R Z6082 u118 118),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u112 Z2073 112),Z7068,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z310,Z5242,Z310,Z310⟩,⟨Z1360,Z6348,Z1360,Z1360⟩,⟨Z2327,(R Z7380 u75 75),Z2327,Z2327⟩,Z3357⟩,⟨⟨(R Z617 u74 74),Z5536,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1559 96),(R Z6692 u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2483 112),Z7550,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3652⟩,⟨⟨(R u50 Z901 50),Z5794,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R Z1844 u34 34) u52 52),Z6887,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R (R Z7845 u118 118) u119 119),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩,Z4736⟩⟩,⟨⟨⟨Z154,Z5097,Z154,Z154⟩,⟨Z1191,(R Z6152 u118 118),Z1191,Z1191⟩,⟨(R u10 Z2146 10),Z7104,(R u10 Z2146 10),(R u10 Z2146 10)⟩,Z3176⟩,⟨⟨Z347,Z5292,Z347,Z347⟩,⟨(R u32 Z1426 32),Z6400,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2352 48),Z7410,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3430⟩,⟨⟨Z664,Z5575,Z664,Z664⟩,⟨(R u96 Z1602 96),Z6728,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2617 113),(R Z7600 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3756⟩,⟨⟨Z980,Z5842,Z980,Z980⟩,⟨(R u101 Z1906 101),Z6934,(R u101 Z1906 101),(R u101 Z1906 101)⟩,Z2991,Z4781⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5141,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1232 96),(R Z6260 u75 75),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2226,(R Z7168 u119 119),Z2226,Z2226⟩,(R Z3259 u119 119)⟩,⟨⟨Z403,Z5407,Z403,Z403⟩,⟨Z1481,Z6466,Z1481,Z1481⟩,⟨(R u48 Z2405 48),(R Z7469 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3503⟩,⟨⟨(R Z720 u74 74),Z5649,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1647 96),Z6793,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 (R u101 Z2726 101) 113),Z7631,(R u113 (R u101 Z2726 101) 113),(R u113 (R u101 Z2726 101) 113)⟩,Z3829⟩,⟨⟨(R u116 Z1028 116),Z5871,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 (R u98 Z1957 98) 101),Z6962,(R u101 (R u98 Z1957 98) 101),(R u101 (R u98 Z1957 98) 101)⟩,Z3031,Z4848⟩⟩,⟨⟨⟨Z267,Z5189,Z267,Z267⟩,⟨(R u89 Z1293 89),Z6298,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u48 Z2261 48),(R Z7320 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3320⟩,⟨⟨Z522,Z5473,Z522,Z522⟩,⟨Z1516,Z6596,Z1516,Z1516⟩,⟨(R u48 Z2458 48),Z7500,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3579⟩,⟨⟨(R Z772 u75 75),Z5712,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z6824 u118 118),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z7787 u118 118) u119 119),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3867⟩,⟨⟨(R Z1094 u81 81),Z6004,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z2028 u119 119),(R Z7017 u118 118),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3075,Z4965⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z5064,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1159,Z6094,Z1159,Z1159⟩,⟨(R (R Z2104 u33 33) u57 57),Z7082,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3140⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5258,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1388 89),Z6366,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u101 Z2332 101),(R (R Z7391 u75 75) u118 118),(R u101 Z2332 101),(R u101 Z2332 101)⟩,Z3385⟩,⟨⟨Z628,Z5540,Z628,Z628⟩,⟨(R u32 Z1573 32),Z6706,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2511 113),(R Z7560 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3672⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5815,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u98 Z1848 98),(R Z6897 u119 119),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2959,(R Z7849 u119 119),Z2959,Z2959⟩,Z4751⟩⟩,⟨⟨⟨Z161,Z5107,Z161,Z161⟩,⟨(R Z1198 u119 119),Z6164,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u98 Z2170 98),Z7115,(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3191⟩,⟨⟨Z351,Z5303,Z351,Z351⟩,⟨(R u96 Z1440 96),Z6416,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2375 112),(R Z7419 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3443⟩,⟨⟨Z668,Z5579,Z668,Z668⟩,⟨(R u96 Z1606 96),Z6735,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u116 Z2664 116),Z7604,(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3761⟩,⟨⟨(R Z988 u81 81),Z5855,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u101 Z1913 101),(R Z6942 u119 119),(R u101 Z1913 101),(R u101 Z1913 101)⟩,(R Z2997 u114 114),Z4808⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5145,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u96 Z1241 96),(R (R Z6276 u75 75) u118 118),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2236,(R Z7294 u75 75),Z2236,Z2236⟩,Z3264⟩,⟨⟨(R u65 Z450 65),Z5422,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u89 Z1497 89),(R Z6480 u119 119),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2411 48),(R Z7481 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3510⟩,⟨⟨Z735,Z5671,Z735,Z735⟩,⟨(R u96 Z1651 96),(R Z6801 u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2748,(R Z7668 u118 118),Z2748,Z2748⟩,Z3852⟩,⟨⟨Z1036,Z5951,Z1036,Z1036⟩,⟨Z1977,Z6968,Z1977,Z1977⟩,Z3041,Z4898⟩⟩,⟨⟨⟨Z276,Z5208,Z276,Z276⟩,⟨(R u89 (R Z1304 u81 81) 89),Z6314,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u112 Z2275 112),(R (R Z7328 u75 75) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3325⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5484,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),(R Z6636 u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2471 48),(R Z7508 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3614⟩,⟨⟨Z777,Z5733,Z777,Z777⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6851 u118 118),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R Z2865 u52 52),(R Z7792 u119 119),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3871⟩,⟨⟨Z1105,Z6022,Z1105,Z1105⟩,⟨(R u48 Z2044 48),(R (R Z7027 u118 118) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u116 Z3086 116),Z4996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5069,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1165,(R Z6108 u75 75),Z1165,Z1165⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7090 u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3153⟩,⟨⟨Z332,Z5262,Z332,Z332⟩,⟨(R u89 Z1399 89),(R Z6385 u119 119),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u101 Z2338 101),Z7398,(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3395⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5560,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1577 32),Z6713,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7564,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3697⟩,⟨⟨Z941,Z5826,Z941,Z941⟩,⟨(R u116 (R u98 Z1858 98) 116),(R Z6918 u75 75),(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,(R u50 Z2964 50),Z4767⟩⟩,⟨⟨⟨Z177,Z5116,Z177,Z177⟩,⟨(R u32 Z1210 32),(R Z6236 u75 75),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2189,(R Z7153 u118 118),Z2189,Z2189⟩,(R Z3210 u118 118)⟩,⟨⟨Z374,Z5309,Z374,Z374⟩,⟨(R u96 Z1450 96),(R Z6432 u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2385 112),(R Z7429 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3452⟩,⟨⟨(R u10 Z676 10),Z5583,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u32 Z1628 32),Z6745,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u116 Z2674 116),Z7617,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3810⟩,⟨⟨(R Z1015 u52 52),Z5860,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u101 (R Z1922 u97 97) 101),Z6950,(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,Z3006,Z4816⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5164,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z1247 96),(R Z6284 u75 75),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2240 u75 75),(R Z7308 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u10 Z475 10),Z5429,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u89 Z1504 89),Z6492,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2431 112),Z7486,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3521⟩,⟨⟨Z740,Z5692,Z740,Z740⟩,⟨(R u96 Z1655 96),Z6805,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u50 Z2753 50),(R Z7679 u118 118),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3858⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z5966 u75 75),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1994,Z6975,Z1994,Z1994⟩,Z3046,Z4910⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5224,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u10 Z1327 10),(R Z6330 u118 118),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u112 Z2285 112),(R (R Z7338 u75 75) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3331⟩,⟨⟨(R u10 Z568 10),Z5502,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u32 Z1535 32),Z6648,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2475 112),Z7532,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3618⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5744,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1800,Z6868,Z1800,Z1800⟩,⟨(R u113 Z2924 113),(R (R Z7823 u118 118) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3875⟩,⟨⟨Z1126,(R Z6040 u75 75),Z1126,Z1126⟩,⟨(R u48 Z2050 48),(R Z7031 u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3101,Z5028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5056,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1143 u118 118),Z6066,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u112 Z2067 112),(R Z7054 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3121⟩,⟨⟨Z300,Z5232,Z300,Z300⟩,⟨(R u89 Z1340 89),Z6342,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2314,(R (R Z7366 u75 75) u119 119),Z2314,Z2314⟩,Z3341⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5526,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1556 96),(R Z6684 u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2480 112),Z7538,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3647⟩,⟨⟨Z883,Z5785,Z883,Z883⟩,⟨(R Z1815 u97 97),(R Z6880 u119 119),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z7829 u119 119),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,Z3881⟩⟩,⟨⟨⟨(R Z139 u75 75),Z5083,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1185,Z6134,Z1185,Z1185⟩,⟨(R Z2135 u97 97),Z7098,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3158⟩,⟨⟨Z344,Z5267,Z344,Z344⟩,⟨(R u32 Z1419 32),Z6397,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2349 48),(R Z7407 u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3424⟩,⟨⟨Z654,Z5565,Z654,Z654⟩,⟨(R u96 Z1599 96),Z6724,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7573 u118 118),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3706⟩,⟨⟨Z967,Z5834,Z967,Z967⟩,⟨(R u101 Z1900 101),(R Z6931 u75 75),(R u101 Z1900 101),(R u101 Z1900 101)⟩,Z2984,Z4778⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5137,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u32 Z1219 32),(R Z6246 u75 75),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2209,(R Z7164 u118 118),Z2209,Z2209⟩,Z3234⟩,⟨⟨Z380,Z5362,Z380,Z380⟩,⟨(R u96 Z1458 96),Z6448,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2390 112),(R Z7457 u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3495⟩,⟨⟨Z706,Z5603,Z706,Z706⟩,⟨(R u96 Z1644 96),(R Z6788 u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7627 u119 119),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3825⟩,⟨⟨(R u116 Z1022 116),Z5866,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u98 Z1951 98) 101),Z6957,(R u101 (R u98 Z1951 98) 101),(R u101 (R u98 Z1951 98) 101)⟩,(R (R Z3023 u51 51) u57 57),Z4824⟩⟩,⟨⟨⟨Z261,Z5184,Z261,Z261⟩,⟨(R u89 Z1287 89),Z6293,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u48 Z2255 48),(R Z7317 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3317⟩,⟨⟨(R u10 (R Z484 u9 9) 10),Z5459,(R u10 (R Z484 u9 9) 10),(R u10 (R Z484 u9 9) 10)⟩,⟨(R u89 Z1510 89),(R Z6588 u119 119),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2436 112),(R Z7497 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3533⟩,⟨⟨Z765,Z5704,Z765,Z765⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6815,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨Z2797,(R Z7777 u118 118),Z2797,Z2797⟩,Z3863⟩,⟨⟨(R Z1089 u81 81),Z5994,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u101 Z2014 101),(R Z7005 u119 119),(R u101 Z2014 101),(R u101 Z2014 101)⟩,Z3051,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5061,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1147 u118 118),(R Z6084 u118 118),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2074 112),(R Z7077 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z320,Z5252,Z320,Z320⟩,⟨Z1380,Z6352,Z1380,Z1380⟩,⟨Z2328,(R (R (R Z7388 u75 75) u118 118) u119 119),Z2328,Z2328⟩,Z3372⟩,⟨⟨Z618,Z5537,Z618,Z618⟩,⟨(R u96 Z1560 96),(R Z6696 u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2484 112),Z7551,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3654⟩,⟨⟨(R u50 Z902 50),Z5807,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u98 Z1845 98),Z6889,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2946,(R Z7846 u118 118),Z2946,Z2946⟩,Z4737⟩⟩,⟨⟨⟨Z158,Z5100,Z158,Z158⟩,⟨Z1195,(R Z6154 u119 119),Z1195,Z1195⟩,⟨(R u98 Z2164 98),Z7105,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3181⟩,⟨⟨Z348,Z5293,Z348,Z348⟩,⟨(R u32 Z1430 32),Z6402,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2361 48),Z7414,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3433⟩,⟨⟨Z665,Z5576,Z665,Z665⟩,⟨(R u96 Z1603 96),Z6729,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u116 Z2660 116),(R Z7601 u119 119),(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3758⟩,⟨⟨(R Z984 u81 81),Z5849,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u101 Z1907 101),Z6937,(R u101 Z1907 101),(R u101 Z1907 101)⟩,(R Z2993 u114 114),Z4782⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5142,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1235 96),(R Z6266 u75 75),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2227,(R Z7169 u119 119),Z2227,Z2227⟩,Z3260⟩,⟨⟨Z404,Z5414,Z404,Z404⟩,⟨Z1486,Z6468,Z1486,Z1486⟩,⟨(R u48 Z2407 48),Z7471,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3505⟩,⟨⟨Z721,Z5652,Z721,Z721⟩,⟨(R u96 Z1648 96),Z6794,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u50 Z2745 50),Z7632,(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3830⟩,⟨⟨Z1029,Z5872,Z1029,Z1029⟩,⟨(R u101 Z1959 101),Z6964,(R u101 Z1959 101),(R u101 Z1959 101)⟩,Z3032,Z4854⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5192,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u89 Z1299 89),Z6300,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R u112 Z2269 112),(R Z7323 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3321⟩,⟨⟨Z531,Z5476,Z531,Z531⟩,⟨(R u32 Z1520 32),Z6598,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2461 48),Z7503,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3589⟩,⟨⟨(R Z773 u75 75),Z5726,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1765,Z6826,Z1765,Z1765⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7788 u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3868⟩,⟨⟨Z1095,(R Z6012 u118 118),Z1095,Z1095⟩,⟨(R u48 Z2035 48),(R Z7018 u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3077 u52 52),Z4969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5066,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1160,Z6096,Z1160,Z1160⟩,⟨(R (R Z2105 u9 9) u33 33),Z7083,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3146⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5259,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1390 89),Z6368,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2333,(R (R Z7394 u75 75) u119 119),Z2333,Z2333⟩,Z3388⟩,⟨⟨Z634,Z5541,Z634,Z634⟩,⟨(R u32 Z1574 32),Z6708,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2512 113),(R Z7561 u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3675⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5816,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u116 Z1850 116),Z6899,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u50 Z2960 50),(R Z7850 u119 119),(R u50 Z2960 50),(R u50 Z2960 50)⟩,Z4753⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5110,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R Z1199 u119 119),Z6166,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u98 Z2176 98),Z7116,(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R Z3205 u118 118)⟩,⟨⟨Z352,Z5304,Z352,Z352⟩,⟨(R u96 Z1444 96),Z6422,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2376 112),Z7420,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3445⟩,⟨⟨Z669,Z5580,Z669,Z669⟩,⟨(R u96 Z1607 96),Z6736,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u116 Z2671 116),(R Z7613 u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3762⟩,⟨⟨Z989,Z5856,Z989,Z989⟩,⟨(R u101 (R Z1918 u97 97) 101),Z6943,(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,(R Z2998 u114 114),Z4811⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5146,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1242 96),(R (R Z6278 u75 75) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2237 u75 75),(R (R Z7302 u75 75) u118 118),(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5423,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1498 89),Z6484,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2428 112),(R Z7482 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3512⟩,⟨⟨Z736,Z5679,Z736,Z736⟩,⟨(R u96 Z1652 96),(R Z6802 u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2749,(R Z7669 u119 119),Z2749,Z2749⟩,Z3854⟩,⟨⟨Z1042,Z5954,Z1042,Z1042⟩,⟨Z1983,Z6969,Z1983,Z1983⟩,Z3042,Z4900⟩⟩,⟨⟨⟨Z287,Z5211,Z287,Z287⟩,⟨(R u89 (R Z1305 u81 81) 89),Z6316,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u112 Z2279 112),(R Z7329 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3326⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5487,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),(R Z6640 u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2472 112),Z7509,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3615⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5738,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1796,Z6853,Z1796,Z1796⟩,⟨(R Z2866 u52 52),(R Z7793 u119 119),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3872⟩,⟨⟨Z1114,Z6026,Z1114,Z1114⟩,⟨(R u48 Z2045 48),(R Z7028 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u116 Z3087 116),Z5001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5070,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,Z6110,Z1167,Z1167⟩,⟨Z2110,(R Z7091 u119 119),Z2110,Z2110⟩,Z3154⟩,⟨⟨Z333,Z5263,Z333,Z333⟩,⟨(R u89 Z1401 89),(R Z6387 u119 119),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u101 Z2339 101),Z7399,(R u101 Z2339 101),(R u101 Z2339 101)⟩,Z3397⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5561,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1578 32),(R Z6715 u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7565,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3699⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5827,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u98 Z1859 98),(R Z6919 u75 75),(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2965,Z4770⟩⟩,⟨⟨⟨Z185,Z5122,Z185,Z185⟩,⟨(R u32 Z1212 32),(R Z6238 u75 75),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2191,(R Z7154 u119 119),Z2191,Z2191⟩,Z3211⟩,⟨⟨Z375,Z5312,Z375,Z375⟩,⟨(R u96 Z1451 96),(R Z6436 u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2386 112),Z7431,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3460⟩,⟨⟨(R u10 Z677 10),Z5584,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u32 Z1629 32),(R Z6765 u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R (R Z7623 u118 118) u119 119),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3820⟩,⟨⟨Z1016,Z5861,Z1016,Z1016⟩,⟨(R u101 (R Z1923 u97 97) 101),Z6952,(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,Z3009,Z4818⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5173,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u89 Z1281 89),(R Z6286 u75 75),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2241 u75 75),(R Z7311 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u10 Z477 10),Z5430,(R u10 Z477 10),(R u10 Z477 10)⟩,⟨(R u89 Z1505 89),Z6574,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2432 112),Z7489,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3522⟩,⟨⟨Z742,Z5693,Z742,Z742⟩,⟨(R u96 Z1656 96),Z6806,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2754,(R Z7680 u118 118),Z2754,Z2754⟩,Z3859⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z5968 u75 75),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1996,(R Z6977 u118 118),Z1996,Z1996⟩,Z3047,Z4915⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5225,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1329 u25 25),(R Z6332 u118 118),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2286 112),(R (R Z7339 u75 75) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3333⟩,⟨⟨(R u10 Z569 10),Z5505,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u96 Z1546 96),Z6652,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2476 112),(R Z7534 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3619⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5745,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1809,(R (R Z6874 u118 118) u119 119),Z1809,Z1809⟩,⟨(R u113 Z2927 113),(R Z7824 u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3877⟩,⟨⟨Z1127,Z6042,Z1127,Z1127⟩,⟨(R u112 Z2058 112),(R Z7032 u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3105,Z5036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5058,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1144 u118 118),Z6074,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u112 Z2070 112),(R Z7055 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨Z308,Z5233,Z308,Z308⟩,⟨(R u89 Z1342 89),Z6344,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2319 u37 37),(R Z7369 u75 75),(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3351⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5529,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1557 96),(R Z6686 u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2481 112),(R Z7547 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3649⟩,⟨⟨(R u50 Z896 50),Z5788,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R Z1817 u97 97),Z6882,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2936 113),(R (R Z7843 u118 118) u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3885⟩⟩,⟨⟨⟨Z141,Z5088,Z141,Z141⟩,⟨Z1186,Z6136,Z1186,Z1186⟩,⟨Z2136,Z7100,Z2136,Z2136⟩,Z3163⟩,⟨⟨Z345,Z5272,Z345,Z345⟩,⟨(R u32 Z1420 32),Z6398,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2350 48),Z7408,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3427⟩,⟨⟨Z658,Z5573,Z658,Z658⟩,⟨(R u96 Z1600 96),(R Z6726 u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2615 113),Z7575,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3735⟩,⟨⟨Z968,Z5836,Z968,Z968⟩,⟨(R u101 Z1901 101),Z6932,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2985,Z4779⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5138,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u32 Z1221 32),(R Z6248 u75 75),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2217,(R Z7165 u118 118),Z2217,Z2217⟩,Z3250⟩,⟨⟨Z383,Z5368,Z383,Z383⟩,⟨Z1466,Z6458,Z1466,Z1466⟩,⟨(R u48 Z2402 48),Z7458,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3500⟩,⟨⟨(R Z718 u74 74),Z5624,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1645 96),(R Z6789 u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 (R u101 Z2724 101) 113),(R Z7629 u119 119),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,Z3827⟩,⟨⟨(R u116 Z1024 116),Z5867,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u101 Z1954 101),Z6958,(R u101 Z1954 101),(R u101 Z1954 101)⟩,(R (R Z3025 u51 51) u57 57),Z4825⟩⟩,⟨⟨⟨Z262,Z5185,Z262,Z262⟩,⟨(R u89 Z1290 89),Z6294,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R u48 Z2259 48),(R Z7318 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3318⟩,⟨⟨Z518,Z5462,Z518,Z518⟩,⟨(R u89 Z1511 89),Z6592,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2437 112),Z7498,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3564⟩,⟨⟨Z770,Z5706,Z770,Z770⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6817,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨Z2807,(R Z7778 u119 119),Z2807,Z2807⟩,Z3864⟩,⟨⟨(R Z1091 u81 81),Z5996,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u101 Z2016 101),Z7006,(R u101 Z2016 101),(R u101 Z2016 101)⟩,Z3052,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z5062,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1148,(R Z6088 u119 119),Z1148,Z1148⟩,⟨(R u112 Z2076 112),(R Z7078 u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3132⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5253,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1383 u25 25),Z6354,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u101 Z2329 101),(R (R Z7389 u75 75) u118 118),(R u101 Z2329 101),(R u101 Z2329 101)⟩,Z3375⟩,⟨⟨Z621,Z5538,Z621,Z621⟩,⟨(R u96 Z1561 96),(R Z6700 u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2485 112),(R (R Z7557 u118 118) u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3656⟩,⟨⟨(R Z904 u17 17),Z5809,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u98 Z1846 98),Z6894,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u50 Z2957 50),(R Z7847 u118 118),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z4745⟩⟩,⟨⟨⟨Z159,Z5101,Z159,Z159⟩,⟨(R Z1196 u119 119),(R Z6156 u119 119),(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u98 Z2167 98),Z7111,(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3182⟩,⟨⟨Z349,Z5298,Z349,Z349⟩,⟨(R u32 Z1431 32),Z6404,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2362 48),Z7416,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3434⟩,⟨⟨Z666,Z5577,Z666,Z666⟩,⟨(R u96 Z1604 96),Z6730,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u116 Z2662 116),Z7602,(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3759⟩,⟨⟨(R Z985 u81 81),Z5852,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u101 Z1911 101),Z6939,(R u101 Z1911 101),(R u101 Z1911 101)⟩,(R Z2994 u114 114),Z4783⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5143,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1236 96),(R Z6268 u75 75),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2229,Z7170,Z2229,Z2229⟩,(R Z3261 u119 119)⟩,⟨⟨Z405,Z5417,Z405,Z405⟩,⟨(R Z1488 u25 25),(R Z6476 u118 118),(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2409 48),(R (R Z7479 u118 118) u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3506⟩,⟨⟨(R Z723 u74 74),Z5657,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1649 96),Z6797,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u50 Z2746 50),(R Z7655 u118 118),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3831⟩,⟨⟨(R u116 Z1030 116),(R Z5934 u118 118),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u98 Z1963 98),(R Z6966 u118 118),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3035,Z4875⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5197,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z6302,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u112 Z2273 112),(R Z7325 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3322⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5477,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),Z6600,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2466 48),Z7505,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3596⟩,⟨⟨Z774,Z5728,Z774,Z774⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6827,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7789 u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3869⟩,⟨⟨Z1101,(R Z6016 u119 119),Z1101,Z1101⟩,⟨(R u48 Z2038 48),Z7020,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3078 u52 52),Z4977⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z5067,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1161,Z6100,Z1161,Z1161⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7086,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3147⟩,⟨⟨Z330,Z5260,Z330,Z330⟩,⟨Z1395,Z6376,Z1395,Z1395⟩,⟨(R u101 Z2335 101),(R Z7395 u75 75),(R u101 Z2335 101),(R u101 Z2335 101)⟩,Z3393⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5557,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),Z6710,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2515 113),(R Z7562 u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3677⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5824,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u116 Z1854 116),Z6900,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u50 Z2961 50),Z4757⟩⟩,⟨⟨⟨Z173,Z5111,Z173,Z173⟩,⟨(R Z1200 u119 119),Z6168,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u98 Z2179 98),(R Z7140 u118 118),(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R Z3206 u118 118)⟩,⟨⟨Z353,Z5305,Z353,Z353⟩,⟨(R u96 Z1445 96),Z6424,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2377 112),Z7425,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3446⟩,⟨⟨Z670,Z5581,Z670,Z670⟩,⟨(R u96 Z1608 96),Z6741,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u116 Z2672 116),Z7615,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3763⟩,⟨⟨Z992,Z5858,Z992,Z992⟩,⟨(R u101 (R Z1919 u97 97) 101),Z6946,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,Z2999,Z4812⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5147,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1244 96),(R (R Z6280 u75 75) u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2238 u75 75),(R (R Z7303 u75 75) u119 119),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u10 Z471 10),Z5426,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u89 Z1499 89),Z6486,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2429 112),(R Z7483 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3517⟩,⟨⟨Z738,Z5684,Z738,Z738⟩,⟨(R u96 Z1653 96),Z6803,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2750,Z7670,Z2750,Z2750⟩,Z3855⟩,⟨⟨Z1044,Z5956,Z1044,Z1044⟩,⟨Z1984,Z6970,Z1984,Z1984⟩,Z3043,Z4903⟩⟩,⟨⟨⟨Z289,Z5217,Z289,Z289⟩,⟨(R u89 (R Z1306 u81 81) 89),Z6322,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u112 Z2280 112),(R Z7330 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3327⟩,⟨⟨Z565,Z5499,Z565,Z565⟩,⟨(R u32 Z1532 32),Z6644,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2473 112),Z7510,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3616⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5740,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1797,(R Z6864 u118 118),Z1797,Z1797⟩,⟨(R (R Z2890 u118 118) u119 119),Z7794,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3873⟩,⟨⟨Z1121,Z6032,Z1121,Z1121⟩,⟨(R u48 Z2047 48),(R Z7029 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u116 Z3092 116),Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5071,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,Z6112,Z1168,Z1168⟩,⟨(R Z2130 u97 97),Z7092,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3155⟩,⟨⟨Z335,Z5264,Z335,Z335⟩,⟨Z1404,(R Z6388 u119 119),Z1404,Z1404⟩,⟨Z2340,Z7402,Z2340,Z2340⟩,Z3399⟩,⟨⟨Z650,Z5562,Z650,Z650⟩,⟨(R u32 Z1579 32),Z6717,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7566,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3701⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5831,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z6923 u75 75),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,Z2975,Z4771⟩⟩,⟨⟨⟨Z186,Z5127,Z186,Z186⟩,⟨(R u32 Z1215 32),(R Z6240 u75 75),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2203,Z7155,Z2203,Z2203⟩,Z3222⟩,⟨⟨Z377,Z5332,Z377,Z377⟩,⟨(R u96 Z1452 96),Z6440,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2387 112),Z7432,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3462⟩,⟨⟨(R u10 Z678 10),Z5585,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u32 Z1633 32),(R (R Z6774 u75 75) u118 118),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z7624 u118 118),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3821⟩,⟨⟨Z1017,Z5862,Z1017,Z1017⟩,⟨Z1924,(R Z6954 u118 118),Z1924,Z1924⟩,Z3018,Z4820⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),Z5181,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨(R u89 Z1283 89),(R Z6288 u75 75),(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u48 Z2249 48),(R Z7313 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u10 (R Z480 u9 9) 10),Z5453,(R u10 (R Z480 u9 9) 10),(R u10 (R Z480 u9 9) 10)⟩,⟨Z1506,Z6576,Z1506,Z1506⟩,⟨(R u112 Z2433 112),Z7492,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3524⟩,⟨⟨Z747,Z5694,Z747,Z747⟩,⟨(R u96 Z1657 96),Z6809,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2758 u53 53),(R Z7681 u118 118),(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3860⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5970,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z2001 u37 37),Z6979,(R Z2001 u37 37),(R Z2001 u37 37)⟩,Z3048,Z4916⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5227,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u89 Z1335 89),(R Z6334 u119 119),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2287 112),(R Z7340 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3335⟩,⟨⟨Z573,Z5508,Z573,Z573⟩,⟨(R u96 Z1547 96),(R (R Z6676 u118 118) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2477 112),(R Z7535 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3620⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5746,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1812 u97 97),(R Z6875 u118 118),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z7825 u118 118),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,Z3878⟩,⟨⟨Z1133,Z6046,Z1133,Z1133⟩,⟨(R u112 Z2061 112),(R Z7033 u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3108,Z5042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5059,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1145 u118 118),Z6076,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u112 Z2071 112),(R Z7065 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨Z309,Z5234,Z309,Z309⟩,⟨(R Z1359 u74 74),Z6346,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u101 Z2326 101),(R (R Z7378 u75 75) u118 118),(R u101 Z2326 101),(R u101 Z2326 101)⟩,Z3352⟩,⟨⟨(R Z616 u75 75),Z5534,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1558 96),(R Z6688 u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2482 112),(R Z7548 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3651⟩,⟨⟨(R u50 Z899 50),Z5792,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1818,Z6886,Z1818,Z1818⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z7844 u118 118) u119 119),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,Z3886⟩⟩,⟨⟨⟨Z153,Z5091,Z153,Z153⟩,⟨Z1188,Z6142,Z1188,Z1188⟩,⟨(R u10 Z2143 10),(R Z7102 u118 118),(R u10 Z2143 10),(R u10 Z2143 10)⟩,Z3175⟩,⟨⟨Z346,Z5291,Z346,Z346⟩,⟨(R u32 Z1425 32),Z6399,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2351 48),Z7409,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3428⟩,⟨⟨Z660,Z5574,Z660,Z660⟩,⟨(R u96 Z1601 96),(R Z6727 u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2616 113),Z7598,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3741⟩,⟨⟨Z979,Z5837,Z979,Z979⟩,⟨(R u101 Z1905 101),Z6933,(R u101 Z1905 101),(R u101 Z1905 101)⟩,Z2988,Z4780⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5139,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u96 Z1229 96),(R Z6258 u75 75),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2223,(R Z7167 u119 119),Z2223,Z2223⟩,(R Z3258 u119 119)⟩,⟨⟨Z401,Z5389,Z401,Z401⟩,⟨Z1475,Z6460,Z1475,Z1475⟩,⟨(R u48 Z2404 48),Z7459,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3501⟩,⟨⟨(R Z719 u74 74),Z5642,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1646 96),Z6791,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2725 113),Z7630,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3828⟩,⟨⟨(R u116 Z1025 116),Z5870,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 (R u98 Z1955 98) 101),Z6959,(R u101 (R u98 Z1955 98) 101),(R u101 (R u98 Z1955 98) 101)⟩,Z3030,Z4843⟩⟩,⟨⟨⟨Z263,Z5186,Z263,Z263⟩,⟨(R u89 Z1292 89),Z6295,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u48 Z2260 48),(R Z7319 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3319⟩,⟨⟨Z519,Z5463,Z519,Z519⟩,⟨Z1512,Z6594,Z1512,Z1512⟩,⟨(R u48 Z2457 48),Z7499,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3572⟩,⟨⟨(R Z771 u75 75),Z5707,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6822,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R Z2808 u51 51) u53 53),Z7779,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3866⟩,⟨⟨(R Z1093 u81 81),Z6002,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u101 Z2018 101),Z7008,(R u101 Z2018 101),(R u101 Z2018 101)⟩,(R Z3074 u52 52),Z4932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5063,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1154,Z6090,Z1154,Z1154⟩,⟨Z2083,Z7079,Z2083,Z2083⟩,Z3133⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5257,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1385,Z6356,Z1385,Z1385⟩,⟨(R u101 Z2330 101),(R (R Z7390 u75 75) u118 118),(R u101 Z2330 101),(R u101 Z2330 101)⟩,Z3384⟩,⟨⟨Z622,Z5539,Z622,Z622⟩,⟨Z1572,Z6704,Z1572,Z1572⟩,⟨(R u112 Z2487 112),(R Z7559 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3660⟩,⟨⟨Z920,Z5813,Z920,Z920⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z6896 u118 118),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨Z2958,(R Z7848 u118 118),Z2958,Z2958⟩,Z4746⟩⟩,⟨⟨⟨Z160,Z5104,Z160,Z160⟩,⟨(R Z1197 u119 119),Z6162,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z2168,(R Z7113 u118 118),Z2168,Z2168⟩,Z3184⟩,⟨⟨Z350,Z5302,Z350,Z350⟩,⟨(R u32 Z1432 32),Z6414,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2364 48),(R Z7418 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3437⟩,⟨⟨Z667,Z5578,Z667,Z667⟩,⟨(R u96 Z1605 96),Z6734,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u116 Z2663 116),Z7603,(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3760⟩,⟨⟨(R Z986 u81 81),Z5854,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u101 Z1912 101),(R Z6941 u118 118),(R u101 Z1912 101),(R u101 Z1912 101)⟩,(R Z2996 u114 114),Z4802⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5144,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 Z1238 96),(R (R Z6274 u75 75) u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2232,(R Z7293 u75 75),Z2232,Z2232⟩,(R Z3262 u119 119)⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5420,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R Z1489 u25 25),(R Z6478 u119 119),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2410 48),(R Z7480 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3509⟩,⟨⟨Z724,Z5658,Z724,Z724⟩,⟨(R u96 Z1650 96),Z6799,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u50 Z2747 50),Z7657,(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3832⟩,⟨⟨(R u116 Z1031 116),(R Z5938 u119 119),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u98 Z1968 98),(R Z6967 u119 119),(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z3037,Z4882⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5203,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z6304,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2274 112),(R (R Z7327 u75 75) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3323⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5480,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),(R Z6634 u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2467 48),(R Z7507 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3613⟩,⟨⟨(R Z775 u75 75),Z5731,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6849,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2840,(R Z7790 u118 118),Z2840,Z2840⟩,Z3870⟩,⟨⟨Z1102,Z6020,Z1102,Z1102⟩,⟨(R u48 Z2039 48),Z7021,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u116 Z3080 116),Z4980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5068,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1164,(R Z6106 u75 75),Z1164,Z1164⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7088,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3152⟩,⟨⟨Z331,Z5261,Z331,Z331⟩,⟨(R u89 Z1397 89),(R Z6384 u118 118),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u101 Z2336 101),(R Z7396 u75 75),(R u101 Z2336 101),(R u101 Z2336 101)⟩,Z3394⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5558,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1576 32),Z6712,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z7563 u119 119),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3684⟩,⟨⟨Z936,Z5825,Z936,Z936⟩,⟨(R u116 (R u98 Z1856 98) 116),(R Z6917 u75 75),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,(R u50 Z2963 50),Z4763⟩⟩,⟨⟨⟨Z174,Z5114,Z174,Z174⟩,⟨(R u32 Z1209 32),(R Z6234 u75 75),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2185 u74 74),Z7142,(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R Z3208 u118 118)⟩,⟨⟨Z354,Z5306,Z354,Z354⟩,⟨(R u96 Z1446 96),(R Z6430 u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2378 112),Z7427,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3447⟩,⟨⟨Z671,Z5582,Z671,Z671⟩,⟨Z1624,(R Z6744 u119 119),Z1624,Z1624⟩,⟨(R u116 Z2673 116),Z7616,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3764⟩,⟨⟨(R Z1014 u52 52),Z5859,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 (R Z1920 u97 97) 101),Z6947,(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,Z3005,Z4815⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z5152,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u96 Z1245 96),(R Z6282 u75 75),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2239 u75 75),(R Z7307 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u10 Z472 10),Z5427,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u89 Z1503 89),Z6488,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2430 112),(R Z7484 u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3519⟩,⟨⟨Z739,Z5687,Z739,Z739⟩,⟨(R u96 Z1654 96),Z6804,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u50 Z2752 50),(R (R Z7678 u118 118) u119 119),(R u50 Z2752 50),(R u50 Z2752 50)⟩,Z3856⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5960,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1987,Z6973,Z1987,Z1987⟩,Z3044,Z4904⟩⟩,⟨⟨⟨Z293,Z5221,Z293,Z293⟩,⟨Z1307,Z6324,Z1307,Z1307⟩,⟨(R u112 Z2281 112),(R Z7331 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3328⟩,⟨⟨(R u10 Z567 10),Z5501,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u32 Z1534 32),Z6646,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2474 112),Z7511,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3617⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5743,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1798,Z6866,Z1798,Z1798⟩,⟨(R u113 Z2921 113),Z7796,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3874⟩,⟨⟨Z1122,(R Z6038 u75 75),Z1122,Z1122⟩,⟨(R u48 Z2048 48),(R Z7030 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u116 Z3093 116),Z5011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5072,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1177,Z6122,Z1177,Z1177⟩,⟨(R Z2133 u97 97),Z7093,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3156⟩,⟨⟨Z336,Z5265,Z336,Z336⟩,⟨(R Z1411 u75 75),Z6392,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u101 Z2341 101),Z7404,(R u101 Z2341 101),(R u101 Z2341 101)⟩,Z3412⟩,⟨⟨Z651,Z5563,Z651,Z651⟩,⟨(R u32 Z1580 32),Z6718,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7569,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3703⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5832,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1863 116),(R Z6925 u75 75),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2976,Z4772⟩⟩,⟨⟨⟨Z187,Z5132,Z187,Z187⟩,⟨(R u32 Z1216 32),(R Z6242 u75 75),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2204,Z7156,Z2204,Z2204⟩,Z3223⟩,⟨⟨Z378,Z5336,Z378,Z378⟩,⟨(R u96 Z1456 96),Z6444,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2388 112),Z7454,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3464⟩,⟨⟨(R u10 Z689 10),Z5586,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u32 Z1642 32),(R Z6776 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z7625 u118 118),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3823⟩,⟨⟨Z1018,Z5864,Z1018,Z1018⟩,⟨(R (R Z1946 u34 34) u37 37),(R Z6955 u119 119),(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,(R (R Z3020 u51 51) u57 57),Z4822⟩⟩,⟨⟨⟨Z247,Z5182,Z247,Z247⟩,⟨(R u89 Z1284 89),(R Z6290 u75 75),(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2253 48),(R (R Z7315 u75 75) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u10 (R Z481 u9 9) 10),Z5455,(R u10 (R Z481 u9 9) 10),(R u10 (R Z481 u9 9) 10)⟩,⟨Z1507,(R Z6582 u118 118),Z1507,Z1507⟩,⟨(R u112 Z2434 112),Z7494,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3525⟩,⟨⟨Z748,Z5696,Z748,Z748⟩,⟨(R u96 Z1658 96),Z6811,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2795,(R Z7682 u119 119),Z2795,Z2795⟩,Z3861⟩,⟨⟨Z1070,Z5978,Z1070,Z1070⟩,⟨(R u101 Z2004 101),Z6980,(R u101 Z2004 101),(R u101 Z2004 101)⟩,Z3049,Z4919⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5230,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u89 Z1337 89),(R Z6336 u119 119),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2295,(R Z7341 u75 75),Z2295,Z2295⟩,Z3337⟩,⟨⟨Z590,Z5519,Z590,Z590⟩,⟨(R u96 Z1548 96),(R Z6680 u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2478 112),Z7536,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3644⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5748,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1813 u97 97),(R Z6876 u118 118),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2930 113),(R Z7826 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3879⟩,⟨⟨Z1138,Z6050,Z1138,Z1138⟩,⟨(R u112 Z2064 112),Z7035,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3109,Z5046⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26252 ok26252)
