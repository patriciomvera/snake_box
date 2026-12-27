import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s18893 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 14094123090) (lf 22541666230281) (lf 22541666230281)) (node (lf 47284235075655) (lf 1062960576022282310) (lf 47284235075655) (lf 47284235075655)) (lf 1144046262788374734) (lf 9371873833230728282170)) (node (node (lf 8191075032088930599054) (lf 135255768875116) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 14027432081) (lf 113643749955258445950812216) (lf 17248878696)) (node (node (lf 7583703087) (lf 909818394260586518) (lf 7583703087) (lf 7583703087)) (lf 16711885013) (lf 3473693) (lf 1157559257941311558)) (node (node (lf 16711622839) (lf 945864778902454308) (lf 16711622839) (lf 16711622839)) (lf 1777873) (lf 9371729710346070769708) (lf 134150754304008))) (node (node (node (lf 1482905) (lf 16509747236) (lf 1482905) (lf 1482905)) (node (lf 128107668906183) (lf 1099005865984163944) (lf 128107668906183) (lf 128107668906183)) (lf 16443662515) (lf 8855419052257054507084)) (node (node (lf 1368103) (lf 97866870800434) (lf 1368103) (lf 1368103)) (lf 5973385299) (lf 68177976049722) (lf 141303217242222)) (node (node (lf 3892756531) (lf 1107996569074843670) (lf 3892756531) (lf 3892756531)) (lf 138003407855771) (lf 3514795) (lf 1157554862176436328)) (node (node (lf 1126004373065261234) (lf 7305712385186817523750) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 66527500509225) (lf 9298113870836938735660) (lf 1071954575231434760))) (node (node (node (lf 100066162573463) (lf 129754318340146) (lf 100066162573463) (lf 100066162573463)) (node (lf 1495254456089575501) (lf 9224480049914646020200) (lf 1495254456089575501) (lf 1495254456089575501)) (lf 139104664576213) (lf 9298239994716249522262)) (node (node (lf 128104984289447) (lf 1044932979615137842) (lf 128104984289447) (lf 128104984289447)) (lf 65426781003799) (lf 139105067180221) (lf 141304022646906)) (node (node (lf 134702859460787) (lf 97866870046756) (lf 134702859460787) (lf 134702859460787)) (lf 14832804045) (lf 9372026936926361485336) (lf 1261576)) (node (node (lf 17114325179) (lf 8781695105466144456742) (lf 17114325179) (lf 17114325179)) (lf 16040960235) (lf 9298077843139431333934) (lf 10067492886))) (node (node (node (lf 119859250970779) (lf 15973564526) (lf 119859250970779) (lf 119859250970779)) (lf 122609439694991) (lf 69277286588470) (lf 141303082745864)) (node (node (lf 15839133869) (lf 1126030758256787566) (lf 15839133869) (lf 15839133869)) (lf 9076798002144061571270) (lf 9445881518900173848766) (lf 1157540564095877158)) (node (node (lf 135801968418983) (lf 1062958374046236742) (lf 135801968418983) (lf 135801968418983)) (lf 17114587351) (lf 9371846801737359360040) (lf 127552879132680)) (node (node (lf 1548465) (lf 1098989371699134514) (lf 1548465) (lf 1548465)) (lf 139104396091621) (lf 9298239976024551850036) (lf 91269531746326)))) (node (node (node (node (lf 39585103085577) (lf 16375824500) (lf 39585103085577) (lf 39585103085577)) (node (lf 118211393167559) (lf 8560235114981610897478) (lf 118211393167559) (lf 118211393167559)) (lf 1144045712696787118) (lf 9150566947541339553850)) (node (node (lf 270367) (lf 135256305746036) (lf 270367) (lf 270367)) (lf 1728595) (lf 136905775554777) (lf 17248927854)) (node (node (lf 11879702701) (lf 9076545764274534137878) (lf 11879702701) (lf 11879702701)) (lf 1794139) (lf 3522847) (lf 141302815080552)) (node (node (lf 16711622825) (lf 1098987168514752548) (lf 16711622825) (lf 16711622825)) (lf 1925349) (lf 9297969755648862617644) (lf 127550328438792))) (node (node (node (lf 1745053) (lf 13557350438) (lf 1745053) (lf 1745053)) (node (lf 127557846040777) (lf 1108015264262176876) (lf 127557846040777) (lf 127557846040777)) (lf 16846315731) (lf 9372081008709192351820)) (node (node (lf 3624206375) (lf 97866064740388) (lf 3624206375) (lf 3624206375)) (lf 134704738771155) (lf 139105067032763) (lf 1157540563022135318)) (node (node (lf 133603213631667) (lf 9002956946363166375958) (lf 133603213631667) (lf 133603213631667)) (lf 9224371956933029609626) (lf 3457393) (lf 1157555961956515948)) (node (node (lf 12685107381) (lf 8781451911086266007590) (lf 12685107381) (lf 12685107381)) (lf 65977744687144) (lf 9371909854331165917228) (lf 1062958370958917640))) (node (node (node (lf 1253401) (lf 137450899849266) (lf 1253401) (lf 1253401)) (node (lf 120960239378634) (lf 9224471046013926146158) (lf 120960239378634) (lf 120960239378634)) (lf 9298276040563618513108) (lf 9298239996915272777818)) (node (node (lf 127555698237606) (lf 111063963123782) (lf 127555698237606) (lf 127555698237606)) (lf 119311441748119) (lf 9445872510601273245884) (lf 17248632868)) (node (node (lf 1499191) (lf 801732003472228390) (lf 1499191) (lf 1499191)) (lf 14832738461) (lf 9297996769550045495326) (lf 13288128520)) (node (node (lf 12819226783) (lf 9076870032243798425638) (lf 12819226783) (lf 12819226783)) (lf 16040943819) (lf 9298113871936450363438) (lf 11946541106))) (node (node (node (lf 12684861595) (lf 127557442535506) (lf 12684861595) (lf 12684861595)) (lf 131405532684431) (lf 136905775308983) (lf 1319066)) (node (node (lf 7449468967) (lf 1044919786012475414) (lf 7449468967) (lf 7449468967)) (lf 9076798002144061472918) (lf 2105597) (lf 1157533967831318578)) (node (node (lf 135801968320663) (lf 1108019659087462516) (lf 135801968320663) (lf 135801968320663)) (lf 17114587295) (lf 8855401018067335692328) (lf 747680004065902600)) (node (node (lf 1515681) (lf 8707809056576439468082) (lf 1515681) (lf 1515681)) (lf 1957999) (lf 8855337975369133785142) (lf 115458787917846)))) (node (node (node (node (lf 113260302041231) (lf 11945787428) (lf 113260302041231) (lf 113260302041231)) (node (lf 14362984647) (lf 9224416980828165046342) (lf 14362984647) (lf 14362984647)) (lf 111225898279994892218925104) (lf 8855392028460266979400)) (node (node (lf 1319069) (lf 801723206573899798) (lf 1319069) (lf 1319069)) (lf 6040485971) (lf 9445854496202495295672) (lf 17248239758)) (node (node (lf 11879686313) (lf 8781451902290172985366) (lf 11879686313) (lf 11879686313)) (lf 138003542139091) (lf 3473729) (lf 141303754604662)) (node (node (lf 103916399648923) (lf 127556905664548) (lf 103916399648923) (lf 103916399648923)) (lf 15906709733) (lf 9371783753541599313964) (lf 111061814788104))) (node (node (node (lf 1237015) (lf 130853024677926) (lf 1237015) (lf 1237015)) (node (lf 129207314800843) (lf 1126030762283319406) (lf 129207314800843) (lf 129207314800843)) (lf 2007157) (lf 9298239990318203011150)) (node (node (lf 11678318759) (lf 130851414065188) (lf 11678318759) (lf 11678318759)) (lf 16443416787) (lf 9372081034554964132026) (lf 17248239652)) (node (node (lf 133053390700723) (lf 9003074039953478221846) (lf 133053390700723) (lf 133053390700723)) (lf 6241869909) (lf 3391869) (lf 1157559260625666158)) (node (node (lf 12685058205) (lf 7748524314949199642662) (lf 12685058205) (lf 12685058205)) (lf 128108474212521) (lf 9150666019036560490540) (lf 127556905664520))) (node (node (node (lf 14563877015) (lf 129755660517446) (lf 14563877015) (lf 14563877015)) (lf 114912858300615) (lf 9298262528114529304756) (lf 9298276037806919712880)) (node (node (lf 385069) (lf 134153975742580) (lf 385069) (lf 385069)) (lf 122609976631495) (lf 69827243663455) (lf 141303216980004)) (node (node (lf 65424633159703) (lf 1107976778133979174) (lf 65424633159703) (lf 65424633159703)) (lf 8523604059) (lf 8855256902879259574312) (lf 15838576648)) (node (node (lf 466993) (lf 9224480013630762303526) (lf 466993) (lf 466993)) (lf 68727060930637) (lf 9298239972726016966702) (lf 15570419816))) (node (node (node (lf 1302559) (lf 135254024044626) (lf 1302559) (lf 1302559)) (lf 5436448785) (lf 1144050661371822262) (lf 13288874054)) (node (node (lf 105015105872015) (lf 1107970180795777046) (lf 105015105872015) (lf 105015105872015)) (lf 5973401625) (lf 3449251) (lf 1157555958064201778)) (node (node (lf 9076653869361651826838) (lf 945847186716147748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 106390194915959185433296928) (lf 9298239969427482083368) (lf 1071939182068416520)) (node (node (lf 2105505) (lf 9003074055346641010738) (lf 2105505) (lf 2105505)) (lf 69826438094895) (lf 9371900852629469298742) (lf 134150485868566)))) (node (node (node (node (lf 114361021759633) (lf 15570108452) (lf 114361021759633) (lf 114361021759633)) (node (lf 57729259986953) (lf 1062964974337228882) (lf 57729259986953) (lf 57729259986953)) (lf 9445818463007429755056) (lf 9372026963314640552008)) (node (node (lf 28590255439909) (lf 1098960781980893206) (lf 28590255439909) (lf 28590255439909)) (lf 133055269994707) (lf 68727731871803) (lf 17248632974)) (node (node (lf 1466419) (lf 9002902903167637831702) (lf 1466419) (lf 1466419)) (lf 138003676356819) (lf 3473749) (lf 1157555960211685458)) (node (node (lf 138001528610995) (lf 1071984262045827108) (lf 138001528610995) (lf 138001528610995)) (lf 1908841) (lf 8855364991469339918380) (lf 1107976775717404680))) (node (node (node (lf 100615985504407) (lf 108863597101106) (lf 100615985504407) (lf 100615985504407)) (node (lf 128657491853515) (lf 9224416987425234813010) (lf 128657491853515) (lf 128657491853515)) (lf 68727329169461) (lf 9150666041026793046100)) (node (node (lf 22542605918217) (lf 111061815640102) (lf 22542605918217) (lf 22542605918217)) (lf 1761367) (lf 68727732084845) (lf 141303083122796)) (node (node (lf 11363716799950966136882) (lf 9076870023447705403414) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 14832853205) (lf 9372026932528314974224) (lf 1157562559563251828)) (node (node (lf 4228309023) (lf 1071967773129556006) (lf 4228309023) (lf 4228309023)) (lf 1117024664621449384) (lf 9372080991117006307372) (lf 1062964968028782600))) (node (node (node (lf 120409073901723) (lf 137452242026566) (lf 120409073901723) (lf 120409073901723)) (lf 131405666967695) (lf 69827109511223) (lf 2105352)) (node (node (lf 1417261) (lf 1108013061212389480) (lf 1417261) (lf 1417261)) (lf 135804653068487) (lf 9445881521099734106334) (lf 141304022384676)) (node (node (lf 101717107859607) (lf 1098976175948988466) (lf 101717107859607) (lf 101717107859607)) (lf 14967070927) (lf 9297996775047603634216) (lf 16778215432)) (node (node (lf 1564849) (lf 945866984368259122) (lf 1564849) (lf 1564849)) (lf 68177238007884) (lf 9150422829054728552500) (lf 16509943926))) (node (node (node (lf 105014032031887) (lf 134155988795496) (lf 105014032031887) (lf 105014032031887)) (lf 16174948559) (lf 2039929) (lf 14093533217)) (node (node (lf 1071961176731410598) (lf 1044917583901655062) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 14564384969) (lf 3383707) (lf 1157540566243360838)) (node (node (lf 8120639513) (lf 111062620192804) (lf 8120639513) (lf 8120639513)) (lf 2105567) (lf 9372080988917983051816) (lf 10335059976)) (node (node (lf 688200) (lf 9076897060438632464434) (lf 688200) (lf 688200)) (lf 132507192090831) (lf 9372062982216054931510) (lf 11141333030))))) (node (node (node (node (node (lf 40133852274697) (lf 15570518120) (lf 40133852274697) (lf 40133852274697)) (node (lf 5235081287) (lf 1071967775277039686) (lf 5235081287) (lf 5235081287)) (lf 1144046262788374702) (lf 9371900854828492554298)) (node (node (lf 8191210140627843104918) (lf 137454792163436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16174948553) (lf 113643749955258445145505848) (lf 15838576673)) (node (node (lf 3288702993) (lf 8560036930209727168534) (lf 3288702993) (lf 3288702993)) (lf 16711885001) (lf 3490077) (lf 1157560357452955718)) (node (node (lf 12416622761) (lf 1044943972181000228) (lf 12416622761) (lf 12416622761)) (lf 2105561) (lf 7822230229749414133804) (lf 91262015537160))) (node (node (node (lf 1745049) (lf 16778215460) (lf 1745049) (lf 1745049)) (node (lf 1044953874766045382) (lf 1108013065238921320) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 16846348531) (lf 9298140910026889052236)) (node (node (lf 30239724216359) (lf 115459056844882) (lf 30239724216359) (lf 30239724216359)) (lf 6241820755) (lf 69277487677498) (lf 141303619895412)) (node (node (lf 102816619602099) (lf 1126010967584358422) (lf 102816619602099) (lf 102816619602099)) (lf 138003407790235) (lf 3539297) (lf 1157559260223012968)) (node (node (lf 1126004373065261210) (lf 909824992404193318) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 65978214719560) (lf 8043744281021662281772) (lf 1107983372787269640))) (node (node (node (lf 117658348617879) (lf 130853829984306) (lf 117658348617879) (lf 117658348617879)) (node (lf 130306155323595) (lf 9076897092324469669996) (lf 130306155323595) (lf 130306155323595)) (lf 136905641205973) (lf 9372026971011221946454)) (node (node (lf 128105521160359) (lf 1062947378124652594) (lf 128105521160359) (lf 128105521160359)) (lf 65426780905495) (lf 9445872513900345131196) (lf 141298384551972)) (node (node (lf 16443154611) (lf 108861986488356) (lf 16443154611) (lf 16443154611)) (lf 16980353237) (lf 9150341751067296202780) (lf 294920)) (node (node (lf 12819292335) (lf 9224416963235979001894) (lf 12819292335) (lf 12819292335)) (lf 16846266603) (lf 9150512897748741242926) (lf 1261710))) (node (node (node (lf 1286173) (lf 16376217716) (lf 1286173) (lf 1286173)) (lf 131405532717199) (lf 65978684325942) (lf 1319054)) (node (node (lf 15839232173) (lf 1108019658282156148) (lf 15839232173) (lf 15839232173)) (lf 8191327264458147414166) (lf 2105473) (lf 1157552658723962918)) (node (node (lf 135801968418967) (lf 1126008768829538374) (lf 135801968418967) (lf 135801968418967)) (lf 14967038111) (lf 9150503887250951602216) (lf 135249460641800)) (node (node (lf 1548449) (lf 1107996570953891890) (lf 1548449) (lf 1548449)) (lf 9298240007368016167084) (lf 9372026952319524274228) (lf 97866601611286)))) (node (node (node (node (lf 39585103151113) (lf 16510042230) (lf 39585103151113) (lf 39585103151113)) (node (lf 117661570236615) (lf 9002956972751445442630) (lf 117661570236615) (lf 117661570236615)) (lf 1974385) (lf 9298239979323086733370)) (node (node (lf 270365) (lf 137455329034356) (lf 270365) (lf 270365)) (lf 50033618231379) (lf 9445854497302812360920) (lf 17248977012)) (node (node (lf 11879702697) (lf 9224119716864478986262) (lf 11879702697) (lf 11879702697)) (lf 1558297154291458130) (lf 3391797) (lf 141303083516012)) (node (node (lf 16711622809) (lf 1107994367903711268) (lf 16711622809) (lf 16711622809)) (lf 1990885) (lf 7600896322462261133356) (lf 137447141048328))) (node (node (node (lf 14295670941) (lf 115459861659686) (lf 14295670941) (lf 14295670941)) (node (lf 120410416455883) (lf 1126029662771691628) (lf 120410416455883) (lf 120410416455883)) (lf 16846315699) (lf 9298140911126400680014)) (node (node (lf 3624255527) (lf 13557153828) (lf 3624255527) (lf 3624255527)) (lf 14564368595) (lf 9372081034555501134042) (lf 1157552657650221078)) (node (node (lf 102266796671155) (lf 8781695096670051434518) (lf 102266796671155) (lf 102266796671155)) (lf 9224362949183415074970) (lf 3482023) (lf 1157559260491448428)) (node (node (lf 12685107357) (lf 9002812839971183280166) (lf 12685107357) (lf 12685107357)) (lf 132506789388489) (lf 8855419034664868462636) (lf 1098987168514752520))) (node (node (node (lf 48929945346057) (lf 13557612614) (lf 48929945346057) (lf 48929945346057)) (node (lf 129757137731789) (lf 9224480053213180903534) (lf 129757137731789) (lf 129757137731789)) (lf 9298276040563618513076) (lf 9372026973210245202010)) (node (node (lf 1044936280432255142) (lf 127556905975912) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 135804250415303) (lf 2089087) (lf 141301337702436)) (node (node (lf 30239992635415) (lf 111061815738406) (lf 30239992635415) (lf 30239992635415)) (lf 16980353181) (lf 9298239963929923944478) (lf 1654792)) (node (node (lf 17114325167) (lf 9224443984833743274022) (lf 17114325167) (lf 17114325167)) (lf 16846250187) (lf 9371900848231422787630) (lf 13288718406))) (node (node (node (lf 14832345243) (lf 129756465823826) (lf 14832345243) (lf 14832345243)) (lf 8781650092566125297862) (lf 135805995245751) (lf 2105498)) (node (node (lf 97318524477583) (lf 1062934184521990166) (lf 97318524477583) (lf 97318524477583)) (lf 9076798001593970114710) (lf 2105593) (lf 1157540564901183538)) (node (node (lf 7010591510958326464662) (lf 801731996492808228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 778329) (lf 9150548923247225389096) (lf 801723200399654920)) (node (node (lf 2105529) (lf 8707908135768241799218) (lf 2105529) (lf 2105529)) (lf 69826572574799) (lf 9150485880549023481910) (lf 127553416003606)))) (node (node (node (node (lf 113261375783055) (lf 13288128548) (lf 113261375783055) (lf 113261375783055)) (node (lf 1646665) (lf 9003074066341757288518) (lf 1646665) (lf 1646665)) (lf 132507192107241) (lf 8855401035659521736776)) (node (node (lf 1319065) (lf 111060741898262) (lf 1319065) (lf 1319065)) (lf 6040502355) (lf 2056315) (lf 17248141348)) (node (node (lf 11879653521) (lf 9002812831175090257942) (lf 11879653521) (lf 11879653521)) (lf 121510733439131) (lf 3391821) (lf 141304023040122)) (node (node (lf 138001394393267) (lf 134153975529508) (lf 138001394393267) (lf 138001394393267)) (lf 16443580645) (lf 7896125292435443646508) (lf 945847186716147720))) (node (node (node (lf 47832447000599) (lf 134151559610406) (lf 47832447000599) (lf 47832447000599)) (node (lf 1053962173398221003) (lf 1108019662308687988) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 68727597867093) (lf 9372026966613175435342)) (node (node (lf 12215189671) (lf 134149948997668) (lf 12215189671) (lf 12215189671)) (lf 16443449557) (lf 9298289549712696230074) (lf 141299190808626)) (node (node (lf 1482805) (lf 9076861016248450646038) (lf 1482805) (lf 1482805)) (lf 6241869901) (lf 3416479) (lf 1157560360137310318)) (node (node (lf 16980091061) (lf 9002902911963730853926) (lf 16980091061) (lf 16980091061)) (lf 132506789159081) (lf 9298239971626505338924) (lf 134153975529480))) (node (node (node (lf 972878685320454294) (lf 130855172161606) (lf 972878685320454294) (lf 972878685320454294)) (lf 114912858300559) (lf 9298276040562678857908) (lf 9372063014101892137072)) (node (node (lf 483373) (lf 135253487370358) (lf 483373) (lf 483373)) (lf 135804116164807) (lf 69827243663423) (lf 141303619682340)) (node (node (lf 93696104730989123407757334) (lf 1125991176643493926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6376087583) (lf 9150404808059149271080) (lf 15972810760)) (node (node (lf 96718788214909369626001440) (lf 909835988325941298) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 68727060930605) (lf 9298276001523035996206) (lf 15838855276))) (node (node (node (lf 1288081172622204950) (lf 137453047332946) (lf 1288081172622204950) (lf 1288081172622204950)) (lf 7583965201) (lf 1117028513516011702) (lf 17248600134)) (node (node (lf 131404458746023) (lf 1125984579305291798) (lf 131404458746023) (lf 131404458746023)) (lf 8120901717) (lf 3482023) (lf 1157559256599134258)) (node (node (lf 8120639543) (lf 1044926379994693668) (lf 8120639543) (lf 8120639543)) (lf 1827037) (lf 9372026945722454507560) (lf 1098960780235292680)) (node (node (lf 9445588753034933305504) (lf 9076861031641613434930) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 69276749652046) (lf 9150666024534118629430) (lf 135249997512726)))) (node (node (node (node (lf 1286297) (lf 15838576676) (lf 1286297) (lf 1286297)) (node (lf 7047094345) (lf 1098993771356258386) (lf 7047094345) (lf 7047094345)) (lf 16577896691) (lf 9298276015816687157320)) (node (node (lf 2953117733) (lf 1107967981235650582) (lf 2953117733) (lf 2953117733)) (lf 133055538430163) (lf 69827243499579) (lf 141301338194002)) (node (node (lf 32439284441139) (lf 945866982489210902) (lf 32439284441139) (lf 32439284441139)) (lf 122610245001371) (lf 3359067) (lf 1157559258746617938)) (node (node (lf 138001528610971) (lf 1108016358136594468) (lf 138001528610971) (lf 138001528610971)) (lf 66528037642313) (lf 9298086849239174463532) (lf 111062620192776))) (node (node (node (lf 118208171548823) (lf 13557448754) (lf 118208171548823) (lf 118208171548823)) (node (lf 128657491869899) (lf 9224435001823744327762) (lf 128657491869899) (lf 128657491869899)) (lf 68177774944340) (lf 9298239993616737894484)) (node (node (lf 57727112241189) (lf 891810592284262450) (lf 57727112241189) (lf 57727112241189)) (lf 52232641470487) (lf 114852675792886373586534460) (lf 141303217340526)) (node (node (lf 12416622771) (lf 9076897045045469675542) (lf 12416622771) (lf 12416622771)) (lf 14832853197) (lf 9372080975723843518480) (lf 1157562559697469558)) (node (node (lf 12819325111) (lf 1107996570148585510) (lf 12819325111) (lf 12819325111)) (lf 1080992018976014504) (lf 7822230230848925761582) (lf 1126015363751493640))) (node (node (node (lf 102265185861787) (lf 14094516306) (lf 102265185861787) (lf 102265185861787)) (lf 122609439695047) (lf 66528440148023) (lf 141299189956616)) (node (node (lf 7315234853) (lf 1108015260235645036) (lf 7315234853) (lf 7315234853)) (lf 122609976533143) (lf 9445881521099734106302) (lf 1157522971909570598)) (node (node (lf 135802102669479) (lf 1107983375203745842) (lf 135802102669479) (lf 135802102669479)) (lf 17114587355) (lf 9371783751342576058408) (lf 9529753608)) (node (node (lf 1564833) (lf 1044946176170590258) (lf 1564833) (lf 1564833)) (lf 68177238007852) (lf 9371783757939645825076) (lf 16778379386))) (node (node (node (lf 122606218076303) (lf 135255500439656) (lf 122606218076303) (lf 122606218076303)) (lf 14027448465) (lf 66528440393833) (lf 14094180434)) (node (node (lf 1071953480082833550) (lf 1071939182068531222) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 16711885015) (lf 3408153) (lf 1157552660871446598)) (node (node (lf 12416639157) (lf 1044932977064558628) (lf 12416639157) (lf 12416639157)) (lf 1810649) (lf 7600842279266732589100) (lf 91269800181768)) (node (node (lf 688204) (lf 9224471013028577312818) (lf 688204) (lf 688204)) (lf 132507192090799) (lf 9372080996614564446262) (lf 11946639410))))) (node (node (node (node (node (lf 40134926016521) (lf 15838953580) (lf 40134926016521) (lf 40134926016521)) (node (lf 5771952199) (lf 1107996572296069190) (lf 5771952199) (lf 5771952199)) (lf 1080995317913600174) (lf 9298122885732774887482)) (node (node (lf 8191210140627843104910) (lf 134156391448686) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14027399313) (lf 113643749955257345633878072) (lf 15838748780)) (node (node (lf 3288670225) (lf 8781397859094644441110) (lf 3288670225) (lf 3288670225)) (lf 14564270233) (lf 3408159) (lf 1157562556476244038)) (node (node (lf 16711622837) (lf 1062958370958917668) (lf 16711622837) (lf 16711622837)) (lf 2105553) (lf 8855247897879028072492) (lf 108856349065224))) (node (node (node (lf 14295670937) (lf 97867675353126) (lf 14295670937) (lf 14295670937)) (node (lf 118761216090310) (lf 1126027463748436072) (lf 118761216090310) (lf 118761216090310)) (lf 16577880275) (lf 9298239989218691383372)) (node (node (lf 29689901285415) (lf 134150754517108) (lf 29689901285415) (lf 29689901285415)) (lf 7852433491) (lf 140204713140411) (lf 141303754113142)) (node (node (lf 133602945179827) (lf 8560235088593331830806) (lf 133602945179827) (lf 133602945179827)) (lf 9224371956933029675210) (lf 3408241) (lf 1157560359734657128)) (node (node (lf 4094074925) (lf 8560090982201348735014) (lf 4094074925) (lf 4094074925)) (lf 65978214719528) (lf 8855401020266358947884) (lf 111063962533896))) (node (node (node (lf 117659959230615) (lf 134152364916786) (lf 117659959230615) (lf 117659959230615)) (node (lf 130306960629963) (lf 9224471044914414518380) (lf 130306960629963) (lf 130306960629963)) (lf 136905641205941) (lf 9298276023513268551766)) (node (node (lf 101166882300070) (lf 1098976175143682098) (lf 101166882300070) (lf 101166882300070)) (lf 119311441748167) (lf 9445872513900345000124) (lf 141299189956644)) (node (node (lf 16443220149) (lf 135250265948196) (lf 16443220149) (lf 16443220149)) (lf 14832803997) (lf 9371765730346996776988) (lf 11140382728)) (node (node (lf 12819292319) (lf 9076861025044543668262) (lf 12819292319) (lf 12819292319)) (lf 15906726091) (lf 9298086850338686091310) (lf 1163300))) (node (node (node (lf 1279072875734892573) (lf 16510435446) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 131406606491847) (lf 69277219209270) (lf 2105486)) (node (node (lf 129754989985965) (lf 84672461963286) (lf 129754989985965) (lf 129754989985965)) (lf 9076798002144061571222) (lf 1056881) (lf 1157554857747251238)) (node (node (lf 105015642742935) (lf 1099008061786194028) (lf 105015642742935) (lf 105015642742935)) (lf 17114587343) (lf 8855392010868080934952) (lf 84672461848584)) (node (node (lf 2105533) (lf 1126010969463406642) (lf 2105533) (lf 2105533)) (lf 9298240007368015970476) (lf 9297996782744185028662) (lf 108861718052886)))) (node (node (node (node (lf 113811198828687) (lf 16778477690) (lf 113811198828687) (lf 113811198828687)) (node (lf 13826064583) (lf 9076743949046417866822) (lf 13826064583) (lf 13826064583)) (lf 62129856946281) (lf 9298276008120105762874)) (node (node (lf 270361) (lf 137455463252086) (lf 270361) (lf 270361)) (lf 49483795300435) (lf 9445854497302812229816) (lf 17248993398)) (node (node (lf 11879702673) (lf 909824991330451478) (lf 11879702673) (lf 11879702673)) (lf 1558312547454246994) (lf 3506487) (lf 141303217733742)) (node (node (lf 1531963) (lf 1126008766681628708) (lf 1531963) (lf 1531963)) (lf 1990891) (lf 8855274919476792344620) (lf 801731996492808200))) (node (node (node (lf 1745077) (lf 127554489745446) (lf 1745077) (lf 1745077)) (node (lf 129206509478091) (lf 1099009164519047278) (lf 129206509478091) (lf 129206509478091)) (lf 16309182643) (lf 9371927887421373104206)) (node (node (lf 100617059377319) (lf 127552879132708) (lf 100617059377319) (lf 100617059377319)) (lf 134705007206611) (lf 9372081034555501134010) (lf 1157554856673509398)) (node (node (lf 133053122248883) (lf 9076843001849941131286) (lf 133053122248883) (lf 133053122248883)) (lf 9224371956382669815962) (lf 3408249) (lf 1157560360003092588)) (node (node (lf 16980091067) (lf 9076599816266155704358) (lf 16980091067) (lf 16980091067)) (lf 132506789388457) (lf 9298140892434703007788) (lf 1107994367903711240))) (node (node (node (lf 10330573028833030774806) (lf 115462009143366) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1695823) (lf 9224480056511715786868) (lf 1695823) (lf 1695823)) (lf 9298276040563618382004) (lf 9298276025712291807322)) (node (node (lf 127555698294953) (lf 129755929231468) (lf 127555698294953) (lf 127555698294953)) (lf 119311441649815) (lf 69827243729007) (lf 141302814277668)) (node (node (lf 65424633258023) (lf 1044926383350677542) (lf 65424633258023) (lf 65424633258023)) (lf 6376087639) (lf 9372026940224896368670) (lf 14093533192)) (node (node (lf 17114325151) (lf 9076897053841562697766) (lf 17114325151) (lf 17114325151)) (lf 1126030764565946570) (lf 9298140893534214635566) (lf 1654926))) (node (node (node (lf 14832607389) (lf 130855977467986) (lf 14832607389) (lf 14832607389)) (lf 8781650092566125297806) (lf 140204310192311) (lf 2105380)) (node (node (lf 131403519221927) (lf 1071941383776747542) (lf 131403519221927) (lf 131403519221927)) (lf 5973401685) (lf 2105585) (lf 1157552659529269298)) (node (node (lf 9076653869361651925158) (lf 891803990382395428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 761945) (lf 9298140890235679752232) (lf 111060740915208)) (node (node (lf 1450145) (lf 8781695112063214223410) (lf 1450145) (lf 1450145)) (lf 69826572574767) (lf 9371846809433940754486) (lf 129752439291926)))) (node (node (node (node (lf 927837191354318991) (lf 1654820) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 7047028807) (lf 9224471024023693590598) (lf 7047028807) (lf 7047028807)) (lf 132507192107185) (lf 9150548940839411433544)) (node (node (lf 1319057) (lf 1062931984961863702) (lf 1319057) (lf 1319057)) (lf 120410953392339) (lf 69827377979483) (lf 141298385403942)) (node (node (lf 16174686377) (lf 909835986446893078) (lf 16174686377) (lf 16174686377)) (lf 121510733373595) (lf 3457357) (lf 1157552661676752978)) (node (node (lf 138001394393243) (lf 135253487173668) (lf 138001394393243) (lf 138001394393243)) (lf 16443613413) (lf 8043699245025388494892) (lf 1044926379994693640))) (node (node (node (lf 47281013456919) (lf 135251071254566) (lf 47281013456919) (lf 47281013456919)) (node (lf 119860593524939) (lf 1126034060818202740) (lf 119860593524939) (lf 119860593524939)) (lf 68727597867061) (lf 9372062995410194464846)) (node (node (lf 12215238823) (lf 135249460641828) (lf 12215238823) (lf 12215238823)) (lf 16443482325) (lf 9372076526007534436538) (lf 141300532985926)) (node (node (lf 31339638579237) (lf 9224434968838395494422) (lf 31339638579237) (lf 31339638579237)) (lf 6241820749) (lf 3506557) (lf 1157562559160598638)) (node (node (lf 16980091037) (lf 9224263840848648126502) (lf 16980091037) (lf 16980091037)) (lf 136904835670185) (lf 9372026947921477763116) (lf 135253487173640))) (node (node (node (lf 120407194837147) (lf 134153707094086) (lf 120407194837147) (lf 120407194837147)) (lf 131405666967751) (lf 2023543) (lf 9372081028500401651824)) (node (node (lf 483375) (lf 137452510625914) (lf 483375) (lf 483375)) (lf 118211661586583) (lf 140204578889967) (lf 141303753916452)) (node (node (lf 101717107957927) (lf 891810593089568818) (lf 101717107957927) (lf 101717107957927)) (lf 6376054815) (lf 9371765736944066543656) (lf 16375513096)) (node (node (lf 1564861) (lf 8781541989675883348018) (lf 1564861) (lf 1564861)) (lf 62129722466349) (lf 9372062977818008420398) (lf 15973073006))) (node (node (node (lf 10551960982613844549654) (lf 129757942218856) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 14027448525) (lf 1144050661371592886) (lf 1654945)) (node (node (lf 131403384938639) (lf 747680004066017302) (lf 131403384938639) (lf 131403384938639)) (lf 8120901657) (lf 3514795) (lf 1157560356110778418)) (node (node (lf 3825639449) (lf 1107976775717404708) (lf 3825639449) (lf 3825639449)) (lf 1827033) (lf 9298275998224501112872) (lf 1107967979624251400)) (node (node (lf 5637767240) (lf 9003083062545895768114) (lf 5637767240) (lf 5637767240)) (lf 61580100878382) (lf 9298239977124063477814) (lf 137449020801046)))) (node (node (node (node (lf 12147990681) (lf 15972810788) (lf 12147990681) (lf 12147990681)) (node (lf 7047028745) (lf 1108000970611015762) (lf 7047028745) (lf 7047028745)) (lf 16846332147) (lf 9372062992111659581512)) (node (node (lf 3489988645) (lf 1125982379745165334) (lf 3489988645) (lf 3489988645)) (lf 133055538446547) (lf 69277555056730) (lf 141302814589032)) (node (node (lf 3624304691) (lf 1071967772055814166) (lf 3624304691) (lf 3624304691)) (lf 138003407855819) (lf 3408225) (lf 1157560358258262098)) (node (node (lf 138001260109979) (lf 1126030756914511908) (lf 138001260109979) (lf 138001260109979)) (lf 66528037642281) (lf 9371873825534146887724) (lf 945853783786012680))) (node (node (node (lf 118209782161559) (lf 115460666966066) (lf 118209782161559) (lf 118209782161559)) (node (lf 1679437) (lf 9224435013918372233320) (lf 1679437) (lf 1679437)) (lf 65978550091828) (lf 9372026969911710318676)) (node (node (lf 57727112241161) (lf 111062620946482) (lf 57727112241161) (lf 57727112241161)) (lf 65426781003847) (lf 139105067245805) (lf 141303619993716)) (node (node (lf 134702591025331) (lf 9224470997635414523926) (lf 134702591025331) (lf 134702591025331)) (lf 16980353243) (lf 9371765728147973521432) (lf 1163272)) (node (node (lf 12819325103) (lf 1126010968658100262) (lf 12819325103) (lf 12819325103)) (lf 1117020815994978472) (lf 8043618181331607306286) (lf 1099005860212703240))) (node (node (node (lf 119857371906203) (lf 15570911336) (lf 119857371906203) (lf 119857371906203)) (lf 131405532717255) (lf 69826975031351) (lf 17248632840)) (node (node (lf 12617908397) (lf 1126029658745159788) (lf 12617908397) (lf 12617908397)) (lf 135804653068439) (lf 9445881521099733975230) (lf 1157533967026012198)) (node (node (lf 105015642841255) (lf 945864783734390854) (lf 105015642841255) (lf 105015642841255)) (lf 14967070879) (lf 7896107275837910876200) (lf 97866064740360)) (node (node (lf 2105535) (lf 1062960574680105010) (lf 2105535) (lf 2105535)) (lf 61579966644268) (lf 9298077846437966217268) (lf 10335993878))) (node (node (node (lf 105014031999119) (lf 137454523727976) (lf 105014031999119) (lf 105014031999119)) (lf 14027432137) (lf 66528440393817) (lf 14093918290)) (node (node (lf 1071961176731410574) (lf 1125982378402283542) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 14564384921) (lf 3375389) (lf 1157554859894734918)) (node (node (lf 12416639145) (lf 1098976173398310948) (lf 12416639145) (lf 12416639145)) (lf 1810641) (lf 8855220876281263800364) (lf 108861986488328)) (node (node (lf 1630279) (lf 945866985710436422) (lf 1630279) (lf 1630279)) (lf 132507191861423) (lf 8043708259921224646714) (lf 13288816710))))) (node (node (node (node (node (lf 40134926082057) (lf 15973171310) (lf 40134926082057) (lf 40134926082057)) (node (lf 5772001351) (lf 1126010970805583942) (lf 5772001351) (lf 5772001351)) (lf 1144046262788145326) (lf 8855419042361449857082)) (node (node (lf 8191210140627843072142) (lf 135255903092846) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 16174948497) (lf 136905775554793) (lf 17248911468)) (node (node (lf 7583703057) (lf 9002758787979561713686) (lf 7583703057) (lf 7583703057)) (lf 16711884953) (lf 3490079) (lf 141301338685522)) (node (node (lf 12416524441) (lf 1071965570347876388) (lf 12416524441) (lf 12416524441)) (lf 9445732885817342951584) (lf 9150395803058917769260) (lf 13556285448))) (node (node (node (lf 1482909) (lf 108862791794726) (lf 1482909) (lf 1482909)) (node (lf 1044953874766045382) (lf 1099008065007419500) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 16577880243) (lf 9372026965513663807564)) (node (node (lf 3087335463) (lf 135250266144886) (lf 3087335463) (lf 3087335463)) (lf 12544308438262711230546) (lf 139105067163867) (lf 141304022548602)) (node (node (lf 133603213615283) (lf 8707809041183276679190) (lf 133603213615283) (lf 133603213615283)) (lf 9224371956933029675162) (lf 3441009) (lf 1157562558757945448)) (node (node (lf 8389107741) (lf 8707664934791293583398) (lf 8389107741) (lf 8389107741)) (lf 61579698176040) (lf 9298122878036193493036) (lf 1044943972181000200))) (node (node (node (lf 117659959279767) (lf 135251876560946) (lf 117659959279767) (lf 117659959279767)) (node (lf 1062970472298815690) (lf 9224480052113669275756) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 139104664461525) (lf 9372062999808240975958)) (node (node (lf 127555161366694) (lf 1107983374398439474) (lf 127555161366694) (lf 127555161366694)) (lf 135804250415315) (lf 9445872513899808129212) (lf 141300532297764)) (node (node (lf 1098981675520925874) (lf 137449289236516) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 16980353229) (lf 9372026939125384740892) (lf 11945787400)) (node (node (lf 17114325175) (lf 9003083055948826001446) (lf 17114325175) (lf 17114325175)) (lf 16846282987) (lf 9150539919346505515054) (lf 11141234726))) (node (node (node (lf 1279072875734892573) (lf 16778870906) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 122609439662223) (lf 136905775538359) (lf 10805755926)) (node (node (lf 1433647) (lf 747682210605482006) (lf 1433647) (lf 1433647)) (lf 9076770979996205891734) (lf 2105599) (lf 1157560355305472038)) (node (node (lf 135802505322663) (lf 1108015261040951404) (lf 135802505322663) (lf 135802505322663)) (lf 14966972575) (lf 9150539916047970631720) (lf 82465788182536)) (node (node (lf 1515697) (lf 8560235103986494619698) (lf 1515697) (lf 1515697)) (lf 9298240007367613317292) (lf 9371783759039157452854) (lf 13557219350)))) (node (node (node (node (lf 95668115996815) (lf 11140382756) (lf 95668115996815) (lf 95668115996815)) (node (lf 14362935495) (lf 9076843028238220197958) (lf 14362935495) (lf 14362935495)) (lf 111225898279995991998988336) (lf 9372062984415078187066)) (node (node (lf 1319071) (lf 82472901836822) (lf 1319071) (lf 1319071)) (lf 5772050515) (lf 9445854497302006923448) (lf 17249026170)) (node (node (lf 16174686383) (lf 8560090973405255712790) (lf 16174686383) (lf 16174686383)) (lf 121510733439179) (lf 3408193) (lf 141303620386932)) (node (node (lf 8254873651) (lf 115462277578788) (lf 8254873651) (lf 8254873651)) (lf 16242262244) (lf 9297996777246626889772) (lf 891803990382395400))) (node (node (node (lf 116560313417880) (lf 129753513033766) (lf 116560313417880) (lf 116560313417880)) (node (lf 129207314784459) (lf 1108016363773804654) (lf 129207314784459) (lf 129207314784459)) (lf 9224480056519836713138) (lf 9150666037728258162766)) (node (node (lf 100067236446375) (lf 129751902421028) (lf 100067236446375) (lf 100067236446375)) (lf 14832804051) (lf 9372081034555501002938) (lf 1157560354231730198)) (node (node (lf 133053390684339) (lf 9224416954439885979670) (lf 133053390684339) (lf 133053390684339)) (lf 1810525) (lf 3424633) (lf 1157562559026380908)) (node (node (lf 12685058221) (lf 9224173768856100552742) (lf 12685058221) (lf 12685058221)) (lf 136904835899561) (lf 9371927868729675431980) (lf 1126008766681628680))) (node (node (node (lf 10330573028833030774792) (lf 127556637229126) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 61028331806791) (lf 9150688575524852891828) (lf 9372063002007264231514)) (node (node (lf 3959808045) (lf 130855440859246) (lf 3959808045) (lf 3959808045)) (lf 135804250415255) (lf 69827243728959) (lf 141303082745892)) (node (node (lf 65424633258007) (lf 1071947981114949670) (lf 65424633258007) (lf 65424633258007)) (lf 6376087631) (lf 7379517376979811090472) (lf 15570108424)) (node (node (lf 516153) (lf 9224471006431507546150) (lf 516153) (lf 516153)) (lf 1941613) (lf 9150666020136072118318) (lf 14094024786))) (node (node (node (lf 990895282853224602) (lf 134154512400466) (lf 990895282853224602) (lf 990895282853224602)) (lf 8781650092566125265038) (lf 1144050661371822294) (lf 17248436274)) (node (node (lf 131403519221903) (lf 1098962981541019670) (lf 131403519221903) (lf 131403519221903)) (lf 8120901719) (lf 3416479) (lf 1157554858552557618)) (node (node (lf 9076653869361651925142) (lf 111061814788132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 729169) (lf 9371927866530652176424) (lf 945838390622994440)) (node (node (lf 2105521) (lf 9076843017243103920178) (lf 2105521) (lf 2105521)) (lf 62129856700463) (lf 9371864823832450269238) (lf 130851950936086)))) (node (node (node (node (lf 113261375897743) (lf 14093533220) (lf 113261375897743) (lf 113261375897743)) (node (lf 4899528713) (lf 1044950575827714130) (lf 4899528713) (lf 4899528713)) (lf 9445818464107209818288) (lf 9298239987019668127816)) (node (node (lf 29140078370853) (lf 1071939184216621078) (lf 29140078370853) (lf 29140078370853)) (lf 119861130461395) (lf 69827377979451) (lf 141300532887622)) (node (node (lf 16174686353) (lf 8560181045397803286550) (lf 16174686353) (lf 16174686353)) (lf 122610245066955) (lf 3424597) (lf 1157554860700041298)) (node (node (lf 105015911276699) (lf 137452510461988) (lf 105015911276699) (lf 105015911276699)) (lf 134156258181349) (lf 9371864818334892130348) (lf 1062940778772611080))) (node (node (node (lf 47282624118807) (lf 137450094542886) (lf 47282624118807) (lf 47282624118807)) (node (lf 128656686547147) (lf 1126035160329830518) (lf 128656686547147) (lf 128656686547147)) (lf 66528305913909) (lf 9372081009808703979598)) (node (node (lf 1384489) (lf 137448483930148) (lf 1384489) (lf 1384489)) (lf 1098999269854716114) (lf 2072701) (lf 141302814687336)) (node (node (lf 64324987412517) (lf 9003083047152732979222) (lf 64324987412517) (lf 64324987412517)) (lf 8389369885) (lf 9371765723749927010320) (lf 1157560360539963508)) (node (node (lf 4228309039) (lf 945866983562952742) (lf 4228309039) (lf 4228309039)) (lf 1117024664621449416) (lf 9298276000423524368428) (lf 137452510461960))) (node (node (node (lf 120409073885339) (lf 135253218738246) (lf 120409073885339) (lf 120409073885339)) (lf 114912858267791) (lf 69827109511255) (lf 141302814277665)) (node (node (lf 3892690988) (lf 1062977064938602600) (lf 3892690988) (lf 3892690988)) (lf 135804116164759) (lf 140204578824383) (lf 137449758998564)) (node (node (lf 135802102669491) (lf 1071954578184716338) (lf 135802102669491) (lf 135802102669491)) (lf 14967070935) (lf 8043618178033072422952) (lf 16509747208)) (node (node (lf 1564857) (lf 9002902918560800620594) (lf 1564857) (lf 1564857)) (lf 68726792233005) (lf 9371765743541136310324) (lf 16375726196))) (node (node (node (lf 87421577519247) (lf 130857453863016) (lf 87421577519247) (lf 87421577519247)) (lf 14027448521) (lf 1144050111280234678) (lf 2105546)) (node (node (lf 855780697969049742) (lf 111060741029910) (lf 855780697969049742) (lf 855780697969049742)) (lf 14564384981) (lf 3547567) (lf 141300801781830)) (node (node (lf 8120639541) (lf 891810587452260388) (lf 8120639541) (lf 8120639541)) (lf 1827025) (lf 9372062974519473537064) (lf 1125982378402168840)) (node (node (lf 622664) (lf 9076870038840868192306) (lf 622664) (lf 622664)) (lf 69276682272814) (lf 9372026953419035902006) (lf 1261604)))) (node (node (node (node (lf 14295474329) (lf 16375513124) (lf 14295474329) (lf 14295474329)) (node (lf 128107132035271) (lf 1071984268219891816) (lf 128107132035271) (lf 128107132035271)) (lf 16443662547) (lf 9372081006510169096264)) (node (node (lf 3490021413) (lf 10335928356) (lf 3490021413) (lf 3490021413)) (lf 1744981) (lf 69277555056698) (lf 141303083024492)) (node (node (lf 3892740147) (lf 1098989369820086294) (lf 3892740147) (lf 3892740147)) (lf 120410684874907) (lf 3440993) (lf 1157562557281550418)) (node (node (lf 855787295844221082) (lf 1126035154961088548) (lf 855787295844221082) (lf 855787295844221082)) (lf 62129453998121) (lf 9150539918246993887276) (lf 1044932977064558600))) (node (node (node (lf 118209782210711) (lf 127555295051826) (lf 118209782210711) (lf 118209782210711)) (node (lf 7315529805) (lf 9224444021117626990696) (lf 7315529805) (lf 7315529805)) (lf 68177573347380) (lf 9150666042126304673878)) (node (node (lf 57727112224777) (lf 945853787812806706) (lf 57727112224777) (lf 57727112224777)) (lf 47834326425623) (lf 139105067245757) (lf 141303754211446)) (node (node (lf 12685058227) (lf 91269800181796) (lf 12685058227) (lf 12685058227)) (lf 14832853149) (lf 9298239960631389061144) (lf 10066509832)) (node (node (lf 12819325087) (lf 8707908129171172032550) (lf 12819325087) (lf 12819325087)) (lf 1117024664621220008) (lf 9297996778346138517550) (lf 1108013059601661960))) (node (node (node (lf 119859250954395) (lf 15839346796) (lf 119859250954395) (lf 119859250954395)) (lf 113813078204559) (lf 69277286588502) (lf 141302814277640)) (node (node (lf 129754989985965) (lf 1108016359747272814) (lf 129754989985965) (lf 129754989985965)) (lf 135804116066455) (lf 9445881521099197104318) (lf 141300801519654)) (node (node (lf 100617327796375) (lf 1044943975536721990) (lf 100617327796375) (lf 100617327796375)) (lf 14967038159) (lf 9150485872852442087464) (lf 13557153800)) (node (node (lf 1548473) (lf 1071967773934862386) (lf 1548473) (lf 1548473)) (lf 68177036410924) (lf 9371909858729212428340) (lf 10066624534))) (node (node (node (lf 122606218043535) (lf 134156257230956) (lf 122606218043535) (lf 122606218043535)) (lf 16174948557) (lf 66528440393785) (lf 17248698450)) (node (node (lf 1071961176664227982) (lf 6567788570245471715350) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14564368585) (lf 3391773) (lf 1157555959406379078)) (node (node (lf 12416639129) (lf 111063962533924) (lf 12416639129) (lf 12416639129)) (lf 2105565) (lf 9297942734051098345516) (lf 127553684439048)) (node (node (lf 47834058006599) (lf 1044946177512767558) (lf 47834058006599) (lf 47834058006599)) (lf 140203773255855) (lf 9298086856935755857978) (lf 1654938))))))
set_option maxRecDepth 524288 in
private def p18893 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7401884e909ce13b432a81a700c613ac32984e307060de40f881ef03d607940ee830900e60dac1a78353069a18cc2a68643010e097c17182e9084a115402f8177023217bc5458541019605e41cc848308e214b409184ef0bc6142c21a813882ef13b42738073069a190c00e803107060de41a7863303ba07c41a9854d010e097c171828909d2195419b866b02ee13e428d830d09260c24031805f03ca06820bbc4e909ce13b432a81a7066e022c0bb407389d2139c2768655034e0cdc045838506fe019427e850309f213d428d853506160a240dc824b00e506e627484e709da19540d3833709d6194c271838306fe0f3c25d843108660adc31e417789fa0192082c517054d01ce0f281ef00cf037427684e9089a00ee1b684f30d0d007600e84ef0073139c27684ff09d21954012c1a7066e022c033401d89ce13b404584eb0ca613ec00e854105ea05e4026401d83de07ac0f281dd1516139c27584ed0ca600943218505011600ec0e78173003a00e42a6835500e900ee29684e709da13ac32980250c860bbc282808b09c6175c240845b003a00e42a6835500e5009627384ed02ee178c296850f09d219540d3808b09d6194c271838503e207bc01d803d0a9a00740b981b903a6175c01280190c7a14e41798105090a2aa42b9417789f6139c27684eb0ca617c42a0817705e6008c31e417789ce13ac276865302ee13a432a843509c614b4242839909ce13ac276865303de07ac55280cd0a5117c60bb808b05ea01322f7c4eb09ce058421384708bdb09a420345e78c7a00ac2f140cb870a0e0c0f781eb0196089c00340338c8600cc00e45d789d2139c276865509d6194c21984350c7a00942f14005873e00122dac3c1080114de01e80528a5313b42738529073614da294c4ed09ce14a430c45978782100a2b0c0dd07c5155615c828e8a5f12b439745258d5a1bbc0f581dd02de1cb40a7801c86df1bf438b82bd0e59007e297839309da13ac1dc83b704260dbc00f44f389da13a427384f30a4a19522a2c44b005a112200fc0b7089a1514099801f013a1b3a2a2c4eb09d2041c29ec29f03f1114e27584e908a50f9e377872d03d607741f3452f889a0dbc553852f003f007c1e880e4803f13b427484e70caa007c279452f870a0e0c11484ed09d6139c29787210ca6186429bc3a10ae514c606e836c8a5f0e141c1822909d6139c3908661043a1874294c39d0ac10016002865e8a4f0b8c237452587aa16e2072c4e909ce13b432a81ef03ca03942dc83d50d0d13ce27684e709e5001e27684eb077e139c32985410ae618641d080070cbd13ce1e883d70b6911fe27684eb070a0e0c23ec225076d114e2108a56889b07bc273836f09d218a4276862703ca03942cb83d30d0d104619186b687cf1b940b6814d00390f96279852886df13a4276827306db0f9c1c483e484e707bc0f280dc820f114c1c5844c803b139c00e81070bdd007600e81d1870a0dfc125410789ce13b42fb84e90bf60f4400e8686803f07bc0f280e4803b139c27585f909d217ec2f6801d07160e441ca84710cae1c94391847f086610d423e85f10bae00ac01285450a7a0cdc0d3801f009e13ec27784ff00c9007e27384e90bf613ac2fc801d072217b41ca8723086617c421a85d70706009429e838503de07ac2aa401d8bda0f3c27384eb0bf213b42fb84e90bf6138c1c1837f0bce00741b6836f05e60bd42f8853d056e10c400f8545034e12ec29884ef1542149429b8107082100762f384e909ce13ac2fc85fb07060dfc00e843108660adc2f8401d8bda0f3c27384eb0bf213b42fb84e90bf6138c1c281f103de00742a28337034e2aac25d81d10a6213bc2928a86803b13b42f683cf09ce13ac2fc85f709c60074242852f09e2149c5508537020e09cc208401d82f205dc29e801d0bad2aae0d38337090a12ec29685330a612a861c281f103de0062543c41104e6006429b45e789da13a455083e309ce13ac2fc85fb03d607940ee8aab071e10b42148a870bae10d454f85e6955b0e54555c41f071d2aa61cc8aa783de07ac0664aa5870a2a922f6c4e709d617e427685f7073617b41c28399154b0e0c1144aa38dda063c39345e78342179a550c3c5071213b4274838506fe07bc0f280dd04920f9a2aac229019a17b40038554953f1ce40c786f2953b10ac0ce813095371ca407486e4953301dc02e4a9788e21cb254ac2d504211066276828308312a4e1a08248952313b420c43f5881a0fd2547c3cd071d2a361bd8228833306640ae842b02611b6608881af01b91b5e36b86d903e52a2e0498053070607ca544c423071d2a1e0d78146950b0f0c541c391071d2a0617f827d045129fe1e38a7d88560e3a029c09300a529ee26a847694b30f1c1c74637884e0e3a318c4ed09d2139c31b83ed0c6117062748a590b8129de27684eb14ed29e627684eb076e084c10145f389da13ac1cf83a10be529de1cf83a10c7d29d61e38a7389da139c2004a71857a081a537c2bd052529b621a811e94d710dc1484a6988720a42533c2a50e6d299605d80a894c705340904a5b826e047a52cc4ed09d2296c52c4a618d9202ec3844a5f829202aa52ec4eb09ce0b4c2374a5b89da13a41ea83d70ba129662bf83d10af9295e0a1844a94ab11bc0b182e294a70e34528c2d50539293e1ea83d70c91) (ReplayFast.packedGroup 6 0xae452ac29f05311c1619086308dfb093410346fb829e0482371c083002d19fe0d7810903e519ee33f867b03e51b6623d83a88d67010417e82e08d5f085c3ae46ab80e200da354c2bd040919ae13c820c8ccb084c15c820e8cc30ae4232465f896612b40e381f08cb312d425581ad0991195e05683be8cab0604246465384aa193e10f820c8c970ae410246438852087c11083190c620a6c16882ad070d18f605e80a88c6b0abc14d452388f6148a18cc31106320e1a319c4b309920754270463188520a72317c3c70c2918b60618159016518ae13f84168c5304cc0834627816e187a311c1d903ce05ba310c4cb08c9187e20683a68c3b03b430cc0c10161185e035805c8c2b10740394613829e17a2303c21303e912c626584af89620e3425746018172026a2fec2170ecd17ee0a880aa8aef15dc10345f9826e027a2fbc3bb076e06242f9c2fb091917c618482928bd7063402d45e9826e04722f3c0b9014d178e10a82048baf086410245cb816e02ca2e1c47b087915f605a80b100f2066e0be816e832b06540cd81f28af7036c2b84579842e08122b9c2790ae515de1268465099610222b9c115152115c605f809a8adf052405a40998292046c05780b7013115ae05b809a8a430ae4290456981ea02c22b0c213049a08322a7c0e70a9d15760af80b48ab710ac0af81308a67057c54e452b81ce02c2272c42b09c9148e22f83a30996102c2004521849a084228fc42b033a04ba272c19d153a0524272451d885604ba272c4650526132c18484b482031394080404d811a0132283c5210a0d145629585148a2714cc28943718a460dc2288c51f06e1074e28e8370811314440e94075811201d2296c3cb0a5907c627381f0839f13a40e7455384fa2a4a2a8c2ef0c61006604a801880df02440374087811e021a041c08f0105105e2768416899313a4264449189d61242270c4e709c1123e275848e891b13ac246448b89d6122a040c08f01010216047808489bf139c26f44dd89ce137226dc4e709b5136627384d8898f13a426344c589d21312261c4e90985153e20584048a9b01dc008454780ee018207fc269042103ee07d81d901fd150615c82928a4f11c40b485268a7713ac2738471029214ea28dc4eb09ce0e0c1bc851a8a7704841a78292866f1334251406789d2139c033430d861a0d3c19b453989721c8a19bc4e909ce0cda29ac4cd000114b627484e70646108c2554529826e026228dc42714aa11c21aac3550881145e1c2838304450e6e23d846286ab0e6c1aa450f863e08ea285c4330b95142627484e7063a12aa282c02300850e6e22e839a8a070c8c335449b89361cca27fc323095513f638284ff0e750d56275835509f913fe15e871e89371bfc15e871886ab13ac24d8a7706a913f624d8615073a157227cc4eb09ce0004327839d0add13de27684e90002192424b860689eb12e425044f3842602dc1df44ef8612128a25dc4ef097513c631a85c307da18ba277c2bd05861aa224dc4ed09350d4e27684eb09d20d4a25dc71d057e1aba24dc56914ee184a220c4eb09ce00042948441073e187224cc2c3040d121603b80468907052409044818572081a1cdc4ed09d60e6c2f985e9073a17aa1cdc4ed09d615442a9839b0a9d110627584e70a5215da207c4cd07ed0fc600d804086d701dc00b4355873615aa1a9c6510ae20e8430b434f893612640024337861a18b424b862a861b13a427385fd0c0212542ff430b8afa0fac2bd42f5819e125c2e242ef87e20fbc00042498c4618841e98594844f1104223838e83e30d6c27041cf836a131a0dcc27d06760e1a080c101081d069e1e0840882f3107c158829a80cf108c256400583de0794002806682ef03a43864005870a07bc33284e909da0e0c1bf81e50492092c1e2800504be083411483910ac1001627384e9070a07bc0f88019000904e606e824906d90416351869d08f61a92072c42514b9001629d838509d2139c1bf800508fe0e4412580e50c51032e37d86ab057e1c52045c41b00e70e4c1c74005800213a42738385070607bc0f580cd044e15e4002861e80cb036c366406381b61ac2027c421028604ba01dc23b00730f14125403389ee142200fc6c1031e1aca00ec00109d6139c307839d0ab5000e3718725029a1bb2000c0030d16139c27680010a8e13ac27480270052041a001c4e709da00042a384e90caa13ac3298433086a179a000c4e909ce13b432a84eb0ca60e140f881ef03d607940ee801d0062006454585390a82000c2268659000215cc00f868b086a178c36c803a80070e14001837f0491001e2788104800713b427380030c7a07bc0ee81e503d600740188a8b09d601cc1c58033000e0edc066403389da139c33580030c7a01cc275865303de07740f281eb003a00c4545854102f20bd4031864b063e0c8c2748655034e0cdc04584e307060de403284ff09de14b45528399090a120c218843508aa178c21782e5024a00ca001c4e709d613b432981ef03ba07940f5801d00622a2c2a0817905ea0e140f880190a7213a432a808b09c60e0c219803909de13ec296804f090a000c1cc82290c3101ce27384ed03de07740f281eb003a00c45458541070a07c400c85390cd6018c325831f00e61864001865880e713ac274838507060dfc11482b7005a0e4c22540638cd6)) (q (ReplayFast.packedGroup 6 0xf9c29d872c87cf04e427584e9099a001422f8293051e10cc1a7829f0e5618a408f43b182720e2c27584e703de07ac15c846f0e5a0dbc26683e7041e084412683f701ce02c41d880cc8a4b04e429286ad00c6124c1c5852f0a5a0ae422e864d042114b609c838b0a4a1ab4296852f89d6139c0b184708a5b04e41c5872d099a14b4098814908c914b61bc838300c604e429286ad09261cb4266852d05c20e240c684a30612193411d452d82721cb42328149090a192a292c13900c61c5c1c584eb09ce0e0c1bc80310ba61ae429682e50e5a149437784ff0e5e1334002864708ca0a3c0a48433025a050c39544ff87160e2427484e709fd149609c872d00620e2c1c484e909ce04642a58525031a1334297452d82721ae41c580630e2e174c27584e708e214b40a4872f0bea14ec37745f587d204e42f786e5153602aa2a5c38b0a9604822e9c13909d6139c15c82c108de1cb22a5c13909d6139c0a4814f152d018e09c80630c121ae2031c38902720e141bf854b0c4e174c20681390712142427481ef03ca07740d180630d82037c35b86b10726036c2fa86bc8cdb0f4c32ec0df0b21018e1c583890a1207740f281a3003e04bc0998063013e1ac22e9c6270ba609341c584eb09ce0004304865d0cda133435a86bf090211ba336c60907121424360465d8712142431385d301ca193612f864a83a304e4000800507a2074422646098712182430d464b82721a7c35386a5099a0004002840d09721a741c986a28c93100c34446278712182430d85d30d76098c348461b863e08e2304c38506fe04e412545f58972163a031c13900c61ae22e9c38902720e141bf824b046d172609c83708b8f0ac414c454b863e092c11c4517849a080a22ec1390a360dba00ec55902721c2c37b854b049a0074388839909d613a42e9870d14e60f1c389845d0e1e12e423d85170c3511762ac86f7003a1c4409c870b0a9609342e385d30e1a13b427384070b9213ac2748449053e117400283d103e9117607387110dee1a6407a86df0156117410245d382721c2c2ac840d0b9300041d184570409171e09c870b09da139c1c684010e1a10341d1800108f61334387841d0e2500762a5824d0dee04e4385855909da139c1bf837903ca07742e3838d0846109c21284010e260684192870d0c4e00722e3c4eb09ce192c237454b8ab2080c37b453f831e0482271c0db0b61133e0a7846288b304e40f781eb03ca077439780db0dad0dc634380db0cd90d4614f81fa86671334398403389da13a41bf849306f20c94324833300020d44275865109c60e0c38884cf08b2115c2fa864105ca00c401e803f0a7e152c046807500660dc22b6c4cd08bd156610e865c8aaf053405544f9872a0e3a23ec149026604b21cec3c1071d00761ce801d069e13e21cec4ed09d613a423e834f092a182c306839d0ab111f627484f708fa0e742b684970aad11f627584e90c9a125c304444183de077405980f88273110409c40f789da139c0f781dd01f203dc131840080cf07940ee80670a5a067a220c44108f916ee1e2838e8a1310a4284444195860e4422083c50b2e0e141c181ef03ba03f412f82290419165e27684e704ba10022c0c16f016511062208acf072a1a2a278c25f0d451106339847d0b2e13ac27384f108821ccc072846f15961c62220c44108fa19cc2788acf072210c427584e70e4a0394237871515921552220cacd08fa13c42c0809f013604cc09b80b70176110405886e6888310c41c1837f01ca0adc2e382a50b7607e410984408b8f1bac2f786e08b0311f427884ed09d207bc0f581e503ba03641b6823d03f61a3415280e50cf513c62cb8689027211f42c085c708f613c412f85cf016a02c40a480b708c20fb455845c7959e0e4409c847d0b921a722c0cacf07221a0409c847d08f61604278840f04be1a9c27484eb0ba62b342188139078a19cc27684e707060dfc255831d04560adc1b685c701b210e404f4acd959e0e4423e81390b2e1b4456686d50d9a11ec278825f0d252b3e5618138959b11f433984eb09ce039423786cb15970ae431cc2a5051d16ee27584e90b750a36152828c8b7b03a4053456589d213dc1f685650b79184600c800e8acb0fb42b244f18b0213b427584e709e1174607480aa8b9b0fac2e8450b856e142a2b2c4970b99110627684eb08820fb431c856507421842564c715054a1c8a2e4c25f0d2916ee2e385c9086a16ea563c71d099a1c7a339c38b09d213b41c68672958b1c9c266872495430a940fd46959542004a2e7c0e90d290c2e27684e70615160617784ed09d6139c2e783eb0ba914c62568734827313b4274838506fe07bc0f2813888fb11f4298430b8b320c2c2c0459985de13b4273859907da1672339c27307c511f627684eb070a0e0c1c8847c8a6314c43398ac10d012b0e0f284ed09d20f141f181ef01b92b0610a81f68a6313b427481ef03ca08f4298459789da139c2cb4abf87fe138255ec181091d2aee0d5806e95730ce41944ab7818602ca087c10f082d03ee07d80fd021602ca55ac1c901090f7620683dc956710a4190829a956311ec1d24aaf802e2aae0088aa9821a00622b7c0e70add2a9e1608292954b084c1074a9380f203c400b4a8b85820a3a1f9c40d0746115c1f94a87829202ca53bc483016929760a880a894af) (ReplayFast.packedGroup 6 0x63c27a860b06120fb41f582f5061a16fc38a80fd04be08fc37c4385800a00043478139003e139c0f781e503ba0e1438b83d309721c6c21081a10dd60ec60c7865c870b001400f868f027213ac27381eb03ca077420f842d03420e14377872b031e183c0a384350bb50e160f281dd003e10b40d0841f000a0004347813909ce07bc1e984b9153e1972185c4b90e610bd609c83850e2d088e27684e904461772179c4cd0de90a36563871884930f241c740d982721a1a00fc139003e1a1a019c4e7069e125c2d7401f803e018c1c7801d07921a2200fc063071e1a3c00f834f0066125400083d3003a0dbc116813903de079406f859901ad00ce347801f069e0fa400e81ef03ba00cc12480f903a208b42e080d901ad0926019868f003e0d3c117868f003e0d3c03184ed09d613a427381e503ba11c42f78149034216fc30580ad081a0ee409086ec845f1a3c00284cd01ca035a019c68f000a133400f834f06120fa400e84ed09d20e0c1bc81e503ba039c07483ed05de154430581a1006617bc352825f0e0602d40af82e90c820a7425d4033803a13ac27386e7006611bc12f82b9040e1b720e8c5510761007e1f481ef03ba007c0e885ef01f213ac27384710292018c1c7813903ca037c124830b01b6174436141d18d1e007c031838f045e133409c81ef03ca037c072824903a212e4229873683a313a40e8859a845f007409c84e703de0794000800506de037c1e9822e803f1a3c17984b9000a13340f281dd034213ac27384f5031e007c37a846f08e20ae4146840d07da0fac376806309da13ac1db8213077202dc34781e5031e052415c813909d207bc05282010db61ba4056820901be0bd4185428d8d1e007427b831f051a1baa1e8c18f023d08be11785ae85e7018c27584e907a213f4224844b053e04cc347806309da13ac27f818f0dea0bcc26686ed09e6181c1db44ff8d1e0cdc08f86f489fb1a3c39b8a9f066d0f4627584e708e205241e88a9f02421bca124c01d045a08c4124449b803a0f242cb445782660472226c23b04220f56184854087a3018c27584e90a890e16206871886df13cc226424989da13a412485950b5a0f442d5424981b213b42748a4f04910bce2068534848f02f4053423f80c629e2072c13909fd00ce2e786a0803b1b241b787090ab204e438584eb09d20394387801d03ee07e41eb829f0c52027a00ec0e50e1e0e141bf8139048e0074386870b06de1c24206855909da13a4312823f03f213a427584ed0ca20e141bf8139048e1894031829f05e6112420f841b083a00cc38940e5803a1c3409c870b06de1c242068559086207e430f83a3086602dc072436f8d92018c27684eb076e084c1dc80b702721c2c274809b013a07dc0fc813307aa0f5c14f81070ca210dc387401d803a04e4385836f016202dc36483df81b6026a1b7c01d01ea1a620bbc42314b1007600e80e70dbe018c27684eb014e02dc1dc8a60803b1b7c03184ed09d6139c1b781770dee007438480e9076e1c341098517080d05de34c836f0dbe05dc27684e70bd90dbe1b786950d310dbe36f836f0e1a018c27684eb07be1c241dc80b7014d0f7e126813907ea1c2a1b7c69900c613b4273840704d2093437b801d14f21c22124c4ed09d209221a9c0bb014d088e2c483d50bc1018e031867683a313b4274800507d616ca07bc2a503f10396384870f09da13ac274838507060dfc328835308f6088c38880e50e0e0adc152863a80c709cc03181d10712165c344406380c60e2427684e703a21bfc20082630d2d018e0e8838909da139c32484fd00c60e2c1c4813901ee149c22b849b06de0af41ef449b89da0e2427385250dfa100222bc3790706018c1c5838901ee149c17080e708ae074427484e70a5a126c2d480d7031a125c298452d86f20e0c031838b071203dc29382e108ae13f427684e70802098c29682bd0d4914b6273838909da1004131838b09d216942d4851b07a2164c11584ab0b461254353451b82721a7a22bc1d100c60e2427684e70b92146c22b84028a3713a40f281dd0a5a146c03386f103421cd40c7858e8a5b13a41c1837905c2126c2d3445789d213b42e484eb0b6e00140e8806307160e24273838306f203dc29382e10b4e126c22b840104c61a92293c4eb09ce0e0c1bc852680cb04e403287208a4b074434444ff87be1cb227ec0630712074438c84e709da100422cc2630d3507462e481d087bf036c36a43b1800a13b427485cd0b8907461d881d100c60f7c0f781eb03ca077433d43f380e2039c00b43df88b20fcc1d884ff09fa12541ef44fd8716139c27584fc89ff0e2411e823906120e2c27384eb08b213f62a0846e88b30fcc1d8845909e6133434644f380020f44002445989da13ac22c84cd000a12e427e83930da6026c27981f689fb000420684eb09d2117c366809f03f604cc14f810688bf0004002840d0a7111661ee872507be0e4c25c873687e7139c274838b07120fcc2558063076208e411e845908be0e4c1ee872688bf1c7c550873887e70fcc031837f06f2140c19343f388be0c241d8806309fe1c7c39d829305220ae427e820f0422084c12683f3054a1c9c1c9873888bf0c24031838b09d6139c23782b90a060a4c38f43b182720ec439784ff07ef04e435c43b182721ae409c80630e2e0e2c29286ef0762))) (q (q (ReplayFast.packedGroup 6 0xee2001c01d0002036403184ed09d613a42738003077202dc01980650242063425783230d61019606c807509d613b403183b9016e00cc1db821301ca05240a686c3019e1aa43634003803a00041e5800500ce036405286cd01fa019452d80330292000c05b8441013103960f580050002007c20e81e5028e07bc09c80df003a0f2c03380d9014a018c27684eb0e661bd407286d50a5204dc05b85850772103439240fd803a000400284e909ce1bb4090818d082212ba067c0a500ea007400083cb03de077405a80fd04be1132052c00114ea093400e82630796165c03a800500ce1a5c53886a480eb000400e83cb0a1201d422c8a7480eb007400083cb0a12029437c83790706001403382e1003e107438d81390e2e1c7403a871508f613b427581eb03ba1c6417a83a5074618fc05b821303fe0d541fa852b02d9029600e80010796142400f841d0e360014033871d00ea1c5423d849b05ea0e8c109820d04be1a6a03ac4eb09da018c1dc80b70272007400083cb0a121c5c00f841d0e36001437586cb0067036c294401f800a007400083cb09d2139c0f281dd095612b4191819e800b007400083cb00c629f2000c01d003e0e34000800500c6165c23f400580661a3c0c7801d003e0e340008a73049a165c00286ed0dd2080c10c865a800b007c1c6801d0002165c2168427084229cc12680050e021c6c5388736800b007c1c6801d0002165c53982630d2e007c1c6801d0002165c216868f000a12e41bc8383084e0b842108a7304c613ac27481050d4a1a6c15e86448067001400f838d09da139c000840301ce0074539826301ae036c3494005803e0e34000801d14e6098c28d4001803e1a3c09c84e703de07940ee8075000200140528421034200cc39486f107a60ec2019c075000a0004347801d0272139c0f781e5024e033c1b783d30252037c2ce822b006504a609c801f014a108403a80050002033c1e981e503ba068427381ef0cb9033e00f80a5083604e4067412785de007c052841b0272049c067c0cf0e59049e00f80a5084201d400280010d1e0f4c06b818f0cdd033e0f281dd003e029421081a100ea08fc347813909d6139c377818f07ce048422d860e814b01d4002868f0272007c1c6801d03ca077406780a5031a06840948427024e12e43968153066e103c184824d0475054e09c80e7016a2a6a093c01d03ba0794052801f0342109c0c6868f00ea00140678139071a018c27684eb0e561cdc22f83b7066e084c184823b049a13c41018700814b1a3c03a8005019e000409c806309da13ac052872b07a6117c1dc80b701361b4a052c68f00ea001406780a5069e08fc1448139003e07bc0ee84b9031e1bbc213872d024e054c07c81d10e4211ec207856d049a0ae4108845c83a3018c09c84ed09d60ee405b80ad0d9e04ac0b9c1330139054e03a8005047e0a2427584e707060dfc28585d4824f01d4002868f097204e400f84270e5a08fc14484e707060de40738a9b016a04940af82e50d5a0b0453485de819f04e41858728814b01d400280010272139c0f781e5014a19b439540a589d6139c03a860f000a1a3c25c8433086a0fdc30185db005613bc02f4075847e1a3c09c801f09d613a40f281dd014a106c21381a100ea1bbc395818f024e04e403a868f003e029421386ef031e08fc20d872b03ca07740d084eb03d612545368a69028e176203ac23f003e0294213841b0d1e01d425c86f3092a125c27584e705260ae42418474819708f4126823680eb032c15c80750d1e0d3c149823e8197007400f80a5084e01d4117838d01962a8c20683d907b608f411b824d019e0fd2065c4eb00c613b40f781eb0772031427584ed00c60ee405284e708ea007c20d842700ea2a7c347834f045e07940ee81a1047e04e400e84e903de07ac05680df028e07442b2822b0b82088c1f68a6b0ca101d6347822f09a613440f281dd003e029421381a1047e0a2400e806309da13ac27481ef0c160fb41f5840d0b7e17fc07c80fd0142097c006854900ea11ac05681690c0a0ee4065407589d213ac306845509ce0e0c1bc84750bca0b8c0b9803102a601d4283850c845f07940ee801f014a109c0d0841b047e1a3c09c84eb09d21ca439886f10972063c093c60d09d6139c090814908ea047c15c8437051d0296344868f003e1334052873708420bcc0c7812701ce03a453b86e6824f1a3c26680e50d1e133400f80a50e6e1084179818f01ad029609c868f099a1cb427684e90972029413980e50b6502963478127031a007c11f8289086210bc26681390e5a12e403184ed09d613a40f781e507da0c341dc80b7045e04ac0a480a50dce02b406f80e50afd08be21881390e5a1a3c25c813314ce10fa093c01f047e0a24218842f02721a3c266872d097213b4274828d024e08bc305428d847e1a3c26681390e5a12e41468333045f0fb4117433389da13ac27486510bc210dc31d428d88620a241c1837f056d08fe00f868f02720e1411f841f084a0ccc1468729099a1cb2199c3330e6d0a361c2801f047e1094347842d05e6063c25c828c861b103456242f385e61bc2146c1e503ba007c11f842d03420e14212868f027213a40f780df0b1e036c07284cd0da108fe1c2868f0272007c00e84ed09d207bc0f281dd0e2e1c64146841b084e1c6c0d086eb0972) (ReplayFast.packedGroup 6 0x176605b80ae89431764250449d899a1272314c2850451177e0c78a6287cf12f42ef83e68b2f04cc2cb844e8c4f02e4054462582961742307cabd089d18361b084de8c170f5411a4231849a08c2303c29f0c0d182613485690b1e176c1d9820c8c0f11e42274605879608ea301c37d06ee09f419382348bff05242e445f58836121c22745ef85260c2411a4441854a11022f6c2a515151796243846e8bc3087c20b4001874600022efc4ab0383070427045dd868e092a2edc26901ea0de4117418588a211240c280fc84bb0f2412e45d9896e04cc22845d594020e444ff45d385be03fa2e7c2a509dd17361c582df08e508660e583ff043117260c681208b8b21bc1ca886a8b8321441c8884e84af099c12b800485b30b6413382108b7f099410845b3864608e22c7c26901ea15a40f4c58f002500760f4801c80db01b4017401d86fe097c106801d042116c60df808281a7034c08f45af872a0e4443c45ad86ce020a240c24d090116ae1ca881a8b5320b41c8882e8b4f0a940f245a58586178a2d1c3230475167605c809c8b3708f456045998406032c560459788f20ea22cac0e70bf5164e05a817d0161163e089857e8b0b09342aa458182b602d21ebc2a507ad15fe05880b502fa0332274c0bf09d1145e10b85168ae705a40594565842e03da2acc217040509ae1b9837d04d5155615f82068aa30724041454b846e152611e81fa8a8b0afc102453b86e60dec171453986b22ae229ac2d5041d079e0ec81e7018216021c1c25b0705066e05a819b016114b60dd852c89ff0e2c27f453188f6133a297c0b5021603320b6c23b07da05b20f5c15903d602ca296c1bd016914ae1c4841501da1012110c2c50442083a294c0e7015d149e0e584de87af04dc1eb443d826e14921d0c09d03f20e8421e4525813a02dc543811c8a37057c096450d82c204b2285c0e90bf513fe15584fe8a130af4147450786720d0411c45038176297227fc2c5053113f616482ab0531097612e82ef84760bbc11b44f78092002a27ac2c9053113ce10384f1849a17c411d44ef8aaa13aa04cc31d0132065411d44ed867200121a9c0bb06a60346068809a89d72a940fc44e9813a10dc1d4443f8572178a1ebc1fb087e0f5c04f44e7857e178a271c21703f1007600e823a89a70afc31c44d1852207ec184823d0471038e0dd80e2819310b414e40c78192079c0634075878201d204cc3cb01310da62118a7a82a7108c0a9403f838a00fa0e6c1cd06d102960c580a4820b0bec08244bb885a04c2196c42d025d073e1a581ce86570cb41b9832a895b03b405a449b8586081224bc16901691256210844e86b70d6c26f447f88462a12236c3c107ed11ae1e084130805119e21282d30539117e1e08a8288bb098c04a445b899a119222cc2bf052511160b08427025a109c0b083c709aa11c40c280b308b211141c7445982c2109c26a847114f60bec24883c7075e0e3a229c17b02e111361c2800488831554108442f832204ba20cc229050609f41b64319881a0c6201fc03f06c6020a208c169045d1036107827704210fde20d84f887db08e413a823a87cf0f0c20e84bd09650da61b484dc8457143c18f838d0539065613a842900ce10a431881950535076e15582c9052d02561e4823a812719d40ed80950456093410382b9057e023c04980430ccd08c6073840e845719c404a822b04620dfc3314095812a198a0f6c3910495025604a808f002107a604a808f03c7097c00841db8cea07a40f181ed03b619ec18f866887bb121c22543d9884204b21e9c29f005d0ec602e8668818b02b406243a58856064c25643a3830605ec05942eb843a07e2071c003032205ba070c0e103c2038a173c2eb06ea0b9a1c3c38d016a02cc0968131037a042c0c1814100050e1617f82f7041d0e0e168821086ff097c11b43798422101420383c701b10dc620c866b15210dbe106821105f208a21aac3c904c608da1a7c2fb09150cf60b280b484ff0afc147410f84fe043a199c17f01650c66114820e861b0cf4263430b84fa2a3412541ef839607ba17ac36505e7071c26e42ef841a084400ec35700390a36140801884e708740fb423f85ee0ba2117c0f50169088e16f804484330d9426f41ff842e07da0f9c189075e03320f7c365157d07ae0c3804083cb08540fc41dd863a18c20e8c06900b5007617c801c8373060455e849108ce13e20cfc42d0531065617b816d86be00120a9c4d508dd051e20184090ae602c209cc1bf06ba01640414129840a116c0544127885604b2082c4690ca903f617d848e81cb0b5c212829881b30d840e3846d09b9033e05e83a8814b0c1c2484099863a08e203ac4130809019e19d834105350196061815b01650006000867e80c70004321403380020c6200fc0010329007600081b8800b00041c3400383e6000627584ed00c6000400f841d01b2000c36980db000a00cc39140058002007c20e80a500061cc406c801d07960f7411e8239003a140c000400381b2029409c84ed09d607bc0f280df01ca000c23d80050da210341b885b0800b0194072800308f607ac0028001003e10740f2814703de04e406f80d909d6036c09b858680cb0394001847b03ca07bc09c80df01b2029400284ed09d61bc4362840d09c5000e00280d900c613b427580030d8a1bb406d80338ad6)) (q (ReplayFast.packedGroup 6 0xccc219859f087216da219c437086a1682199c5890b0e10cc2c14187830e0cca1fac3f50ac2187a1a5c1b50695190e160814f006d179632183b686b70c3c00241c7890e179423981c706b51be6225845106022af237bc6e70261031608580c4890303ac0b3848087cf05a402341f5842a07d452b820483df0ddc0f7433187860f9a0c4c38b0311060e0c183308d9f09f400c45e588361792358c3930d9d1a9e21486b08beb0e4c2fa453b84d20832186c1ad061909d619d827488e30bfc35343e7883a0f9a221c48708360e4c22481b30be90b8e171844285f711dc238853b05c60d8c17d80048deb0a0455441c98392070c02046f385f20a1400246f1829a053c48246ef8fe6052c42346ed84c6168a375c0bd133119a60f080f886c3036c40b41c186c20702198c1110199001e1988006837319a40b081b88d9b0c4c15782968257057c03b81eb00821bac010819700061b340758113001d0086010812a8dd701a40c8805a82cf059c0ad8002827b04f40a0800280af050c29b83e5056205e40178057067e2aea2a8c425053914360a4850c89530c7c30d8235071a096c128829b053a021c17b8345000911b6008855100250e76212839c861b12a41864369885a057c0dc812c85c70ddc1c082e282a702ec04e410582a611b41ce810506d1197620e83c30cb91b5e21286d68d3319fc0dcc6e7097500e618b837706e6143c01c8234820b0e441c58389020a1a640dc46e7835214b434b86e68dd304fc28e4057852a015c01746e78746000a372c31d02f11b861c4838d089d1b7e13b828500211b7612982368db70ae41154265863e0a5a042c2650109143609983d88993050c1ec44818c8a1a5c001433d81e20cf21aec36b09021212195c35d09920c9c195800d067608da264c35d1569055e21381570a1a058426481310bee02d236bc2d30dab0a74369c29903a70844206835906720e14002408d811a074a13ac35904ea0012368c303091917861de85e107711b3e243841b0bea0d0c22546cd81d602ba092c42505360a6418782c70009048e09181250cbd1b2e0a6863c8d93003c13d8016810f0174043805e8d8f0ae452a81f88d8b00a402f46c3817e0272360c045014a11ca35fc01f0965166e2cd85b28197080c06581f68d6b0e2c18f86b505391af616a83ae8d770c4c31a46b98d72248416a8a048d730b4c16b89148d6f0ac455946b587160e2418f849105350ebe1c583af05391ac618e829a8cc3032424886808813102410884cb0cc1045608a817d00051ab626a83c7080513761ac826c8397072c26e45c785f200121f2c41f0b8d045e08b83e48d5702b41dd430785aa0a5a0dfc28b0fed062e0c5830700a5021e0df80868d4f0d0413e80048d43204c06d88508bef06a40de80028b7f104c2da45118ca6088400282d10b7d0d361c485f684f709ec346425587da0b5412e825f04b60a5c283826e810b0954002408181020212178c11107c50bb6406818f0ff50a2e06d8804800f0d3414582ed000e14420e9c2f103a500ae1908a9d0056147a293c16905ae0394011c023008911d61ac821087ff01dc02143b580ba06ac0d042df86ba0d8c064421982d20b7c108820f016a02cc1ff8319076a1a8410c847487ff0dd418186a108ea0ffc29346898f7a1e2409b879e8a730a6429c829c8ceb10a45424673879600720fac21503e9023e098812d0a5a06a40014001811e0002276c08f0d111246047867482db023c0b64443811e19ca137c08f04dd0bbe04782ee84af023c12b4099811e026212ec08f04b9038e04780e2870f023c1c34195811e0652031c08f00c500ce0478032803f023c00f4005811e0012001c08f00050ebe047821106b2103414c84ff09d906260b480b308e60ebc0c4844306021242310c149096b0ae41cd43b18c4212d20f7c07b155d024e1e18a88812307bc255408f811e024404983b08d4b0e542dd46a3872a0e72350c42308e51a7e09b809c8d3b0a7c0cf469b831a035a1e9c11b0155012602483d28993058434b448f8986132418883430d0103f624780fd0d330c0414c46978166042c05a469581d602c2349c0ed016204541bc469189860c3417e84c689c3100c13284dc83e313840f8836101911a3e0de833c8a1b109c286468d82260062345c18f12811a2617b8343000902060e2804501011a1e0d984c48a3b064c28e43e5821a101a1a5c34b099105ae058816a8057048c340802b00bd0bf6156867a819f11ec10e80ce82ff05fc17e410187ca03a4080415782ae04ec09640f381e60cf229bc421025d0bf617e8536889b04fc095426f889a09ba340c42d053519d6283867488a712ec229832c85cf0b9c17282f9041916b600785ad002519fe216812c80df0d2c037467b883e0a6a33bc303091519d617b816c8ce70ce417b8357000919c612f85a28cdf0fb41a4824a8cdb098c2a5466b85721aaa301c2770c0502661e5809887bb0e4c1ee4631872618c2334c4250a19199e26381068cc704541b844f9883a0f0c27c465d897a12aa32dc3cb0c29025618480948ca3097c108464d84be08321eec41b07b9166610a85988c9708543544649857a18e22d9c3cb0b65168e1e585a28c8f052c09080d5015519160b380f10169190e1de8115082d19061e2808a8c7f03d403a463b853e1282318c41b090e1122250c4a1023d) (ReplayFast.packedGroup 6 0x404094829f00960e54080816305d61d520b1c1010012154c0b141b7875e0022094c2eb0ead012e025810180120e24094810110bd01b609f82af00d904a61c88129001105862ca8408825316f442e40a589820e92004c0a5025200242d085c10b120a940b0839104fe07c20b0c5890aca1d42004c161014a002c00481b7108a118444441b7836e058409480a50016169c41e846110e106de0b080a5001620e4230885682c304a4052800b02c2214441c884d072a11a442a85ed0fc9058609480a5001600240b08649107a11a42d287e882c32114437846909ce1fc2094c12902c2215c4408391036e21ea0b0c1d507220294005816103e209040db883884e30e2c3638204848311a43f28215044708140fc82b90d3907c600585ae82c307541c880a5001607c42cf816110fa00ac0f9c0990ffd07c62d287fd0d6a212a0eac0a50016210442884690fda0b0c0f84189811e05241cd4129814a002c09481b90b3e079441c4129853e02940dc838b05320ae4005859f0bc620e2052c0a5025220bc1ca8833031220ac41381b7836e0a7c0f241b78716064a0c4c2a502c70bac3a240a5825202945324129814a16a4094839110ba04a41c8884f07221624218800b0b3e0e240db85a1054a152c126827f040e1fac15e887b02c606220dbc3910d6a200a094c6270ea1029600581290b3e06dc42880a50b42075415c81f18af21d420eac19f053e138c3a841b7836e0e4440186b510b906de1c8884f0292162421885a1054a0a3c0c4c38b05720afc15e87eb0d8221ea094c38b025220bc41383951066178c0f282b9053e0a940f8415383ca04d614f81928253002c0a480bb071604d40968839014e039c1c58389042a178c10183a9074e0ae412684790252102c1f78473080a221a09ac13302a5040e0b9812c8017040c09a83950016062442a400b8206075409a83910dee040c1ca81b7001620cc0a480b30d2e07cc066818704461fc41538044844705241c5814f11120a9c239400b829205340a588890fe2002c42a82150712032c43141b7820604d437b8395036e215429f888b10c6166c40441b7820604d40d2c39503131f5c1c48395003a218a081c1030bd204d41c886f7020606dc05d80b7031204dc1ca838b029202cc1d0829f054a06940f8c299105506de34f8102834b06940a5814f104e20ac1698834834b05240d2884d10561fa40a6800b10e106960d286bd01ca209c0a68856834b04643f087e5029a0b4c3774189820604dc37b821501ee07e414f8189013a0e2c05d882b032710fc14c4189820617a4081813702eb05242e5809c820704d437b8743072a0e2c40f821d05d603dc14f881705320ae42eb881305a6040c2988820826b05d409a885e82eb05d452d881a82eb002443f413587160e240c6818f100a220c2d9832307da177425941039026207c3ef85cf0d7a205a052c85f014a21441c48101803a1f4a052c0a50012134c43f40a582021d44004887f014a21ac15284e309d62142080c0a510d60ae4004863910fd02960f8875107160226271829f0532013615c8578809700241cc83968017088c05285cc801310c41ca85ab0b121a0c34281d50a3a012c417821d017e029c004800b0c0218f41d38273020609c40ba81a5020206dc044404b8862075428e8133072a0e4c02587ed0312064c428804d05720c64107805106060c2c0178107036a073c03785b310bd013621881d50b1209cc1ca804b032607c443584310b12075410e85ab0fda11a4420828f05460a8428e8135017e00240058271009a090427d4193831210c40ea85890716064c2e28299054f0ae42eb4193886207542c4839500961fb42eb838b05720af444081690ae61a5c0f9847283130e54218804b0fda16241c9829f05660ac4435828f05720c640c488510c962202025c4310b120754025808d853e0baa025c3950096214421881d50b120e2c2eb84e70572064a025c43103aa162410e85ab017e0e5434283890012002c175827304e2012c19a82a70dae21ac257829305760234120c51304810a9e1ca8881071212bc553833508620a9c28c85158a2a0902186c2d1055a001207ec38b05360e541c9812f061a03f2361c13d024d147621885890d8616aa257c23d061208e442f41f18fda1af442841d58ea20e543aa4193853217120bdc1d503c2064c0bd84af078e07c2247c48f036614722bbc19d0a3e0c8c013805e82c3023c0b0887b029211a43f58701109e0b0c3e8845b10ee0e2407a85768e03023c0b0887b029211a43f5870110ee116c15c82c10e051c062c787d089c3036438040ed8712000c34980ed016204542704703875e21a2380c2f504211bfe09f842e8dfb0afc01b46f78b1216b4310c13701a7034c04f461f826e0f422dec389003a1f422dbc2d3075d16be3f584690b3d16b640c839110351686434839110d5167e4208391107d11f623e80a88b1316bc43f839310e911a60af808e81fb10b414c867f020e060423480fc8b0f1bdc0964553811e18841d7403b868200ec2a94583831e230a062c17d018910ce0ec8432812b093404a446182c2023a1d1c47b08c1023e34b838b011e0e8c09641278a3a049c0aa800282f710ac09884b3025e06cc0bd80028ac30fb411c8245000910e61308004886b02f42de43f5816602d405b80e707e910ce08985ac8667)))) (q (q (q (ReplayFast.packedGroup 6 0x4062b7840e815b1a6411086d7066a10b40808313015a082408483fd0cad042610480b102120eb41fc838e82130d3420140ad841a02b41d583b3071e0fec05840ad86f210040568389077100060ae851504520df413e8283021204bc34384190002060c058410982aa064407184c506da044408480b08a2b0e5c5474313891a195455b42fd86260bf2289c32109f62aca1d4c9d9121a274c1d489de8a1b00ac3ff450181a20b9a1f9c3f3006d13ee0148a9889230b4424844f7832a12ce05c874a81a301dc06844ab8266147a031c3a700c60dd20e0c4ab038212ca279c0ff0d72246c2e98a1c83db1f340cac4f70646168c2d98195047a13cc12f81ed109a07fc3a644f7813207b440044f383da13cc19185a30b6606543e744f383da026445144e98236035a05cc0b9014d07b627484fb09e613dc2d986ed064615dc2d18501047a094c1e5881d1582191c07488190fbe155c54c8821069207b45444501847a2b044bd865b154225f227dc4f309d213dc2d1825f102513de27487f689e71f14274c4f30b6613a411e8ac103fe1d3c32d81fb054a1d52274c4f30b6608f427485a304be094c19185771072191c0fd87e5054a2a6442a834909f2092a279c4e9079600743fe82410e8113a63e185b3047a13a40ff873c89d31f2c233c25d0e7a06243ea42a7857a13ca120c217019502ee06d80bb0135062607485e682c707740b182d1058a06220b1c6a703ba10a418e83cb02c6119c15383430966090425544d991e223a41cd88ee896f03ac30c41d38a76176c0e98568896b10ac54244b1875a1ab21d2c42b02be0e942ad44af845e052429f44a9810a1a4a012c14300490c3610b849a8203194c0398221066a0c3408044a78292116a248c005043e0dd21f0c0db013d00ce1c483e104f200cc255446b87262a241588179094e18c217ac07505ea11aa23ec4210d450dd61ba820e88e705342e8408f811e29f2238c57302d2011405b84f688d30664361446188c218da225c1f9053e165c04e412d884214dc09686f9031a12dc24f443f816202cc0738149081e148422d4439853e17d2204c0b908fa16721f7c0b9015214342ce437586ea08321dac42d075f0b543698a5087530b5407f43a786220bf21d2c6e702590e864f98933148e27142998966847308e41f685dc8183000c06081708733085c354438b829a052c490438786ae171a1c2c3b500c10dd6162825686cb0d9426c408181b62102021c08100850dae212829b09221542198c65d06ca0cc2037c1b500dd075e06681d701f50b6e16d861a824b10940928317053506f60de866903450d860e1840686b7093411a434f861212821a0c25308710b3618f861b046a294c1664335885a1b52197c25f0ca22a5415b42ff85fe0be40cf431993ca12e44ee411382260a32181c955031e258a179c38d047501ce20f807285b70e3414d42d386c221aa033c193000a019c11a416386e60ddc1ba835f02c50b3612f84a8857711c410642b788da1bcc10642a78cb2070431942a3831a12c2120c25d04810a862368019155207643714247831208da121c429062218d2120c2d30381086e20f86a283e30f1411d40d195560daa020c07700420102053c0d1014d074e1d98662834b04c40d4812c817b091c2a780bc83270c5c1ad4189848a090c0024163800a092c1ab8232817b02f41d34135854a207a094c6d90cca0e6a080c39308420e1c30e815502ba000c09e812f035a114207ec41d097e112a03fc35508ba098c19d836b002e01fc19340c78a0e0bfc002404b85be16c2012c2b101f9002e180819e8013002400588170b5a0094152804a8017002c0048811004a16b4063880f08d21f7c0808821025206241c582b905860a740e988128253002408088210016204401285ad07160a6415c81888203002400581b91021031e00485ad071604043ef86bd102604d40634101801216b4080882102520a7c025412982a2002401285ad071612d414c410182020e2c00485b71026064c2d64101853e031e00485ad00970bac3a14025801216ac40f4009801604040258395004a0024422839508c204a4419400980120404012800b018e173c09484610b6e20aa094c38b020702ec0818a64818f16dc2e7883c804b012c1ca81010016009442281d50e8d009602583950202009405f875503e2173c0044025809600240d281f102c6012c1ca810107320024152824108d2031c094847b05420d3c1668567056e0cbc1be8341068a0d0c11485630a8615d42af80250436145428042a1841e0c6433b83850acd09060f882a5020204a4152810105d62a2c39f41f182c604042e2874d03ab087427482ea836f0b6c23a41638202002402581b703e2058c05f80bb04820ae41ca81d484830524047874483ab0e6c3aa41638012040402581b702c607c41c5829b05720e54120830f03aa0e6c43141d58292023c0ea882884830e2c12081038292040a120c241001206dc080804b03e20ae435e839507361fc452e8832848300240db82c5020207c415c808f0292090412b839b00960e543eb42418012023c0db82d1058a0014080804b03e20ae41ca820d04260a0c2a9880902920e5401582f30b6a1b64445845b110907c64328389003a1f620eac09d015204cc0a4867e82c70a7c00486bd0202058c09481010a060bac39f4163853e) (ReplayFast.packedGroup 6 0x31c05e853d156502f606783c7008603fc15c853b042609a432380ed125a02f43ba40ed829a1362067c043078e03fc15c853b042609a409780cf0296063437d80ec825f24244818523120d033e12e894a818f01cc02180ff05a214ec13483a70de61adc236407380c601cc06388ff121e244421a876a818f018c03980c713da27dc4d48957025e27d406787a0825f074c4ef40c780e6031c28589ef086a1e8a063c043018e018c03989ad134a04bc4d5847b02c626bc2b682b91346097c115416395660a7c175878c825f074c4d140c780e6031c285895a818f01cc031894880e7018c03980c7120a24e449588ed025e24dc0678770825f24ac49c86cb025d031e0398063018e242449684350ee9031e23980c682970c843628ab2825f074c3b640c7818e01cc03189030296241c23d81631216063c097856d06120ae414b829f09d5058e559829f069a23d20a5c1d31201031e03988f100c611cc473407380c601cc0b180c702961bc432389c7138211ec29f89cb0e0a0ae42674163818e191c0e989b8829727240a5853f149613dc4cd40c78c8e253a039c06300e6058c32380c70086089c4dd40ed845a26ea063c50b029e010c29f80c703ce270c4e7825f0db614c2063c4290e0a0c8415c814f0242031c0c683c300be0d2c076416380c6058c312894b045b010c12f831d0c0901ce03180730d6e074c0f386251375079e28581b283a70bf4021831f059a0dd4540867a8367053c0c2c53f137901ce039816382c618944a841638a16053c29f895280e701cc4a884f7128901ce28580731295031e0a786fb031a0ec2039c41f0086097c00e865107120b4415b830f055a08d41a3818480c7010c063806304d218fc0e94063818e019c03989df018e019c039891d018e019c039806302c6053c51741638a7e28c2063c043018e097c32882650459031e021858f00e6277c021858f00e628bc03980430b1e247403987ff02c6010c2c780c7029e14fc19741638086163c0638a1f029e08cc29f825a818f010c2c781b280e701cc06380678442019c02140d981c605bc03c806080e701cc0b18043018e19441288265057223ac47481e701b1031e3f38073818e01cc132883a80e701cc0b180c704da0994432426d84ca09b4119c14f023a04cc021841f05fa0e5436a83750572084c267860703f101ce063826502c60fa41e6823300e6099413689951466187c51b426d829e14fc4cb843d146909960218227803a0e34113423384ca08cc511426582c6053c29f8a2504b71edc515857b132d09461e2801c818f094402182210ffe019e12f801d018e0e0c1c6806684a3010c3ff825f0ca208b610682c505a218a423641e782920fd20b1c1e707d2058c3f341e787d2018c0f3842904b60fa40b189db07d2058c4bc89dd01b615c43cd41e787d208b4031c1630852010c33a822103ce1ffc38283211566018c08882e3068a0d0c02f81c1003e0e2406185e0845b08b41f48163144610a4128825b879e0f0c12ac009071d09461f481630467265451480db0ae21ed2116c3e903671bec0c6814f02c61ffc38283210cd601820bdc243022103b60a786fb0546119206cc8f308b623c2043c309031e0cda029c18700a5010e02187c2810b0f1454140438086021c04240c784a2193a056c31f0cc1021e18f82cd0d0208f41a840859156010c043842d01da021445c80ad08be23343af80db0c0102b61da80851172224c4658503018d021621681b9066a161c46982b902920364056808511960e6c46840ed810e010c21681b30372161c0cc80ed02aa05ec02181b3045a021a0bdc5110c3a117c1888003091e05ea116c0ed06f229fa076ca7f09fe10b40768586810f021c45540c78dae234a043c087008610b445c84090ebd021e02187ff005610b40dc83350b0e0ae40a488cf11a6116c46a4043808609743e64043818e22f404380431121021e45e8031010e2282063c0c7119e08b40218896845b1b5c06388cf0132237c0a7853f11c1021e18f82cd044e0e3417783ed04b6021a063c0c7115608b4021888e845b1b5c45a814f1156026429f88b6818f031c11680430f8108b61168892818f1f3406386d70fb1031e0a7823308b6047415c8137041e084436a840d04b60e3420f80c704ca2292119c0990fb508b616a840d152a09b426e822c80870b541d7840d0a6a2a541c6825b04aa0c7c0218192845b0c1c1b38504810f021c1a4826f000a0b1414b42278d6a0b3418f86d5071e0a6c168822d05750776212838e83af1b441dc4163863a0f2c214838f0b6e077435382d10382089c276816304a208ca0d9c1ed117105f634b81d701650506216813108a603641b0412382aa057409380030366048a076c469074e12a2042c47d0dae10b42c38335058a2af40aa815d09c202140f0814106e20cb40d686f9020e0e24156817c810b1b5c348800301da112434982ad01090de61cb8a7f085a161c0aa815d066a0b14374824300060214295436d85620f94162842d004a13240a1860e80870c14021434d826e170a197ca490c2626720bec0850801058e12e8162806710a401940c182fa0302189c2cd065d00ee13e803a8217042c219425584aa2a52171c31309150a561e28560824f0664093420986ae11d20c1c29505c504162128104825f0cdc4844111858a1242084c6cd0009)) (q (ReplayFast.packedGroup 6 0x36c1ef80b70162039c17680d6841705540714209924e24942bd876e83f701c437e41e9857e13c42aa41e7926a24bc2bd877683af075c1dd41db84c603d4089835483b315ec3ce41d58f7615ec51d416b8c8a160405a81e902d5018e2a68063046d074e10a82170f61044e0098113016102be007827b0032188c05741d183860c9a0e5c01700221bd411a41c386ee098455741bd842207bc17340cf82ae0074328825f071a08342c382f902be00fc17280cf03c60d5c36782348377055c00e865104be0e34106858705f2057c0f782e4830f061c00141b78b9e264a0d9c20d0c060dba0d5c07702a21b7c18a8386833f0c042374197859e12120c9c2a509f2264a0c2c357064a0dec170417186be07ba0b6c3cb054d00f626483e5007a015a020c0411039058e20f82a909e9054603b8547153206ac0d081bb07e101362a38a9903561a3c0d04041902a01340208151113e0c7c340829f09c61d6a0a8c04d0082054444f831f013205c40b184250aa205b414d4163911e22d408688a881931a0411f80c8809b0104026818302c505b614f82b902d9060e18f80c905721a0414f816d83f6081c11e835a809b01040a88183128202644a3868b02da01342128944809b02644a3816d030a0c244a2853f094605242658779009a11da0c2c29b053e07e410b877882db1334251830902da0e3411d824d0932239201cc31f05360a7417b82e906be00e20c1c04102a2060a0b6c16d0df617f20c1c31f03062084212855105361aec17b829f0682152411a4183863e07f422a810b071a143c126849902f709043b3410b85360a7401482ab021505c618f88fd0f16085c24d899f084a05b629e829a82a3054440a41638ef2058610b822282a301043e281418fee04f618f84fb1532076c14b829b00d60e340b6413b827a0f6209ac3c507ed045e15c847080831fdc40a8041102e045c3a1412f8b6608f40ff4117842e15143ef410d831e1bea020c7c50082045a07cc0770d661212020c12b008209342ac8742808301dc00b854d021a03e40cb81c30081045e3e28117102e1d0c09a84e2822f204440b87430a2e01dc2d180170a9a208c554818f05021b7411a8389071a0c2431d829082230a0413a854c8217060c174836300b9042615e845a81ff12e41ed4095857e155404a829281df0aac09240ed93060bac3c240bd878a0d0412340a980a6061c0b4852f0ae501b62a38077036e01b2039c01f03a2000a036c325067e016a033c6c90161012e000854d0422004403d82e6808710f450d400180020b5402186510ffe000416a804307fe0844107840d04ce0c14084403780ee1412000c6d70002010c01b842d0daa044416882210486042c134806d0095000601b804300ce219403980a9008600dc21686d502220b440008117006e10b405e86d480e700dc021842d00e602a205ec0a1009502a600080a1006e010c05482690a76097407f821305fe08a414180bd02821ffc36f805901bb14f434040bd806e010c29d82ff04520a0c134836d0dd229fc1e383970802101426b80ef08a603742528418815300040508037085a02a41b9837b06fa090c35d86350216064c0258538815300dc02180a90192067c10482ab04ae00141058651017a143419440bd805a1b7c02c832c81530ae401b836d000210b405e8409015223e421a88fa8153054428586eb015102f639f815101d9000601b842d0086000436a82d1022202f408bc26902170df421680430d760a8205ec10b000202f401b8043085a1b54088804b86fa00dc21680430d760abc31a833f022e0694098804b037a068c00781d90031045e0bf803f005e04ec0b881d903861842085c001006e010c21686d502220884036c58700a6057403680aa817b00dc021842d00e502ae2c3815501821a540014001806e010c05e80010f0625cc10e81f9053e09cc0cf8681047a0b444b7830f062500060858037085a010c19a858f0156161c1628000821700dc116850c817b00dc05580bd022e042c3c8883303aa20b208bc037085a010c2c38335058a163c000c10b0ffe000435d837482170db401b40ed8eaa0e6c3a740cf81d6031e08580b0817b143401b40ab8086019e1c1825f066a09941b7837d056d018e140824a806f018c055803700ce278a031c0ab006e019c4868063017a010c07f82b904d205441f985fa817b018c01b80ab00ce031a031c0ab00c602f401b40c78a16277a05ec067134501d603a81cb0b7d02ae01b80670156031c49040ab817a00dc03380c70156177c49140c78c8e02f601b806700c626ec01b806700c6240401b806700c6053c0c280ab8852010c039c17b0da900de021828903fa01cc1f4825d01560ea4055807304ba278c03980ab00c602f401b8042817b09744d1403782a203fc15c8269017a0f0401b84650bf601c426580e7002a101c08b8370817b05440b040ab80e60974021828903fa02f405580c7019e13cc0a6804301fe0ae429d8463042614fc08e893d086e07e2067c647018f02f4055804300e603fc15c825d00c6240406389cd13a2187c4ba40c7829e118c29f89c308f6273a055c0bd008601cc07f82d104ba14ec1348063018e033c17e86f30026039c1c580aa819f018c03980bd04ba031c021828903fa191c279814d0a7e23ca063c25d120206cc4dd40bd808601cc29d821300c6) (ReplayFast.packedGroup 6 0x4ac3f4874d061a21c200ec01d1096001c0ab874b0732219200ec0070256055c01d80eb003a013c3f288570bda2152027c04f00aa1d5c2b2888880ab0afc24d8639042e1d52027c7f30c921fc201dc1db0256055c05a8067029201c401d804f10a61f9442b82c108b5013e37e87ef02121fca01dc859111a0e643ac401d809e082c264401b83b608ca003c01b10b6001c304801b003a094412f8651045a06ac1c4820d15260b2c306805300760c541c3821f0dbe0a0c02c8817037603841698055031e16342c5859107d621b202ac1d51471001e003801b10b5001e00d883d0036076c0248873031e213443686790cfa1d3410b843d019607e44378389071a0a7c10182050942093c00340498082260200dc0631076006c0318049102a10f416c874b10c6106c036885d03b2015415a832480db087405f857b0012112a02ac06503b200b4071404980c6015400d81bd00f2099c078800d070a0c24192804900d617aa031c0550036182400e825104be19441168389041a0ae416580530be200ee549823500760c2c089810f096e0194061802f0bee017a02ac01b043201340d5830900da0634024c60910ce009e432833710c1006e013801b009220e442180f500ce01c42088063045d012600d88390036009c0248055020e0c2422c87e2820f106c1f48645021a01c403d84df05f6018e0a486fd0fc501563a385651089012603b804d07aa0f9a013c01b019a01240138839108e1f8c1868746809327543d0839913ed009e026819b01f2006c0b28159009a0c2403b807901d6000c034805b031a212419b88468037009c024801b0612066c031810701ea08bc033814900aa115c0ed832506f60ce4029802e820f214c18484590fdd018e03b854107cd006e01380cd10a60124013801b019a018a00dc19b01f201dc1848483031a006a066c0f500f305fc03b80668093009c02680cd0c8a0e1403d804900f225fc50180f50ad2164c05b809d026604dc42a841b01c615fc0b581e104b2068402f806b000a0acc2448107089e0e5426340e38c8a12dc1ee8003035a06d402f4079809201340668645070a01c4013807901c608bc0a486fd029214fc3fa40e3943e139c3f740798c8a12dc032800300d2017c0c681a9035a0f7403c8483045d01e63a985651459012602680cd0c8a0e1403d802708ba137c024885302b6052422e804d008205440a484b700f2059a066c04d004e05fc07a885300c71fbc15f85790ea500d609081490bb2026a013c02700c608dc0e283e9006a19141c2807b09be009c031823701c6072c0c281c308360bec0ad80cc830b08dc0318027006a19141c280e303960fa403d84df019a056c17d841b030903360758481019a01a405985ff00bd072e032848100d2017c0c681a9035a0f740c28a5b10a9061621e87f10a8a085c3d940e38c8a0e140388581016a02c40a480b701c612dc0b5824d0396213c0e1818508361a841ca844b043a1e920e5c6fd0ab21cfa071c0b5029216040714035806a009c0318237038b066c192837b00d60ce4029802f026614920cdc35903dd05fe05a819b038a019a06cc0b50b26036201ac23700c6009c0868071006a14940bf811b0dfa14fc491417f8242088c3f3410d870a03c4033402780c608dc1f480270c8a0434184831b09be072c038805503ce0a4429281c3053e04cc20d802f05f605fc0c5846e83cf08ec21e82910a4a1a5c14f8133029200bc37e817f0316079c23741cb87d2191426f806701d608ec148852503860a7c099841b05260ae40e5423b887a0a44292829f02660a4c15c82bf0396079e20d87f0839711dc2378167031601a401741c3887a2152086c0270c8a018c11b83e9070a01ec26f8049029204340ad8151087a061435081350a7e28520c2c121031a026c02f80b700d212040584151887a14940908133031a017c0358069005212040b5824d068215543f881350912199a086c645096e0194071c00300f301a42e4805e809302d417d800d05e500d63f2864310ad009e0c2807900e2018c11b819b01d60034013830900aa070c21e82910a4a0a7c099802f0526062c15f82bd02a21b8449d402787d208ec11a8389071a0f1411e862b006a00a401381cf0186114421e888900921f940868a1480930af432181cb08b6079a01ac05f031a06840ef81ad006a038c350856b016500d621e8525026604840e58247057e09fc0248034848f07fc3ba41cb871a0e240a78509053e11443f840c380d601a4125800304fa030c1dd415183d20542057c1cb070a0fb407880ae830b018c03380f1070a0c240c281c38fca2a9c42b418585260afc0a8c2bd0fe5018e03b8063030a090c0318077067a07ac03380eb000601a402d805d031a05420c2c07707d212dc316833d000601a402d805d031a05441f382dd064a0df413580d082a30614241848480c701dc0a88309062a018c0e18243892e15cc0f580eb0199070e0a8830900ee070c07c814902ca090c0d0801b80b6006c2a083fe848701dc03485c900b5018e03b81c300c61504242406380ee0a4c15c83ff00a202f41a0800500c6005c2a686df050e0e24355423787d208ce020881283b3191425b80650886000a0ddc9e903b2279a067c1bb019d08b612f81bd0357097c10681ab0ca108a650e85a5142d089e432845b10c1088e0a788648443))) (q (q (ReplayFast.packedGroup 6 0x24c409e896480b7001404c80351115014e0208988809f01044bf404381121e6a003c0070086001435b87fe80871b94002401f87be2772003c00703b6007a017c53f132d001e0038005083e00bc021800500020f341c7804f13a6054c4ed404f8002013c50380351401013e0e982708087001c002841f00860014000801a805f001420f8393071e0f34002802f000d01261108840805f12dc017804384422012017c41f000204f418f80d90cf60a7407882a9070a01ec174401b827a00e2003c005000201044c3898d12ee262c0438178800b001c00286730c12006c27c83c3005e010c23084b5011e052409180eb016202dc50e8a1b0252285a021c007000a19cc017898f003613e402189d8805f001c017801b078610ac1e782548063064c175402f800e001400d802f0ce613e401885cf13c100c621e8862805f001c0028673003613e40db401b8036001401780070ce6055c41d8673087a1d2c211886300da014c42e402f805e0014003867310b500be00380050ce6217c00380050ce6006c018802f07be02fc42e40318ce61d2a017c007005e10ac1d281990dd202aa017c007000a19cc41d8007000a19cc00d87ff009e21943f3843d01a60b0454584cf10c604cc14f84790dc2185200dc007000a19cc40a4005800e0014017822f02ba03d42b4801b00e6132c222805d029201c40188049141228341d18a0a8093001c22281db143a001c03883a5045e05242b4805d02ba03d403984cb00b60f0c2bf84150092101202dc925074624a2017c02f006227f4003800500360f0c034802f0062016c0ab822880b700140178031000e0e9448d402f800a006c00383c3005d01261268498805f055c21580628037006c01881db131e28642b480b707bd006e0028031000e006c017803113f900be2bb895c803700c4002815700ca006c0178228803700c400d891b000a0e94003401b800a00c40248065000e08241e5842b0a3604cc1f0801a806300c4003800500b6019c0cc80f5045e15a403984cb00ba01c40ed8157140a08bc0a483a500d624641d1891680cf001c018800502ae016c0ed8067140a0f1c07a814709960e940ed8915045e0524035c2c108c9019e02d8569000a019c003405b800a00c402d80070786055c03b806b122a2814160806e80ef15dc3fe405b80ee1ffc0038031000a147c099805b01231a8404f406580ca001a03bc031000a016c03b800680c7161c031812280ef0f2c034857712c2257c06d85710ef901ce1e38403014a0452038c3a5078e15a41178157033212dc20983910182049c26081af07c5019e11783a502ae066437480c080630014003803100ce055c43282bd078601be27287fe80cf001c033857702ae202a033c3c3054d00c6002805b000e00c4037815700ce28a2037c2bd0ffe066454e851f033a0554099809d016e02c40758003036217c402f406b8a661ffa032c199085612dc2c381550dd2000a018c157079605b4032842b0a3604cc01881570232124c05083e1074101a60ab842b096e048c2c3406781b6027c25587fe80cb07a43f940638aee03ac1d280c680b7204c003805b000901761e38469072a12f420a82f080b701040ed822f02ba0e942b480f511ee01041e386e9022a1614202401d81b617e2002c01d000a216a00ec01d000a20ea02cc04112ed014e32284b700ca121c1c98003028a03f200ec005003a212a027c4b700ee18b419e8072803b00143ff801d00a6013c002800709f211fc02c843d1442139c48f401f819a1ffa00ec005009e001c02987ff003a007c02cc0770485007e3f381d30a89007625b8065003e12dc3228065000601a402d805f00e201dc184885f087a149400e829102360a7c37e81d90fe1014e00287ff000a21940298149029e1f9c07c81710909014e5378121061206342a3806103f61f9a01fc0f5007d013e002881480770f1c2588a88800b00144268005005f001c1e582410e99006e12087b8800b006c0038005107210f401784f910a900be01787fc800b013c00380530ff60f2c19185a30b660fb41308245000a00ec02c8169032d014e3fd83cb064616cc1f6824b00d62a6401d402f879600ba027c007009e006a017c3230b4616cc1f6824b06f6141c035805d1532003402980b1005e02dc0b9404f8796013c544852503d204cc03183cf0011018e1e5842300c60c8c02a8239096e019435f4063837e026c05b85730fb901561e583230b660fb4125837b0a0e01ac054802e809f10f41e5804f09f2015402c8781073225a202cc32300f201dc2a380eb03d6007a02ac1e9054e24ea027c1db009e20241e583230b4616cc03c83ed001a185c125404f8a4a04cc1e5841d071e013c0df809b016e02c405980f101d60524090818d0cbe01bc25f8447030e00ba027c3cb0646168c03c8239012100fe03b857c807707a43f14035831e007606d80d701ce00d200cc3651526136a003c019000e200200cc0070ffe0074003825104be194410681b30c0612dc00c81e3007e02cc05b87f70516026a00ec01d000e1ffa00ec007003a1ff40ab803a803b076c003801d009e1fec1768a5b0442202409a8804809f1ff401dc80b057a15e43a0401d8082250a003c007003a00ec067885a8077001c0ab812b003a06f412680cf0c12219c3f38865058221840808226803b001c00e884d02ae) (ReplayFast.packedGroup 6 0x1261c8804908ba0c5c02640618bbe011a02fc98309ee2842014c2b1072611ac0144059854a134202bc2a5136613e44da404780ae01640234057808e00fc02b84670f99015e01f8047000202e43a6874b04ba097c3a9844101d21d5452f84c8808f204401f88150f8a011c12f8441103e13240a485d104ba2072023c001102d00fe01f8047107100fe02b804700be018401f83ef0e9100fe3e58855007e214c0c4874880c3015c02f804700c2109c204874880c31ff442687cb085a006a02fc047109500fe152803e80af204c023c04700ae016605c874680af2044023c057032a017c023842109920fbc08181490ba201643e8805d0fa9016601280610ea5011e023838d085a0162023c04708121d02023c04700c60e34120873c80c7102439e40478306011c1c68059884e09043a687550c921d5a023c183032a10243a680610ea617443aa8149054a134c14780590572011a030c74d0072025439f405f80ae01041e482410e85015e2598814804f0e740134047834a04c4023848500fa068a01ec0bd061e0a52012c2b10286009402b803d0316125202ec3930491016e1e280ac80b31cfc0c487ee80730f2401c845d06aa01fc19d832b03a1015651f8a3d073a290201cc26306aa117401c80d080770b5c20f803b05390136131807480930f240ee4043863e117200ec01d048100fe1e4866c8077106c0e340398702044201ac001019100ce0028970801b003400f4007800e007a002c005003d00be1e480ac804304fc001401f8f8a006600c801f0372006400f87c300660084216802e8043006400f87c3004200ce216800106d200e2013c45f11b1008600088c8803f1f343e7801900420f240138095054e00d415281e50066055c46c801f114d00ce0198018806b00cc0af815701e612b409d88e28067055c44d4027804209743e540218032055c01087d9057a15e439e40218032055c3e580190042173c47184210d4a236c06d83df016e027c058813301ce1a6c29b4021804e006401980350042225a01ac0190076227401a843f08421a9405b83df112900ee00c80218aba057c07d852d0042072201ac5cf113100ce3ea82c10c721f5c21085870292116c3ed4027803215dc3e1401f82be03cc316861d0006064422640198f8a007c45e87c30032007c3ae80270032007c3ae88bf0d5e1aa44638545040a045c448402f81121d7a00fc01f0f8600643e6802f0e7a00cc1e2824080671f6c0c7853f02921f4c06d83df01ae02dc294402f8cb616cc11e81ff15821d82014c487083e11242218690804f085c18f84e303ee0a7c11e82da803f18843eb401d871a022200cc7c50f961f243e6801d0032007c12e87d5031e00d409087d302920f1432080b505de08c43ec40198f9a09740c781210292006200ec7db003a22a4013801d1175009e00e802709f2230c06d88bd0cb623042b8875c804f007446280010b9e22fa00ec7cb0f9a007400087ce803b097401388b1005213e432d88af115a227c1fa85ff003900a62e788b2804f007c27c841d0cb6097400c8149023a04cc3e1825d07960c8c2d98239061601540e0820e803f10f43eb401d87960c8c2d9866f00bd00660be80b4801b001400c800d013220ea00cc00d0032076c41d4019801a00140038019084a010a00cc00d0082001c0028645003201243228019084a0c7c2a8829b058e1aec01480810682017c11a818d0226039c06b400d801a001404c87ff000a0034003801d0082026435b814b031a296c431401d81ea15a41e381770d5a135401d8147034e04141638032801b0074257800c803b00340ed8866801b00340038005084a02243a5400d800e0014322800d0033109400c400d801a001c0028425003a00d40448750803b001c002842501121d6200cc3c506d60c3c18b80bd09be0e04163819f02490036020822f0292076c0174007800e00343ff8005003210a4000805c8033001c006883b000e0034002801901ea08bc2b4821b05ea052405b801d023a04dc431401d8002264c4bf89951322085436c4019800a0004003800d009e10f4003800d10c60074002841f000e0034000801906120a6c14e82a905d20d8c1af87ff15260e1200ec007001a0064184804d0ffd0066433818f004d00360028099000a00343fd8019087a00140068809078a2ab2006c3c5027a0c7c28780af001a01e200cc1db000a00041194007800e016400e8569016e007c00c8005003a001c117814900b204843ff818d064200fc030401d800a001c02c8001009e20ec00e885e8033001c02c8019045e15a40a480b700b6007e00f897880b717a40174019800e01640028001009e016c4f189df13ca133418c849f031a127418489dd01b61ffc00c805f039e03842dc405b80b6187c515405b806a219a02cc0050132016c42080050002076c02d805901b60f7c04f80b702661fec0028431000204f418f80b1016603c4075816f070a077c0c0807b001a130c06f822b047e0cca02dc1db000a000421e8041130e26344c2898b00a713340c784b9093d001e0038053144e016c002842900021ffc02ec3210a26042a02dc99313c200d451a4053800a00040ed80530132016c50a8a13006a275a02dc0050132076c000805300b627ec4f889f513f20f7c05b8959027a244c05982c3094d016e002809900b62914521818f0df6)) (q (ReplayFast.packedGroup 6 0x1940038003001600440c1877a80230584003400b800601944144003800e0034012801b06d206e4010832d00a210b40ae8155003e12dc001842f024e002c0098011018a1b22008c3890036007c25b81b906d200c41be8377002200d2010c15d02aa006c00f84b70041004e0dc81550036007c25b815d06d2004a003c03700461a6401f8007004500fe01f8022806f008c01b803f8372149c0148001107100de01180070046009401181550016057400d801f096e000c1b4842d00260e24091803700620df41bb80350dfe01c4008c32904a6004436e40318036009c000841700620efa01bc01b0046055400f84b702ba10b400180c50dfe008c00f801586d201c436440138016000c216801b004e00dc06280130bca0edc13c82870dfe0052009c00105fe089413b8285002500de0eb8059077900c617f82248047000441380790002011c01487fd027a1f2a00dc037003e008c01f8001107200dc01f8079037210b4000801b006100de0118047007e01d2011c0290046149c08c8006804700fc03a80010046026402740238002011401f802300ae0122011c0290232000416b80e5006e0c0c09081490045013e41484f7009d011601f80010f9500fe0228877007e014c044874e80a710b420f8425085220fc43c887b00a621f2022c03f02a610b4006804501760102022c0551049006600c87c6807f009c020803f001a01141a989a700ab01ec3e34045804e27ac4df807311ad00fe013803f10ea085402280271009011618f80dc807f217c013c045004e10b40a9803f008a009c21680890e96009c1c8842d0b7500fe02a803f100501560138045085a02243d8405185be04e401a4045800200c4425803f80b6009a018c0010ff9009e0228027007e01b4018800100aa012402b80511369015e02b835300bd015e0c7835314c6283a02ac001008a009c01f806d0052039414f80ed004e00fc000882706a6213a022c02700020e4402281dd078a212a024c96d131a177c4c540458002009c01f8827004e00fc0368031000221642ef8856807f009c000803d800e149c0148838804f00fc01388150f8a00a403d845d007a058c022403f804e000401f800d12d5009e02b804700fa015c01380d301aa0f4a013ca6314b6009c1e7804900aa0d4c2c44055804e0fa401883cf06a60152024c3c100620e4422f81dd083e2932013c031079e063c1a98a5b0b120e74013806108be012420f8a63146501860c7835314c602e43df4027879e16243eb841f00c2009a03ec05706a601cc01d87d080af0034414800d00ae003400e878c80af00c441b8051831e296c419841f072a01f2018c03103e5011601e8045027a015c028842d09f9014600380471291011603f8355047a026402480450292046404c813d00a2047400e8ac10d110116164804480a3046416480010606014203fc13d02320264000807b06060b24028c12102920116028804480fb0ac41a7817880f704640068073007600a4414813d00fa2532039c03b00e600a402084f700f604f403f814d14ca0184512407f80820d4c511407b80761ffc03e801d0efd01ce01d8073008200dc1a9880280e700ec014852701ca0a7c0f2882c806f00a416b803701c900ee0148073008213dc05380d3012e04dc03d808100fe00ec442408181d213a42e8407f89ee201c09e8a2f00c228c203dc0730082034c09b80b909ee00a43eb803b0ec6053403085d111c101ce03d806380c60074414406380f61d12014c11900c600340148001102500a6039813700c60464003800100f2215409a885100521d242bd884e80e7047c0318119000e01cc040813500fe00040c78a0681030004048407f813201e6000884a80e7000442a806302ea17a2031c06300f2203c039861f106605e418f87f880af0c5c1878057017900f618b803c80fb16641c6815280eb0004413406380c601d203cc0750c8e20a203ac0790eda01d441480b911ed01e603c87c080eb01d403dc119001901e608c8075001a01d403c83c904c6143c00e876480f3026403c8075008200743bb861f0ee501e603c841f00ea026403d804100fa02e43bb407d80ea0104044877101a6029c0c780e9012e035a03dc41f00ea02243b44079883e01741aa823d0fd601d420f81f480eb00043f240739052026441b406d800201b200ac01500e30b7c041406f8f4e022c3d640598506105a02bc38101dd00960128004809b11e4231403180ee01d4018883310520f0c02c804c80630f0c018839100ee01d44148a890b460c8c3178330809b01dc018839100de01c44148099105500c602b80790ce201cc27b899100ae01cc03c867109ee1e1c039807900ae19c40008075009a13dc018407380ae07f4039407983da01d43e3405780ea01e402b819509ee25fa03cc07500ee20a42d9823d025e2b043ca404d832a013203bc4f7032a205203ac0a100de0034039404b8002012c0f7820d04220a14280407380e601d403b82510f8d01de039882900eb0004002407380ae01bc1e7800500e2026455985d5011a1e9202bc057136202644144057892620a402b83c309a101c6049800680df0464023802b000a15dc414406d808e2682008c28d002101ae020896c80d3106c1ee86b1085e147c263400b8be6002c246406780ca007c3e340658232011a031c647008d01364db84f7131d) (q (ReplayFast.packedGroup 5 0x1d62004c18f014e0f4429f80970019001e03b8002800b011c001c003000e00060008011000a20a400080050f8a00cc004800f00d60254009800a8023004400088168023011c3e28815032a191c0058009001d002e00087c5008200e402083c902f5002612f864d042607dc11e860b0ca1001e414800700160064128801a800f20a400a882f0012005c0078011023220d41cc800680130f1400a80090c6d005e4148011002e20cc00d83c5154208f41bf87c6802f10844148015002e021441740179052006c27c8017106d006e00a882e802f050c12e83c5072a18dc0968831099a20d200ac7f9002e004406d83df013e02dc099851f106e005441982a5097203fc07b843b08160e7c1098479077e20b200ac011002e036c04f81330a3e20dc41483cf084213240a487450af620b402e801500d220c400781091069005e3fc882500220f5c419800b01b61d142bd882d1052005604f81330032097c27784390095004e02087c50dda24fa005c00f1052004441280d3026e20cc00988370796166412082a7105a002c1c98a888027209400780111052034c09b8833026600640c7853f02921fe400987e106ba121407382b901ae0814103829301b6085c126830903e21e5a009c00f09ce151413f86fb105a085c14f85f500150046000882a801f000400288271096204c05c8195008e1ebc1a9818f001e296c3d487ab078a298c03740078002011c00380051051001e0038047001700040028798800f0004003804700160044002878d057a0004002863910660e4c147829f0992050c0a4804d0929004600080050f25002e00080050f1d001e000800700060044023878f00161e4a008c0470f31002e5608215057a08f4100824d0bdd001e023879500070014000c0010006002c007800703da1f6a001c007004e00040f6800b0006019c46188dd0b06296c1a987d711ae107c02e88cc80171f14003c0070016036c00084f7001e18043ac400f81b6011c0c7853f014e003605180d680170004023802902822052003c003004e217c0218804800300040058007000620a401787f88003001c0008063104d002e4128007800e0034000803d000f000c003802b0d3205740dc842d003e15a407a800b039a003c20386ff0229003e00183690372001c00f856901ea002c028832d005e0934216802d05320ae410380788017005c00782590d19001e001801f01ea15a434c815d0029000e001800b097619fc3738007002220a2003c011000e000c005867f0266007400983e10081004e01387968017004400d80070076209400680068007002c0038003003600ec4128011800e006c01d80468017) (ReplayFast.packedGroup 0 0x1400080030012000c00080070172))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18893 : (runProg 6 (evenMask 217) (s18893,get4 s18893 0) p18893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h53 h57 h66 h67 h74 h85 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u139 := (R Z3424 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u5 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33) u129 129)
  have u6 := (R u21 (R u5 (R u1 Z200 1) 5) 21)
  have u7 := (R u21 (R u5 (R u1 Z206 1) 5) 21)
  have u13 := (R u21 (R u5 (R u1 Z211 1) 5) 21)
  have u37 := (R u21 (R u5 (R u1 Z213 1) 5) 21)
  have good : Claims4 f s18893 := ⟨⟨⟨⟨⟨⟨Z158,(R (R (R Z6939 u6 6) u13 13) u70 70),Z158,Z158⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z7771 u37 37),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,(R Z2834 u115 115),Z5731⟩,⟨⟨Z772,(R (R Z7029 u6 6) u70 70),Z772,Z772⟩,(R u112 Z2071 112),Z3075,(R (R Z6080 u6 6) u70 70)⟩,⟨⟨(R u32 Z1210 32),(R Z7324 u37 37),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2280 112),Z3455,Z6592⟩,⟨⟨(R u96 Z1446 96),(R Z7532 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2481 112),Z5430,(R (R Z6790 u13 13) u68 68)⟩⟩,⟨⟨⟨(R u74 (R u66 Z499 66) 74),(R (R (R Z6957 u6 6) u70 70) u82 82),(R u74 (R u66 Z499 66) 74),(R u74 (R u66 Z499 66) 74)⟩,⟨Z1852,(R Z7805 u37 37),Z1852,Z1852⟩,(R u113 Z2928 113),Z5807⟩,⟨⟨Z936,(R (R Z7071 u7 7) u13 13),Z936,Z936⟩,(R u34 Z2138 34),(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z6156 u7 7)⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z7375 u37 37),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,Z2340,Z3763,Z6656⟩,⟨⟨(R Z1514 u85 85),Z7579,(R Z1514 u85 85),(R Z1514 u85 85)⟩,Z2648,Z5492,(R Z6835 u68 68)⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z6987 u6 6) u70 70),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R Z1948 u6 6) u37 37),Z7842,(R (R Z1948 u6 6) u37 37),(R (R Z1948 u6 6) u37 37)⟩,Z2978,Z5858⟩,⟨⟨Z1022,(R Z7122 u7 7),Z1022,Z1022⟩,Z2205,Z3193,(R Z6348 u13 13)⟩,⟨⟨Z1340,(R (R Z7400 u13 13) u82 82),Z1340,Z1340⟩,(R u112 Z2385 112),Z5053,(R (R (R (R Z6716 u6 6) u13 13) u68 68) u70 70)⟩,⟨⟨(R u96 Z1602 96),Z7619,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2708 113),Z5557,(R (R (R Z6885 u6 6) u7 7) u70 70)⟩⟩,⟨⟨⟨(R (R Z670 u69 69) u73 73),(R (R (R Z7012 u6 6) u37 37) u70 70),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z2018,(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z6012 u68 68)⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),(R Z7169 u7 7),(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,Z2236,Z3262,Z6424⟩,⟨⟨Z1401,(R Z7456 u13 13),Z1401,Z1401⟩,(R u112 Z2433 112),Z5381,(R (R Z6742 u7 7) u68 68)⟩,⟨⟨(R u96 Z1649 96),(R Z7709 u37 37),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2771,Z5648,(R (R Z6919 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z6943 u6 6) u13 13) u70 70),(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1796,Z7776,Z1796,Z1796⟩,(R Z2839 u115 115),Z5744⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7034 u6 6) u70 70),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2083,Z3081,(R (R Z6088 u6 6) u70 70)⟩,⟨⟨(R u96 Z1229 96),Z7330,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2295,Z3467,(R Z6608 u37 37)⟩,⟨⟨(R u96 Z1457 96),(R Z7536 u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u113 Z2507 113),Z5441,(R (R Z6800 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),(R (R (R Z6963 u6 6) u37 37) u70 70),(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,⟨(R (R Z1870 u68 68) u98 98),(R Z7810 u37 37),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,(R u113 Z2936 113),Z5816⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R Z7084 u7 7) u82 82),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,Z2165,Z3141,Z6268⟩,⟨⟨Z1293,Z7380,Z1293,Z1293⟩,Z2345,Z3829,Z6676⟩,⟨⟨(R u96 Z1546 96),Z7584,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z5498,(R Z6851 u68 68)⟩⟩,⟨⟨⟨Z565,(R (R Z6991 u6 6) u70 70),Z565,Z565⟩,⟨(R (R Z1972 u70 70) u98 98),Z7850,(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,Z2993,Z5864⟩,⟨⟨(R (R Z1039 u68 68) u82 82),(R (R Z7137 u7 7) u37 37),(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,Z2219,Z3210,(R (R Z6372 u37 37) u82 82)⟩,⟨⟨Z1360,(R Z7412 u13 13),Z1360,Z1360⟩,(R u112 Z2389 112),Z5266,(R (R (R Z6722 u6 6) u68 68) u70 70)⟩,⟨⟨(R u96 Z1606 96),Z7628,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2719 113),Z5570,(R (R (R Z6890 u6 6) u7 7) u70 70)⟩⟩,⟨⟨⟨(R u74 Z703 74),(R (R Z7016 u6 6) u70 70),(R u74 Z703 74),(R u74 Z703 74)⟩,Z2022,Z3035,(R (R (R Z6042 u6 6) u13 13) u70 70)⟩,⟨⟨(R u21 Z1161 21),(R Z7301 u13 13),(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2240,(R u112 (R u96 Z3306 96) 112),Z6500⟩,⟨⟨Z1406,(R Z7486 u13 13),Z1406,Z1406⟩,(R u112 Z2437 112),Z5404,(R Z6766 u68 68)⟩,⟨⟨(R u96 Z1653 96),Z7713,(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2787,Z5668,(R (R Z6925 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R (R Z6948 u6 6) u70 70) u82 82),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z7786,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2866,Z5770⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7057 u7 7),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3104,(R (R Z6112 u7 7) u13 13)⟩,⟨⟨(R u96 Z1238 96),Z7349,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2327,Z3617,(R Z6624 u37 37)⟩,⟨⟨Z1498,(R (R Z7540 u37 37) u82 82),Z1498,Z1498⟩,(R u113 Z2549 113),Z5463,(R (R Z6810 u37 37) u68 68)⟩⟩,⟨⟨⟨Z512,(R (R Z6967 u6 6) u70 70),Z512,Z512⟩,⟨Z1911,(R Z7814 u37 37),Z1911,Z1911⟩,Z2946,Z5833⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z7091 u7 7) u82 82),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R u74 Z2172 74),Z3155,(R (R Z6296 u13 13) u82 82)⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z7389,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,(R u48 Z2349 48),Z3874,Z6692⟩,⟨⟨(R u96 Z1557 96),Z7598,(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2670,Z5503,(R (R Z6857 u37 37) u68 68)⟩⟩,⟨⟨⟨(R u74 Z595 74),(R (R Z7004 u6 6) u70 70),(R u74 Z595 74),(R u74 Z595 74)⟩,Z2004,Z2997,Z5869⟩,⟨⟨(R u21 (R u5 Z1045 5) 21),(R (R Z7149 u7 7) u37 37),(R u21 (R u5 Z1045 5) 21),(R u21 (R u5 Z1045 5) 21)⟩,Z2226,Z3225,(R Z6388 u82 82)⟩,⟨⟨Z1380,(R Z7421 u13 13),Z1380,Z1380⟩,(R u48 Z2404 48),Z5359,(R (R (R Z6726 u6 6) u68 68) u70 70)⟩,⟨⟨(R u32 Z1636 32),Z7632,(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2748,Z5582,(R (R (R Z6895 u6 6) u7 7) u70 70)⟩⟩,⟨⟨⟨Z724,(R (R Z7020 u6 6) u70 70),Z724,Z724⟩,(R u48 Z2045 48),(R Z3047 u115 115),(R (R Z6066 u6 6) u70 70)⟩,⟨⟨Z1191,(R Z7305 u13 13),Z1191,Z1191⟩,(R u48 Z2249 48),Z3333,Z6520⟩,⟨⟨Z1411,(R Z7494 u82 82),Z1411,Z1411⟩,(R u48 Z2471 48),Z5413,(R Z6775 u68 68)⟩,⟨⟨(R u96 Z1657 96),Z7724,(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2807,Z5692,(R (R Z6929 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R Z405 u68 68) u70 70),(R (R (R Z6953 u6 6) u70 70) u82 82),(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨Z1828,(R Z7798 u37 37),Z1828,Z1828⟩,Z2892,Z5785⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R Z7065 u7 7),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,(R (R Z2133 u73 73) u97 97),Z3115,(R (R Z6140 u7 7) u37 37)⟩,⟨⟨Z1254,Z7367,Z1254,Z1254⟩,Z2333,Z3712,Z6640⟩,⟨⟨Z1505,(R Z7553 u82 82),Z1505,Z1505⟩,Z2628,Z5484,(R Z6816 u68 68)⟩⟩,⟨⟨⟨Z544,(R (R Z6983 u6 6) u70 70),Z544,Z544⟩,⟨(R (R Z1922 u69 69) u97 97),Z7822,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2965,Z5847⟩,⟨⟨Z992,(R (R Z7099 u7 7) u37 37),Z992,Z992⟩,Z2189,Z3163,(R Z6332 u13 13)⟩,⟨⟨(R Z1330 u10 10),Z7393,(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u112 Z2375 112),Z4900,Z6708⟩,⟨⟨(R u32 Z1578 32),(R Z7608 u37 37),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z2676 u115 115),Z5508,(R Z6864 u68 68)⟩⟩,⟨⟨⟨Z660,(R (R Z7008 u6 6) u70 70),Z660,Z660⟩,Z2013,Z3006,(R (R (R Z5956 u6 6) u68 68) u70 70)⟩,⟨⟨Z1095,(R Z7161 u7 7),Z1095,Z1095⟩,Z2232,Z3258,(R Z6400 u82 82)⟩,⟨⟨Z1394,(R Z7441 u13 13),Z1394,Z1394⟩,(R u112 Z2429 112),Z5371,(R (R (R Z6730 u6 6) u68 68) u70 70)⟩,⟨⟨(R u96 Z1645 96),(R Z7705 u37 37),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z5605,(R (R (R Z6899 u6 6) u7 7) u70 70)⟩⟩,⟨⟨⟨Z764,(R (R Z7024 u6 6) u70 70),Z764,Z764⟩,(R u112 Z2064 112),Z3052,(R (R Z6073 u6 6) u70 70)⟩,⟨⟨(R Z1196 u85 85),(R Z7314 u82 82),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u112 Z2273 112),Z3341,Z6576⟩,⟨⟨(R u32 Z1432 32),(R (R Z7514 u37 37) u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2475 112),Z5417,(R (R (R Z6779 u13 13) u68 68) u82 82)⟩,⟨⟨(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162),Z7730,(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162)⟩,Z2816,Z5706,(R (R (R Z6933 u6 6) u13 13) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,(R (R (R Z6940 u6 6) u13 13) u70 70),Z159,Z159⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z7772 u37 37),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,(R Z2835 u115 115),Z5737⟩,⟨⟨Z773,(R (R Z7030 u6 6) u70 70),Z773,Z773⟩,(R u112 Z2073 112),Z3077,(R (R Z6081 u6 6) u70 70)⟩,⟨⟨(R u32 Z1215 32),Z7326,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2285 112),Z3456,Z6596⟩,⟨⟨(R u96 Z1450 96),(R Z7533 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2482 112),Z5436,(R (R Z6793 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),(R (R (R Z6958 u6 6) u70 70) u82 82),(R u74 (R u66 Z500 66) 74),(R u74 (R u66 Z500 66) 74)⟩,⟨(R Z1865 u98 98),(R Z7806 u37 37),(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u113 Z2930 113),Z5809⟩,⟨⟨Z941,(R (R Z7075 u7 7) u13 13),Z941,Z941⟩,(R u34 Z2141 34),(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z6160 u7 7)⟩,⟨⟨Z1281,(R Z7376 u37 37),Z1281,Z1281⟩,Z2341,Z3764,Z6664⟩,⟨⟨(R Z1516 u85 85),(R Z7580 u37 37),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z5494,(R Z6837 u68 68)⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z6988 u6 6) u70 70),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1953,Z7846,Z1953,Z1953⟩,Z2986,Z5859⟩,⟨⟨Z1024,(R Z7123 u7 7),Z1024,Z1024⟩,Z2209,Z3206,(R Z6352 u82 82)⟩,⟨⟨(R u74 Z1343 74),(R (R Z7402 u13 13) u82 82),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u112 Z2386 112),Z5085,(R (R (R (R Z6717 u6 6) u68 68) u70 70) u82 82)⟩,⟨⟨(R u96 Z1603 96),Z7622,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2712 113),Z5563,(R (R (R (R Z6886 u6 6) u7 7) u13 13) u70 70)⟩⟩,⟨⟨⟨Z671,(R (R (R Z7013 u6 6) u37 37) u70 70),Z671,Z671⟩,Z2019,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z6030 u6 6) u7 7) u70 70)⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),(R Z7170 u7 7),(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,Z2237,Z3264,Z6428⟩,⟨⟨Z1402,(R Z7460 u13 13),Z1402,Z1402⟩,(R u112 Z2434 112),Z5387,(R (R Z6746 u7 7) u68 68)⟩,⟨⟨(R u96 Z1650 96),(R Z7710 u37 37),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2782,Z5649,(R (R Z6921 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z6944 u6 6) u13 13) u70 70),(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R (R Z1812 u97 97) u115 115),Z7779,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z2840,Z5748⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7035 u6 6) u70 70),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2084,Z3099,(R (R Z6092 u6 6) u70 70)⟩,⟨⟨(R u96 Z1232 96),Z7331,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R (R Z2317 u13 13) u37 37),Z3564,(R Z6612 u37 37)⟩,⟨⟨(R u96 Z1458 96),(R Z7537 u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u113 Z2508 113),Z5456,(R (R Z6805 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u74 Z504 74),(R (R Z6964 u6 6) u70 70),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1899,(R Z7811 u37 37),Z1899,Z1899⟩,(R u113 Z2937 113),Z5830⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R Z7087 u7 7) u37 37) u82 82),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,(R u74 Z2166 74),Z3152,Z6272⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z7384,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2346,Z3830,Z6680⟩,⟨⟨(R u96 Z1548 96),Z7585,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2666,Z5499,(R Z6853 u68 68)⟩⟩,⟨⟨⟨Z574,(R (R (R Z7001 u6 6) u37 37) u70 70),Z574,Z574⟩,⟨(R (R Z1976 u70 70) u98 98),Z7851,(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,Z2994,Z5865⟩,⟨⟨(R Z1040 u68 68),(R (R Z7146 u7 7) u37 37),(R Z1040 u68 68),(R Z1040 u68 68)⟩,Z2223,Z3211,(R Z6376 u82 82)⟩,⟨⟨Z1374,(R (R Z7415 u13 13) u37 37),Z1374,Z1374⟩,(R u112 Z2390 112),Z5308,(R (R (R (R Z6723 u6 6) u37 37) u68 68) u70 70)⟩,⟨⟨(R u96 Z1607 96),Z7629,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u113 Z2724 113),Z5571,(R (R (R Z6892 u6 6) u7 7) u70 70)⟩⟩,⟨⟨⟨(R u74 Z704 74),(R (R Z7017 u6 6) u70 70),(R u74 Z704 74),(R u74 Z704 74)⟩,Z2024,Z3041,(R (R (R Z6044 u6 6) u13 13) u70 70)⟩,⟨⟨Z1180,(R Z7302 u13 13),Z1180,Z1180⟩,Z2241,(R u112 (R u96 Z3309 96) 112),Z6508⟩,⟨⟨Z1407,(R Z7490 u82 82),Z1407,Z1407⟩,(R u48 Z2457 48),Z5405,(R Z6768 u68 68)⟩,⟨⟨(R u96 Z1654 96),Z7718,(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2795,Z5669,(R (R Z6926 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R Z6950 u6 6) u70 70) u82 82),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1818,Z7788,Z1818,Z1818⟩,Z2867,Z5775⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7060 u7 7) u37 37),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z3105,(R (R Z6116 u7 7) u82 82)⟩,⟨⟨(R u96 Z1244 96),Z7350,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2328,Z3672,(R Z6628 u37 37)⟩,⟨⟨Z1499,(R (R Z7543 u37 37) u82 82),Z1499,Z1499⟩,(R u113 Z2550 113),Z5475,(R Z6811 u68 68)⟩⟩,⟨⟨⟨Z522,(R (R Z6968 u6 6) u70 70),Z522,Z522⟩,⟨(R Z1918 u97 97),(R Z7815 u37 37),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2958,Z5834⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z7092 u7 7) u82 82),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R u74 Z2178 74),Z3156,(R Z6308 u13 13)⟩,⟨⟨Z1307,Z7390,Z1307,Z1307⟩,(R u48 Z2350 48),Z3875,Z6696⟩,⟨⟨(R u96 Z1558 96),Z7602,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2673,Z5504,(R (R Z6860 u37 37) u68 68)⟩⟩,⟨⟨⟨(R Z616 u68 68),(R (R Z7005 u6 6) u70 70),(R Z616 u68 68),(R Z616 u68 68)⟩,Z2007,Z2998,Z5870⟩,⟨⟨(R u21 (R u5 Z1050 5) 21),(R (R Z7150 u7 7) u37 37),(R u21 (R u5 Z1050 5) 21),(R u21 (R u5 Z1050 5) 21)⟩,Z2229,Z3226,(R Z6392 u82 82)⟩,⟨⟨Z1385,(R Z7422 u13 13),Z1385,Z1385⟩,(R u48 Z2405 48),Z5360,(R (R (R Z6727 u6 6) u68 68) u70 70)⟩,⟨⟨(R u32 Z1642 32),(R Z7697 u37 37),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2749,Z5584,(R (R (R Z6896 u6 6) u7 7) u70 70)⟩⟩,⟨⟨⟨(R (R Z746 u7 7) u13 13),(R (R Z7021 u6 6) u70 70),(R (R Z746 u7 7) u13 13),(R (R Z746 u7 7) u13 13)⟩,(R u48 Z2050 48),(R Z3049 u115 115),(R (R Z6068 u6 6) u70 70)⟩,⟨⟨Z1192,(R Z7306 u13 13),Z1192,Z1192⟩,(R u48 Z2254 48),Z3335,Z6524⟩,⟨⟨(R u32 Z1420 32),(R Z7495 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2472 112),Z5414,(R Z6776 u68 68)⟩,⟨⟨(R u96 Z1658 96),Z7725,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z5702,(R (R Z6930 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u66 Z496 66) 74),(R (R (R Z6954 u6 6) u70 70) u82 82),(R u74 (R u66 Z496 66) 74),(R u74 (R u66 Z496 66) 74)⟩,⟨(R u34 Z1830 34),(R Z7800 u37 37),(R u34 Z1830 34),(R u34 Z1830 34)⟩,(R u113 Z2921 113),Z5786⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z7066 u7 7),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,(R (R Z2134 u73 73) u97 97),Z3121,(R Z6144 u7 7)⟩,⟨⟨Z1255,(R Z7370 u37 37),Z1255,Z1255⟩,Z2336,Z3733,Z6644⟩,⟨⟨Z1508,(R Z7562 u82 82),Z1508,Z1508⟩,Z2645,Z5486,(R (R Z6831 u37 37) u68 68)⟩⟩,⟨⟨⟨Z545,(R (R (R Z6984 u6 6) u37 37) u70 70),Z545,Z545⟩,⟨(R (R Z1923 u69 69) u97 97),Z7826,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5848⟩,⟨⟨Z993,(R Z7119 u7 7),Z993,Z993⟩,Z2202,Z3184,(R Z6336 u13 13)⟩,⟨⟨(R u74 Z1336 74),Z7395,(R u74 Z1336 74),(R u74 Z1336 74)⟩,(R u112 Z2376 112),Z4903,Z6712⟩,⟨⟨(R u96 Z1599 96),(R Z7610 u37 37),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2677 u115 115),Z5514,(R Z6868 u68 68)⟩⟩,⟨⟨⟨(R (R Z665 u69 69) u73 73),(R (R (R Z7009 u6 6) u37 37) u70 70),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z2014,Z3009,(R Z5988 u68 68)⟩,⟨⟨(R u21 Z1102 21),(R Z7165 u7 7),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2233,Z3259,Z6408⟩,⟨⟨Z1395,(R Z7442 u13 13),Z1395,Z1395⟩,(R u112 Z2430 112),Z5372,(R (R (R Z6734 u7 7) u68 68) u82 82)⟩,⟨⟨(R u96 Z1646 96),(R Z7706 u37 37),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z5607,(R (R (R Z6900 u6 6) u7 7) u70 70)⟩⟩,⟨⟨⟨Z765,(R (R Z7025 u6 6) u70 70),Z765,Z765⟩,(R u112 Z2065 112),Z3054,(R (R Z6074 u6 6) u70 70)⟩,⟨⟨(R Z1197 u85 85),(R Z7316 u82 82),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u112 Z2274 112),Z3433,Z6580⟩,⟨⟨(R u96 Z1440 96),(R Z7516 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2477 112),Z5423,(R (R Z6780 u13 13) u68 68)⟩,⟨⟨(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162),Z7731,(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162)⟩,Z2817,Z5707,(R (R (R Z6935 u6 6) u13 13) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,(R (R (R Z6941 u6 6) u13 13) u70 70),Z160,Z160⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z7774 u37 37),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,(R Z2836 u115 115),Z5741⟩,⟨⟨Z774,(R (R Z7031 u6 6) u70 70),Z774,Z774⟩,(R u112 Z2074 112),Z3078,(R (R Z6083 u6 6) u70 70)⟩,⟨⟨(R u32 Z1218 32),Z7328,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2286 112),Z3462,Z6600⟩,⟨⟨(R u96 Z1452 96),(R Z7534 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2484 112),Z5439,(R (R Z6797 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u74 Z501 74),(R (R Z6960 u6 6) u70 70),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z7807 u37 37),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,(R u113 Z2933 113),Z5812⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R (R Z7079 u7 7) u13 13),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,(R u34 Z2144 34),Z3135,(R Z6164 u7 7)⟩,⟨⟨Z1284,Z7377,Z1284,Z1284⟩,Z2342,Z3827,Z6668⟩,⟨⟨(R u32 Z1530 32),Z7582,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z5495,(R (R Z6848 u37 37) u68 68)⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z6989 u6 6) u70 70),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1958,Z7847,Z1958,Z1958⟩,Z2987,Z5860⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R Z7125 u7 7),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,Z2217,Z3207,(R Z6360 u82 82)⟩,⟨⟨(R u74 Z1352 74),(R (R Z7409 u13 13) u82 82),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u112 Z2387 112),Z5137,(R (R (R Z6718 u6 6) u68 68) u70 70)⟩,⟨⟨(R u96 Z1604 96),Z7625,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2713 113),Z5564,(R (R (R (R Z6887 u6 6) u7 7) u70 70) u82 82)⟩⟩,⟨⟨⟨(R (R Z694 u10 10) u13 13),(R (R (R Z7014 u6 6) u37 37) u70 70),(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,Z2020,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z6032 u6 6) u7 7) u70 70)⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R (R Z7293 u13 13) u82 82),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,Z2238,(R u48 (R u32 Z3284 32) 48),Z6432⟩,⟨⟨Z1403,(R Z7480 u13 13),Z1403,Z1403⟩,(R u112 Z2435 112),Z5399,(R (R Z6764 u13 13) u68 68)⟩,⟨⟨(R u96 Z1651 96),(R Z7711 u37 37),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2784,Z5661,(R (R Z6923 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨Z346,(R (R (R Z6945 u6 6) u13 13) u70 70),Z346,Z346⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z7780,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2841,Z5750⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7036 u6 6) u70 70),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R (R Z2105 u9 9) u33 33) u169 169),Z3101,(R (R Z6096 u6 6) u70 70)⟩,⟨⟨(R u96 Z1235 96),(R Z7345 u37 37),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R (R Z2320 u13 13) u37 37),Z3578,(R Z6616 u37 37)⟩,⟨⟨Z1466,(R Z7538 u82 82),Z1466,Z1466⟩,(R u113 Z2515 113),Z5460,(R Z6807 u68 68)⟩⟩,⟨⟨⟨(R u74 (R u66 Z505 66) 74),(R (R Z6965 u6 6) u70 70),(R u74 (R u66 Z505 66) 74),(R u74 (R u66 Z505 66) 74)⟩,⟨Z1900,(R Z7812 u37 37),Z1900,Z1900⟩,(R u113 Z2939 113),Z5831⟩,⟨⟨Z967,(R (R Z7089 u7 7) u82 82),Z967,Z967⟩,Z2168,Z3153,Z6276⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z7386,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2347,Z3859,Z6684⟩,⟨⟨(R u96 Z1549 96),Z7586,(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2667,Z5501,(R Z6854 u68 68)⟩⟩,⟨⟨⟨(R Z588 u10 10),(R (R Z7002 u6 6) u70 70),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1977,Z7852,Z1977,Z1977⟩,Z2995,Z5866⟩,⟨⟨(R (R Z1041 u68 68) u82 82),(R (R Z7147 u7 7) u37 37),(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,Z2224,Z3222,(R Z6380 u82 82)⟩,⟨⟨Z1375,(R Z7417 u13 13),Z1375,Z1375⟩,(R u48 Z2402 48),Z5309,(R (R (R Z6724 u6 6) u68 68) u70 70)⟩,⟨⟨(R u96 Z1608 96),Z7630,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R Z2731 u85 85),Z5579,(R (R (R (R Z6893 u6 6) u7 7) u37 37) u70 70)⟩⟩,⟨⟨⟨(R u74 Z716 74),(R (R Z7018 u6 6) u70 70),(R u74 Z716 74),(R u74 Z716 74)⟩,Z2027,Z3044,(R (R (R Z6048 u6 6) u70 70) u82 82)⟩,⟨⟨Z1181,(R Z7303 u13 13),Z1181,Z1181⟩,(R u48 Z2243 48),(R u112 (R u96 Z3310 96) 112),Z6512⟩,⟨⟨Z1408,(R Z7492 u82 82),Z1408,Z1408⟩,(R u48 Z2461 48),Z5410,(R (R Z6771 u37 37) u68 68)⟩,⟨⟨(R u96 Z1655 96),Z7719,(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2796,Z5671,(R (R Z6927 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R Z351 u67 67),(R (R (R (R Z6951 u6 6) u37 37) u70 70) u82 82),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u34 Z1821 34),Z7795,(R u34 Z1821 34),(R u34 Z1821 34)⟩,Z2870,Z5776⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7063 u7 7),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2110,Z3108,(R Z6120 u7 7)⟩,⟨⟨(R u96 Z1245 96),(R Z7362 u37 37),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2330,Z3675,Z6632⟩,⟨⟨Z1502,(R (R Z7544 u37 37) u82 82),Z1502,Z1502⟩,(R u113 Z2553 113),Z5476,(R Z6812 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),(R (R Z6969 u6 6) u70 70),(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7816 u37 37),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2959,Z5836⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z7093 u7 7) u82 82),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u74 Z2181 74),Z3157,(R Z6316 u13 13)⟩,⟨⟨Z1309,Z7391,Z1309,Z1309⟩,(R u48 Z2359 48),Z3878,Z6700⟩,⟨⟨(R u96 Z1561 96),Z7604,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2674,Z5505,(R (R Z6861 u37 37) u68 68)⟩⟩,⟨⟨⟨Z648,(R (R Z7006 u6 6) u70 70),Z648,Z648⟩,Z2009,Z2999,Z5871⟩,⟨⟨(R u21 (R u5 Z1056 5) 21),(R (R Z7151 u7 7) u37 37),(R u21 (R u5 Z1056 5) 21),(R u21 (R u5 Z1056 5) 21)⟩,Z2230,Z3248,(R Z6396 u82 82)⟩,⟨⟨Z1388,(R Z7435 u13 13),Z1388,Z1388⟩,(R u48 Z2408 48),Z5362,(R (R (R Z6728 u6 6) u68 68) u70 70)⟩,⟨⟨(R u96 Z1643 96),Z7701,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2750,Z5585,(R (R (R Z6897 u6 6) u7 7) u70 70)⟩⟩,⟨⟨⟨(R Z749 u7 7),(R (R Z7022 u6 6) u70 70),(R Z749 u7 7),(R Z749 u7 7)⟩,(R u112 Z2058 112),(R Z3050 u115 115),(R (R (R Z6070 u6 6) u37 37) u70 70)⟩,⟨⟨Z1193,(R Z7307 u82 82),Z1193,Z1193⟩,(R u48 Z2261 48),Z3337,Z6528⟩,⟨⟨(R u32 Z1425 32),(R Z7499 u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2473 112),Z5415,(R Z6777 u68 68)⟩,⟨⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162),Z7727,(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u162 162)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5703,(R (R Z6931 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u74 Z497 74),(R (R (R Z6955 u6 6) u70 70) u82 82),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u34 Z1834 34),(R Z7801 u37 37),(R u34 Z1834 34),(R u34 Z1834 34)⟩,(R u113 Z2924 113),Z5787⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z7067 u7 7),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,(R (R Z2135 u73 73) u97 97),(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z6148 u7 7)⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z7373 u37 37),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,Z2338,Z3759,Z6648⟩,⟨⟨Z1511,(R Z7563 u82 82),Z1511,Z1511⟩,Z2646,Z5487,(R Z6832 u68 68)⟩⟩,⟨⟨⟨Z548,(R (R Z6985 u6 6) u70 70),Z548,Z548⟩,⟨Z1924,Z7836,Z1924,Z1924⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5849⟩,⟨⟨Z999,(R (R Z7120 u7 7) u37 37),Z999,Z999⟩,Z2203,Z3189,(R Z6340 u13 13)⟩,⟨⟨Z1337,Z7396,Z1337,Z1337⟩,(R u112 Z2377 112),Z5001,(R (R (R (R Z6713 u6 6) u7 7) u68 68) u70 70)⟩,⟨⟨(R u96 Z1600 96),(R Z7611 u37 37),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2678 u115 115),Z5537,(R Z6871 u68 68)⟩⟩,⟨⟨⟨(R (R Z666 u69 69) u73 73),(R (R (R Z7010 u6 6) u37 37) u70 70),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z2015,Z3018,(R (R Z6000 u37 37) u68 68)⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R Z7166 u7 7),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,Z2234,Z3260,Z6416⟩,⟨⟨Z1397,(R Z7454 u13 13),Z1397,Z1397⟩,(R u112 Z2431 112),Z5376,(R (R Z6737 u7 7) u68 68)⟩,⟨⟨(R u96 Z1647 96),(R Z7707 u37 37),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z5623,(R (R (R Z6917 u6 6) u13 13) u70 70)⟩⟩,⟨⟨⟨Z767,(R (R Z7026 u6 6) u70 70),Z767,Z767⟩,(R u112 Z2067 112),Z3055,(R (R Z6075 u6 6) u70 70)⟩,⟨⟨(R Z1198 u85 85),(R Z7319 u82 82),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u112 Z2275 112),Z3451,Z6584⟩,⟨⟨(R u96 Z1444 96),(R Z7519 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2478 112),Z5427,(R (R Z6784 u13 13) u68 68)⟩,⟨⟨Z1765,(R Z7769 u37 37),Z1765,Z1765⟩,Z2823,Z5727,(R (R (R Z6937 u6 6) u13 13) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,(R (R (R Z6942 u6 6) u13 13) u70 70),Z161,Z161⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z7775 u37 37),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,(R Z2838 u115 115),Z5743⟩,⟨⟨Z775,(R (R Z7032 u6 6) u70 70),Z775,Z775⟩,(R u112 Z2076 112),Z3080,(R (R Z6084 u6 6) u70 70)⟩,⟨⟨(R u32 Z1221 32),Z7329,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2287 112),Z3465,(R Z6604 u37 37)⟩,⟨⟨(R u96 Z1456 96),(R Z7535 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2487 112),Z5440,(R (R (R Z6798 u37 37) u68 68) u82 82)⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),(R (R Z6962 u6 6) u70 70),(R u74 (R u66 Z502 66) 74),(R u74 (R u66 Z502 66) 74)⟩,⟨(R Z1869 u68 68),(R Z7809 u37 37),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R u113 Z2934 113),Z5813⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R Z7080 u7 7) u13 13),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,(R Z2159 u10 10),Z3139,(R Z6168 u7 7)⟩,⟨⟨Z1287,Z7378,Z1287,Z1287⟩,Z2344,Z3828,Z6672⟩,⟨⟨(R u32 Z1535 32),Z7583,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z5497,(R Z6850 u68 68)⟩⟩,⟨⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z6990 u6 6) u70 70),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R Z1971 u98 98),Z7848,(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z2989,Z5861⟩,⟨⟨(R (R Z1038 u68 68) u82 82),(R Z7126 u7 7),(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,Z2218,Z3208,(R Z6368 u82 82)⟩,⟨⟨(R Z1355 u82 82),(R (R Z7410 u13 13) u82 82),(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R u112 Z2388 112),Z5189,(R (R (R Z6720 u6 6) u68 68) u70 70)⟩,⟨⟨(R u96 Z1605 96),Z7627,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2718 113),Z5569,(R (R (R Z6888 u6 6) u7 7) u70 70)⟩⟩,⟨⟨⟨(R (R Z697 u6 6) u10 10),(R (R (R Z7015 u6 6) u37 37) u70 70),(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,Z2021,Z3029,(R (R Z6038 u6 6) u70 70)⟩,⟨⟨Z1148,(R Z7294 u13 13),Z1148,Z1148⟩,Z2239,(R u112 (R u96 Z3300 96) 112),Z6444⟩,⟨⟨Z1404,(R Z7481 u13 13),Z1404,Z1404⟩,(R u112 Z2436 112),Z5400,(R (R Z6765 u68 68) u82 82)⟩,⟨⟨(R u96 Z1652 96),Z7712,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2786,Z5662,(R (R (R Z6924 u6 6) u37 37) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R (R Z6946 u6 6) u70 70) u82 82),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z7785,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2864,Z5751⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7054 u7 7) u82 82),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3103,(R (R Z6100 u6 6) u70 70)⟩,⟨⟨(R u96 Z1236 96),Z7347,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2326,Z3615,(R Z6620 u37 37)⟩,⟨⟨(R u21 Z1484 21),(R (R Z7539 u37 37) u82 82),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z5462,(R Z6809 u68 68)⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),(R (R Z6966 u6 6) u70 70),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1905,(R Z7813 u37 37),Z1905,Z1905⟩,Z2942,Z5832⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z7090 u7 7) u82 82),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R u74 Z2169 74),Z3154,Z6288⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z7387,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2348,Z3860,Z6688⟩,⟨⟨(R u96 Z1556 96),Z7587,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2669,Z5502,(R Z6855 u68 68)⟩⟩,⟨⟨⟨(R Z591 u10 10),(R (R Z7003 u6 6) u70 70),(R Z591 u10 10),(R Z591 u10 10)⟩,Z1983,Z2996,Z5867⟩,⟨⟨(R u21 Z1044 21),(R (R Z7148 u7 7) u37 37),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2225,Z3224,(R Z6384 u82 82)⟩,⟨⟨Z1376,(R Z7419 u13 13),Z1376,Z1376⟩,(R u48 Z2403 48),Z5353,(R (R (R Z6725 u6 6) u68 68) u70 70)⟩,⟨⟨(R u32 Z1628 32),Z7631,(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2734,Z5581,(R (R (R Z6894 u6 6) u7 7) u70 70)⟩⟩,⟨⟨⟨(R Z721 u70 70),(R (R Z7019 u6 6) u70 70),(R Z721 u70 70),(R Z721 u70 70)⟩,Z2028,(R Z3046 u115 115),(R (R Z6060 u6 6) u70 70)⟩,⟨⟨Z1184,(R Z7304 u13 13),Z1184,Z1184⟩,(R u48 Z2248 48),Z3331,Z6516⟩,⟨⟨Z1409,(R (R Z7493 u37 37) u82 82),Z1409,Z1409⟩,(R u48 Z2465 48),Z5411,(R Z6772 u68 68)⟩,⟨⟨(R u96 Z1656 96),Z7721,(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2797,Z5679,(R (R Z6928 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R (R Z6952 u6 6) u70 70) u82 82),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u34 Z1822 34),(R Z7797 u37 37),(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z2890,Z5784⟩,⟨⟨Z894,(R Z7064 u7 7),Z894,Z894⟩,(R (R Z2131 u73 73) u97 97),Z3109,(R Z6136 u7 7)⟩,⟨⟨(R u96 Z1247 96),Z7364,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2332,Z3710,Z6636⟩,⟨⟨Z1504,(R (R Z7545 u37 37) u82 82),Z1504,Z1504⟩,(R (R Z2574 u82 82) u98 98),Z5480,(R Z6813 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),(R (R Z6970 u6 6) u70 70),(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7817 u37 37),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2962,Z5837⟩,⟨⟨Z989,(R (R Z7094 u7 7) u82 82),Z989,Z989⟩,(R Z2183 u98 98),Z3158,(R Z6328 u13 13)⟩,⟨⟨Z1316,Z7392,Z1316,Z1316⟩,(R u48 Z2364 48),Z4848,Z6704⟩,⟨⟨(R u32 Z1577 32),(R Z7605 u37 37),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R Z2675 u115 115),Z5506,(R (R Z6862 u37 37) u68 68)⟩⟩,⟨⟨⟨Z654,(R (R Z7007 u6 6) u70 70),Z654,Z654⟩,Z2010,Z3005,Z5930⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R Z7158 u7 7),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,Z2231,Z3252,(R Z6398 u82 82)⟩,⟨⟨Z1390,(R Z7440 u13 13),Z1390,Z1390⟩,(R u112 Z2428 112),Z5368,(R (R (R Z6729 u6 6) u68 68) u70 70)⟩,⟨⟨(R u96 Z1644 96),Z7702,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2754,Z5597,(R (R (R Z6898 u6 6) u7 7) u70 70)⟩⟩,⟨⟨⟨Z761,(R (R Z7023 u6 6) u70 70),Z761,Z761⟩,(R u112 Z2061 112),(R Z3051 u115 115),(R (R (R Z6072 u6 6) u37 37) u70 70)⟩,⟨⟨(R Z1195 u85 85),(R (R Z7312 u37 37) u82 82),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u112 Z2269 112),Z3339,(R Z6572 u37 37)⟩,⟨⟨(R u32 Z1426 32),(R Z7513 u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2474 112),Z5416,(R Z6778 u68 68)⟩,⟨⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162),Z7728,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5704,(R (R (R (R Z6932 u6 6) u13 13) u70 70) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u74 Z498 74),(R (R (R Z6956 u6 6) u70 70) u82 82),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1850,(R Z7804 u37 37),Z1850,Z1850⟩,(R u113 Z2927 113),Z5788⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R Z7068 u7 7) u13 13) u82 82),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,Z2136,(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z6152 u7 7)⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z7374 u37 37),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,Z2339,Z3760,Z6652⟩,⟨⟨(R Z1513 u85 85),(R Z7566 u82 82),(R Z1513 u85 85),(R Z1513 u85 85)⟩,Z2647,Z5491,(R Z6833 u68 68)⟩⟩,⟨⟨⟨Z557,(R (R Z6986 u6 6) u70 70),Z557,Z557⟩,⟨(R u34 Z1936 34),Z7839,(R u34 Z1936 34),(R u34 Z1936 34)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5857⟩,⟨⟨Z1005,(R Z7121 u7 7),Z1005,Z1005⟩,Z2204,Z3191,(R Z6344 u13 13)⟩,⟨⟨(R u74 Z1339 74),(R (R Z7398 u13 13) u82 82),(R u74 Z1339 74),(R u74 Z1339 74)⟩,(R u112 Z2378 112),Z5052,(R (R (R Z6715 u6 6) u68 68) u70 70)⟩,⟨⟨(R u96 Z1601 96),Z7618,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2679 u115 115),Z5540,(R Z6872 u68 68)⟩⟩,⟨⟨⟨(R (R Z669 u69 69) u73 73),(R (R (R Z7011 u6 6) u37 37) u70 70),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z2016,(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z6008 u68 68)⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z7168 u7 7),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,Z2235,Z3261,(R Z6420 u37 37)⟩,⟨⟨Z1400,(R Z7455 u13 13),Z1400,Z1400⟩,(R u112 Z2432 112),Z5379,(R (R (R Z6740 u7 7) u37 37) u68 68)⟩,⟨⟨(R u96 Z1648 96),(R Z7708 u37 37),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z5642,(R (R (R Z6918 u6 6) u70 70) u82 82)⟩⟩,⟨⟨⟨Z768,(R (R Z7028 u6 6) u70 70),Z768,Z768⟩,(R u112 Z2070 112),Z3056,(R (R Z6076 u6 6) u70 70)⟩,⟨⟨(R Z1200 u85 85),Z7321,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u112 Z2279 112),Z3452,Z6588⟩,⟨⟨(R u96 Z1445 96),(R (R Z7531 u37 37) u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2479 112),Z5429,(R (R Z6787 u13 13) u68 68)⟩,⟨⟨Z1770,(R Z7770 u37 37),Z1770,Z1770⟩,Z2833,Z5730,(R (R (R (R Z6938 u6 6) u13 13) u37 37) u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18893 ok18893)
